import Refine.Freshet.Statement.Prepare.Opened
import Refine.Freshet.Statement.Prepare.Reads
import Refine.Freshet.Statement.Prepare.Bodies
import Refine.Freshet.Statement.Prepare.SoundRun
import Refine.Nilas.Statement.Raw
/-! # The game from Hello on, played on bytes

Prepare.Game draws a table with a typed value for each point, and its oracles give bytes and values apart. Here each request runs on one function G on a label and an
input, which the crate reads as src/hash.rs reads cSHAKE256 (reading). Under the labels commit, draw, table, digest, multipliers, check, key, salt and pad, G is one
random function r at the bytes of points, and the adversary calls it on bytes. The table of the game is read from r. At all other inputs G lays out what Prepare.Game
gives there. The bounds for opened sessions hold in this game. Random adds a function of any law for the fixed hash, with the rule on guesses.

**Seats.** The crate hashes lots under the name of a session and tables as bytes, where the model has the number of the session and a digest of plan and keys. The
adversary joins them itself, at no cost (seat). It gives a name a number before it hashes under the name or sends a request there, and it gives the bytes of a table a point
before it hashes them or asks for a vouch on them. Hello needs no seat, since a name hashes the replies to Hello (Greets). A win counts if each session bears the name at its seat and each such table was at the seat of its point, or if a link
failed, as by vouches for one table in two sessions. No term pays for an adversary that cannot tell the seat, as in a call under a name whose shape it learns later, or on
a table whose plan or keys it learns later.

**Limits.** A value of r has 2^18 bytes and is uniform among those on which no reading runs out. All do but a share under 2^-540 for a commitment and under 2^-10000
else (arithmetic outside Lean). The values under commit, draw and table are drawn inside the mean over all others. As written, plain draws a whole value for each new
call. Tags, weights, digests of parcels and the ideal values of a dealing stay points or marks. They reach the crate as bytes, but a call on their bytes is not joined to
them. The list of members and the card are tested as in Prepare.Game, all of whose other limits hold, and the term for failed links has no bound here (Prepare.Linked is not carried to this game). -/
noncomputable section
namespace Refine.Freshet.Whole.Raw
open Aeneas Aeneas.Std Result Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label byteList padOfStream IsStandard IsReal)
open Refine.Nilas.Code (value)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (Vals zeros seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)

/-! ## Streams, as src/hash.rs reads them -/

abbrev Flow := ℕ → Fin 256
abbrev Block := Fin (2 ^ 18) → Fin 256
/-- A value as a stream, with zeros after its end. -/
def flow (f : Block) : Flow := fun i => if h : i < 2 ^ 18 then f ⟨i, h⟩ else 0
/-- Value number k after a head of h bytes, and the number of values before triple i. -/
def kept (F : Flow) (h k : ℕ) : Fq := (candidate F h (Nat.nth (candidate F h · < q) k) : ℕ)
def before (F : Flow) (h i : ℕ) : ℕ := Nat.count (candidate F h · < q) i
/-- The three readings of G, from the one function F on a label and an input. -/
def reading (O : Oracles) (F : Bytes → Bytes → Flow) : Oracles :=
  { O with g := F, gq := fun l x => padOfStream (F l x), values := fun l x => kept (F l x) }
/-- A label and an input. -/
abbrev Spot := Bytes × Bytes
variable [Lock] (Y : Setting)
def head (y : Spot) : Option ℕ := headAt Y.s.n Y.shape.keyLots y.1 y.2
/-- No reading runs out: six polynomials of a commitment, or 768 values among 2,048 triples after the head. -/
def Fits (y : Spot) (f : Block) : Prop :=
  if y.1 = label "freshet/commit" then Nilas.Raw.Full (flow f) else ∀ h ∈ head Y y, 768 ≤ before (flow f) h 2048
abbrev Cell (y : Spot) := {f // Fits Y y f}
instance (y : Spot) : Nonempty (Cell Y y) := ⟨⟨0, by
  have z : flow 0 = fun _ => 0 := funext fun i => by unfold flow; split <;> rfl
  have z' : Nilas.Raw.stream 0 = fun _ => 0 := funext fun i => by unfold Nilas.Raw.stream; split <;> rfl
  unfold Fits; split
  · rw [z, ← z']; exact Nilas.Raw.zero_fits (_, []) rfl
  · exact fun h _ => le_trans (by norm_num) (Nat.count_iff_forall.2 fun i _ => by simp [z, candidate, q]).ge⟩⟩
variable {Y}

/-! ## Points and their bytes -/

/-- The digest that stands in front of a table in the model. -/
def front : Point Y.G → Dig | .g (.table x _) => fix 64 x | _ => 0
/-- The label and input of a point under the name sid, for all byte forms but those of tags and of tables over 2^24 bytes. -/
def spot (sid : Bytes) (z : Point Y.G) : Option Spot := ((List.finRange Y.U).findSome? fun κ => form κ sid [] (front z) z).bind fun y =>
  if y.1 = "freshet/tag" ∨ y.1 = "freshet/table" ∧ 2 ^ 24 < y.2.length then none else some (label y.1, y.2)
def Coded (z : Point Y.G) : Prop := (spot [] z).isSome
/-- The bytes of a point under some name. -/
def Spotted (Y : Setting) (y : Spot) : Prop := ∃ n : Dig, ∃ z : Point Y.G, spot (.ofFn n) z = some y
/-- What the crate reads of the stream F at a point. The parts of an answer that it does not read there come from v. -/
def got : (z : Point Y.G) → z.Ans → Flow → z.Ans
  | .commit .., v, F => ((padOfStream F).1, (padOfStream F).2, v.2.2)
  | .draw e _, v, F => let h := Y.reads e.2.2 + 48; (fun i => if i.val < h then F i else v.1 i, fun j => kept F h j)
  | .g (.table ..), _, F | .g (.digest _), _, F | .g (.check ..), _, F | .g (.key ..), _, F | .g (.salt ..), _, F => fun i => F i
  | .g (.mult _), _, F => fun k => ofVals ((List.range 18).map (kept F 0)) (9 * k)
  | .g (.pad ..), _, F => fun j => kept F 0 j
  | _, v, _ => v
/-- What the model numbers: a session, or a table with its session and the digest in front. What the crate hashes in their place: a name, or the bytes of a table. -/
abbrev Slot (Y : Setting) := Fin Y.U ⊕ Point Y.G
abbrev Key := Dig ⊕ {x : Bytes // x.length ≤ 2 ^ 24}
omit [Lock] in
instance : Fintype Key := have := (List.finite_length_le (Fin 256) (2 ^ 24)).to_subtype; .ofFinite (Dig ⊕ {x : Bytes | x.length ≤ 2 ^ 24})
abbrev Seats (Y : Setting) := Slot Y → Option Key
def Seats.take (S : Seats Y) (i : Slot Y) (n : Key) : Seats Y := if S i = none ∧ ∀ j, S j ≠ some n then update S i (some n) else S
def Seats.name (S : Seats Y) (κ : Fin Y.U) : Option Dig := (S (.inl κ)).bind Sum.getLeft?
/-- The label and input of a point. A point of a lot stands under the name at the seat of its session, and a table needs its bytes at its seat. -/
def place (S : Seats Y) : Point Y.G → Option Spot
  | z@(.commit e _) | z@(.draw e _) => (S.name e.1).bind fun n => spot (.ofFn n) z
  | z => (spot [] z).filter fun y => y.1 = label "freshet/table" → ∃ x, S (.inr z) = some (.inr x) ∧ x.1 = y.2
/-- The table of the game: what the crate reads from the bytes r, and t at all other points. -/
def read (t : Y.Table) (r : Spot → Block) (S : Seats Y) : Y.Table := fun z => (place S z).elim (t z) fun y => got z (t z) (flow (r y))
/-- The bytes and values that O gives, laid out as one stream. -/
def lay (O : Oracles) (l x : Bytes) : Flow := fun i =>
  if l = label "freshet/commit" then (List.ofFn (O.gq l x).1).getD i (Nilas.Raw.put (O.gq l x).2 0 i) else match head Y (l, x) with
  | some h => if i < h then O.g l x i else .ofNat 256 ((O.values l x h ((i - h) / 3)).val / 256 ^ ((i - h) % 3))
  | none => O.g l x i
/-- The function G of a call to which Prepare.Game gives the oracles O: r at the bytes of a point under any name, and else what O gives, laid out if O does not read its
values from its bytes. -/
def hash (r : Spot → Block) (O : Oracles) (l x : Bytes) : Flow :=
  if Spotted Y (l, x) then flow (r (l, x))
  else if O.gq l x = padOfStream (O.g l x) ∧ O.values l x = kept (O.g l x) then O.g l x else lay (Y := Y) O l x

/-! ## The game -/

/-- A move of Prepare.Game, the choice of a seat, or a call of G on bytes. -/
inductive Move (Y : Setting) | code (x : Whole.Move Y) | seat (i : Slot Y) (n : Key) | hash (y : Spot)
abbrev Move.Reply : Move Y → Type | .code x => x.Reply | .seat .. => Unit | .hash _ => Option Block
abbrev Adversary (Y : Setting) := (Rho × Mat) × (Party Y → Bytes) → Prog (Move Y) Move.Reply Code.Output
abbrev Pts (Y : Setting) := {z : Point Y.G // Coded z}
/-- The reply that ends a move at once: points with bytes are called on bytes, and a request after Hello needs a number that a name holds. -/
def shut (S : Seats Y) : (x : Whole.Move Y) → Option x.Reply
  | .point z => if Coded z then some none else none
  | .ask κ _ c => if S.name κ = none ∧ c ≠ .hello then some (none, none) else none
  | _ => none
/-- The host of Prepare.Game, where a call to which it gives the oracles O runs on π O. -/
def serve (π : Oracles → Oracles) (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) : (x : Whole.Move Y) → State Y → Play (x.Reply × State Y)
  | .ask κ l c, s => match s.group with
    | some grp => if l ∈ Y.C ∨ ¬ c.Fits then pure ((none, none), s) else do
      let R ← sample (Fresh.law Y)
      let p := s.hall.enter Proc.read .idle .gone κ l c; let g := groupOf Y a grp
      (value (@run (Y.X (π (oraclesFor g T a s κ l R p.read c))) grp (Y.sh κ) ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) p c)).elim
        (pure ((none, none), { s with broke := True })) fun y => closes g T a k s κ l c R p y.1 y.2
    | none => pure ((none, none), s)
  | x, s => Whole.host T a k x s
/-- The table that a request for a vouch has its party hash is at the seat of the point that Prepare.Game reads for it. -/
def Claimed (T : Y.Table) (a : Rho × Mat) (s : State Y) (S : Seats Y) : Whole.Move Y → Prop
  | .ask κ l (.vouch req _) => ∀ grp ∈ s.group, ∀ x, (s.hall.proc κ l).read = .opened x →
    let t := s.notes κ l; let O := tabled a T κ t.sid [] 0 fun _ _ => none; let req := bytes req.val; let n := 51 * x.session.shape.keys * x.plan.makers.length
    ∀ keys ∈ (x.plan.keys O (groupOf Y a grp) x.session.sid x.sorted x.digests req).toOption, req.length = n + 774 * x.session.shape.views →
      let y := le 1 Y.s.n ++ (x.digest ++ (x.session.shape.terms keys).bytes ++ byteList x.base ++ req.drop n)
      ∃ z, form κ [] [] (t.plan.elim 0 fun π => T (.tab κ π (keyVectors O x req))) z = some ("freshet/table", y) ∧ place S z = some (label "freshet/table", y)
  | _ => True
/-- The state of Prepare.Game, the seats, and a mark that all tables were claimed. -/
abbrev Stage (Y : Setting) := State Y × Seats Y × Prop
def host (π : Oracles → Oracles) (t : Y.Table) (r : Spot → Block) (a : Rho × Mat) (k : Pairs Y) : (x : Move Y) → Stage Y → Play (x.Reply × Stage Y)
  | .code x, (s, S, c) => (shut S x).elim ((fun e => (e.1, e.2, S, c ∧ Claimed (read t r S) a s S x)) <$> serve π (read t r S) a k x s) fun v => pure (v, s, S, c)
  | .seat i n, (s, S, c) => pure ((), s, S.take i n, c)
  | .hash y, (s, S, c) => pure (if ∃ z : Pts Y, place S z.1 = some y then some (r y) else none, s, S, c)
/-- Each session bears the name at its seat, and all tables were claimed. -/
def Seated (e : Stage Y) : Prop := (∀ κ, ∀ x ∈ e.1.hall.names κ, (e.2.1.name κ).map .ofFn = some x) ∧ e.2.2
/-- The end of a run: whether it is a win of Prepare.Game, whether a link failed, and whether it is seated. -/
def game (π : Oracles → Oracles) (t : Y.Table) (r : Spot → Block) (A : Adversary Y) : Play (Prop × Prop × Prop) := do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.s.n fun _ => sample Y.keygen
  let e ← (A (a, fun i => (k i).1)).serve (host π t r a k) (.start, fun _ => none, True)
  pure (Forged t a e.1 e.2.1, ¬ e.2.1.sound, Seated e.2)
omit [Lock] in
/-- A win counts if the run is seated or a link failed. -/
def Won (e : Prop × Prop × Prop) : Prop := e.1 ∧ (e.2.2 ∨ e.2.1)
/-- Under the labels of lots, an input of 118 bytes is a name and 54 further bytes. The input of a table is a key alone. -/
abbrev Tail := Option (Bool × (Fin 54 → Fin 256))
def Tail.at : Tail → Bytes → Spot
  | some c, n => (label (if c.1 then "freshet/draw" else "freshet/commit"), n ++ .ofFn c.2)
  | none, x => (label "freshet/table", x)
abbrev Part (Y : Setting) := (c : Tail) → Cell Y (c.at (zeros 64))
omit [Lock] in
/-- The input is a key with its tail. -/
def Named (y : Spot) : Prop := ∃ e : Key × Tail, e.2.at (e.1.elim .ofFn (·.1)) = y ∧ e.1.isLeft = e.2.isSome
/-- One function on labels and inputs, from its values ρ at these inputs and u at all others. -/
def glue (u : (y : Spot) → Cell Y y) (ρ : Key → Part Y) (y : Spot) : Block :=
  if h : Named y then (ρ (Exists.choose h).1 (Exists.choose h).2).1 else (u y).1
abbrev Outer (Y : Setting) : Point Y.G ⊕ Spot → Type := Two Point.Ans (Cell Y)
/-- The chance of an event, over uniform tables and a uniform function on bytes, on which all calls of honest parties run. -/
def chance (A : Adversary Y) (E : Prop × Prop × Prop → Prop) : ENNReal :=
  letI : ∀ c, MeasurableSpace (Outer Y c) := fun _ => ⊤
  ∫⁻ u : (c : _) → Outer Y c, ((unif (Key → Part Y)).bind fun ρ => let r := glue (fun y => u (.inr y)) ρ
    Common.fixed (fun _ => ()) (E <$> game (fun O => reading O (hash (Y := Y) r O)) (fun z => u (.inl z)) r A)) True
    ∂Measure.infinitePi fun c => (laws Point.law (fun y => unif (Cell Y y)) c).toMeasure

/-! ## The adversary on tables -/

/-- The values v in the place of the first kept triples after the head. The top bit of each triple and all other bytes stay. -/
def put (h : ℕ) (v : Vals) (F : Flow) : Flow := fun p => let i := (p - h) / 3; let k := before F h i
  if h ≤ p ∧ candidate F h i < q ∧ k < v.length then .ofNat 256 ((v[k]!.val + 2 ^ 23 * ((F (h + 3 * i + 2)).val / 128)) / 256 ^ ((p - h) % 3)) else F p
/-- The value of a point inside a stream. -/
def mend : (z : Point Y.G) → z.Ans → Flow → Flow
  | .commit .., v, F => fun p => (List.ofFn v.1).getD p (Nilas.Raw.put v.2.1 F p)
  | .draw e _, v, F => let h := Y.reads e.2.2 + 48; fun p => ((List.ofFn v.1).take h).getD p (put h (.ofFn v.2) F p)
  | z, v, F => fun p => (shown z v).1.getD p (put 0 (shown z v).2 F p)
/-- The private value of a point. -/
abbrev Own (z : Pts Y) := Cell Y ((spot (zeros 64) z.1).getD ([], []))
def fit {z : Pts Y} (f : Own z) (F : Flow) : Own z := if h : Fits Y _ fun p => F p then ⟨_, h⟩ else f
abbrev Below (Y : Setting) := Prog (Whole.Move Y ⊕ Pts Y) (Two Whole.Move.Reply Own)
/-- The adversary keeps the seats itself, and finds the point of a call on bytes. -/
def seating : (x : Move Y) → Seats Y → Below Y (x.Reply × Seats Y)
  | .code x, S => (shut S x).elim ((·, S) <$> call (R := Two Whole.Move.Reply Own) (.inl x)) fun v => pure (v, S)
  | .seat i n, S => pure ((), S.take i n)
  | .hash y, S => if h : ∃ z : Pts Y, place S z.1 = some y then
      (fun f : Own h.choose => (some f.1, S)) <$> call (R := Two Whole.Move.Reply Own) (.inr h.choose) else pure (none, S)
/-- The bytes of a point are a private value with the answer of the table inside. -/
def mending : (x : Whole.Move Y ⊕ Pts Y) → Below Y (Two Whole.Move.Reply Own x)
  | .inl x => call (R := Two Whole.Move.Reply Own) (.inl x)
  | .inr z => do
    let f : Own z ← call (R := Two Whole.Move.Reply Own) (.inr z)
    (fun v : Option z.1.Ans => v.elim f fun v => fit f (mend z.1 v (flow f.1))) <$> call (R := Two Whole.Move.Reply Own) (.inl (.point z.1))
def plain (A : Adversary Y) : Whole.Adversary Y := fun i =>
  aside (fun z => unif (Own z)) ((Prod.fst <$> (A i).serve seating fun _ => none).via mending)

/-! ## The claims -/

def Move.isPoint : Move Y → Bool | .code x => x.isPoint | .seat .. => false | .hash _ => true
def Move.isSent : Move Y → Bool | .code x => x.isSent | _ => false
def Move.isGuess : Move Y → Bool | .code x => x.isGuess | _ => false
def Move.session : Move Y → Option (Fin Y.U) | .code x => x.session | _ => none
/-- At most q calls of tables and of G on bytes, n requests, u guesses, and m sessions with a request after Join. -/
def Counted (A : Adversary Y) (m q n u : ℕ) : Prop := ∀ i,
  (A i).Calls Move.isPoint q ∧ (A i).Calls Move.isSent n ∧ (A i).Calls Move.isGuess u ∧ NamesAtMost Move.session m (A i) ∅
omit [Lock] in
/-- **A win on bytes is a forgery in the model**, short of the terms of Whole.Carried. A call on bytes costs one call of the table, and no session is added. -/
def Carried : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (m q n u : ℕ), Y.Ok → Counted A m q n u →
  chance A Won ≤ .ofReal (Dealing.chance (toModel E (plain A)) Dealing.Ending.Forged + loss E (plain A) q n + guessed Y n u) + chance A (·.2.1) ∧
  Whole.Counted (plain A) q n u ∧ ∀ i, NamesAtMost Whole.Move.session m (plain A i) ∅
omit [Lock] in
/-- **The bound of SecureOpened, on bytes.** -/
def Secure : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (m q n u : ℕ), Y.Ok → Counted A m q n u →
  ∀ (W : ShortLived.Widths) (eS μ e δ : ℝ), Y.G.views.S.Fit W eS μ → 0 ≤ e → Core.Late.RawNear W e δ → 0 ≤ δ →
  let qh := hashes Y q n; let qm := moves Y n; let B := plain A
  chance A Won ≤ chance A (·.2.1) + .ofReal (loss E B q n + guessed Y n u + Dealing.lossDeal Y.G (qh + qm * Y.G.perMove) +
    ∑ j ∈ Finset.range (Y.K * m), Dealing.perKeyLate W eS e δ (Y.G.coreCalls 0 qh qm) (Views.toNth j (Dealing.toViews (toModel E B))) +
    Views.lockLoss Y.G.views (qh + (2 * Y.s.n + 2 * Y.K + 10) * qm))
/-- The solvers that the reduction makes of B have advantage at most εM and εS. -/
def Solves (E : Fin Y.G.D ↪ Party Y) (B : Whole.Adversary Y) (W : ShortLived.Widths) (m : ℕ) (εM εS : ℝ) : Prop :=
  ∀ j < Y.K * m, let C := Views.toNth j (Dealing.toViews (toModel E B))
    World.rom.mlwe65 (Core.Late.toKey W C) ≤ εM ∧ ∀ guess, World.rom.stmsis65 (Core.Late.toSis W guess C) ≤ εS
omit [Lock] in
/-- **The same in the figures of SecureOpenedAtRows.** -/
def SecureAtRows : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (m q n u : ℕ), Y.Ok → Counted A m q n u →
  q + u ≤ 2 ^ 127 → n ≤ 2 ^ 64 → 1 ≤ Y.U → Y.U ≤ 2 ^ 156 → ∀ w ∈ Rows.rows, Y.row = { w with L := Y.row.L } → ∀ εM εS : ℝ, 0 ≤ εM →
  Solves E (plain A) w.widths m εM εS → chance A Won ≤ chance A (·.2.1) + .ofReal (∑ i, Y.scheme.euf World.rom.env (toForger E (plain A) i) +
    m * Y.K * (1.004 * εM + 1.005 * (Y.row.L + 1) * εS + 1.001 / 2 ^ 160) + 1.1 * (q + u + 2 ^ 44 * (n + 1)) / 2 ^ 205)
omit [Lock] in
/-- **Bytes and table give one game.** For all values, each event of seated runs has the same chance on bytes and on the oracles of Prepare.Game at the table that is read
from them. So no step reads past a value, under another name, or under one of the nine labels outside the calls that Prepare.Game answers from the table. -/
def Same : Prop := ∀ [Lock] (Y : Setting) t r (A : Adversary Y) (E : Prop × Prop × Prop → Prop), Y.Ok → (∀ e, E e → e.2.2) →
  Common.fixed (fun _ => ()) (E <$> game (fun O => reading O (hash (Y := Y) r O)) t r A) True = Common.fixed (fun _ => ()) (E <$> game id t r A) True
/-- Some run on these moves leads from e to e'. -/
def Runs (π : Oracles → Oracles) (t : Y.Table) (r : Spot → Block) (a : Rho × Mat) (k : Pairs Y) (xs : List (Move Y)) (e e' : Stage Y) : Prop :=
  ((), e') ∈ (Common.fixed (fun _ => ()) ((xs.foldr (fun x p => .ask x fun _ => p) (.ret ()) : Prog _ Move.Reply _).serve (host π t r a k) e)).support
omit [Lock] in
/-- **No seated run is lost.** Let seats with different keys name all sessions. Each table is read from some bytes, each run of Prepare.Game on it is a run here on its
oracles, and if this run is seated, it is a run on the bytes. The ends differ in the processes alone. -/
def Plays : Prop := ∀ [Lock] (Y : Setting) (S : Seats Y) T, Y.Ok → (∀ i j n, S i = some n → S j = some n → i = j) → (∀ κ, S.name κ ≠ none) →
  ∃ t r, (∀ y, Fits Y y (r y)) ∧ read t r S = T ∧ ∀ a k xs s, EndsIn T a k xs s → ∃ c, Runs id t r a k (xs.map .code) (.start, S, True) (s, S, c) ∧
    (Seated (s, S, c) → ∃ H, H.names = s.hall.names ∧ Runs (fun O => reading O (hash (Y := Y) r O)) t r a k (xs.map .code) (.start, S, True) ({ s with hall := H }, S, True))
omit [Lock] in
/-- **Hello comes before the seats.** Under each number and at all seats, Hello is the request of Prepare.Game on the oracles of the call. It reads no table and
keeps the seats, so an adversary learns the lives that a name hashes before it seats the name. -/
def Greets : Prop := ∀ [Lock] (Y : Setting) π t r a k T κ l s S c,
  host (Y := Y) π t r a k (.code (.ask κ l .hello)) (s, S, c) = (fun e => (e.1, e.2, S, c)) <$> serve π T a k (.ask κ l .hello) s
omit [Lock] in
/-- **The calls that answer**, with the label and input of the crate, and the seats that are given. The table of a request of the right length has a point for each
session and digest in front. -/
def Answers : Prop := ∀ [Lock] (Y : Setting) π t r a k (e : Stage Y) (κ : Fin Y.U), let S := e.2.1; let H y := host π t r a k (.hash y) e = pure (some (r y), e)
  (∀ x, H (label "freshet/digest", x)) ∧ (∀ d : Dig, H (label "freshet/multipliers", .ofFn d) ∧
    (∀ φ : Fin (Y.s.f + 1) → F, H (label "freshet/salt", .ofFn d ++ encs (.ofFn φ))) ∧
    ∀ l ∈ ["freshet/check", "freshet/key", "freshet/pad"], ∀ (i : Party Y) y, H (label l, .ofFn d ++ le 1 (i.val + 1) ++ enc y)) ∧
  (∀ n ∈ S.name κ, ∀ (i : Party Y) (b : Lot Y) (o : Op), let x := .ofFn n ++ lotName (i.val + 1) b ++ seedBytes (.ofFn o)
    H (label "freshet/draw", x) ∧ (b.val < Y.shape.keyLots → H (label "freshet/commit", x))) ∧
  (∀ pd z x, form κ [] [] pd z = some ("freshet/table", x.1) → S (.inr z) = some (.inr x) → H (label "freshet/table", x.1)) ∧
  (∀ i n, S i = none → (∀ j, S j ≠ some n) → host π t r a k (.seat i n) e = pure ((), e.1, update S i (some n), e.2.2)) ∧
  (Y.Ok → ∀ g (x : Prepare.Opened) O req keys pd, g.s = Y.s → x.Ok g → x.session.shape = shapeOf (Y.sh κ) → x.digest.length = 64 →
    x.plan.keys O g x.session.sid x.sorted x.digests req = .ok keys → ∀ n, req.length = n + 774 * x.session.shape.views →
      let y := le 1 Y.s.n ++ (x.digest ++ (x.session.shape.terms keys).bytes ++ byteList x.base ++ req.drop n)
      y.length ≤ 2 ^ 24 ∧ ∃ z, form κ [] [] pd z = some ("freshet/table", y))
omit [Lock] in
/-- **These are the crate's readings.** On cSHAKE256 they are those of its bodies, and a value that holds the first bytes of a stream gives what the stream gives. -/
def Real : Prop := (∀ O : Oracles, IsStandard Fips204.real O.toRange.toOracles → IsReal (reading O Fips204.Keccak.cshake256).toRange.toOracles) ∧
  ∀ [Lock] (Y : Setting) (n : Dig) (z : Point Y.G) v (f : Block) (F : Flow), Y.Ok → ∀ y ∈ spot (.ofFn n) z, Fits Y y f → (∀ i, f i = F i) →
    got z v (flow f) = got z v F

/-! ## All other inputs from a random function too -/

/-- The setting with G in place of its fixed hash. -/
def Setting.on (Y : Setting) (G : Bytes → Bytes → Flow) : Setting := { Y with O := reading Y.O G }
/-- The value that a call names: the seed of a dealing, or a secret, key or salt behind the names of its link. -/
def names (y : Spot) : Option Bytes := if y.1 = label "freshet/dealer" then some (y.2.take 64) else
  if y.1 ∈ ["freshet/stream", "freshet/link", "freshet/sieve", "freshet/grain", "freshet/leaf", "freshet/column", "freshet/echo", "freshet/stamp"].map label
  then some (y.2.take 98) else none
/-- An adversary that knows G by its calls alone. -/
abbrev Blind (Y : Setting) := (Rho × Mat) × (Party Y → Bytes) → Prog (Move Y ⊕ Spot) (Two Move.Reply fun _ => Flow) Code.Output
/-- Its moves in the setting with G. A call off the bytes of points gives G, and is played as a guess of the value that it names. -/
def opens (G : Bytes → Bytes → Flow) : (x : Move Y ⊕ Spot) → Prog (Move (Setting.on Y G)) Move.Reply (Two Move.Reply (fun _ => Flow) x)
  | .inl (.code (.point z)) => .ask (.code (.point z)) .ret
  | .inl (.code (.parcel κ i l pc)) => .ask (.code (.parcel κ i l pc)) .ret
  | .inl (.code (.enrol keys)) => .ask (.code (.enrol keys)) .ret
  | .inl (.code (.ask κ l c)) => .ask (.code (.ask κ l c)) .ret
  | .inl (.code (.sign i m)) => .ask (.code (.sign i m)) .ret
  | .inl (.code (.guess x)) => .ask (.code (.guess x)) .ret
  | .inl (.seat i n) => .ask (.seat i n) .ret
  | .inl (.hash y) => .ask (.hash y) .ret
  | .inr y => (names y).elim (pure (G y.1 y.2)) fun x => .ask (.code (.guess x)) fun _ => .ret (G y.1 y.2)
def sees (G : Bytes → Bytes → Flow) (A : Blind Y) : Adversary (Setting.on Y G) := fun i => (A i).via (opens G)
omit [Lock] in
/-- The mean of f under μ is at most ε. It is taken from above, so f need not be measurable. -/
def Mean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (ε : ℝ) : Prop := ∃ g, Integrable g μ ∧ (∀ x, f x ≤ g x) ∧ ∫ x, g x ∂μ ≤ ε
omit [Lock] in
/-- **The bound where the fixed hash has any law μ**, such as the uniform one, and the adversary learns it by calls alone. Each reduction runs on G, and εI, εM and εS
bound the mean over G of its advantage, which is signed for MLWE. No bound is asked at each G, since a G may map keys to their seeds (MeanApart). The premise can be
assumed small only for a law that a solver can draw call by call, and no claim gives this solver. u counts the calls that name a value, and all other calls of G have no count. The term for failed links is a chance
over G too, and has no bound here. Both chances over G are lower integrals. -/
def Random : Prop := ∀ [Lock] (Y : Setting) (E : Fin Y.G.D ↪ Party Y) (A : Blind Y) (m q n u : ℕ) [MeasurableSpace (Bytes → Bytes → Flow)] (μ : Measure (Bytes → Bytes → Flow))
  [IsProbabilityMeasure μ], Y.Ok → (∀ i, (A i).Calls (Sum.elim Move.isPoint fun _ => false) q ∧ (A i).Calls (Sum.elim Move.isSent fun _ => false) n ∧
    (A i).Calls (Sum.elim Move.isGuess fun y => (names y).isSome) u ∧ NamesAtMost (Sum.elim Move.session fun _ => none) m (A i) ∅) →
  q + u ≤ 2 ^ 127 → n ≤ 2 ^ 64 → 1 ≤ Y.U → Y.U ≤ 2 ^ 156 → ∀ w ∈ Rows.rows, Y.row = { w with L := Y.row.L } → ∀ εI εM εS : ℝ, 0 ≤ εM →
  (∀ j < Y.K * m, let C G := Views.toNth j (Dealing.toViews (toModel (Y := Setting.on Y G) E (plain (sees G A))))
    Mean μ (fun G => World.rom.mlwe65 (Core.Late.toKey w.widths (C G))) εM ∧ ∀ guess, Mean μ (fun G => World.rom.stmsis65 (Core.Late.toSis w.widths guess (C G))) εS) →
  (∀ i : Party Y, Mean μ (fun G => Y.scheme.euf World.rom.env (toForger (Y := Setting.on Y G) E (plain (sees G A)) i)) εI) →
  ∫⁻ G, chance (sees G A) Won ∂μ ≤ ∫⁻ G, chance (sees G A) (·.2.1) ∂μ + .ofReal (Y.s.n * εI +
    m * Y.K * (1.004 * εM + 1.005 * (Y.row.L + 1) * εS + 1.001 / 2 ^ 160) + 1.1 * (q + u + 2 ^ 44 * (n + 1)) / 2 ^ 205)
omit [Lock] in
/-- The uniform law of G. -/
def uniform : Measure (Bytes → Bytes → Flow) :=
  Measure.infinitePi fun _ => Measure.infinitePi fun _ => Measure.infinitePi fun _ => (unif (Fin 256)).toMeasure
omit [Lock] in
/-- **A mean over G can lie far below the value at the worst G.** Mean is the integral of an integrable function. Let pk give different seeds of 32 bytes different keys. The
share of seeds that begin the value of G at their key is 1 at some G, and its mean under the uniform law is 2^-256. No adversary of the game is run. -/
def MeanApart : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (ε : ℝ), Integrable f μ → (Mean μ f ε ↔ ∫ x, f x ∂μ ≤ ε)) ∧
  IsProbabilityMeasure uniform ∧ ∀ (l : Bytes) (pk : (Fin 32 → Fin 256) → Bytes), Injective pk →
    let right (G : Bytes → Bytes → Flow) : ℝ := (Finset.univ.filter fun s => ∀ i : Fin 32, G l (pk s) i = s i).card / 2 ^ 256
    (∃ G, right G = 1) ∧ ∀ ε, Mean uniform right ε ↔ 1 / 2 ^ 256 ≤ ε
omit [Lock] in
/-- **The rule on guesses meets the marks.** As in MarksKeyed, for a name of 64 bytes and secrets of 32. A call on an input that a dealer's marks answer, but for weights,
covers, listed openings and streams of corrupt receivers, is played as a guess of a noted secret or hidden value. So is a call for the keys of a link or under its first key. -/
def Noted : Prop := ∀ [Lock] (Y : Setting) g T a κ l R (x : Joined) (req : Slice U8) (y : Dealt) r v (t : Notes Y) (N : Fin Y.U → Party Y → Notes Y),
  t.sid = x.session.sid → N κ l = t.after g l R v (.joined x) (.deal req) (.dealt y) r →
  let secret := secretsOf g x (bytes req.val) R
  let Counts (z : Spot) := ∃ k ∈ names z, (k ∈ newSecrets l (N κ l) ∨ Hidden N ⊥ k) ∧
    ∀ G, opens (Y := Y) G (.inr z) = .ask (.code (.guess k)) fun _ => .ret (G z.1 z.2)
  t.sid.length = 64 → (∀ m, (secret m).length = 32) → (∀ s z, (dealerMark g T a κ l R x (bytes req.val) s z).isSome → s ∈ ["freshet/weights", "freshet/cover", "freshet/listed"] ∨
    (∃ m ∈ Y.C, s = "freshet/stream" ∧ z = pair t.sid (l + 1) (m + 1) ++ secret m) ∨ Counts (label s, z)) ∧
  ∀ m ∉ Y.C, (∀ s ∈ ["freshet/link", "freshet/sieve"], Counts (label s, pair t.sid (l + 1) (m + 1) ++ secret m)) ∧
    ∀ s ∈ ["freshet/column", "freshet/echo", "freshet/stamp"], ∀ w, Counts (label s, link Y.O t.sid (l + 1) (m + 1) (secret m) ++ w)

end Refine.Freshet.Whole.Raw
