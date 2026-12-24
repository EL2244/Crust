import MoulinTables.Proof.Two.Engine.Draws
import MoulinCores.Proof.Cells
import Common.KeyOnly.Proof.Whole

/-! # From the functionality to ideal batches: three programs on one family of oracles, the values of a batch, and the steps -/
noncomputable section
namespace MoulinTables.Two.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame
open MoulinCores (Sim Under)
open MoulinCores.Circuits (Bit number square)
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : ℕ) (X : F.Rules C C') {α : Type}

/-! ## Oracles -/
variable (F C C') in
abbrev O := F.Code (F.setting C C').Hash (Setting.Hash.Ans _)
variable (F C C') in
abbrev Z := ((F.setting C C').Hash ⊕ Bytes) ⊕ Wire.Table F.R
variable (F C C') in
abbrev ZV : Z F C C' → Type := Two (Two (Setting.Hash.Ans (F.setting C C')) fun _ => Out) Table.Val
def ν : (z : Z F C C') → PMF (ZV F C C' z) | .inl (.inl z) => Setting.Hash.law _ z | .inl (.inr _) => unif Out | .inr z => z.law
variable (F C C') in
abbrev Move' := F.Turn C C' (F.setting C C').Adv
/-- A whole game, from the code for the moves, the first state and the book that the state holds. -/
def whole {σ : Type} (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key) (k : (x : Move' F C C') → σ → O F C C' (x.Reply ℕ (Adv.Ans _) × σ))
    (book : σ → Book p) (s : σ) : O F C C' Prop := do
  let r ← P.serve (σ := σ) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => k x s) s
  pure ((← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ (book r.2).key ≠ none ∧ r.1.1 ∉ (book r.2).signed)

/-! ## The left side -/
def serveRuns (c : F.Code (F.setting C C').Both (Both.Ans _) α) (f : (F.setting C C').Func) : O F C C' (α × (F.setting C C').Func) :=
  c.serve (fun
    | .inl (.inl (.inl u)), f => port (user X.profile u f)
    | .inl (.inl (.inr z)), f => port (adversary matching z f)
    | .inl (.inr z), f => (·, f) <$> hashed z
    | .inr z, f => (·, f) <$> look z) f
def left (key : Key) (υ : F.Dg → F.Rounds) (x : Move' F C C') (s : F.Home × (F.setting C C').Func) :
    O F C C' (x.Reply ℕ (Adv.Ans _) × F.Home × (F.setting C C').Func) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> serveRuns X (turnBy N (F.runPorts C C') key υ x s.1) s.2
def first (t : F.Dg → F.Sources × F.Values) : (F.setting C C').Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none,
    fun _ _ => False, fun _ _ _ => none⟩
def gameL (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); let υ ← sample (unif (F.Dg → F.Rounds)); let t ← sample (unif (F.Dg → F.Sources × F.Values))
  whole (P w) key (left N X key υ) (·.1.desk.book) ({}, first t)

/-- The number of a batch. -/
def batchOf (rid : F.Dg) : ℕ := (Fintype.equivFin F.Dg rid).val
/-- The hidden stream `h` with its pieces of keys, seeds, labels and blinds set so that the sums take the values `ck`, `kk` and `dd`. -/
def keyed (C' : Sets p.Party p.f) (k : F.Streams) (ck : F.Index → CoinKeys F.R) (kk : F.Index → Keys F.R) (dd : p.Party → Labels F.R)
    (h : F.Sources × F.Values) : F.Sources × F.Values :=
  let own {β : Type} [AddCommGroup β] (l : p.Party) (v : β) (g : F.Sources → β) : β :=
    if l ∈ C'.1 then g h.1 else v - ∑ U with U ≠ C' ∧ l ∉ U.1, g (k U).1
  let all {β : Type} [AddCommGroup β] (v : β) (g : F.Sources → β) : β := v - ∑ U with U ≠ C', g (k U).1
  ({ h.1 with
    seed := fun a l b => own l (if b then (kk a l).1.2 else (kk a l).1.1) (·.seed a l b)
    label := fun a l => own l (kk a l).2.1 (·.label a l)
    delta := fun l => own l (dd l) (·.delta l)
    toss := fun a x => match x with
      | .inl _ => h.1.toss a x
      | .inr (l, 0) => own l (ck a l).1 (·.toss a x)
      | .inr (l, 1) => all (ck a l).2.1 (·.toss a x)
      | .inr (l, 2) => all (ck a l).2.2 (·.toss a x) }, h.2)
variable (F C C') in
abbrev Left := F.Home × (F.setting C C').Func × (F.Dg → Option F.Rounds)
/-- The streams under a name are drawn when it first appears. -/
def touchL (s : Left F C C') (rid : F.Dg) : O F C C' (Left F C C') := if (s.2.2 rid).isSome then pure s else do
  let ck ← each F.most fun a => look (.coinKeys (F.name rid a)); let kk ← each F.most fun a => look (.keys (F.name rid a))
  let dd ← look (.deltas (batchOf rid))
  let h ← sample (unif (F.Sources × F.Values)); let υ ← sample (unif F.Rounds)
  pure (s.1, { s.2.1 with
    hid := update s.2.1.hid rid (keyed C' (under s.2.1 rid) ck kk dd h)
    known := s.2.1.known.map fun n P => update (n P) rid (withRounds (n P rid) υ) }, update s.2.2 rid (some υ))
def lateLeft (key : Key) : (x : Move' F C C') → Left F C C' → O F C C' (x.Reply ℕ (Adv.Ans _) × Left F C C')
  | .fix k, s => pure ((), { s.1 with fixed := True }, { s.2.1 with known := some (s.2.1.known.getD fun _ => k.src) }, s.2.2)
  | .read rid, s => if s.1.fixed ∧ s.1.desk.book.key ≠ none then (fun s => (s.2.2 rid, s)) <$> touchL s rid else pure (none, s)
  | .start j x, s => do
    let r ← left N X key 0 (.start j x) (s.1, s.2.1)
    match (r.1 : Option (F.Dg × ℕ)) with
    | some b => (some b, ·) <$> touchL (r.2.1, r.2.2, s.2.2) b.1
    | none => pure (none, r.2.1, r.2.2, s.2.2)
  | x, s => (fun r => (r.1, r.2.1, r.2.2, s.2.2)) <$> left N X key 0 x (s.1, s.2.1)
def firstLeft : Left F C C' := ({}, first fun _ => (default, 0), fun _ => none)
def gameLL (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); whole (P w) key (lateLeft N X key) (·.1.desk.book) firstLeft

/-! ## The right side -/
variable (F C C') in
abbrev Right := F.Copy C C' × Desk F.R × Vault p
def serveWire (key : Key) (c : F.Relay C C' α) (w : Desk F.R × Vault p) : O F C C' (α × Desk F.R × Vault p) :=
  c.serve (fun
    | .inl (.inl z), w => (·, w) <$> hashed z
    | .inl (.inr x), w => (moveBy C C'.1 N key x w).via fun | .inl z => hashed z | .inr z => look z
    | .inr z, w => (·, w) <$> port (call z)) w
def right (key : Key) (x : Move' F C C') (s : Right F C C') : O F C C' (x.Reply ℕ (Adv.Ans _) × Right F C C') :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> serveWire N key (Copy.move X x s.1) s.2
def firstRight : Right F C C' := ({ func := first fun _ => (default, 0) }, {}, {})
def gameR (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); whole (P w) key (right N X key) (·.2.1.book) firstRight

/-! ## The values of a batch -/
section Values
variable (C') (t : F.Streams)
def rootOf (r : F.Root) : ZMod (2 ^ (r.size.val + 1)) := ∑ U, (t U).1.root r
def wideBits (a : F.Index) (i : Fin (5 * 256)) : Option (Fin F.wide.drawn) → Bit
  | none => parity (rootOf t (.sign a (.inl i))) | some b => ∑ U, (t U).1.wide a i b
def narrowBits (a : F.Index) (i : Fin (6 * 256)) : Option (Fin F.narrow.drawn) → Bit
  | none => parity (rootOf t (.sign a (.inr i))) | some b => ∑ U, (t U).1.narrow a i b
def coinBits (a : F.Index) : Fin F.kit.drawn → Bit := ∑ U, (t U).1.coin a
def nonceX (a : F.Index) : Pair := (fun i => F.wide.value (wideBits t a i), fun i => F.narrow.value (narrowBits t a i))
def liftedBit : F.Lifted → Bit
  | .wide a i b => (F.wide.out b).value () (F.wide.gates.wires () (wideBits t a i))
  | .narrow a i b => (F.narrow.out b).value () (F.narrow.gates.wires () (narrowBits t a i))
  | .low a b => (F.kit.low b).value () (F.kit.toss.wires () (coinBits t a))
/-- `e_u` under the key `s`. -/
def coverOf (s : Pair) (a : F.Index) (c : Fin 256) : Ring p.row := (product (nonceX t a) s c : Ring p.row) - ∑ U, ((t U).1.piece a).1 c
/-- `g₀ Γ` under the key `s`. -/
def gainOf (p : Profile) (s : Pair) (i : Fin 128) : Fp := p.row.gain * gram s (i.castLE (by norm_num))
/-- The true values of the open places under the key `s`, at all indices. -/
def shown (s : Pair) : F.Values
  | .square r => square (rootOf t r)
  | .lifted l => liftedBit t l + parity (rootOf t (.mask l))
  | .cover a c => (coverOf t s a c).val
  | .difference a => ((number fun b => parity (rootOf t (.cell a b)) : ℕ) - ((F.kit.coin (coinBits t a)).1 : ℕ) -
      ∑ U, ((t U).1.piece a).turn ((t U).1.round a) : Dial)
  | .gram a i => (gainOf p s i - ∑ U, ((t U).1.piece a).2.1 i : Fp)
  | _ => 0
def attemptOf (s : Pair) (a : F.Index) : Attempt p.row p.seeds :=
  ⟨⟨spread (C' := C') fun U => (t U).1.piece a, spread (C' := C') fun U => (t U).1.round a,
    (coverOf t s a, fun i => shown t s (.gram a i), shown t s (.difference a))⟩,
    nonceX t a, (t C').1.piece a, (t C').1.round a, F.kit.coin (coinBits t a), ∑ U, (t U).1.μ a⟩
def tossOf (a : F.Index) : F.R.K × F.R.K := (∑ U, (t U).1.toss a (.inl false), ∑ U, (t U).1.toss a (.inl true))
/-- The sum over the sets without `l`. -/
def ownOf {β : Type} [AddCommMonoid β] (l : p.Party) (g : F.Sources → β) : β := ∑ U with l ∉ U.1, g (t U).1
/-- Keys, seeds, labels and blinds have the values of the tables. -/
def Keyed (a : F.Index) (ck : CoinKeys F.R) (kk : Keys F.R) (dd : p.Party → Labels F.R) : Prop := ∀ l,
  (l ∉ C'.1 → ownOf t l (·.seed a l false) = (kk l).1.1 ∧ ownOf t l (·.seed a l true) = (kk l).1.2 ∧ ownOf t l (·.label a l) = (kk l).2.1 ∧
    ownOf t l (·.delta l) = dd l ∧ ownOf t l (·.toss a (.inr (l, 0))) = (ck l).1) ∧
  ∑ U, (t U).1.toss a (.inr (l, 1)) = (ck l).2.1 ∧ ∑ U, (t U).1.toss a (.inr (l, 2)) = (ck l).2.2
/-- The true streams and those of the copy agree in all that shows. -/
def Link (s : Pair) (t' : F.Streams) : Prop := (∀ U, U ≠ C' → t U = t' U) ∧ shown t s = shown t' 0
end Values
/-- `û`, `Γ̂` and `r̂` of an attempt, as `Two.Wire.values` reads them. -/
def secondOf {r : Row} {m : ℕ} (t : Attempt r m) (i : Fin 256) : Fm m :=
  (∑ U, scaled (modulus m) ((t.known U).1 i, (t.spread U).1 i) + scaled (modulus m) (t.hidden.1 i, t.dither.1 i) + near (modulus m) (t.reply.1 i) : ℕ)
def gramOf {r : Row} {m : ℕ} (t : Attempt r m) (i : Fin 128) : Fm m :=
  (∑ U, scaled (modulus m) ((t.known U).2.1 i, (t.spread U).2.1 i) + scaled (modulus m) (t.hidden.2.1 i, t.dither.2.1 i) +
    near (modulus m) (t.reply.2.1 i) : ℕ)
def maskOf {r : Row} {m : ℕ} (t : Attempt r m) : Fm m := ∑ U, (t.known U).2.2 + t.hidden.2.2 + near (modulus m) t.reply.2.2
/-- A hand whose lasting wires hold the key `s`. -/
def Fair (s : Pair) (h : (F.setting C C').Hand) : Prop :=
  (∀ l, h.las (.ring p.row.wideTop) l = ((Sum.elim s.1 s.2 l.2 : ℤ) : F.words.R)) ∧ ∀ i, h.las .wide i = F.up (gainOf p s i)
def attemptDraw (s : Pair) (known : Fin p.seeds → Piece p.row p.seeds) : PMF (Attempt p.row p.seeds) := do
  let x ← p.row.table; let υ ← unif (Fin p.seeds → Piece p.row p.seeds); let hidden ← unif (Piece p.row p.seeds)
  let dither ← unif (Piece p.row p.seeds); let E ← p.row.coin; let o ← unif Dial; let μ ← unif (Vec 5 Fq)
  pure ⟨⟨known, υ, ((fun i : Fin 256 => (product x s i : Ring p.row)) - ∑ U, (known U).1 - hidden.1,
    gainOf p s - ∑ U, (known U).2.1 - hidden.2.1, o - E.1 - (∑ U, (known U).turn (υ U) + hidden.turn dither))⟩, x, hidden, dither, E, μ⟩
/-- The pieces `υ_U` and the hidden stream of the copy, as `Copy.touch` forms them. -/
def copied (C' : Sets p.Party p.f) (k : F.Streams) (w : F.Index → Attempt p.row p.seeds) (h : F.Sources × F.Values)
    (u : F.Index → Piece p.row p.seeds) : F.Rounds × (F.Sources × F.Values) :=
  let υ : F.Rounds := fun U a => if U = C' then u a else gather (C' := C') (w a).spread U
  let t : F.Streams := fun U => if U = C' then h else withRounds k υ U
  (υ, ({ h.1 with
    piece := fun a => (-(w a).reply.1 - ∑ U with U ≠ C', ((k U).1.piece a).1, -(w a).reply.2.1 - ∑ U with U ≠ C', ((k U).1.piece a).2.1,
      ((modulus p.seeds * (opening (C' := C') t a - (w a).reply.2.2).val + 2 ^ 22 - 1) / 2 ^ 22 : ℕ))
    round := 0 }, h.2))
end Over
open Over

/-- What the steps may take for granted. -/
structure Given {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (ε : ℝ) : Prop where
  (profile : p.Ok) (rings : F.R.Ok ε) (frame : F.Ok) (rules : X.Ok) (within : C ⊆ C'.1)

/-- **Open places and public values.** -/
def ValuesShown : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (L : F.Layout C C') (o : F.Order)
  (s : Pair) h x named r, F.Ok → let P := o.program L; (0 < o.attempts → Fair s h) →
  (∀ y how, P.Opens y how → P.round y ≤ r + 1 → P.truth h x (P.run h x named r) y = shown h.t s y) ∧ (∀ y, ¬ P.Loose y) ∧
  ∀ y, P.pub (P.run h x named r) y = if P.round y ≤ r ∧ ∃ how, P.Opens y how then shown h.t s y else 0
/-- **Outputs,** on a whole run. -/
def ValuesOut : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (L : F.Layout C C') (o : F.Order)
  (s : Pair) h x named r, F.Ok → p.seeds + 1 = Fintype.card (Sets p.Party p.f) → let P := o.program L; (0 < o.attempts → Fair s h) → P.depth ≤ r →
  let value {k : Sort' p} (w : F.Line C C' k) := P.wire w none h (P.run h x named r)
  ∀ a : F.Index, o.Has a → let x := attemptOf C' h.t s a
    (∀ i, F.down₁ (value (nonceWire a p.row.wideTop 1 (.inl i))) = (nonceX h.t a).1 i) ∧
    (∀ i, F.down₂ (value (nonceWire a p.row.narrowTop 1 (.inr i))) = (nonceX h.t a).2 i) ∧
    (∀ i c u, o.out (.small i) (.second a c) = some u → value u.wire = ((secondOf x c).val : Res p i)) ∧
    (∀ i c u, o.out (.small i) (.gram a c) = some u → value u.wire = ((gramOf x c).val : Res p i)) ∧
    (∀ i u, o.out (.small i) (.mask a) = some u → value u.wire = ((maskOf x).val : Res p i)) ∧
    ∀ b u, o.out .bit (a, b) = some u → F.embE (value u.wire) = if x.Passes b.val then 1 else 0
/-- **The draw at the first appearance of a name.** -/
def LawTouch : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (s : Pair) (k : F.Streams) ck kk dd, F.Ok →
  let t (h : F.Sources × F.Values) (υ : F.Rounds) : F.Streams := Setting.pick (G := F.setting C C') h (withRounds k υ)
  Coupled (fun (l : (F.Sources × F.Values) × F.Rounds)
      (r : (F.Index → Attempt p.row p.seeds) × (F.Index → Toss) × (F.Sources × F.Values) × (F.Index → Piece p.row p.seeds)) =>
      let c := copied C' k r.1 r.2.2.1 r.2.2.2; let u := t (keyed C' k ck kk dd l.1) l.2
      c.1 = l.2 ∧ Link C' u s (t c.2 c.1) ∧ ∀ a, r.1 a = attemptOf C' u s a ∧ F.R.enc (r.2.1 a) = tossOf u a ∧ Keyed C' u a (ck a) (kk a) dd) 1 0
    (do pure (← unif (F.Sources × F.Values), ← unif F.Rounds)) do
    let w ← each F.most fun a => attemptDraw s (spread (C' := C') fun U => (k U).1.piece a)
    let c ← each F.most fun _ => unif Toss
    pure (w, c, ← unif (F.Sources × F.Values), ← unif (F.Index → Piece p.row p.seeds))

/-- Both games in the form of `whole`. -/
def Normal : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ)
  (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)), onRunsBy N X P = (lazy ν (gameL N X P) (fun _ => none) True).toReal ∧
    Pr (gameBy C C'.1 N fun w => translate X (P w)) = (lazy ν (gameR N X P) (fun _ => none) True).toReal
/-- Streams are drawn late, with keys from the tables. -/
def StepLate : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ)
  (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)), lazy ν (gameL N X P) (fun _ => none) True ≤ lazy ν (gameLL N X P) (fun _ => none) True
/-- Under fixed oracles the two sides agree. -/
def StepSim : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ)
  (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) (ε : ℝ) g, Given X ε → fixed g (gameLL N X P) True ≤ fixed g (gameR N X P) True

end MoulinTables.Two.Run
