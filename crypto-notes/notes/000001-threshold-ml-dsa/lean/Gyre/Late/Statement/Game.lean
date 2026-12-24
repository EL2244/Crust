import Gyre.Engine.Statement.Game
/-! # The late game: real digests over ideal links

The parties of `Gyre.Engine`, where digests stand for lists, parcels, transcripts, bodies, names and groups. Digests, hashed
keys, challenges, and the streams and pads of pairs with a corrupt end are values of public random oracles. A corrupt dealer's
parcel and key reach a member at its test, which may come long after the challenge. The points of honest dealers, the pads of
honest pairs, tags and signatures are ideal. The reductions against quantum queries run this game around the adversary. -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators

/-- The types that the game reads through a few maps alone. `Key` is a key of a stream or a pad, `Node` an input of the hash, and `Context`,
`Spare` and `Aux` the rest of a task, of a hello and of a first transcript. `Digests` are the digests in a header, `Long` is a stream
and `Slot` the place of a pad. `kappa` is the hashed key in a parcel. With `r` rows in use, a member's points are `spread r` of its stream
plus `item r` of its parcel. `pick M j` is the digest of member `j`'s parcel, and `coeff` reads the coefficients of `Σ` from a header. -/
structure Kinds (p : Setup) where
  (Key Digest Node Context Spare Aux Parcel Digests Long Slot : Type) [finK : Fintype Key] [finD : Fintype Digest] [finL : Fintype Long]
  [finS : Fintype Slot] [inhK : Inhabited Key] [inhD : Inhabited Digest] [inhL : Inhabited Long]
  (kappa : Parcel → Digest) (item : ℕ → Parcel → Rows p Fq) (spread : ℕ → Long → Rows p Fq)
  (pick : Members p → Party p → Digests → Option Digest) (coeff : Members p → Party p → (Fin (p.f + 1) → Ext Fq) ≃ (Fin (p.f + 1) → Ext Fq))
attribute [instance] Kinds.finK Kinds.finD Kinds.finL Kinds.finS Kinds.inhK Kinds.inhD Kinds.inhL
variable {p : Setup} {κ : Kinds p}
abbrev Digests (κ : Kinds p) := κ.Digests
structure Head (κ : Kinds p) where (digests : Digests κ) (sums : Fin (p.f + 1) → Ext Fq)
inductive Job (κ : Kinds p) | keygen (c : κ.Context) | sign (c : κ.Context) (name : κ.Digest) (w B : ℕ)
abbrev Hellos (κ : Kinds p) := Party p → Option (κ.Digest × κ.Spare)
/-- What a member states to the others: a transcript, shares on a transcript, or a vote to disclose. -/
inductive Claim (κ : Kinds p) | vouch (V : κ.Digest) | shares (V body : κ.Digest) | vote
/-- What the parties hash. -/
inductive Datum (κ : Kinds p)
  | list (job : Job κ) (M : Hellos κ) (objections : Finset (Party p × Party p)) (key : Option (Rho × Vec 6 Fq)) | parcel (w : κ.Parcel)
  | dealt (sid : κ.Digest) (i : Party p) (d : Digests κ)
  | first (sid : κ.Digest) (D : Finset (Party p)) (h : Party p → Option (Head κ)) (aux : κ.Aux)
  | next (V : κ.Digest) (e : Event p) | group (V : κ.Digest) (G : Finset (Party p)) | body (v : List Fq)
  | name (sid V : κ.Digest) (rho : Rho) (t : Vec 6 Fq)
/-- How a datum is hashed, and the place of the pad of value `v` among `n` values and `m` dealers. -/
structure Format (κ : Kinds p) where
  (code : Datum κ → Prog κ.Node (fun _ => κ.Digest) κ.Digest) (slot : (n m v : ℕ) → κ.Slot) (aux : Option (Rho × Vec 6 Fq) → κ.Aux)
def listed (M : Hellos κ) : Members p := fun i => (M i).map fun _ => 0
def Head.sigma (k : Head κ) (M : Hellos κ) (i : Party p) : Fin (p.f + 1) → Ext Fq := κ.coeff (listed M) i k.sums
def Job.task (rho : Rho) (t : Vec 6 Fq) : Job κ → Task p
  | .keygen _ => .keygen | .sign _ _ w B => .sign ⟨fun _ => none, [], rho, t⟩ w B
def rows (job : Job κ) (M : Hellos κ) : ℕ := rowsOf (job.task 0 0, listed M)

/-- The oracles. `pad` with no key serves an honest pair. -/
inductive In (κ : Kinds p)
  | hash (x : κ.Node) | kappa (k : κ.Key) (sid : κ.Digest) (i l : Party p) | challenge (d : κ.Digest)
  | stream (k : κ.Key) (sid : κ.Digest) (i l : Party p) | pad (k : Option κ.Key) (sid group : κ.Digest) (u : κ.Slot) (i l : Party p)
abbrev In.Out : In κ → Type
  | .hash _ | .kappa .. => κ.Digest | .challenge _ => Ext Fq | .stream .. => κ.Long | .pad .. => Fq
def In.law : (x : In κ) → PMF x.Out
  | .hash _ | .kappa .. => unif κ.Digest | .challenge _ => unif (Ext Fq) | .stream .. => unif κ.Long | .pad .. => unif Fq
/-- A test brings the parcel and key of each corrupt dealer, and the pad key for each corrupt partner.
In `parts`, `groups` stands for a list of one entry for each value of the round, which the adversary writes out: `none` asks for nothing and gets 0,
places past the round are not read, and the move may be repeated. It is refused unless `F.slot` gives the values distinct places. This test reads public counts
alone, so it can be decided once for each length and number of dealers. -/
inductive Move (κ : Kinds p)
  | start (i : Party p) (job : Job κ) (ek : κ.Spare)
  | deal (n : ℕ) (M : Hellos κ) (objections : Finset (Party p × Party p)) (d : Digests κ)
  | test (n : ℕ) (D : Finset (Party p)) (h : Party p → Option (Head κ)) (w : Party p → Option (κ.Parcel × κ.Key)) (pads : Party p → κ.Key)
  | parts (n : ℕ) (groups : ℕ → Option (Finset (Party p))) | sums (n : ℕ) (o : List Fq) | coin (n : ℕ)
  | vouch (n : ℕ) | pass (n : ℕ) | release (n : ℕ) | take (n : ℕ) (P : List (Poly p)) | message (n : ℕ) (m : Bytes)
  | vote (n : ℕ) | disclose (n : ℕ)
/-- The dealers, the digest of the first transcript, the later events and the digest of the whole transcript. -/
structure Seen (κ : Kinds p) where (D : Finset (Party p)) (head : κ.Digest) (rest : View p) (V : κ.Digest)
/-- The public part of a process. -/
structure Face (κ : Kinds p) where
  (party : Party p) (job : Job κ) (hello : κ.Digest × κ.Spare) (batch : Option (κ.Digest × Hellos κ)) (own : Option (Head κ))
  (seen : Option (Seen κ)) (halted : Bool) (said : List (Claim κ × View p))
structure Proc (κ : Kinds p) extends Face κ where (points : Party p → Rows p Fq) (pads : Party p → κ.Key)
structure Share (κ : Kinds p) where (party : Party p) (name sid : κ.Digest) (rho : Rho) (t : Vec 6 Fq) (s1 : Vec 5 Fq)
/-- What honest code has hashed, with the digests and challenges that it got. No step reads this list. -/
inductive Entry (κ : Kinds p) | datum (a : Datum κ) (d : κ.Digest) | read (x : In κ) (y : x.Out)
structure State (κ : Kinds p) where
  (procs : List (Proc κ)) (disk : List (Share κ)) (first : List (Job κ × κ.Digest × κ.Digest × ℕ)) (disclosed : List (Party p × κ.Digest))
  (log : List (Entry κ))
/-- A move gives values, the face of the process after it, the kind of step that comes next and whether it has locked. -/
abbrev Reply (κ : Kinds p) := List Fq × Option (Face κ × ℕ × Bool)
abbrev Adversary (κ : Kinds p) := Prog (In κ ⊕ Move κ) (Two In.Out fun _ => Reply κ) (κ.Digest × Bytes × Sig)
/-- The polynomials and the nonce of each process. -/
abbrev Draws (κ : Kinds p) := Coins p × (Fin p.procs → κ.Digest)
def State.stored (s : State κ) (i : Party p) (name : κ.Digest) : Option (Share κ) := s.disk.find? fun x => x.party = i ∧ x.name = name
/-- The first process of `i` in the batch. -/
def State.member (s : State κ) (sid : κ.Digest) (i : Party p) : Option (Proc κ × ℕ) :=
  s.procs.zipIdx.find? fun y => y.1.party = i ∧ y.1.batch.map (·.1) = some sid
/-- The claim counts from `i`: it is listed, and corrupt or it made the claim. -/
def State.valid (s : State κ) (sid : κ.Digest) (M : Hellos κ) (y : Claim κ) (i : Party p) : Prop :=
  (M i).isSome ∧ (i ∈ p.C ∨ ∃ x ∈ s.member sid i, y ∈ x.1.said.map (·.1))

variable (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The stored key and share that the signing task of process `x` names, and zero in key generation. -/
def State.key (s : State κ) (x : Proc κ) : Rho × Vec 6 Fq × Vec 5 Fq := match x.job with
  | .sign _ name .. => (s.stored x.party name).elim 0 fun k => (k.rho, k.t, k.s1) | _ => 0
/-- The public key that a task names. -/
def State.named (s : State κ) (x : Proc κ) : Option (Rho × Vec 6 Fq) := match x.job with
  | .sign .. => some ((s.key x).1, (s.key x).2.1) | _ => none
def node (s : State κ) (x : Proc κ) (D : Finset (Party p)) (rest : View p) : Plan Fq × Bool :=
  (program Γ H E (x.batch.elim 0 (rows x.job ·.2) * (#D - p.f)) (s.key x).2.2 (tape D x.points)
    (x.job.task (s.key x).1 (s.key x).2.1)).run rest
def place (s : State κ) (x : Proc κ) : Plan Fq × Bool := x.seen.elim (.stop, false) fun V => node Γ H E s x V.D V.rest
def kind : Plan Fq → ℕ
  | .sum .. => 0 | .coin _ => 1 | .echo _ => 2 | .show .. => 3 | .tell .. => 4 | .lock _ => 5 | .ask _ => 6 | .store .. => 7 | .stop => 8

section Host
variable {Q σ : Type} {R : Q → Type}
/-- Honest code calls the layer below, hashes data and reads oracles. -/
abbrev Act (κ : Kinds p) (Q : Type) (R : Q → Type) := Prog (Q ⊕ Datum κ ⊕ In κ) (Two R (Two (fun _ => κ.Digest) In.Out))
def look (x : In κ) : Act κ Q R x.Out := call (R := Two R (Two (fun _ => κ.Digest) In.Out)) (.inr (.inr x))
def hash (a : Datum κ) : Act κ Q R κ.Digest := call (R := Two R (Two (fun _ => κ.Digest) In.Out)) (.inr (.inl a))
/-- What a process releases, given whether it has locked. -/
abbrev Hook (κ : Kinds p) (Q : Type) (R : Q → Type) (σ : Type) :=
  Bool → State κ → Proc κ → κ.Digest → Seen κ → Note → List Fq → σ → Prog Q R (List Fq × σ)
def part (x : Proc κ) (sid V : κ.Digest) (G : Finset (Party p)) (u : κ.Slot) (a : Fq) : Act κ Q R Fq := do
  let d ← hash (.group V G)
  (G.erase x.party).toList.foldlM (fun a i => (fun (y : Fq) => if x.party < i then a + y else a - y) <$>
    look (.pad (if i ∈ p.C then some (x.pads i) else none) sid d u (min i x.party) (max i x.party))) (weight G x.party * a)
/-- The points of dealer `i` for `x`, if they pass. -/
def points (ω : Coins p) (s : State κ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (i : Party p) (k : Head κ)
    (w : Option (κ.Parcel × κ.Key)) : Act κ Q R (Option (Rows p Fq)) :=
  if i ∈ p.C then w.elim (pure none) fun w => do
    let d ← hash (.parcel w.1); let c : κ.Digest ← look (.kappa w.2 sid i x.party)
    let v : Rows p Fq := κ.spread (rows x.job M) (← look (.stream w.2 sid i x.party)) + κ.item (rows x.job M) w.1
    let γ : Ext Fq ← look (.challenge (← hash (.dealt sid i k.digests)))
    pure (if κ.pick (listed M) x.party k.digests = some d ∧ c = κ.kappa w.1 ∧ ∑ e, point x.party ^ e.val • k.sigma M i e = total γ v then some v else none)
  else pure (((s.member sid i).filter (·.1.own = some k)).map fun y t => (trim (rows x.job M) (ω.of y.2) t).at x.party)

/-- One step of process `n`, which has joined the batch `sid` with the list `M`. -/
def step (hook : Hook κ Q R σ) (ω : Coins p) (n : ℕ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (mv : Move κ)
    (s : State κ) (z : σ) : Act κ Q R (List Fq × State κ × σ) :=
  let j := x.party
  let (c, locked) := place Γ H E s x
  let put (y : Proc κ) : State κ := { s with procs := s.procs.set n y }
  let said (y : Claim κ) : Prop := y ∈ x.said.map (·.1)
  let say (y : Proc κ) (a : Claim κ) : Proc κ := { y with said := (a, x.seen.elim [] (·.rest)) :: y.said }
  match mv with
  | .vote _ => pure ([], if locked then s else put (say { x with halted := true } .vote), z)
  | .disclose _ => pure <| if said .vote ∧ p.T ≤ #{i | s.valid sid M .vote i} then
      ((List.ofFn (ω.of n)).flatMap List.ofFn, { s with disclosed := (j, sid) :: s.disclosed }, z) else ([], s, z)
  | .test _ D h w pads => if x.halted ∨ x.seen.isSome then pure ([], s, z) else do
      let v ← each p.N fun i => (h i).elim (pure none) fun k => points ω s x sid M i k (w i)
      if j ∈ D ∧ p.T ≤ #D ∧ ∀ i, if i ∈ D then (M i).isSome ∧ (v i).isSome else h i = none then
        (fun V => ([], put { x with points := fun i => (v i).getD 0, pads, seen := some ⟨D, V, [], V⟩ }, z)) <$> hash (.first sid D h (F.aux (s.named x)))
      else pure ([], put { x with halted := true }, z)
  | mv => match x.halted, x.seen with
    | false, some V =>
      let next (y : Proc κ) (e : Event p) : Act κ Q R (Proc κ) :=
        (fun d => { y with seen := some { V with rest := V.rest ++ [e], V := d } }) <$> hash (.next V.V e)
      let go (e : Event p) : Act κ Q R (List Fq × State κ × σ) := (fun y => ([], put y, z)) <$> next x e
      let give (v : List Fq) (note : Note) (told : Bool) : Act κ Q R (List Fq × State κ × σ) := do
        let (v, z) ← (hook locked s x sid V note v z).via fun a => call (R := Two R (Two (fun _ => κ.Digest) In.Out)) (.inl a)
        let y := say x (.shares V.V (← hash (.body v)))
        let s' := put (← if told then next y .told else pure y)
        pure (v, if locked ∧ ¬ ∃ k, (x.job, sid, V.V, k) ∈ s.first then
          { s' with first := (x.job, sid, V.V, note.length) :: s.first } else s', z)
      match mv, c with
      | .parts _ g, .sum v _ => if (∀ i < v.length, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * p.f + 1) ∧ Set.InjOn (F.slot v.length #V.D) (Set.Iio v.length) then
          (·, s, z) <$> (List.range v.length).mapM fun i =>
            match g i with | some G => if j ∈ G then part x sid V.V G (F.slot v.length #V.D i) (v.getD i 0) else pure 0 | none => pure 0
        else pure ([], s, z)
      | .sums _ o, .sum v _ => if o.length = v.length then go (.sums o) else pure ([], s, z)
      | .coin _, .coin _ => do go (.coin (← look (.challenge V.V)))
      | .vouch _, .echo _ => pure ([], put (say x (.vouch V.V)), z)
      | .pass _, .echo _ => if said (.vouch V.V) ∧ p.T ≤ #{i | s.valid sid M (.vouch V.V) i} then go .echoed else pure ([], s, z)
      | .message _ m, .ask _ => go (.message m)
      | .release _, .show v note _ => give v note false
      | .release _, .tell v _ => give v [] true
      | .take _ P, .show v _ k => do
        let d ← each p.N fun i => hash (.body (P.map (·.at i)))
        let fits (i : Party p) := s.valid sid M (.shares V.V (d i)) i
        let o := P.map (· 0)
        if ¬ (P.length = v.length ∧ fits j ∧ 2 * p.f + 1 ≤ #{i | fits i}) then return ([], s, z)
        let y ← next x (.shown o)
        let .store rho t s1 := k o | pure ([], put y, z)
        let name ← hash (.name sid (y.seen.elim V.V (·.V)) rho t)
        pure ([], { put y with disk := s.disk ++ [⟨j, name, sid, rho, t, s1⟩] }, z)
      | _, _ => pure ([], s, z)
    | _, _ => pure ([], s, z)
def Move.proc (s : State κ) : Move κ → ℕ
  | .start .. => s.procs.length
  | .deal n .. | .test n .. | .parts n _ | .sums n _ | .coin n | .vouch n | .pass n | .release n | .take n _ | .message n _
  | .vote n | .disclose n => n
/-- A listed honest party is named by the hello of one of its processes, and an objection has a corrupt end. -/
def drive (hook : Hook κ Q R σ) (ω : Draws κ) (mv : Move κ) (s : State κ) (z : σ) : Act κ Q R (List Fq × State κ × σ) :=
  match mv, s.procs[mv.proc s]? with
  | .start i job ek, _ =>
    let holds : Prop := match job with | .keygen _ => True | .sign _ name .. => (s.stored i name).isSome
    pure ([], if i ∉ p.C ∧ s.procs.length < p.procs ∧ holds then
      { s with procs := s.procs ++ [⟨⟨i, job, (if h : s.procs.length < p.procs then ω.2 ⟨_, h⟩ else default, ek), none, none, none, false, []⟩, 0, default⟩] } else s, z)
  | .deal n M obj d, some x =>
    if x.batch = none ∧ M x.party = some x.hello ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
        (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs, y.party = i ∧ y.job = x.job ∧ y.hello = m) ∧
        ∀ a ∈ obj, (M a.1).isSome ∧ (M a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C) then do
      let sid ← hash (.list x.job M obj (s.named x))
      let k : Head κ := ⟨d, (κ.coeff (listed M) x.party).symm
        (header (rows x.job M) (ω.1.of n) (← look (.challenge (← hash (.dealt sid x.party d))))).sigma⟩
      pure (p.C.toList.flatMap fun i => List.ofFn fun t => (trim (rows x.job M) (ω.1.of n) t).at i,
        { s with procs := s.procs.set n { x with batch := some (sid, M), own := some k } }, z)
    else pure ([], s, z)
  | mv, some x => x.batch.elim (pure ([], s, z)) fun b => step F Γ H E hook ω.1 (mv.proc s) x b.1 b.2 mv s z
  | _, none => pure ([], s, z)
def below (x : In κ) : Prog (Q ⊕ In κ) (Two R In.Out) x.Out := call (R := Two R In.Out) (.inr x)
/-- Data are hashed by the format, and each read but a pad is listed. -/
def resolve : (x : Q ⊕ Datum κ ⊕ In κ) → List (Entry κ) →
    Prog (Q ⊕ In κ) (Two R In.Out) (Two R (Two (fun _ => κ.Digest) In.Out) x × List (Entry κ))
  | .inl a, l => (·, l) <$> call (R := Two R In.Out) (.inl a)
  | .inr (.inl a), l => (fun d => (d, .datum a d :: l)) <$> (F.code a).via fun x => below (.hash x)
  | .inr (.inr x), l => (fun y => (y, if x matches .pad .. then l else .read x y :: l)) <$> below x
/-- The adversary reads the pad of an honest pair once an end has disclosed. -/
def answer (hook : Hook κ Q R σ) (ω : Draws κ) : (x : In κ ⊕ Move κ) → State κ × σ →
    Prog (Q ⊕ In κ) (Two R In.Out) (Two In.Out (fun _ => Reply κ) x × State κ × σ)
  | .inl (.pad none sid d u i l), s =>
    if (i, sid) ∈ s.1.disclosed ∨ (l, sid) ∈ s.1.disclosed then (·, s) <$> below (.pad none sid d u i l) else pure ((0 : Fq), s)
  | .inl x, s => (·, s) <$> below x
  | .inr mv, s => (fun (y, l) => ((y.1, (y.2.1.procs[mv.proc s.1]?).map fun x =>
      (x.toFace, kind (place Γ H E y.2.1 x).1, (place Γ H E y.2.1 x).2)), { y.2.1 with log := l }, y.2.2)) <$>
    (drive F Γ H E hook ω mv s.1 s.2).serve (resolve F) s.1.log
def play (hook : Hook κ Q R σ) (z : σ) (𝒜 : Adversary κ) : Prog Q R (Draws κ × (κ.Digest × Bytes × Sig) × State κ × σ) := do
  let ω ← sample (unif (Draws κ))
  (ω, ·) <$> aside In.law (𝒜.serve (answer F Γ H E hook ω) (⟨[], [], [], [], []⟩, z))
end Host

/-! ## The game and the reduction -/
def State.born (s : State κ) : List κ.Digest :=
  (s.first.reverse.filterMap fun x => match x.1 with | .keygen _ => some x.2.1 | _ => none).eraseDups
def State.Excused (s : State κ) (name : κ.Digest) (m : Bytes) : Prop := ∃ c w B sid V, p.T ≤ #p.C + #{j | ∃ x ∈ s.procs,
  x.party = j ∧ x.job = .sign c name w B ∧ x.batch.map (·.1) = some sid ∧ ∃ rest, (Claim.vouch V, rest ++ [.message m]) ∈ x.said}
/-- The rule for winning of `Gyre.Engine.game`, in a run whose nonces differ. -/
def game (NG N : ℕ) (𝒜 : Adversary κ) : Prog Empty (fun _ => Unit) Prop := do
  let (ω, (name, m, σ), s, _) ← play F Γ H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
  let some k := s.disk.find? (·.name = name) | pure False
  pure ((← accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 (.of (k.rho, E k.rho) k.t) m σ) ∧ Function.Injective ω.2 ∧
    ¬ s.Excused name m ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2.2)).sum ≤ N)
section Reduction
variable {Q : Type} {R : Q → Type}
def sharesAt (s : State κ) (V : Seen κ) (x : Proc κ) : List Fq :=
  match (node Γ H E s x V.D V.rest).1 with | .show v .. => v | .tell v _ => v | _ => []
/-- `Gyre.Engine.moved`, on the members that accepted the same dealings. `Setup.padded` is one fixed set of `f` parties that holds the corrupt ones. -/
def moved (s : State κ) (x : Proc κ) (sid : κ.Digest) (V : Seen κ) (o : List Fq) : List Fq :=
  let G : Finset (Party p) := {a | ∃ y ∈ s.member sid a, y.1.seen.map (·.head) = some V.head}
  (sharesAt Γ H E s V x).mapIdx fun i a => a + (∏ c ∈ p.padded, (1 - point x.party * (point c)⁻¹)) *
    (o.getD i 0 - ∑ b ∈ G, weight G b * ((s.member sid b).elim [] fun y => sharesAt Γ H E s V y.1).getD i 0)
abbrev Script (κ : Kinds p) := List (κ.Digest × View p × List Fq)
def script (head : κ.Digest) (os : List (List (List Fq))) : Script κ → ℕ → View p → Script κ
  | z, 0, V => (os.find? (Γ.joint < ·.length)).elim z fun o => (head, V, o.getD Γ.joint []) :: z
  | z, k + 1, V => let o := os.flatMap (·.getD (Γ.joint - (k + 1)) [])
    script head os ((head, V, o) :: z) k (V ++ [.shown o])
/-- `Gyre.Engine.planted` for key generation number `g`. -/
def planted (g N : ℕ) (rho : Rho) (t : Vec 6 Fq) (attempt : List Fq × Bytes → Prog Q R (List (List Fq))) :
    Hook κ Q R (Script κ × ℕ) := fun locked s x sid V note v z =>
  if ¬ locked then pure (v, z) else match x.job with
  | .keygen _ => pure (if (s.born ++ [sid])[g]? ≠ some sid ∨ sid ∈ s.born.take g then v else moved Γ H E s x sid V <|
      if V.rest.getLast? = some .echoed then List.ofFn fun k : Fin 16 => ((nth rho (2 * k)).val + 256 * (nth rho (2 * k + 1)).val : ℕ)
      else List.ofFn t, z)
  | .sign _ name .. => if s.born[g]? ≠ (s.stored x.party name).map (·.sid) then pure (v, z) else do
      let z ← if note = [] ∨ (∃ o, (V.head, V.rest, o) ∈ z.1) ∨ N < z.2 + note.length then pure z
        else (fun os => (script Γ V.head os z.1 Γ.joint V.rest, z.2 + note.length)) <$> note.mapM attempt
      pure (moved Γ H E s x sid V ((z.1.find? fun y => y.1 = V.head ∧ y.2.1 = V.rest).elim [] (·.2.2)), z)
end Reduction
/-- The forger of the online game. -/
def toOnline (g N : ℕ) (𝒜 : Adversary κ) : Online.Forger (.plain H E) := fun pk =>
  (·.2.1.2) <$> play F gyre H E (planted gyre H E g N pk.1.1 pk.2 fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (d, x.2))) ([], 0) 𝒜
end Gyre.Late
