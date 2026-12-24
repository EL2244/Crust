import GyreHelped.Links.Statement.Simulator
import Common.Tools.OracleTable
import Common.Channels.Proof.PadsLaw
/-! # The games between the parties on ideal links and the simulator, and the steps of `Mimics`

* **Game 2** (`run₂`): the parties on the ideal links, as one program on the simulator's kind of tables (`Own`).
* **Game A** (`runA`): the same, where each cell whose digest has a meaning is read at the ideal game's name for it
  (`Core.place`), and a ghost record notes what was named and whether a new digest or nonce met it (`Ghost.bad`).
* **Deep tables** (`Deep`): the cells of streams, keys and blinds come from one table `ω`, and the pads of one digest from one
  block of values for all pairs.
* **Game I** (`runI`): the simulator against the ideal game, on the deep tables: the pads of the honest signers are the
  zero-shares of a block, and the seed of round 3 is a cell. -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
open scoped BigOperators ENNReal
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

abbrev Seeds (p : Setup) (L : Layer.LockField) (κ : Capsule Key) (S : ℕ) := Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S)
abbrev Result (p : Setup) := Run p × Bytes × Sig
/-- The lasting public keys. -/
def Seeds.keys₀ {S : ℕ} (z : Seeds p L κ S) : Party p → κ.EK := fun a => (z.keys (none, a)).1

section Wins
variable (H : Bytes → Out) (expandA : Rho → Mat)
/-- The stock verifier accepts. -/
def Accepted (pk : (Rho × Mat) × Vec 6 Fq) (m : Bytes) (σ : Sig) : Prop :=
  Env.closed.Pr (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (PK.of pk.1 pk.2) m σ) = 1
/-- The rule for winning on links, and in the ideal game. -/
def Wins (count n : ℕ) (y : Result p) (s : State p L) : Prop :=
  Accepted H (s.keyOf expandA y.1) y.2.1 y.2.2 ∧ y.1 ∈ s.born ∧ ¬ s.Signed y.1 y.2.1 ∧ s.born.length ≤ count ∧
    ∀ r' ∈ s.born, #(s.lanes r') ≤ n
def IdealWins (count n : ℕ) (ω : Table p L) (y : Result p) (s : Engine.State p L) : Prop :=
  Accepted H (keyOf expandA ω s y.1) y.2.1 y.2.2 ∧ y.1 ∈ s.born ∧ ¬ s.Signed y.1 y.2.1 ∧ s.born.length ≤ count ∧
    ∀ r' ∈ s.born, (s.lanes r').length ≤ n
end Wins

/-! ## Game 2 -/

/-- The calls of the parties' code on the ideal links, with each signal answered by its own value. -/
def host₂ {S : ℕ} (z : Seeds p L κ S) : (x : Call p L κ) → (net p L).Book κ → Prog (Own p L κ) Own.Out (x.Reply × (net p L).Book κ)
  | .inl x, b => (Net.ideal z x b).via fun w => call (R := Own.Out) (.inr w)
  | .inr (.inl x), b => (·, b) <$> call (R := Own.Out) (.inl x)
  | .inr (.inr x), b => pure (x.own, b)

/-! ## Game A -/

/-- The ideal game's names for cells. -/
inductive Near (p : Setup) (L : Layer.LockField)
  | slot (r : Run p) (d : Dealing p) (k : Fin 8) (a b : Role p) | key (r : Run p) (i : Fin p.N) | blind (r : Run p) (a : Fin p.M)
  | coin (x : CoinIn p) | g (x : GIn p L) | stream (lab : Label p) (g : ℕ) (a : Fin p.M) (j : Fin p.N)
  | pad1 (d : Bare.D1 (Name p)) (i j : Fin p.N) | pad2 (d : Bare.D2 (Name p)) (i j : Fin p.N)
  | pad3 (d : Bare.D3 (Name p)) (i j : Fin p.N) | draw (d : Bare.D3 (Name p)) (j : Fin p.N)
abbrev Near.Out : Near p L → Type
  | .slot .. => Fin p.len → Fq | .key .. => Fin L.ℓ → L.F | .blind .. => Ext Fq | .coin _ => Ext Fq | .g _ => Fin 640 → Fq
  | .stream .. => Layer.Share L p.N | .pad1 .. => Fin 308 → Fq | .pad2 .. => Vec 5 Fq × Vec 6 Fq | .pad3 .. => Layer.Third L p.N
  | .draw .. => L.F
def Near.law : (x : Near p L) → PMF x.Out
  | .slot .. | .key .. | .blind .. | .coin _ | .g _ | .stream .. | .pad1 .. | .pad2 .. | .pad3 .. | .draw .. => unif _
abbrev Far (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := Own p L κ ⊕ Near p L
abbrev Far.Out : Far p L κ → Type := Two Own.Out Near.Out
def Far.law : (x : Far p L κ) → PMF x.Out | .inl x => x.law | .inr x => x.law
/-- The role of a party. -/
def role (a : Party p) : Role p := finSumFinEquiv.symm a
/-- The ideal name of a value of an honest pair, if its digest has a meaning under the run. -/
def Core.value (c : Core p) (r : Run p) (a b : Party p) : (y : Value p) → Option {w : Near p L // w.Out = y.Out L}
  | .deal rid k => (c.get rid).bind fun
    | .batch R [] => if R.run = r then some ⟨.slot r (.inl (R.task, R.nonces)) k (role a) (role b), rfl⟩ else none
    | _ => none
  | .keyDeal r' k => if r' = r then some ⟨.slot r (.inr ()) k (role a) (role b), rfl⟩ else none
  | .key r' => if r' = r ∧ a = b then (holderOf (role a)).map fun i => ⟨.key r i, rfl⟩ else none
  | .blind r' => if r' = r ∧ a = b then (role a).helper.map fun j => ⟨.blind r j, rfl⟩ else none
  | .handoff lab g => (c.label lab).bind fun lb => if lb.rid.run = r then (role a).helper.bind fun i =>
      (holderOf (role b)).map fun j => ⟨.stream lb g i j, rfl⟩ else none
  | .pad1 d => (c.get d).bind fun
    | .d1 m => if m.1.1.rid.run = r then (holderOf (role a)).bind fun i => (holderOf (role b)).map fun j => ⟨.pad1 m i j, rfl⟩ else none
    | _ => none
  | .pad2 d => (c.get d).bind fun
    | .d2 m => if m.1.1.rid.run = r then (holderOf (role a)).bind fun i => (holderOf (role b)).map fun j => ⟨.pad2 m i j, rfl⟩ else none
    | _ => none
  | .pad3 d => (c.get d).bind fun
    | .d3 m => if m.1.1.rid.run = r then (holderOf (role a)).bind fun i => (holderOf (role b)).map fun j => ⟨.pad3 m i j, rfl⟩ else none
    | _ => none
  | .draw d => (c.get d).bind fun
    | .d3 m => if m.1.1.rid.run = r ∧ a = b then (holderOf (role a)).map fun j => ⟨.draw m j, rfl⟩ else none
    | _ => none
/-- Where a cell is read: at its ideal name, or at its own place. Only members of the committee have ideal names. -/
def Core.place (c : Core p) : (x : Own p L κ) → {w : Far p L κ // w.Out = x.Out}
  | .inl (.coin d t) => (c.coin d t).elim ⟨.inl (.inl (.coin d t)), rfl⟩ fun y => ⟨.inr (.coin y), rfl⟩
  | .inl (.lock d j g) => (c.lock d j g).elim ⟨.inl (.inl (.lock d j g)), rfl⟩ fun y => ⟨.inr (.g y), rfl⟩
  | .inr (.inr (.use r a b y)) =>
    ((c.value r a b y).filter fun _ => a ∈ (net p L).members ∧ b ∈ (net p L).members).elim ⟨.inl (.inr (.inr (.use r a b y))), rfl⟩
      fun w => ⟨.inr w.1, w.2⟩
  | x => ⟨.inl x, rfl⟩
/-- The digest whose meaning a cell reads. -/
def Own.names : Own p L κ → Option Digest
  | .inl (.hash (.keyNext d _)) | .inl (.hash (.next d _)) | .inl (.hash (.label _ d ..)) | .inl (.hash (.attempt d ..))
  | .inl (.hash (.reply d _)) | .inl (.hash (.replies d ..)) | .inl (.coin d _) | .inl (.lock d ..)
  | .inr (.inr (.use _ _ _ (.deal d _))) | .inr (.inr (.use _ _ _ (.handoff d _))) | .inr (.inr (.use _ _ _ (.pad1 d)))
  | .inr (.inr (.use _ _ _ (.pad2 d))) | .inr (.inr (.use _ _ _ (.pad3 d))) | .inr (.inr (.use _ _ _ (.draw d))) => some d
  | _ => none
/-- A cell names the value `v` as a nonce of party `a`. -/
def Own.Nonced (a : Party p) (v : Digest) : Own p L κ → Prop
  | .inl (.hash (.batch _ _ ns)) => ∃ j, party (.inl j) = a ∧ ns j = v
  | .inl (.hash (.label _ _ rq _)) => ∃ i, party (.inr i) = a ∧ rq.nonces i = v
  | _ => False
/-- The record of game A: the simulator's record, the cells read so far, the digests made with their inputs, the nonces drawn,
and whether a new digest or nonce met one that was made or named before. -/
structure Ghost (p : Setup) (L : Layer.LockField) (κ : Capsule Key) where
  (core : Core p) (seen : List (Own p L κ)) (made : List (Node p × Digest)) (drawn : List (Party p × Digest)) (bad : Prop)
def Ghost.empty : Ghost p L κ := ⟨.empty, [], [], [], False⟩
variable (cap : Cap p)
/-- The record after the cell `x` gave the value `v`. -/
def Ghost.step (u : Ghost p L κ) : (x : Own p L κ) → x.Out → Ghost p L κ
  | x@(.inl (.hash y)), (d : Digest) => if x ∈ u.seen then u else
    { u with core := u.core.note cap y d, seen := x :: u.seen, made := (y, d) :: u.made
             bad := u.bad ∨ (∃ e ∈ u.made, e.2 = d) ∨ ∃ w ∈ x :: u.seen, w.names = some d }
  | x@(.inr (.inr (.nonce a _))), (v : Digest) => if x ∈ u.seen then u else
    { u with seen := x :: u.seen, drawn := (a, v) :: u.drawn, bad := u.bad ∨ (a, v) ∈ u.drawn ∨ ∃ w ∈ u.seen, w.Nonced a v }
  | x, _ => { u with seen := x :: u.seen }
/-- A read of a cell at its place. -/
def watch (x : Own p L κ) (u : Ghost p L κ) : Prog (Far p L κ) Far.Out (x.Out × Ghost p L κ) :=
  (fun v => (cast (u.core.place x).2 v, u.step cap x (cast (u.core.place x).2 v))) <$> call (R := Far.Out) (u.core.place x).1
/-- The calls of the parties' code in game A. -/
def hostA {S : ℕ} (z : Seeds p L κ S) : (x : Call p L κ) → (net p L).Book κ × Ghost p L κ →
    Prog (Far p L κ) Far.Out (x.Reply × (net p L).Book κ × Ghost p L κ)
  | .inr (.inr x), u => pure (x.own, u.1, { u.2 with core := u.2.core.after x })
  | x, u => (fun y => (y.1.1, y.1.2, y.2)) <$> (host₂ z x u.1).serve (watch cap) u.2

/-! ## The deep tables -/

/-- The cells that both last games read: coins, `G`, hand-off streams, a block of pads for each digest, and seeds. -/
inductive Block (p : Setup) (L : Layer.LockField)
  | coin (x : CoinIn p) | g (x : GIn p L) | stream (lab : Label p) (g : ℕ) (a : Fin p.M) (j : Fin p.N)
  | pads1 (d : Bare.D1 (Name p)) | pads2 (d : Bare.D2 (Name p)) | pads3 (d : Bare.D3 (Name p))
  | draw (d : Bare.D3 (Name p)) (j : Fin p.N)
abbrev Block.Out : Block p L → Type
  | .coin _ => Ext Fq | .g _ => Fin 640 → Fq | .stream .. => Layer.Share L p.N | .pads1 _ => Fin p.N × Fin p.N → Fin 308 → Fq
  | .pads2 _ => Fin p.N × Fin p.N → Vec 5 Fq × Vec 6 Fq | .pads3 _ => Fin p.N × Fin p.N → Layer.Third L p.N | .draw .. => L.F
def Block.law : (x : Block p L) → PMF x.Out
  | .coin _ | .g _ | .stream .. | .pads1 _ | .pads2 _ | .pads3 _ | .draw .. => unif _
abbrev Deep (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := Own p L κ ⊕ Block p L
abbrev Deep.Out : Deep p L κ → Type := Two Own.Out Block.Out
def Deep.law : (x : Deep p L κ) → PMF x.Out | .inl x => x.law | .inr x => x.law
abbrev Below (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := Prog (Deep p L κ) Deep.Out
def block (x : Block p L) : Below p L κ x.Out := call (R := Deep.Out) (.inr x)
/-- A cell of game A, read from the table `ω` and the deep tables. -/
def down (ω : Table p L) : (x : Far p L κ) → Below p L κ x.Out
  | .inl x => call (R := Deep.Out) (.inl x)
  | .inr (.slot r d k a b) => pure fun x => ω.1 (r, d, k, a, b, x)
  | .inr (.key r i) => pure (ω.key r i)
  | .inr (.blind r a) => pure (ω.blind r a)
  | .inr (.coin x) => block (.coin x)
  | .inr (.g x) => block (.g x)
  | .inr (.stream lab g a j) => block (.stream lab g a j)
  | .inr (.pad1 d i j) => (· (i, j)) <$> block (.pads1 d)
  | .inr (.pad2 d i j) => (· (i, j)) <$> block (.pads2 d)
  | .inr (.pad3 d i j) => (· (i, j)) <$> block (.pads3 d)
  | .inr (.draw d j) => block (.draw d j)
/-- The pads of the honest signers `S` from a block: their zero-shares, and zero at the others. -/
def shareOut {Γ : Type} [AddCommGroup Γ] (S : Finset (Fin p.N)) (y : Fin p.N × Fin p.N → Γ) (j : Fin p.N) : Γ :=
  if j ∈ S then Pads.zs S y j else 0
/-- The ideal game's private oracles on the deep tables. -/
def oracleOf : (x : Empty ⊕ Oracle p L) → Below p L κ (Two (fun _ => Unit) Oracle.Reply x)
  | .inl e => e.elim
  | .inr (.coin x) => block (.coin x)
  | .inr (.g x) => block (.g x)
  | .inr (.stream lab g a j) => block (.stream lab g a j)
  | .inr (.pad1 d) => shareOut (d.1.1.req.signers \ p.Cs) <$> block (.pads1 d)
  | .inr (.pad2 d) => shareOut (d.1.1.req.signers \ p.Cs) <$> block (.pads2 d)
  | .inr (.pad3 d) => shareOut (d.1.1.req.signers \ p.Cs) <$> block (.pads3 d)

variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The ideal game's answer on the deep tables. Round 3 reads its seed from a cell. -/
def answerD (ω : Table p L) : (mv : Engine.Move p L) → Engine.State p L → Below p L κ (mv.Reply × Engine.State p L)
  | .round3 a j psi psi', s => match s.took a j, a.pub, s.msg1 a j, s.e2 a j, holderKey expandA sl ω s j a.1.rid.run with
    | some named, some (false, d), some msg, some e, some (key, rho, t) => if s.v3 a j = none then do
        let mu ← digest (fun x => (pure (H x) : Below p L κ Out)) (PK.of (rho, expandA rho) t) msg
        let w1 := Layer.highOfPacked d e
        let c := Wrapped.chal H mu w1
        let s := { s with v3 := update s.v3 a (update (s.v3 a) j (some (psi, psi'))) }
        if Passes d t c (w1, psi, psi') then do
          let g : L.F ← block (.draw (a, msg, e, psi, psi') j)
          let mask : Fin 640 → Fq ← block (.g ((a, msg, e, psi, psi'), j, g))
          let pads ← oracleOf (.inr (.pad3 (a, msg, e, psi, psi')))
          let sh ← (shareOf a j named).via oracleOf
          let lock := Layer.lockOf L a.1.req.signers j sh key (ω.key a.1.rid.run j) g c t (L.pack (e, psi, psi'))
          pure (some ((sh.2.2.2.1 + mask, lock) + pads j), s)
        else pure (none, s)
      else pure (none, s)
    | _, _, _, _, _ => pure (none, s)
  | mv, s => (answer H expandA sl ω mv s).via oracleOf
/-- The simulator's calls: moves of the ideal game, and its own tables. -/
def low (ω : Table p L) : (x : Engine.Move p L ⊕ Own p L κ) → Engine.State p L →
    Below p L κ (Two Engine.Move.Reply Own.Out x × Engine.State p L)
  | .inl mv, s => answerD H expandA sl ω mv s
  | .inr x, s => (·, s) <$> call (R := Deep.Out) (.inl x)
/-- The calls of the shadows' code in game I. -/
def hostI {S : ℕ} (z : Seeds p L κ S) (ω : Table p L) (x : Call p L κ) (u : ((net p L).Book κ × Core p) × Engine.State p L) :
    Below p L κ (x.Reply × ((net p L).Book κ × Core p) × Engine.State p L) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (respond cap z x u.1).serve (low H expandA sl ω) u.2

/-! ## The runs -/
variable (𝒜 : Adversary p L κ)
def run₂ {S : ℕ} (z : Seeds p L κ S) : Prog (Own p L κ) Own.Out ((Result p × State p L) × (net p L).Book κ) :=
  (served cap.n H expandA sl 𝒜 z.keys₀).serve (host₂ z) .empty
def runA {S : ℕ} (z : Seeds p L κ S) : Prog (Far p L κ) Far.Out ((Result p × State p L) × (net p L).Book κ × Ghost p L κ) :=
  (served cap.n H expandA sl 𝒜 z.keys₀).serve (hostA cap z) (.empty, .empty)
def runI {S : ℕ} (z : Seeds p L κ S) (ω : Table p L) :
    Below p L κ ((Result p × State p L) × ((net p L).Book κ × Core p) × Engine.State p L) :=
  ((𝒜 z.keys₀).serve (answerWith Role.Bad cap.n H expandA sl) .empty).serve (hostI cap H expandA sl z ω) ((.empty, .empty), .empty)

/-! ## The steps -/

/-- A claim for all setups, adversaries and counts. -/
def Each (P : (p : Setup) → (L : Layer.LockField) → Key.Slots L → (κ : Capsule Key) → Cap p → (Bytes → Out) → (Rho → Mat) →
    Adversary p L κ → (count n Q : ℕ) → Prop) : Prop :=
  ∀ p L sl κ cap H expandA 𝒜 count n Q Nn Qc QG Qb Rk, p.Ok → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk →
    P p L sl κ cap H expandA 𝒜 count n Q
/-- The game on ideal links is game 2. -/
def Flattens : Prop := Each fun p L sl κ cap H E 𝒜 count n _ =>
  Net.chance cap.runs (game cap.n H E sl count n 𝒜) = (mean (Kem.seeds κ ((net p L).host (S := cap.runs))) fun z =>
    mean (lazy Own.law (run₂ cap H E sl 𝒜 z) fun _ => none) fun y => ind (Wins H E count n y.1.1 y.1.2 ∨ y.2.Clash)).toReal
/-- Cells may be read at their ideal names until a digest or nonce meets another. -/
def Relabels : Prop := Each fun p L sl κ cap H E 𝒜 _ _ _ => ∀ (z : Seeds p L κ cap.runs) (φ : _ → Prop),
  mean (lazy Own.law (run₂ cap H E sl 𝒜 z) fun _ => none) (fun y => ind (φ y)) ≤
    mean (lazy Far.law (runA cap H E sl 𝒜 z) fun _ => none) fun y => ind (φ (y.1, y.2.1) ∨ y.2.2.bad)
/-- That is rare. -/
def Rare : Prop := Each fun p L sl κ cap H E 𝒜 _ _ Q => ∀ z : Seeds p L κ cap.runs,
  mean (lazy Far.law (runA cap H E sl 𝒜 z) fun _ => none) (fun y => ind y.2.2.bad) ≤ (Q : ℝ≥0∞) ^ 2 / 2 ^ 512
/-- The cells of streams, keys and blinds may be drawn at the start, and the pads of a digest at once. -/
def Blocks : Prop := ∀ (p : Setup) (L : Layer.LockField) (κ : Capsule Key) (α : Type) (c : Prog (Far p L κ) Far.Out α),
  lazy Far.law c (fun _ => none) = (unif (Table p L)).bind fun ω => lazy Deep.law (c.via (down ω)) fun _ => none
/-- On whole tables, a win or a clash in game A that is not bad is a win in game I. -/
def Follows : Prop := Each fun p L sl κ cap H E 𝒜 count n _ => ∀ (z : Seeds p L κ cap.runs) ω (g : (x : Deep p L κ) → x.Out),
  mean (fixed g ((runA cap H E sl 𝒜 z).via (down ω)))
      (fun y => ind ((Wins H E count n y.1.1 y.1.2 ∨ y.2.1.Clash) ∧ ¬ y.2.2.bad)) ≤
    mean (fixed g (runI cap H E sl 𝒜 z ω)) fun y => ind (IdealWins H E count n ω y.1.1 y.2.2)
/-- Game I is the ideal game with the simulator. -/
def Lifts : Prop := Each fun p L sl κ cap H E 𝒜 count n _ =>
  (mean (Kem.seeds κ ((net p L).host (S := cap.runs))) fun z => mean (unif (Table p L)) fun ω =>
    mean (lazy Deep.law (runI cap H E sl 𝒜 z ω) fun _ => none) fun y => ind (IdealWins H E count n ω y.1.1 y.2.2)).toReal ≤
  (Layer.W H E).Pr (Engine.game H E sl count n (simulator cap H E sl 𝒜))
/-- The simulator keeps the ideal game's counts. -/
def Keeps : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ), p.Ok → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk →
  Bounded (simulator cap H expandA sl 𝒜) Qc QG Qb Rk
end GyreHelped.Links
