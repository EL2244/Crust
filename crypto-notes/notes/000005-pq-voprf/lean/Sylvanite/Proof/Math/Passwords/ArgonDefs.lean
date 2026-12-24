import Sylvanite.Spec.Lemmas.Math.Passwords.ArgonDefs
import Sylvanite.Spec.Passwords.HardenArgon
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Passwords.RaidDefs
/-!
Argon2id as a random oracle. The simulator is changed so that it takes the values of honest keys from a
second function and reads the functionality's point only when it pays for it or when the adversary calls
Argon2id on its value.
-/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model
variable [Channel]

/-- The adversary's queries as effects: those of `M`, which count nothing, and Argon2id. -/
noncomputable def argM (M : Model Bytes H) : Model Bytes H where
  E := (M.E ⊕ Bytes) ⊕ Arg
  RE := SumR (SumR M.RE H) fun _ => Bytes
  σ := M.σ
  init := M.init
  step
    | .inl (.inl q), s => M.step q s
    | .inl (.inr _), s => PMF.pure ([], s)
    | .inr q, s => M.step (.inr q) s
  cost := Sum.elim (fun _ => 0) fun _ => 1

/-- The weight for oracle costs. -/
def wA (M : Model Bytes H) : (argM M).E ⊕ Bytes → ℕ :=
  Sum.elim (Sum.elim (Sum.elim M.cost fun _ => 1) fun _ => 1) fun _ => 1

section
variable {M : Model Bytes H} {Leak G α : Type} {RG : G → Type}
noncomputable def liftQ : ∀ q : (M.E ⊕ Bytes) ⊕ ((G ⊕ Arg) ⊕ Unit), Adv (argM M) Leak G RG
    (SumR (SumR M.RE H) (SumR (SumR RG fun _ => Bytes) fun _ => List Leak) q)
  | .inl q => alone (Comp.ask (Q := (argM M).E ⊕ Bytes) (R := SumR (argM M).RE H) (.inl (.inl q)))
  | .inr (.inl (.inl g)) => Model.call (RG := SumR RG fun _ => List Leak) (.inl g)
  | .inr (.inl (.inr a)) => alone (Comp.ask (Q := (argM M).E ⊕ Bytes) (R := SumR (argM M).RE H) (.inl (.inr a)))
  | .inr (.inr u) => Model.call (RG := SumR RG fun _ => List Leak) (.inr u)
noncomputable def lift (A : Adv M Leak (G ⊕ Arg) (SumR RG fun _ => Bytes) α) : Adv (argM M) Leak G RG α := A.subst liftQ

/-- At most `qH` queries to the hash function and to Argon2id, and at most `q` calls to the game. -/
def ABounded (A : Adv M Leak (G ⊕ Arg) (SumR RG fun _ => Bytes) α) (qH q : ℕ) : Prop :=
  A.Cost (Sum.elim (Sum.elim M.cost fun _ => 1) (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0)) qH ∧
    Calls A (Sum.elim (Sum.elim (fun _ => 1) fun _ => 0) fun _ => 0) q
end

variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] (ef : Effect O) (ob : O → Bytes) (blank : O)
  {Leak : Type} {M : Model Bytes H} (X : Uc.Simulator M (ef.world ob blank) Leak)

abbrev SA := (ef.world ob blank).M.Adv Triple fun _ => Option O
noncomputable def rd (p : Point) : SA ef ob blank O := alone (Uc.read (W := ef.world ob blank) p)

/-- Points whose value the simulator has seen, oldest first, with the value and what was bought. -/
abbrev Seen (O : Type) := List (Triple × O × O)

section
variable (rdF : Triple → SA ef ob blank O) (rdA : Arg → Option Triple → O → SA ef ob blank Bytes)
  (rdO : Point → SA ef ob blank O)

noncomputable def inner (cor : List ℕ) :
    ∀ q : ((ef.world ob blank).M.E ⊕ (Bytes ⊕ Point)) ⊕ Triple, Seen O →
    SA ef ob blank (SumR (SumR (ef.world ob blank).M.RE (SumR H fun _ => O)) (fun _ => Option O) q × Seen O)
  | .inl (.inr (.inr (.own i, t))), l => if i ∈ cor then (fun y => (y, l ++ [((i, t), y, 0)])) <$> rdF (i, t)
      else pure (blank, l)
  | .inl (.inr (.inr p)), l => (·, l) <$> rdO p
  | .inl q, l => (·, l) <$> alone (Comp.ask q)
  | .inr t, l => if t.1 ∈ cor then (fun y => (some y, l ++ [(t, y, 0)])) <$> rdF t else do
      let some y' ← Model.call (RG := fun _ : Triple => Option O) t | pure (none, l)
      (fun y => (some y, l ++ [(t, y, y')])) <$> rdF t

/-- Argon2id on a value that was seen is tied to the oldest point with that value. -/
noncomputable def argCall (cor : List ℕ) (l : Seen O) (a : Arg) : SA ef ob blank Bytes :=
  match l.find? (ob ·.2.1 = a.2.2) with
  | none => rdA a none 0
  | some e => do
    let m ← if e.1.1 ∈ cor then rd ef ob blank (.own e.1.1, e.1.2) else pure e.2.2
    rdA a (some e.1) m

noncomputable def pass (q : (M.E ⊕ Bytes) ⊕ Uc.SimQ) (s : X.σ × List ℕ × Seen O) :
    SA ef ob blank (SumR (SumR M.RE H) (Uc.SimQ.Ans Leak) q × (X.σ × List ℕ × Seen O)) :=
  (fun o => (o.1.1, o.1.2, corAfter q s.2.1, o.2)) <$>
    (X.step q s.1).sim (inner ef ob blank rdF rdO (corAfter q s.2.1)) s.2.2

noncomputable def mk : Uc.Simulator (argM M) (ef.world ob blank) Leak where
  σ := X.σ × List ℕ × Seen O
  init := (X.init, [], [])
  step
    | .inl (.inl (.inl q)), s => pass ef ob blank X rdF rdO (.inl q) s
    | .inl (.inl (.inr a)), s => (·, s) <$> argCall ef ob blank rdA s.2.1 s.2.2 a
    | .inl (.inr q), s => pass ef ob blank X rdF rdO (.inl (.inr q)) s
    | .inr q, s => pass ef ob blank X rdF rdO (.inr q) s
end

/-! ### The second function and Argon2id, fixed or kept at reserved points -/

/-- With `three`, the value of the tied point is added. -/
noncomputable def fixedSim (φA : Arg → O) (φF : Triple → O) (three : Bool) :=
  mk ef ob blank X (fun t => pure (φF t)) (fun a _ m => pure (ob (if three then m + φA a else φA a))) (rd ef ob blank)

abbrev Res (O : Type) := Triple ⊕ (Arg × Option Triple × O) ⊕ Point
noncomputable def enc (r : Res O) : Point :=
  (.other (List.replicate ((exists_injective_nat (Res O)).choose r) 0) none, [], [])
noncomputable def dec : Point → Option (Res O) := Function.partialInv enc

noncomputable def codedSim := mk ef ob blank X (fun t => rd ef ob blank (enc (O := O) (.inl t)))
  (fun a l m => ob <$> rd ef ob blank (enc (.inr (.inl (a, l, m))))) fun p => rd ef ob blank (enc (O := O) (.inr (.inr p)))

abbrev MQ := ((ef.model blank).E ⊕ Pw.X) ⊕ EnvQ
abbrev MR : MQ ef blank → Type := SumR (SumR (ef.model blank).RE (RX O)) EnvR

/-- Reserved points answered from fixed functions. -/
noncomputable def res (φA : Arg → O) (φF : Triple → O) (three : Bool) : ∀ q : MQ ef blank, MA ef blank (MR ef blank q)
  | .inl (.inr (.inr p)) => match dec (O := O) p with
    | some (.inl t) => pure (φF t)
    | some (.inr (.inl (a, _, m))) => pure (if three then m + φA a else φA a)
    | some (.inr (.inr p)) => rdP ef blank p
    | none => rdP ef blank p
  | q => Comp.ask q

/-- Queries on cells: Argon2id under a twist, the second function, and the other cells `P`. -/
abbrev TQ (O P : Type) := Twist (fun _ : Arg => O) ⊕ (Triple ⊕ P)
abbrev TR (O : Type) {P : Type} (RP : P → Type) : TQ O P → Type :=
  SumR (fun q : Twist fun _ : Arg => O => (fun _ : Arg => O) q.1) (SumR (fun _ => O) RP)
abbrev TA {P : Type} (RP : P → Type) := (ef.model blank).Adv (TQ O P) (TR O RP)
/-- The cells: Argon2id, the second function, others. -/
abbrev CR (O : Type) {P : Type} (RP : P → Type) : Arg ⊕ (Triple ⊕ P) → Type :=
  SumR (fun _ => O) (SumR (fun _ => O) RP)
abbrev CA {P : Type} (RP : P → Type) := (ef.model blank).Adv (Arg ⊕ (Triple ⊕ P)) (CR O RP)

section
variable {P β : Type} {RP : P → Type}
noncomputable def rdT (p : Point) : TA ef blank RP O := alone (hon (Comp.ask (R := RX O) (.inr p)))
noncomputable def cells (env : ∀ q : EnvQ, TA ef blank RP (EnvR q)) : ∀ q : MQ ef blank, TA ef blank RP (MR ef blank q)
  | .inl (.inr (.inr p)) => match dec (O := O) p with
    | some (.inl t) => Model.call (RG := TR O RP) (.inr (.inl t))
    | some (.inr (.inl (a, _, m))) => Model.call (RG := TR O RP) (.inl ⟨a, Equiv.addLeft m⟩)
    | some (.inr (.inr p)) => rdT ef blank p
    | none => rdT ef blank p
  | .inl q => alone (Comp.ask q)
  | .inr q => env q

/-- The permutation is applied at every call. -/
noncomputable def always : ∀ q : TQ O P, CA ef blank RP (TR O RP q)
  | .inl q => q.2 <$> Model.call (RG := CR O RP) (.inl q.1)
  | .inr p => Model.call (RG := CR O RP) (.inr p)
end

/-- The argument of Argon2id for an envelope call, given the value of its point. -/
def argOf (u : U₂) (y : O) : Arg := (u.2.1.2.2.1.1, u.2.1.2.2.2, ob y)

noncomputable def envReal : ∀ q : EnvQ, TA ef blank (fun _ : ℕ => Block) (EnvR q)
  | .inl (u, _, z) => do
    let y : O ← Model.call (RG := TR O fun _ : ℕ => Block) (.inr (.inl u.1))
    let m ← rdT ef blank (.own u.1.1, u.1.2)
    let a : O ← Model.call (RG := TR O fun _ : ℕ => Block) (.inl ⟨argOf ob u y, Equiv.addLeft m⟩)
    let rw ← blk _ (ins₁ ob (fun _ _ _ => ob a) u.2 y)
    blk _ (ins₂ z rw)
  | .inr k => Model.call (RG := TR O fun _ : ℕ => Block) (.inr (.inr k))

abbrev IC := ((ℕ × Nm) × Z) ⊕ ℕ
abbrev IR : IC → Type := SumR (fun q : (ℕ × Nm) × Z => (fun _ : Z => Block) q.2) fun _ => Block
noncomputable def envIdeal : ∀ q : EnvQ, TA ef blank IR (EnvR q)
  | .inl q => Model.call (RG := TR O IR) (.inr (.inr (.inl q.2)))
  | .inr k => Model.call (RG := TR O IR) (.inr (.inr (.inr k)))

/-! ### The calls on Argon2id, and clashes of their names -/

/-- A call of the simulator, with its tie and what it adds, or an envelope call. -/
abbrev Entry (O : Type) := (Arg × Option Triple × O) ⊕ U₂
noncomputable def noteC : MQ ef blank → List (Entry O) → List (Entry O)
  | .inl (.inr (.inr p)), l => match dec (O := O) p with
    | some (.inr (.inl e)) => .inl e :: l
    | _ => l
  | .inr (.inl q), l => .inr q.1 :: l
  | _, l => l
noncomputable def logC {β} (c : MA ef blank β) : MA ef blank (β × List (Entry O)) :=
  c.sim (fun q l => (·, noteC ef blank q l) <$> Comp.ask q) []

def Entry.name (φF : Triple → O) : Entry O → Arg := Sum.elim (·.1) fun u => argOf ob u (φF u.1)
def Entry.tie : Entry O → Option Triple := Sum.elim (·.2.1) fun u => some u.1
/-- One argument with two ties. -/
def Clash (φF : Triple → O) (l : List (Entry O)) : Prop :=
  ∃ e ∈ l, ∃ e' ∈ l, e.name ob φF = e'.name ob φF ∧ e.tie ≠ e'.tie

/-- Reads the second function at the points of the envelope calls. -/
noncomputable def readF {P} {RP : P → Type} : List (Entry O) → CA ef blank RP (Triple → O)
  | [] => pure fun _ => 0
  | .inl _ :: l => readF l
  | .inr u :: l => do
    let y : O ← Model.call (RG := CR O RP) (.inr (.inl u.1))
    (Function.update · u.1 y) <$> readF l
noncomputable def flagged {P β} {RP : P → Type} (env : ∀ q : EnvQ, TA ef blank RP (EnvR q)) (c : MA ef blank β) :
    CA ef blank RP (β × Prop) := do
  let o ← via (always ef blank) ((logC ef blank c).subst (cells ef blank env))
  (fun φ => (o.1, Clash ob φ o.2)) <$> readF ef blank o.2

/-- Argon2id and the values as in the game; with the tied values added; with ideal envelopes. -/
noncomputable def run₂ {β} (c : MA ef blank β) : PMF β :=
  runP _ (via untwist (c.subst (cells ef blank (envReal ef ob blank))))
noncomputable def run₃ {β} (c : MA ef blank β) : PMF (β × Prop) := runP _ (flagged ef ob blank (envReal ef ob blank) c)
noncomputable def runI {β} (c : MA ef blank β) : PMF (β × Prop) := runP _ (flagged ef ob blank (envIdeal ef blank) c)

/-- Values are uniform strings of `digestBytes` bytes, and the ideal world is classical. -/
structure Plain : Prop where
  inj : Function.Injective ob
  law : (PMF.uniformOfFintype O).map ob = bytes num(digestBytes)
  empty : IsEmpty ef.E

end Sylvanite.Pw.Raid.Argon
