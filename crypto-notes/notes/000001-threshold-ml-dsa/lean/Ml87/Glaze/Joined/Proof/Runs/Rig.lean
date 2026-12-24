import Ml87.Glaze.Joined.Proof.Honest.PoolDesk
import Ml87.Glaze.Joined.Proof.Runs.Replies
import Ml87.Glaze.Common.Tools.OracleTable
-- A copy of `Glaze.Joined.Proof.Runs.Rig` at the constants of ML-DSA-87.
/-! # The honest run over the argument: the uses of the argument, and hosts that answer them -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {X Z α β : Type}

/-- A proof with what it is checked against. -/
inductive Probe (Γ : Setting)
  | block (o : Opening) (r : Node Γ) (K : ℕ) (s : Shown) | key (π : Proof .key) (r : KeyRoot Γ) (s : KeyClaim)
def Probe.code : Probe Γ → Code₃ Γ Prop | block o r K s => o.check r K s | key π r s => π.checkKey r s
/-- What a party does with the argument. -/
inductive Use (Γ : Setting)
  | commit (id : Sid) (i : Party Γ.ρ) (K B : ℕ) (k : (Fin 128 → ℤ) × Four) (e : ℕ → Option Leaf)
  | prove (m : Made) (i : Party Γ.ρ) (r : Node Γ) (K : ℕ) (c : FullClaim Γ) (radius : ℤ)
  | proveKey (m : Made) (i : Party Γ.ρ) (r : KeyRoot Γ) (c : KeyClaim) | check (p : Probe Γ)
abbrev Use.Ans : Use Γ → Type | commit .. => Made | prove .. => Option (Trial × Opening) | proveKey .. => Option (Proof .key) | check _ => Prop
/-- A proof that is checked once when it is made. The verdict is dropped. -/
def checked (p : Code₃ Γ (Option β)) (c : β → Probe Γ) : Code₃ Γ (Option β) := p >>= fun o => o.elim (pure none) fun b => (fun _ => some b) <$> (c b).code
def Use.code : (u : Use Γ) → Code₃ Γ u.Ans
  | commit id i K B k e => commitPool id i K B k e
  | prove m i r K c radius => checked (m.prove r.1 i c radius) fun o => .block o.2 r K c.shown
  | proveKey m i r c => checked (m.proveKey r.1 i c) fun π => .key π r c
  | check p => p.code
theorem fixed_checked (g : (z : Ora₃ Γ) → z.Ans) (p : Code₃ Γ (Option β)) (c) : fixed g (checked p c) = fixed g p := by
  rw [checked, fixed_bind]
  refine (congrArg _ (funext ?_)).trans (PMF.bind_pure _)
  rintro (_ | b)
  exacts [rfl, (fixed_map ..).trans (PMF.map_const ..)]
/-- A host for the uses. -/
abbrev Rig (Γ : Setting) (X : Type) := (u : Use Γ) → X → PMF (u.Ans × X)
/-- The uses under a table, and under random oracles. -/
def fixedRig (g : (z : Ora₃ Γ) → z.Ans) : Rig Γ Unit := fun u _ => (fixed g u.code).map (·, ())
def lazyRig : Rig Γ (Table₃ Γ) := fun u T => lawWith (ro Ora₃.law) u.code T
/-- A block or a key block under its name. -/
abbrev Place (Γ : Setting) := Kind × Name Γ
/-- What a state of the host says: who committed to what, which blocks are not yet proved, and which proofs check. -/
structure Marks (Γ : Setting) (X : Type) where
  On : Party Γ.ρ → (Fin 128 → ℤ) × Four → (ℕ → Option Leaf) → Made → X → Prop
  Free : Place Γ → X → Prop
  Good : Probe Γ → X → Prop
/-- A use at the place `n` keeps all marks but that `n` is free. -/
def Marks.Keeps (D : Marks Γ X) (n : Option (Place Γ)) (x x' : X) : Prop :=
  (∀ i k e m, D.On i k e m x → D.On i k e m x') ∧ (∀ p, D.Good p x → D.Good p x') ∧ ∀ n', some n' ≠ n → D.Free n' x → D.Free n' x'
/-- A host under which honest proofs check until a state is `Bad`, and whose test has the law `τ`. -/
structure Rigged (J : Job Γ) (τ : Testing) (R : Rig Γ X) extends Marks Γ X where
  Bad : X → Prop
  stays : ∀ u x, Bad x → ∀ r ∈ (R u x).support, Bad r.2
  commit : ∀ i k e x, ∀ r ∈ (R (.commit J.id i J.B.K J.B.blocks k e) x).support, On i k e r.1 r.2 ∧ r.1.listed.1.length = J.B.blocks ∧ toMarks.Keeps none x r.2
  prove : ∀ i k e m x (c : FullClaim Γ) radius (l : Leaf) (ok : Prop), let b := c.n / J.B.K; let r : Node Γ := (J.id, i, b, m.listed.1.getD b 0)
    On i k e m x → Free (.block, J.id, i, b) x → Γ.line c.row ∈ lines → Tame c.w.1.rounded → (∀ t, |c.pick.2 t| ≤ 1) → c.n < J.B.size → Short k.1 →
    (∀ y, (sheetOf k e).Proves y c radius ↔ y = l ∧ ok) →
    Cpl (fun a t => (a.1.isSome ↔ ok ∧ t = true) ∧ (∀ o ∈ a.1, Good (.block o.2 r J.B.K c.shown) a.2) ∧ toMarks.Keeps (some (.block, J.id, i, b)) x a.2)
      (R (.prove m i r J.B.K c radius) x) ((τ l.entry.a).map (·.isSome))
  proveKey : ∀ i k e m x (c : KeyClaim), On i k e m x → Free (.key, J.id, i, 0) x → c.Holds k → ∀ a ∈ (R (.proveKey m i (J.id, i, m.listed.2) c) x).support,
    (∃ π ∈ a.1, Good (.key π (J.id, i, m.listed.2) c) a.2) ∧ toMarks.Keeps (some (.key, J.id, i, 0)) x a.2
  check : ∀ p x, Good p x → Bad x ∨ R (.check p) x = .pure (True, x)
/-- All blocks and key blocks of the members are free. -/
def Marks.Fresh (D : Marks Γ X) (J : Job Γ) (x : X) : Prop := ∀ i ∈ J.S, D.Free (.key, J.id, i, 0) x ∧ ∀ b < J.B.blocks, D.Free (.block, J.id, i, b) x

/-! ## The run as a program on the oracles of the pool and the uses -/
abbrev Asked (Γ : Setting) := (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Use Γ
abbrev Asked.Ans : Asked Γ → Type := Two (Hashes₂ Γ) Use.Ans
abbrev Code₄ (Γ : Setting) := Prog (Asked Γ) Asked.Ans
abbrev Proofs (Γ : Setting) := Party Γ.ρ → Option Evidence
/-- What a member keeps for the argument with its last proof, and the state of the session. -/
abbrev Own := Kept × Option Evidence
abbrev Sess (Γ : Setting) := Sid → Option (Coins Γ)
abbrev Acts (Γ : Setting) := Act (stepped (Γ := Γ) realTest (step₂ false))
def uses (u : Use Γ) : Code₄ Γ u.Ans := call (R := Asked.Ans) (.inr u)
/-- What answers the calls of members to the session, and the call that makes it. -/
structure Teller (Γ : Setting) (Z : Type) where
  own : Party Γ.ρ → (x : Run Γ) → Z → PMF (x.Ans × Z)
  net : (early Γ).Net → Z → PMF (Unit × Z)
abbrev tell (bad : Party Γ.ρ → Prop) : Teller Γ (Sess Γ) := ⟨(early Γ).own bad, (early Γ).net bad⟩
variable (bad : Teller Γ Z)
def lowCode (os : Proofs Γ) (i : Party Γ.ρ) : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Own × Z → Code₄ Γ (Two (Hashes₂ Γ) Ask₂.Ans y × Own × Z)
  | .inl y, u => (·, u) <$> call (R := Asked.Ans) (.inl y)
  | .inr (.inl (.take id T B)), (s, z) =>
    (fun r => (r.1, ((if r.1 = none then s.1.1 else update s.1.1 id B.K, s.1.2), s.2), r.2)) <$> sample (bad.own i (.take id T B) z)
  | .inr (.inl x), (s, z) => (fun r => (r.1, s, r.2)) <$> sample (bad.own i x z)
  | .inr (.inr (.commit id B κ ν e)), (s, z) => (fun m => (m.listed, ((s.1.1, update s.1.2 id (some m)), s.2), z)) <$> uses (.commit id i (s.1.1 id) B (κ, ν) e)
  | .inr (.inr (.prove r c radius _)), (s, z) => (fun o => (o.map (·.1), (s.1, o.map fun o => .inl o.2), z)) <$>
      (s.1.2 r.1).elim (pure none) fun m => uses (.prove m i r (s.1.1 r.1) c radius)
  | .inr (.inr (.verify r c)), u => ((os r.2.1).bind Sum.getLeft?).elim (pure (false, u)) fun o => (fun ok => (decide ok, u)) <$> uses (.check (.block o r (u.1.1.1 r.1) c.shown))
  | .inr (.inr (.proveKey r c)), (s, z) => (fun π => (π.isSome, (s.1, π.map .inr), z)) <$> (s.1.2 r.1).elim (pure none) fun m => uses (.proveKey m i r c)
  | .inr (.inr (.verifyKey r c)), u => ((os r.2.1).bind Sum.getRight?).elim (pure (false, u)) fun π => (fun ok => (decide ok, u)) <$> uses (.check (.key π r c))
  | .inr (.inr (.bind ..)), u | .inr (.inr (.accept ..)), u => pure ((), u)
/-- The proofs that a step reads. -/
def heard (os : Proofs Γ) (x : Command (types Γ) ⊕ In₂ Γ) : Proofs Γ := x.elim (fun _ _ => none) fun _ => os
abbrev Seats (Γ : Setting) := Party Γ.ρ → State₂ Γ × Kept
variable (S : Finset (Party Γ.ρ))
def stepCode (os : Proofs Γ) (x : Command (types Γ) ⊕ In₂ Γ) (i : Party Γ.ρ) : StateT (Seats Γ × Z) (Code₄ Γ) (Option (Said₃ Γ)) := fun w =>
  if i ∈ S then (fun r => (some (r.1.1, r.2.1.2), update w.1 i (r.1.2, r.2.1.1), r.2.2)) <$> (step₂ false i 0 x (w.1 i).1).serve (lowCode bad os i) (((w.1 i).2, none), w.2)
  else pure (none, w)
def upperCode : (x : Acts Γ) → Proofs Γ × Seats Γ × Z → Code₄ Γ (x.Ans × Proofs Γ × Seats Γ × Z)
  | .oracle y, s => (·, s) <$> call (R := Asked.Ans) (.inl y)
  | .net (.inl y), s => (fun r => ((), s.1, s.2.1, r.2)) <$> sample (bad.net y s.2.2)
  | .net (.inr _), s => pure ((), s)
  | .round x, s => (fun r => (fun i => (r.1 i).map (·.1), fun i => (r.1 i).bind (·.2), r.2)) <$> each _ (stepCode bad S (heard s.1 x) x) s.2
def seats (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) : Seats Γ := fun i => ((dealt k d K i, fun _ => none), 0, fun _ => none)
/-- Key and result of the run. -/
def wholeCode (bad : Party Γ.ρ → Prop) (J : Job Γ) (last : Party Γ.ρ) : Code₄ Γ (Public × Option Sig) :=
  .draw (Common.unif (Rho × Mat)) fun a => .draw (given (deal Γ.ρ) Γ.Δ.pass) fun d => .draw (Common.unif _) fun K => let k : Public := (a, image a.2 d.secret)
    (fun r => (k, r.1)) <$> (J.lead₂ (k, d.estimate ∅) last).run.serve (upperCode (tell bad) J.S) (fun _ => none, seats k d K, fun _ => none)

/-! ## The same as hosts -/
variable (g : Table₂ Γ) (R : Rig Γ X)
def both : (y : Asked Γ) → X → PMF (y.Ans × X) | .inl y, x => .pure (g y, x) | .inr u, x => R u x
def low₃ (os : Proofs Γ) (i : Party Γ.ρ) : Low Γ (Own × Z × X) := fun y u =>
  (lawWith (both g R) (lowCode bad os i y (u.1, u.2.1)) u.2.2).map fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)
def move₃ (os : Proofs Γ) (x : Command (types Γ) ⊕ In₂ Γ) (i : Party Γ.ρ) (s : State₂ Γ × Kept) (z : Z × X) : PMF ((Said₃ Γ × State₂ Γ × Kept) × Z × X) :=
  (move (low₃ bad g R os) x i s.1 ((s.2, none), z)).map fun r => (((r.1.1, r.2.1.2), r.1.2, r.2.1.1), r.2.2)
/-- The state of the run: the last proofs, the members, the session and the host of the uses. -/
abbrev Stand (Γ : Setting) (Z X : Type) := Proofs Γ × Seats Γ × Z × X
def upper : (x : Acts Γ) → Stand Γ Z X → PMF (x.Ans × Stand Γ Z X)
  | .oracle y, s => .pure (g y, s)
  | .net (.inl y), s => (bad.net y s.2.2.1).map fun r => ((), s.1, s.2.1, r.2, s.2.2.2)
  | .net (.inr _), s => .pure ((), s)
  | .round x, s => (each _ (stepBy (move₃ bad g R (heard s.1 x) x) S) s.2).map fun r => (fun i => (r.1 i).map (·.1), fun i => (r.1 i).bind (·.2), r.2)
theorem each_abs {σ τ : Type} {n : ℕ} {m : Fin n → StateT σ PMF β} {m' : Fin n → StateT τ PMF β} (abs : σ → τ)
    (e : ∀ i s, (m i s).map (fun r => (r.1, abs r.2)) = m' i (abs s)) (s : σ) : (each n m s).map (fun r => (r.1, abs r.2)) = each n m' (abs s) := by
  rw [each_eq_lawWith, each_eq_lawWith]
  exact lawWith_abs (R := fun _ => β) abs e ..
theorem law_upper (p : Prog (Acts Γ) Act.Ans α) (s : Proofs Γ × Seats Γ × Z) (x : X) :
    (lawWith (both g R) (p.serve (upperCode bad S) s) x).map (fun r => (r.1.1, r.2)) = (lawWith (upper bad S g R) p (s.1, s.2.1, s.2.2, x)).map fun r => (r.1, r.2.2.2.2) := by
  rw [lawWith_serve', ← lawWith_abs (h := under (both g R) (upperCode bad S)) (fun u => (u.1.1, u.1.2.1, u.1.2.2, u.2)) ?_ p (s, x), PMF.map_comp, PMF.map_comp]
  · rfl
  rintro (y | (y | y) | y) ⟨s, x⟩ <;> simp only [under, upperCode, upper, lawWith_map, lawWith_call, lawWith_sample, lawWith_pure, both, PMF.map_comp, PMF.pure_map]
  · rfl
  have := each_abs (m' := stepBy (move₃ bad g R (heard s.1 y) y) S) (fun u : (Seats Γ × Z) × X => (u.1.1, u.1.2, u.2))
    (m := fun i u => (lawWith (both g R) (stepCode bad S (heard s.1 y) y i u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) (fun i u => ?_) (s.2, x)
  · rw [← lawWith_each_state, PMF.map_comp] at this
    rw [← this, PMF.map_comp]; rfl
  unfold stepCode stepBy
  split_ifs
  · rw [move₃, move, ← lawWith_abs (h := under (both g R) (lowCode bad (heard s.1 y) i)) (fun u => (u.1.1, u.1.2, u.2)) (fun _ _ => PMF.map_comp ..) _ ((((u.1.1 i).2, none), u.1.2), u.2)]
    simp only [lawWith_map, lawWith_serve', PMF.map_comp]
    rfl
  · simp only [lawWith_pure, PMF.pure_map]
/-- The run under a table and a host. -/
theorem law_whole (bad : Party Γ.ρ → Prop) (J : Job Γ) (last x) : lawWith (both g R) (wholeCode bad J last) x =
    (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => (Common.unif _).bind fun K => let k : Public := (a, image a.2 d.secret)
      (lawWith (upper (tell bad) J.S g R) (J.lead₂ (k, d.estimate ∅) last).run (fun _ => none, seats k d K, fun _ => none, x)).map fun r => ((k, r.1), r.2.2.2.2) := by
  simp only [wholeCode, lawWith]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun K => ?_)))
  generalize (J.lead₂ _ last).run = p
  have := congrArg (PMF.map fun r => (((a, image a.2 d.secret), r.1), r.2)) (law_upper (tell bad) J.S g R p (fun _ => none, seats (a, image a.2 d.secret) d K, fun _ => none) x)
  rw [PMF.map_comp, PMF.map_comp] at this
  rw [lawWith_map]
  exact this

end Glaze.Game.Joined.Run
