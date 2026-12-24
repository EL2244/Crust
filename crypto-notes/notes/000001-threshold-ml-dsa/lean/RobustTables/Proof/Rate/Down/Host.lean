import RobustTables.Proof.Rate.Plan
import RobustTables.Proof.Ends.Hosts
import RobustTables.Proof.Ends.Base

/-! # The base game with any law for Commit, as a host under a fixed function in place of the hash -/
noncomputable section
namespace RobustTables.Rate.Down
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Ends
open MoulinTables.Wire.Ends (beside Answers Tally.mapM each0 costs_pick)
open MoulinTables.Wire.Ends.Relay (keeper_eq law_vault)
open MoulinCores (Costs)
open MoulinCores.Wire.Relay (both mean_aside)
variable {p : Profile} {α : Type}

/-- Two hosts that agree on the calls that cost nothing give one law to code that costs nothing. -/
theorem law_quiet {Q σ : Type} {R : Q → Type} {c : Q → ℕ} {h h' : (x : Q) → σ → PMF (R x × σ)} (e : ∀ x, c x = 0 → ∀ s, h x s = h' x s)
    {d : Prog Q R α} (hd : Costs c d 0) (s : σ) : lawWith h d s = lawWith h' d s := by
  induction d generalizing s with
  | ret a => rfl
  | draw μ k ih =>
    refine ext_mean fun φ => ?_
    simp only [lawWith, mean_bind]
    exact mean_congr _ fun b hb => by rw [ih b (hd b hb)]
  | ask x k ih =>
    simp only [lawWith]
    rw [e x (Nat.le_zero.1 hd.1)]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hd.2 r.1) r.2)

/-- A call of the ideal Commit costs one. -/
def commits : Bytes ⊕ Ask p → ℕ | .inr (.commit ..) => 1 | _ => 0
theorem step_quiet (C F : Finset p.Party) (Q : ℕ) {x : Call p} (hx : ∀ a u, x ≠ .commit a u) (B : Book p) : Costs commits (Book.step C F Q x B) 0 := by
  have v (y : Ask p) (hy : commits (.inr y) = 0) : Costs commits (vault y) 0 := Costs.call hy.le
  unfold Book.step
  cases B.key with
  | none =>
    cases x with
    | key => exact Costs.ite trivial (v _ rfl).map
    | _ => trivial
  | some k =>
    cases x with
    | commit a u => exact (hx a u rfl).elim
    | nonce | kit | coin => exact Costs.ite trivial (v _ rfl).map
    | plus => exact (v _ rfl).map
    | list j l => exact Costs.ite (Costs.ite (v _ rfl).map trivial) trivial
    | step j n toss reply more =>
      simp only [Book.act]
      cases B.lists j n with
      | none => trivial
      | some o =>
        refine Costs.ite (Costs.bind (a := 0) (b := 0) ((Tally.mapM (a := 0) (fun i => ?_) _).le (by simp)) (fun picks => Costs.ite trivial ?_) le_rfl) trivial
        · exact (costs_pick (j := 0) (u := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) ..).le (by simp)
        · generalize Book.records _ n = ρ
          cases ρ with
          | none => trivial
          | some r =>
            refine Costs.ite (Costs.bind (a := 0) (b := 0) ((Tally.mapM (a := 0) (fun i => ?_) _).le (by simp)) (fun _ => trivial) le_rfl) trivial
            exact v _ rfl
    | ask n =>
      simp only [Book.act]
      cases B.records n with
      | none => trivial
      | some r =>
        dsimp only [Option.elim]
        split
        · exact Costs.ite (v _ rfl).map trivial
        · trivial
    | _ => trivial

variable (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (D : Draws p)
/-- The answers of the vault, where Commit draws by `D`. -/
def ansBy : Answers p
  | .commit a C u, V => (D a C u (V.nonces a)).map (·, V)
  | x, V => Vault.answer key x V
def vaultBy (x : Act p) (V : Vault p) : PMF (x.Reply × Vault p) := fixed (V := fun _ => Out) g (keepBy key D x V)
/-- The base game on this vault. -/
def hostBy (x : Bytes ⊕ Base p) (u : (Spare × Told) × Book p × Vault p) : PMF (Two (fun _ => Out) Base.Reply x × (Spare × Told) × Book p × Vault p) :=
  (lawWith (vaultBy g key D) (baseAct C C' Q x (u.1, u.2.1)) u.2.2).map fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)
theorem law_via (c : Code p α) (V : Vault p) {f : (x : Bytes ⊕ Ask p) → Steps p (Two (fun _ => Out) Ask.Reply x)} (h₁ : ∀ z, f (.inl z) = act (.inl z))
    (h₂ : ∀ y, f (.inr y) = act (.inr (.inl y))) : lawWith (vaultBy g key D) (c.via f) V = lawWith (beside g (ansBy key D)) c V := by
  rw [lawWith_via]
  congr 1
  funext x V
  rcases x with z | y
  · simp only [h₁, act, lawWith_call, vaultBy, keepBy, fixed_map, fixed_call, PMF.pure_map]; rfl
  · simp only [h₂, act, lawWith_call, vaultBy]
    cases y <;> simp only [keepBy, fixed_map, fixed_sample] <;> rfl
theorem hostBy_call (x : Call p) (U : Spare) (said : Told) (B : Book p) (V : Vault p) : hostBy g C C' Q key D (.inr (.call x)) ((U, said), B, V) =
    if U.Lets x then (lawWith (beside g (ansBy key D)) (Book.step C C' Q x B) V).map fun o => (o.1.1, (U.after x, recorded said x o.1.1), o.1.2, o.2)
    else .pure (x.refuse, (U, said), B, V) := by
  simp only [hostBy, baseAct]
  split_ifs
  · rw [lawWith_map, law_via g key D _ _ (fun _ => rfl) fun _ => rfl, PMF.map_comp]; rfl
  · rw [lawWith_pure, PMF.pure_map]
/-- A call of the ideal Commit costs one. -/
def asks : Bytes ⊕ Base p → ℕ | .inr (.call (.commit ..)) => 1 | _ => 0
/-- Beside Commit the host is that of the base game. -/
theorem hostBy_eq (x : Bytes ⊕ Base p) (hx : asks x = 0) (u) : hostBy g C C' Q key D x u = baseHost C C' Q key g x u := by
  obtain ⟨⟨U, said⟩, B, V⟩ := u
  rcases x with z | x | y | n
  · simp only [hostBy, baseAct, act, lawWith_map, lawWith_call, vaultBy, keepBy, fixed_map, fixed_call, PMF.pure_map, baseHost]
  · have nc : ∀ a u, x ≠ .commit a u := by rintro a u rfl; cases hx
    rw [hostBy_call, law_quiet (h' := beside g (Vault.answer key)) (c := commits) (by rintro (z | y) e V; rfl; cases y <;> first | rfl | cases e)
      (step_quiet C C' Q nc B)]
    simp only [baseHost, baseMove]
    split_ifs
    · rw [fixed_map, fixed_lawWith, keeper_eq]
    · rfl
  · simp only [hostBy, baseAct, baseHost, baseMove, Spare.reveal]
    split_ifs
    · simp only [act, lawWith_map, lawWith_call, vaultBy, keepBy, fixed_pure, PMF.pure_map]
    · simp only [lawWith_pure, fixed_pure, PMF.pure_map]
  · simp only [hostBy, baseAct, baseHost, baseMove, lawWith_pure, fixed_pure, PMF.pure_map]

variable {X : Firm p}
/-- The translator beside this host, as a host of the low game. -/
def lowerOn := under (both (Table.law (R := X.R)) (hostBy g C C' Q key D)) (lowerHost (X := X) C C' Q)
theorem base_run (A : X.LowPlayer α) (last : Book p → Vault p → P Prop) :
    under' g (do let r ← (baseCode C C' Q (lower C C' Q A)).serve (keepBy key D) {}; last r.1.2.2 r.2) =
      mean (lawWith (lowerOn g C C' Q key D) A (({}, {}, {}), fun _ => none, ({}, fun _ => none), {}, {})) fun r =>
        under' g (last r.2.2.2.2.1 r.2.2.2.2.2) := by
  have e : lower C C' Q A = Prod.fst <$> aside Table.law (A.serve (lowerHost C C' Q) ({}, {}, {})) := by
    unfold lower; congr 3
  have a (c : BasePlayer p α) (s) := lawWith_abs (h := under (vaultBy g key D) (baseAct C C' Q)) (h' := hostBy g C C' Q key D)
    (fun u => (u.1.1, u.1.2, u.2)) (fun x s => by simp only [under, hostBy, PMF.map_comp]; rfl) c s
  simp only [under', fixed_bind, bind_true]
  rw [fixed_lawWith, baseCode]
  refine (mean_lawWith_serve (vaultBy g key D) _ _ _ _ _).trans ?_
  refine Eq.trans ?_ ((congrArg (mean · fun r => fixed (V := fun _ => Out) g (last r.2.2.1 r.2.2.2) True) (a (lower C C' Q A) ((({}, fun _ => none), {}), {}))).trans ?_)
  · rw [mean_map]
  rw [e, mean_lawWith_map, mean_aside, mean_lawWith_serve]
  rfl

end RobustTables.Rate.Down
