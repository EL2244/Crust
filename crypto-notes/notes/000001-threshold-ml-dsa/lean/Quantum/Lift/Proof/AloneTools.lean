import Quantum.Lift.Statement.Alone
import Quantum.Lift.Proof.Cells
import Quantum.Borrow.Proof.Bytes
/-! # Close cells in a game, borrowed or read from uniform values -/
noncomputable section
namespace Quantum.Cells
open Classical Common Common.Ladder Function Lifting Borrow
variable {X O Q Z I α σ : Type} {R : Q → Type} {V : Z → Type} {δ ε : ℝ}

theorem Close.refl (ν : PMF α) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) : Close ν ν δ ε :=
  Near.close (fun a => by rw [sub_self, abs_zero]; exact mul_nonneg hδ ENNReal.toReal_nonneg) hε
theorem Close.mono {ν ν' : PMF α} {δ' : ℝ} (h : Close ν ν' δ ε) (l : δ ≤ δ') : Close ν ν' δ' ε :=
  let ⟨μ, a, b⟩ := h; ⟨μ, a, Near.mono b l⟩
def cost (D δ ε : ℝ) : ℝ := 2 * D * δ + 8 * D ^ 2 * ε
theorem close_cost [∀ z, Fintype (V z)] (A : Attacker Unit Z V Prop) {j q d h : ℕ} (c : A.Caps (fun _ => true) j q d h)
    {ν ν' : (z : Z) → PMF (V z)} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (u : ∀ z, Close (ν z) (ν' z) δ ε) :
    |(Env.random ν').Pr (A.shadow ()) - (Env.random ν).Pr (A.shadow ())| ≤ cost (2 * j * q + h) δ ε := by
  choose μ a b using u
  exact (abs_sub_le _ _ _).trans (add_le_add (Weights.tilted _ _ A j q d h c μ ν' δ hδ b) (Weights.mixed _ _ A j q d h c ν μ ε hε a))
theorem law_aside {Y : X → Type} (κ : (x : X) → PMF (Y x)) (ν : (z : Z) → PMF (V z)) (p : Prog (X ⊕ Z) (Two Y V) α) :
    (Env.random κ).law (aside ν p) = (Env.random (lawsOf κ ν)).law p := by
  have j : (joined (fun _ => none) fun _ => none : (c : X ⊕ Z) → Option (Two Y V c)) = fun _ => none :=
    funext fun c => by cases c <;> rfl
  rw [Ladder.law_random, Ladder.law_random, ← j, lazy_joined]; rfl
/-- A game around a circuit, with its private cells borrowed from the oracle. -/
theorem borrowed [Fintype O] [∀ z, Fintype (V z)] (ρ : Room X O Z V) (κ : PMF O) (ν : (z : Z) → PMF (V z))
    (B : Attacker I (X ⊕ Z) (Two (fun _ => O) V) α) {j q d h n₁ n₂ : ℕ} (c : B.Caps (fun _ => true) j q d h)
    (pre : Prog (X ⊕ Z) (Two (fun _ => O) V) (I × σ)) (post : α → σ → Prog (X ⊕ Z) (Two (fun _ => O) V) Prop)
    (h₁ : Law.Calls (fun _ => true) pre n₁) (h₂ : ∀ a s, Law.Calls (fun _ => true) (post a s) n₂) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (u : ∀ z, Close (ν z) (ρ.cell κ z) δ ε) : let game := pre >>= fun y => B.shadow y.1 >>= (post · y.2)
    (Env.random fun _ => κ).Pr (aside ν game) ≤ (Env.random fun _ => κ).Pr (game.via ρ.lend) +
      cost (2 * j * q + (n₁ + h + n₂ : ℕ)) δ ε := by
  intro game
  obtain ⟨c', same⟩ := around_meets B (fun _ : Unit => pre) post c (fun _ => h₁) h₂
  let : ∀ c : X ⊕ Z, Fintype (Two (fun _ => O) V c) := fun
    | .inl _ => (inferInstance : Fintype O)
    | .inr z => (inferInstance : Fintype (V z))
  have := close_cost _ c' (ν := lawsOf (fun _ => κ) ν) (ν' := lawsOf (fun _ => κ) (ρ.cell κ)) hδ hε fun
    | .inl _ => .refl _ hδ hε
    | .inr z => u z
  rw [← pr_eq_of_same (same ()), ← pr_eq_of_same (same ())] at this
  simp only [Env.Pr, lends _ _ _ _ _ ρ κ, law_aside] at this ⊢
  linarith [(abs_le.1 this).1]
theorem relabel {V' : Z → Type} (ν' : (z : Z) → PMF (V' z)) (m : (z : Z) → V' z → V z) (p : Prog Z V α) :
    lazy ν' (p.via fun z => m z <$> call z) (fun _ => none) = lazy (fun z => (ν' z).map (m z)) p fun _ => none :=
  blocks (fun c x => decide (c = x)) (fun _ _ _ a b => (of_decide_eq_true a).symm.trans (of_decide_eq_true b))
    (fun z => m z <$> call z) 1
    (fun _ => ⟨decide_eq_true rfl, one_pos, fun _ => trivial⟩) (fun _ => rfl) p
/-- Passes calls of the first family on, and reads the second through m. -/
def through {V' : Z → Type} (m : (z : Z) → V' z → V z) : (c : Q ⊕ Z) → Prog (Q ⊕ Z) (Two R V') (Two R V c)
  | .inl y => call (R := Two R V') (.inl y)
  | .inr z => m z <$> call (R := Two R V') (.inr z)
theorem reading_eq {V' : Z → Type} (m : (z : Z) → V' z → V z) : (reading id m : Code I (Two R V) α I (Two R V') α) =
    ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> through m c, fun a _ => pure (id a)⟩ :=
  congrArg (Code.mk Unit _ · _) (funext fun c => funext fun _ => by cases c <;> rfl)
theorem caps_plain {G β : Type} {RG : G → Type} (g : (x : Q) → Prog G RG (R x)) (fin : α → β) (A : Attacker I Q R α) {j q d h : ℕ}
    (pl : ∀ x, Law.Plain (fun _ => true) (g x) 1) (c : A.Caps (fun _ => true) j q d h) :
    (A.inside ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> g c, fun a _ => pure (fin a)⟩).Caps (fun _ => true) j q d h := by
  refine ⟨c.1, fun i => ?_⟩
  have := caps_via (m := 1) (o := fun _ => true) (a := fun _ => true) (ok' := (Law.Plain (fun _ => true) · j)) g fin (fun x => (pl x).calls) (c.2 i)
    fun f v => (plain_served (fun x s _ => ⟨_, pl x, rfl⟩) v ()).mono (mul_one j).le
  rwa [one_mul] at this
theorem caps_reading {V' : Z → Type} (m : (z : Z) → V' z → V z) (A : Attacker I (Q ⊕ Z) (Two R V) α) {j q d h : ℕ}
    (c : A.Caps (fun _ => true) j q d h) : (A.inside (reading id m)).Caps (fun _ => true) j q d h := by
  rw [reading_eq]
  exact caps_plain _ _ A (fun x => by cases x <;> exact ⟨rfl, one_pos, fun _ => trivial⟩) c
/-- A circuit beside fixed functions, with its private oracles read from values of one type U. -/
theorem reread {U : Type} {V₁ : Z → Type} [∀ z, Fintype (V₁ z)] (g : (x : Q) → R x) (υ : PMF U) (ν₁ : (z : Z) → PMF (V₁ z))
    (m : (z : Z) → V₁ z → V z) (r : (z : Z) → U → V₁ z) (T : Attacker Unit (Q ⊕ Z) (Two R V) Prop) {j q d h : ℕ}
    (c : T.Caps (fun _ => true) j q d h) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (u : ∀ z, Close (ν₁ z) (υ.map (r z)) δ ε) :
    |(Env.fixed g).Pr (aside (fun _ => υ) ((T.inside (reading (W' := fun _ => U) id fun z => m z ∘ r z)).shadow ())) -
      (Env.fixed g).Pr (aside (fun z => (ν₁ z).map (m z)) (T.shadow ()))| ≤ cost (2 * j * q + h) δ ε := by
  let g₁ (x : Q ⊕ Z) : Prog Z V₁ (Two R V x) := (TwoStep.fixLeft g x).via fun z => m z <$> call z
  have := close_cost _ (caps_plain g₁ id T (fun x => by
    cases x
    · trivial
    · exact ⟨rfl, one_pos, fun _ => trivial⟩) c) hδ hε u
  rw [← shadow_via g₁ id T (), id_map] at this
  rw [reading_eq, ← shadow_via _ id T (), id_map]
  simp only [Env.Pr, Ladder.law_random, Ladder.law_fixed, aside, TwoStep.fixed_aside] at this ⊢
  rw [← relabel (fun _ => υ) r] at this
  rw [← relabel ν₁ m]
  simp only [via_via] at this ⊢
  convert this using 6 <;> exact congrArg (Prog.via · _) (funext fun x => by cases x <;> rfl)
theorem map_equiv {β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) : (unif α).map e = unif β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => if_neg fun h => ha (by rw [h, e.symm_apply_apply]),
    if_pos (e.apply_symm_apply b).symm, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]
theorem spelled [Fintype α] [Nonempty α] {B : ℕ} (k : ℕ) [NeZero (B ^ k)] (e : α ≃ Fin B) (f : ℕ → O) :
    ((fun cs : Fin k → α => f (∑ i, (e (cs i) : ℕ) * B ^ (i : ℕ))) <$> each k fun _ => unif α) =
      (unif (Fin (B ^ k))).map fun m => f m.val := by
  rw [← unif_pi, ← map_equiv ((Equiv.piCongrRight fun _ : Fin k => e).trans finFunctionFinEquiv), PMF.map_comp]
  rfl
end Quantum.Cells
