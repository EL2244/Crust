import MoulinUnaided.Proof.Box.BasePlus
noncomputable section
namespace MoulinUnaided.Box.Waves
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {ι A B X W U : Type}

theorem mean_pairs [Fintype (ι → A × B)] [Fintype (ι → A)] [Fintype (ι → B)] [Nonempty A] [Nonempty B]
    (g : (ι → A × B) → ℝ≥0∞) :
    avg (unif (ι → A × B)) g = avg (unif (ι → A)) fun x => avg (unif (ι → B)) fun y => g fun i => (x i, y i) := by
  rw [← mean_unif_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => A) fun _ => B).symm, mean_unif_prod]
  rfl
def Carries [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (φ : A → B) (ε : ℝ≥0∞) : Prop :=
  ∀ f : B → ℝ≥0∞, (∀ b, f b ≤ 1) → avg (unif A) (fun a => f (φ a)) ≤ avg (unif B) f + ε
section
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
theorem Carries.mono {φ : A → B} {ε ε' : ℝ≥0∞} (h : Carries φ ε) (e : ε ≤ ε') : Carries φ ε' :=
  fun f hf => (h f hf).trans (add_le_add le_rfl e)
theorem Carries.onto [AddGroup A] [AddGroup B] {φ : A → B} (add : ∀ a a', φ (a + a') = φ a + φ a') (h : Surjective φ) :
    Carries φ 0 := fun f _ => (mean_unif_onto (AddMonoidHom.mk' φ add) h f).le.trans (add_zero _).ge
theorem Carries.then [Fintype X] [Nonempty X] {φ : A → B} {ψ : B → X} {ε : ℝ≥0∞} (h : Carries φ ε) (h' : Carries ψ 0) :
    Carries (fun a => ψ (φ a)) ε := fun f hf =>
  (h (fun b => f (ψ b)) fun _ => hf _).trans (add_le_add ((h' f hf).trans_eq (add_zero _)) le_rfl)
theorem Carries.pi [Fintype ι] [Fintype (ι → A)] [Fintype (ι → B)] {φ : ι → A → B} {ε : ι → ℝ≥0∞}
    (h : ∀ i, Carries (φ i) (ε i)) : Carries (fun (x : ι → A) i => φ i (x i)) (∑ i, ε i) := fun f hf => by
  let mix (S : Finset ι) (x : ι → A) (y : ι → B) : ι → B := fun i => if i ∈ S then φ i (x i) else y i
  have key (S : Finset ι) : avg (unif (ι → A)) (fun x => avg (unif (ι → B)) fun y => f (mix S x y)) ≤
      avg (unif (ι → B)) f + ∑ i ∈ S, ε i := by
    induction S using Finset.induction_on with
    | empty => simp [mix]
    | insert j S hj ih =>
      have e1 (x y a) : mix (insert j S) (update x j a) y = update (mix S x y) j (φ j a) := funext fun i => by
        by_cases e : i = j
        · subst e; simp [mix]
        · simp [mix, e]
      have e2 (x y b) : update (mix S x y) j b = mix S x (update y j b) := funext fun i => by
        by_cases e : i = j
        · subst e; simp [mix, hj]
        · simp [mix, e]
      rw [(Lens.entry j).redraw, sum_insert hj, add_comm (ε j), ← add_assoc]
      refine le_trans (mean_mono _ fun x _ => ?_) ((mean_add _ _ fun _ => ε j).le.trans
        (add_le_add ih (mean_const _ _).le))
      rw [mean_comm, (Lens.entry j).redraw fun y => f (mix S x y), ← mean_const (unif (ι → B)) (ε j), ← mean_add]
      refine mean_mono _ fun y _ => ?_
      simp only [Lens.entry, e1, ← e2]
      exact h j (fun b => f (update (mix S x y) j b)) fun _ => hf _
  simpa [mix] using key univ
end

abbrev Local := Keys × Moulin.F
instance : Fintype Local := inferInstance
def put (n : Noises G) (r : ℕ) (ω : Tn → Local) : Noises G := n.set r ((nth n r).setTry ω)
theorem nth_put {r : ℕ} (hr : r < G.runs) (n : Noises G) (ω : Tn → Local) : nth (put n r ω) r = (nth n r).setTry ω :=
  n.nth_set _ hr
theorem tries_le [Fintype W] [Nonempty W] [Fintype U] [Nonempty U] [Fintype (Tn → U)] {r : ℕ} (hr : r < G.runs)
    {φ : Tn → Local × W → Local × U} {ε : Tn → ℝ≥0∞} (hφ : ∀ i, Carries (φ i) (ε i)) {real : Noises G → ℝ≥0∞}
    {sim : (Tn → U) → Noises G → ℝ≥0∞} (hs : ∀ u n, sim u n ≤ 1)
    (h : ∀ n (w : Tn → W), real n ≤ sim (fun i => (φ i ((nth n r).try i, w i)).2)
      (put n r fun i => (φ i ((nth n r).try i, w i)).1)) :
    avg (unif (Noises G)) real ≤ avg (unif (Tn → U)) (fun u => avg (unif (Noises G)) (sim u)) + ∑ i, ε i := by
  let L := Noises.field hr Noise.onTry
  have again (g : Noises G → ℝ≥0∞) : avg (unif (Noises G)) g =
    avg (unif (Noises G)) fun n => avg (unif (Tn → Local)) fun ω => g (put n r ω) := L.redraw g
  have twice (n : Noises G) (ω ω') : put (put n r ω) r ω' = put n r ω' := L.put_put n ω ω'
  have got (n : Noises G) (ω) : (nth (put n r ω) r).try = ω := L.get_put n ω
  rw [again real, funext fun u => again (sim u), mean_comm (unif (Tn → U)),
    ← mean_const (unif (Noises G)) (∑ i, ε i), ← mean_add]
  refine mean_mono _ fun n _ => ?_
  have key := Carries.pi hφ (fun y => sim (fun i => (y i).2) (put n r fun i => (y i).1)) fun _ => hs _ _
  rw [mean_pairs (B := W), mean_pairs (B := U), mean_comm _ (unif (Tn → U))] at key
  refine le_trans (mean_mono _ fun ω _ => ?_) key
  rw [← mean_const (unif (Tn → W)) (real _)]
  refine mean_mono _ fun w _ => (h _ w).trans_eq ?_
  rw [got, twice]
end MoulinUnaided.Box.Waves
