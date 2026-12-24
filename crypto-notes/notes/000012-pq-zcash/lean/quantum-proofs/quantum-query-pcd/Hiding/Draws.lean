import CompressedOracle.Reprogram
/-! Lemma 15 for one draw, and sums over draws. -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  {cl : Cu → ι} {π : Pic F Cu Y C Pt} {M M' Z : Type} [Fintype M] [Fintype M'] [Fintype Z]
variable {a : ι} {j : ℕ} {u : Ix C cl Y M → ℂ}
/-- real, with at most j entries when all cells but a are conjugated -/
abbrev Sm (π : Pic F Cu Y C Pt) (a : ι) (j : ℕ) (u : Ix C cl Y M → ℂ) : Prop := Small π a (fun _ => {a}) j u
abbrev cp (π : Pic F Cu Y C Pt) (a : ι) (u : Ix C cl Y M → ℂ) : Ix C cl Y M → ℂ := π.comp (fun _ => {a}) *ᵥ u
lemma nn_ten' (u : Ix C cl Y M → ℂ) (s : Z → ℂ) : nn (ten u fun _ => s) = nn u * nn s := by
  rw [nn_ten, ← sum_mul, sum_comm, ← nn_split]
lemma nn_smul {I : Type} [Fintype I] (α : ℂ) (v : I → ℂ) : nn (α • v) = ‖α‖ ^ 2 * nn v := by simp [nn, mul_pow, mul_sum]
lemma fresh_one (hu : Sm π a j u) (X : Finset ι) (xa : a ∉ X) (E0 : DB cl Y → Prop) (hE : ∀ D z, E0 (exch X (D, z)).2 ↔ E0 z) :
    nn (act (fun _ _ => exch X) (ten u fun _ => cut E0 unif) - ten u fun _ => cut E0 unif) ≤
      4 * (nn (cut (fun x => ∃ i ∈ X, i ∈ dom a x.2.1) (cp π a u)) * nn (cut E0 unif)) := by
  set χ := cp π a u with hχ
  let E : Ix C cl Y M → Prop := fun x => ∃ i ∈ X, i ∈ dom a x.2.1
  have sp : u = cp π a (cut E χ) + cp π a (cut (fun x => ¬ E x) χ) := by
    rw [← mulVec_add, cut_add_not, hχ, π.comp_comp]
  have fx : act (fun _ _ => exch X) (ten (cp π a (cut (fun x => ¬ E x) χ)) fun _ => cut E0 unif) =
      ten (cp π a (cut (fun x => ¬ E x) χ)) fun _ => cut E0 unif := by
    funext ⟨c, D, m, z⟩
    simp only [act, ten, cut, hE]
    split_ifs
    swap; · simp
    refine exch_flat X (fun D => cp π a (cut (fun x => ¬ E x) χ) (c, D, m)) (fun i hi D => ?_) D z
    rcases comp_empty (π := π) (fun _ => {a}) i (cut (fun x => ¬ E x) χ) (fun x n => by
      obtain ⟨q, n⟩ := cut_ne n
      have z : x.2.1 i = none := by_contra fun k => q ⟨i, hi, mem_filter.2 ⟨mem_univ _, fun e => xa (e ▸ hi), k⟩⟩
      exact ⟨by_contra fun f => hu.re.fil x n i f z, z⟩) c m with ⟨-, q⟩ | ⟨-, q⟩
    · exact ⟨0, fun o => by rw [cp, q, mul_zero]⟩
    · exact ⟨_, fun o => by rw [cp, q]; cases o <;> simp only [Option.elim, zero_mul] <;> rfl⟩
  have t := act_close (σ := fun _ _ => exch X) (σ' := fun _ _ => 1) (fun _ _ => True) (fun _ _ n => absurd trivial n)
    (ten (cp π a (cut E χ)) fun _ => cut E0 unif)
  rw [cut_true, nn_ten', π.nn_comp] at t
  refine le_trans (le_of_eq ?_) t
  congr 1
  conv_lhs => rw [sp, ten_add]
  funext x
  have := congrFun fx x
  simp only [act, Pi.sub_apply, Pi.add_apply, Equiv.Perm.coe_one, id] at this ⊢
  rw [this]; ring
lemma cut_ten (E : C → M → Prop) (u : Ix C cl Y M → ℂ) (s : M → Z → ℂ) :
    cut (fun x => E x.1 x.2.2.1) (ten u s) = ten (cut (fun x => E x.1 x.2.2) u) s := funext fun x => by
  simp only [cut, ten]; split_ifs <;> simp
/-- the cells other than a that meet B⁺ -/
def met (π : Pic F Cu Y C Pt) (cl : Cu → ι) (a : ι) (J : Finset Pt) (c : C) : Finset ι := ((π.Bp J c ∪ ∅).image cl).erase a
lemma calls_one {H : Type} [Fintype H] (hist : F → H) (J : H → Finset Pt) (inv : ∀ f g, g ∈ π.van (J (hist f)) → hist (f + g) = hist f)
    {X : Finset ι} {σ : Finset ι → Equiv.Perm (DB cl Y × Z)} (ac : Acts X σ) (xa : a ∉ X) (v : Ix C cl Y (M × Z) → ℂ) :
    ∑ h, nn (act (fun _ _ => σ univ) (π.hat (Pic.dg fun _ f => hist f = h) *ᵥ v) -
      π.hat (Pic.dg fun _ f => hist f = h) *ᵥ act (fun _ _ => σ univ) v) ≤
    4 * ∑ h, nn (cut (fun x => ∃ i ∈ X, i ∈ met π cl a (J h) x.1) (π.hat (Pic.dg fun _ f => hist f = h) *ᵥ v)) := by
  let O := fun h : H => Pic.dg (F := F) fun (_ : M) f => hist f = h
  have rd : ∀ h, π.Reads (O h) (fun _ => J h) (fun _ => ∅) (fun _ => J h) (fun _ => ∅) := fun h => π.dg_reads fun m f g x y e => by
    subst e; exact inv f g x
  have oa : ∀ h, (Pic.dg fun (_ : M × Z) f => hist f = h) = aside Z (O h) := fun h => (dg_aside fun (_ : M) f => hist f = h).symm
  let E : H → Ix C cl Y (M × Z) → Prop := fun h y => ∃ i ∈ X, i ∈ met π cl a (J h) y.1
  let A := fun h => act (fun _ _ => σ univ) (π.hat (aside Z (O h)) *ᵥ v)
  let B := fun h => π.hat (aside Z (O h)) *ᵥ act (fun _ _ => σ univ) v
  have sw : ∀ h v, cut (fun y => ¬ E h y) (act (fun _ _ => σ univ) v) =
      cut (fun y => ¬ E h y) (act (fun c (_ : M) => σ (apart cl (π.Bp (J h) c ∪ ∅))) v) := fun h v => by
    funext y; simp only [cut, act]
    split_ifs with n
    · rfl
    · rw [ac.same univ (apart cl (π.Bp (J h) y.1 ∪ ∅)) fun i hi => by
        simp only [mem_univ, true_iff, mem_apart]
        exact fun p hp e => n ⟨i, hi, mem_erase.2 ⟨fun k => xa (k ▸ hi), mem_image.2 ⟨p, hp, e⟩⟩⟩]
  have cm : ∀ h v, cut (fun y => ¬ E h y) (π.hat (aside Z (O h)) *ᵥ v) = π.hat (aside Z (O h)) *ᵥ cut (fun y => ¬ E h y) v :=
    fun h v => cut_mulVec fun y y' n _ => by
      rw [dg_aside] at n
      obtain ⟨-, nr, -⟩ := π.hat_ne (π.dg_reads (J := fun _ : M × Z => J h) (S := fun _ => ∅) fun m f g p q e => by
        rw [← e] at p ⊢; exact inv f g p) n
      simp only [E, met, π.Bp_eq _ _ _ nr]
  have ag : ∀ x, cut (fun y => ¬ E x y) (A x) = cut (fun y => ¬ E x y) (B x) := fun x => by
    rw [sw, far_hat (Ω := Unit) (ω := ()) (X := fun _ _ => X) (X' := fun _ _ => X) (σ := fun _ _ => σ) (σ' := fun _ _ => σ) (rd x)
      (fun _ => ac) (fun _ => ac) fun _ _ _ _ => rfl, cm, cm, sw]
  have nA : ∑ x, nn (A x) = ∑ x, nn (B x) := by
    simp only [A, B, ← oa, nn_act]
    rw [calls_norm fun _ : M × Z => hist, calls_norm fun _ : M × Z => hist, nn_act]
  have eAB : ∑ x, nn (cut (E x) (B x)) = ∑ x, nn (cut (E x) (A x)) := by
    rw [sum_congr rfl fun x _ => (nn_cut_not (E x) (A x)).symm, sum_congr rfl fun x _ => (nn_cut_not (E x) (B x)).symm] at nA
    simp only [sum_add_distrib, ag] at nA
    linarith
  have := nf_sub (fun x => cut (E x) (A x)) fun x => cut (E x) (B x)
  rw [show (fun x => cut (E x) (A x) - cut (E x) (B x)) = fun x => A x - B x from funext fun x => by
    rw [eq_sub_of_add_eq (cut_add_not (E x) (A x)), eq_sub_of_add_eq (cut_add_not (E x) (B x)), ag]; abel] at this
  rw [nf, nf, nf, eAB, ← two_mul] at this
  have k := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => nn0 _), Real.sq_sqrt (sum_nonneg fun _ _ => nn0 _)] at k
  simp only [oa]
  refine k.trans (le_of_eq ?_)
  rw [show (2:ℝ) ^ 2 = 4 by norm_num]
  exact congrArg _ (sum_congr rfl fun h _ => (congrArg nn (act_cut _ (fun c _ => ∃ i ∈ X, i ∈ met π cl a (J h) c) _)).trans (nn_act _ _))
lemma met_card {Q : F → Prop} {J : Finset Pt} (inv : ∀ f g, g ∈ π.van J → Q f → Q (f + g)) {k} (hu : Sm π a j u) (hk : π.iota * #J ≤ k)
    (room : j + k ≤ π.n0) (x) (n : (π.hat (Pic.dg fun _ => Q) *ᵥ u) x ≠ 0) : #(met π cl a J x.1) ≤ j + k := by
  obtain ⟨y, p, q⟩ := mulVec_ne n
  obtain ⟨-, nr, -⟩ := π.hat_ne (π.dg_reads (J := fun _ : M => J) (S := fun _ => ∅) fun m f g p _ e => inv f g p e) p
  have := Nat.le_mul_of_pos_left #J π.iota_pos
  have kc : #(π.K cl {a} J ∅ y.1) ≤ k := (Pic.K_card (hu.tied y q).1 (by omega) fun _ _ _ => rfl).trans (by simpa [Pic.weight] using hk)
  refine (card_le_card (t := ((π.B y.1).image cl).erase a ∪ π.K cl {a} J ∅ y.1) fun i hi => ?_).trans
    ((card_union_le _ _).trans (add_le_add (hu.tied y q).2 kc))
  simp only [met, ← π.Bp_eq _ _ _ nr, mem_erase, mem_image] at hi
  by_cases b : ∃ p ∈ π.B y.1, cl p = i
  · exact mem_union_left _ (mem_erase.2 ⟨hi.1, mem_image.2 b⟩)
  · exact mem_union_right _ (π.mem_K.2 ⟨π.mem_free.2 ⟨by simpa using hi.1, fun p x e => b ⟨p, x, e⟩⟩, hi.2⟩)
/-- Under the weights w, X holds any cell with probability at most ε given κ. -/
def Hid {Γ K : Type} [Fintype Γ] (w : Γ → ℝ) (κ : Γ → K) (X : Γ → Finset ι) (ε : ℝ) : Prop :=
  ∀ φ : K → ℝ, (∀ k, 0 ≤ φ k) → ∀ i, ∑ γ, (if i ∈ X γ then w γ * φ (κ γ) else 0) ≤ ε * ∑ γ, w γ * φ (κ γ)
lemma fhits {Γ K I : Type} [Fintype Γ] [Fintype I] {w : Γ → ℝ} {κ : Γ → K} {X : Γ → Finset ι} {ε : ℝ} (h : Hid w κ X ε) (w0 : ∀ γ, 0 ≤ w γ)
    (ε0 : 0 ≤ ε) (β : K → I → ℂ) (T : K → I → Finset ι) {b : ℕ} (hT : ∀ k x, β k x ≠ 0 → #(T k x) ≤ b) :
    ∑ γ, w γ * nn (cut (fun x => ∃ i ∈ X γ, i ∈ T (κ γ) x) (β (κ γ))) ≤ b * ε * ∑ γ, w γ * nn (β (κ γ)) := by
  calc _ ≤ ∑ γ, ∑ i, if i ∈ X γ then w γ * nn (cut (fun x => i ∈ T (κ γ) x) (β (κ γ))) else 0 := sum_le_sum fun γ _ => by
        rw [← sum_filter, ← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (w0 γ)
        refine le_trans (cut_mono fun x _ ⟨i, a, c⟩ => ⟨i, a, c⟩) ((cut_exists (E := fun i x => i ∈ X γ ∧ i ∈ T (κ γ) x) _).trans ?_)
        rw [sum_filter]
        exact sum_le_sum fun i _ => by
          split_ifs with k
          · exact cut_mono fun _ _ h => h.2
          · simp [k, cut, nn]
    _ ≤ ∑ i, ε * ∑ γ, w γ * nn (cut (fun x => i ∈ T (κ γ) x) (β (κ γ))) := by
        rw [sum_comm]; exact sum_le_sum fun i _ => h (fun k => nn (cut (fun x => i ∈ T k x) (β k))) (fun _ => nn0 _) i
    _ ≤ _ := by
        rw [← mul_sum, sum_comm, mul_comm (b : ℝ), mul_assoc, mul_sum _ _ (b : ℝ)]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ => ?_) ε0
        rw [← mul_sum, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (cut_sum fun x n => by simpa using hT _ x n) (w0 γ)
/-- calls that the draw g fixes, given its part canon g -/
lemma tail_sum {G : Type} [Fintype G] (Q : G → F → Prop) (canon : G → G) (idem : ∀ g, canon (canon g) = canon g)
    (uq : ∀ f g g', Q g f → Q g' f → canon g = canon g' → g = g') (e : G → Ix C cl Y M → ℂ) :
    ∑ g, nn (π.hat (Pic.dg fun _ => Q g) *ᵥ e (canon g)) ≤ ∑ g, if canon g = g then nn (e g) else 0 := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun g => canon g = g) (g := canon) (fun g _ => by simp [idem]), ← sum_filter]
  refine sum_le_sum fun g0 _ => ?_
  rw [sum_filter, ← π.nn_un (e g0)]
  refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) ((cut_sum (b := 1) (E := fun g x => canon g = g0 ∧ Q g x.2.1) fun x _ => ?_).trans_eq
    (one_mul _))
  · split_ifs with k
    · rw [← π.nn_un, π.un_dg, k]; simp [k]
    · simp [k, cut, nn]
  · refine Nat.cast_le_one.2 (card_le_one.2 fun g a g' b => ?_)
    simp only [mem_filter, mem_univ, true_and] at a b
    exact uq _ _ _ a.2 b.2 (a.1.trans b.1.symm)
/-! Small states stay small. -/
lemma Sm.mono {j'} (h : Sm π a j u) (l : j ≤ j') : Sm π a j' u :=
  ⟨h.real, fun x n => ⟨π.uses_mono _ _ _ l (h.sup x n).1, (h.sup x n).2.trans l⟩⟩
lemma Sm.hat (h : Sm π a j u) {G : F → Matrix M' M ℂ} {J S J' S'} (rd : π.Reads G J S J' S') {k}
    (wt : ∀ m, π.weight cl {a} (J m) (S m) ≤ k) (room : j + k ≤ π.n0) : Sm π a (j + k) (π.hat G *ᵥ u) := by
  have r : ∀ m, #(J m) ≤ k := fun m => by
    have := wt m; have := Nat.le_mul_of_pos_left (#(J m)) π.iota_pos
    unfold Pic.weight at *; omega
  have pre : ∀ x, cp π a u x ≠ 0 → π.Pre a (fun _ => {a}) J S (j + k) k x := fun x z =>
    Pic.pre_of (mem_singleton_self a) (h.re.fil x z) (h.sup x z).1 (h.sup x z).2 (by have := r x.2.2; omega) (wt _) le_rfl
  have post := (Pic.cmp_good (out' := fun _ => {a}) rd (fun _ _ _ _ => rfl) pre).2
  simp only [Pic.cmp, π.comp_comp] at post
  refine ⟨fun x z => ?_, fun x z => ⟨?_, (card_le_card subset_union_left).trans (post x z).2.1⟩⟩
  · obtain ⟨y, p, q⟩ := mulVec_ne z
    rw [(π.hat_ne rd p).1]; exact h.real y q
  · obtain ⟨y, p, q⟩ := mulVec_ne z
    obtain ⟨y', p', q'⟩ := mulVec_ne q
    rw [(ctl_ne p).1]
    exact π.uses_mono _ _ _ (add_le_add le_rfl (r _)) (π.uses_step _ j _ _ (h.tied _ q').1 (π.hat_ne rd p').2.1)
lemma Sm.dg (h : Sm π a j u) {Q : F → Prop} {J S} (inv : ∀ f g, g ∈ π.van J → (∀ p ∈ S, π.r g p = 0) → Q f → Q (f + g)) {k}
    (wt : π.weight cl {a} J S ≤ k) (room : j + k ≤ π.n0) : Sm π a (j + k) (π.hat (Pic.dg fun _ => Q) *ᵥ u) :=
  h.hat (π.dg_reads (J := fun _ => J) (S := fun _ => S) fun _ => inv) (fun _ => wt) room
/-- any map of the memory: each new memory state is a multiple of an old one -/
lemma Sm.mem (h : Sm π a j u) (e : M' → M) (α : M' → ℂ) : Sm π a j fun x => α x.2.2 * u (x.1, x.2.1, e x.2.2) :=
  ⟨fun x n => h.real _ (right_ne_zero_of_mul n), fun ⟨c, D, m⟩ n => h.sup (c, D, e m) fun z => n (by
    simp only [Pic.comp, ctl_apply] at z ⊢
    rw [show (fun D => α m * u (c, D, e m)) = α m • fun D => u (c, D, e m) from rfl, mulVec_smul, Pi.smul_apply, z, smul_zero])⟩
end QueryPcd
