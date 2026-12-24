import ClassicalCalls.Vectors
/-! A query, and a call. -/
open Finset Classical Matrix LowDegreeOracle
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd.Ana
variable {F Cu Y C Pt ι L T Ω : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype T] [Fintype Ω] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {n : ℕ} {ε η η2 : ℝ} {M M' : Type} [Fintype M] [Fintype M']
  {A : Ana π cl L T n ε η η2} {Λ : Second π} {μ : Mem M L Pt Cu} {μ' : Mem M' L Pt Cu} {O : F → Matrix M' M ℂ}
  {J : M → Finset Pt} {S : M → Finset Cu} {J' : M' → Finset Pt} {S' : M' → Finset Cu} {k j jq jc T' : ℕ} {X Lr β : ℝ}
  {v : Ix C cl Y M → ℂ} {r : ι → Ix C cl Y M → ℂ} {b1 b2 : ι × T → Ix C cl Y M → ℂ}
/-- the points of the next call join Q -/
def more (μ : Mem M L Pt Cu) (J : M → Finset Pt) (S : M → Finset Cu) : Mem M L Pt Cu := ⟨μ.log, fun m => μ.Q m ∪ J m, fun m => μ.S m ∪ S m⟩
lemma locs_more (m) : A.locs Λ μ m ⊆ A.locs Λ (more μ J S) m :=
  image_subset_image (union_subset_union (Λ.R_mono _ _ subset_union_left) subset_union_left)
section locate
variable (A Λ μ J S)
def New (ξ : ι) (y : Ix C cl Y M) : Prop := ξ ∈ A.locs Λ (more μ J S) y.2.2 \ A.locs Λ μ y.2.2
def Om (ξ : ι) (y : Ix C cl Y M) : Prop :=
  ξ ∉ A.locs Λ (more μ J S) y.2.2 ∧ ξ ∈ (Λ.B (μ.Q y.2.2) y.1).image cl \ (Λ.B ((more μ J S).Q y.2.2) y.1).image cl
def rN (v : Ix C cl Y M → ℂ) (r : ι → Ix C cl Y M → ℂ) (ξ : ι) :=
  cut (fun y => ξ ∉ A.locs Λ (more μ J S) y.2.2) (r ξ) + cut (A.Om Λ μ J S ξ) v
def FN (ξ : ι) (u : Ix C cl Y M → ℂ) := proj ξ (fun c m => ξ ∈ A.locs Λ (more μ J S) m \ A.locs Λ μ m ∧ A.EF Λ μ ξ c m)
  (fun c m => Λ.z (μ.Q m) c ξ) u
variable {A Λ μ J S}
lemma an (c m) : Λ.B ((more μ J S).Q m) c ⊆ Λ.B (μ.Q m) c := Λ.anti _ _ c subset_union_left
lemma chi_more (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) (ξ) : A.chi Λ (more μ J S) v (A.rN Λ μ J S v r) ξ =
    A.chi Λ μ v r ξ + A.FN Λ μ J S ξ v - A.FN Λ μ J S ξ (r ξ) := by
  funext ⟨c, D, m⟩
  have lm : ξ ∈ A.locs Λ μ m → ξ ∈ A.locs Λ (more μ J S) m := fun h => locs_more m h
  simp only [chi, In, Fq, FN, rN, Om, proj, cut, upd, EF, Pi.add_apply, Pi.sub_apply, mem_sdiff, mem_image, not_exists, not_and]
  simp only [show (more μ J S).log = μ.log from rfl, ne_eq]
  by_cases o : ξ ∈ A.out (μ.log m)
  · simp [o]
  by_cases l : ξ ∈ A.locs Λ (more μ J S) m
  · by_cases l0 : ξ ∈ A.locs Λ μ m <;> simp [l, l0, o]
    ring
  have l0 : ξ ∉ A.locs Λ μ m := fun x => l (lm x)
  by_cases b : ∀ p ∈ Λ.B (μ.Q m) c, ¬ cl p = ξ
  · have b' : ∀ p ∈ Λ.B ((more μ J S).Q m) c, ¬ cl p = ξ := fun p hp => b p (an c m hp)
    have z : Λ.z ((more μ J S).Q m) c ξ = Λ.z (cl := cl) (μ.Q m) c ξ := AddChar.ext _ _ fun a => prod_congr rfl fun p _ => by
      rw [Λ.s_eq (μ.Q m) ((more μ J S).Q m) c p.1 subset_union_left (fun x => l (mem_image.2 ⟨_, mem_union_left _ x, p.2⟩)) fun x => b _ x p.2]
    have : ¬ ∃ p ∈ Λ.B (μ.Q m) c, cl p = ξ := fun ⟨p, a, c⟩ => b p a c
    simp only [o, l, l0, eq_true b, eq_true b', z, this, not_false_eq_true, and_self, if_true, false_and, and_false, if_false,
      add_zero, sub_zero, true_and]
  · have r0 : ∀ D, r ξ (c, D, m) = 0 := fun D => by_contra fun x => b (h.rs ξ _ x).2
    have : ∃ p ∈ Λ.B (μ.Q m) c, cl p = ξ := by simpa using b
    by_cases b' : ∀ p ∈ Λ.B ((more μ J S).Q m) c, ¬ cl p = ξ
    · simp only [o, l, l0, eq_false b, eq_true b', this, r0, not_false_eq_true, and_self, if_true, false_and, and_false, if_false,
        add_zero, sub_zero, true_and, zero_add, sub_add_cancel]
    · simp only [o, l, l0, eq_false b, eq_false b', not_false_eq_true, and_self, if_true, false_and, and_false, if_false,
        add_zero, sub_zero, true_and]
lemma fn (ε0 : 0 ≤ ε) (u : ι → Ix C cl Y M → ℂ) :
    ∑ x : ι × T, nn (A.WP μ.log x (A.FN Λ μ J S x.1 (u x.1))) ≤ ε * ∑ ξ, nn (cut (A.New Λ μ J S ξ) (u ξ)) :=
  (WP_proj ε0 μ.Q (E := fun ξ c m => ξ ∈ A.locs Λ (more μ J S) m \ A.locs Λ μ m ∧ A.EF Λ μ ξ c m) (fun ξ c m e => e.2.far) u).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun ξ _ => proj_le.trans (cut_mono fun _ _ e => e.1)) ε0)
lemma sn {x u y} (z : A.WP μ.log x (A.FN Λ μ J S x.1 u) y ≠ 0) : x.1 ∈ A.locs Λ (more μ J S) y.2.2 ∧ x.1 ∉ A.locs Λ μ y.2.2 := by
  obtain ⟨y', p, e⟩ := WP_ne z
  rw [← e]; exact mem_sdiff.1 (proj_ne p).1.1
lemma or2 {u u' : Ix C cl Y M → ℂ} {y} (z : (u + u') y ≠ 0 ∨ (u - u') y ≠ 0) : u y ≠ 0 ∨ u' y ≠ 0 := by
  by_contra x; push Not at x; simp [x] at z
lemma loc_n1 (ε0 : 0 ≤ ε) (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) (p : ℕ) :
    ∑ x, nn (b1 x + A.WP μ.log x (A.FN Λ μ J S x.1 v)) + ε * wt (fun y => ((T' + p : ℕ) : ℝ) - #(A.locs Λ (more μ J S) y.2.2)) v ≤
      ε * (T' + p : ℕ) := by
  rw [sum_congr rfl fun x _ => (nn_disj fun y a b => (sn b).2 (h.s1 x y a)).1, sum_add_distrib]
  have a1 := fn (A := A) (Λ := Λ) (μ := μ) (J := J) (S := S) ε0 fun _ => v
  have a2 := cut_wt (v := v) (E := A.New Λ μ J S) (fun y => A.locs Λ (more μ J S) y.2.2 \ A.locs Λ μ y.2.2) fun _ _ _ a => a
  have a3 : wt (fun y => (#(A.locs Λ (more μ J S) y.2.2 \ A.locs Λ μ y.2.2) : ℝ)) v +
      wt (fun y => ((T' + p : ℕ) : ℝ) - #(A.locs Λ (more μ J S) y.2.2)) v ≤ wt (fun y => T' - #(A.locs Λ μ y.2.2)) v + p := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg p) h.norm))
    rw [← wt_add, ← wt_const, ← wt_add]
    refine wt_mono fun y _ => le_of_eq ?_
    rw [card_sdiff_of_subset (locs_more _), Nat.cast_sub (card_le_card (locs_more _))]; push_cast; ring
  have b2 := mul_le_mul_of_nonneg_left a2 ε0
  have b3 := mul_le_mul_of_nonneg_left a3 ε0
  have := h.n1
  rw [mul_add, mul_add] at b3
  rw [Nat.cast_add T' p, mul_add ε (T' : ℝ)] at *
  linarith
lemma loc_n2 (ε0 : 0 ≤ ε) (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) :
    ∑ x, nn (b2 x - A.WP μ.log x (A.FN Λ μ J S x.1 (r x.1))) + ε * ∑ ξ, nn (A.rN Λ μ J S v r ξ) ≤
      ε * (Lr + ∑ ξ, nn (cut (A.Om Λ μ J S ξ) v)) := by
  rw [sum_congr rfl fun x _ => (nn_disj fun y a b => (sn b).2 (h.s2 x y a)).2, sum_add_distrib]
  have a1 := fn (A := A) (Λ := Λ) (μ := μ) (J := J) (S := S) ε0 r
  have a2 : ∑ ξ, nn (cut (A.New Λ μ J S ξ) (r ξ)) + ∑ ξ, nn (A.rN Λ μ J S v r ξ) ≤ ∑ ξ, nn (r ξ) + ∑ ξ, nn (cut (A.Om Λ μ J S ξ) v) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    rw [rN, (nn_disj fun y a b => by
      obtain ⟨p, hp, e⟩ := mem_image.1 (mem_sdiff.1 (cut_ne b).1.2).1
      exact (h.rs ξ y (cut_ne a).2).2 p hp e).1, ← add_assoc, nn_cut_not (fun y => ξ ∈ A.locs Λ (more μ J S) y.2.2) (r ξ)]
    exact add_le_add (add_le_add (cut_mono fun _ _ e => (mem_sdiff.1 e).1) le_rfl) le_rfl
  have b2 := mul_le_mul_of_nonneg_left a2 ε0
  have := h.n2
  rw [mul_add, mul_add] at b2
  rw [mul_add]
  linarith
lemma loc_tied (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) :
    wt (fun y => (#(Λ.B ((more μ J S).Q y.2.2) y.1) : ℝ)) v ≤ β - ∑ ξ, nn (cut (A.Om Λ μ J S ξ) v) := by
  have a2 := cut_wt (v := v) (E := A.Om Λ μ J S) (fun y => (Λ.B (μ.Q y.2.2) y.1 \ Λ.B ((more μ J S).Q y.2.2) y.1).image cl)
    fun y _ ξ a => by
      obtain ⟨⟨p, hp, e⟩, b⟩ := (mem_sdiff.1 a.2).imp_left mem_image.1
      exact mem_image.2 ⟨p, mem_sdiff.2 ⟨hp, fun x => b (mem_image.2 ⟨p, x, e⟩)⟩, e⟩
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl a2) (le_trans ?_ h.tied)
  rw [← wt_add]
  refine wt_mono fun y _ => ?_
  have a := card_sdiff_add_card_eq_card (an (Λ := Λ) (μ := μ) (J := J) (S := S) y.1 y.2.2)
  have b := card_image_le (s := Λ.B (μ.Q y.2.2) y.1 \ Λ.B ((more μ J S).Q y.2.2) y.1) (f := cl)
  exact_mod_cast (by omega : _ + _ ≤ _)
lemma Inv2.locate (ε0 : 0 ≤ ε) (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) {p : ℕ} (hp : ∀ m, #(J m) + #(S m) ≤ p)
    (w : ∀ m, π.weight cl (A.out (μ.log m)) (J m) (S m) ≤ k) :
    ∃ r' b1' b2' ω, 0 ≤ ω ∧ A.Inv2 Λ (more μ J S) j jq (jc + k) (T' + p) X (Lr + ω) (β - ω) v r' b1' b2' := by
  refine ⟨A.rN Λ μ J S v r, fun x => b1 x + A.WP μ.log x (A.FN Λ μ J S x.1 v), fun x => b2 x - A.WP μ.log x (A.FN Λ μ J S x.1 (r x.1)),
    ∑ ξ, nn (cut (A.Om Λ μ J S ξ) v), sum_nonneg (fun _ _ => nn0 _), h.ok, h.norm, le_trans (le_of_eq ?_) h.main,
    fun x y z => (or2 (.inl z)).elim (fun a => locs_more _ (h.s1 x y a)) fun a => (sn a).1,
    fun x y z => (or2 (.inr z)).elim (fun a => locs_more _ (h.s2 x y a)) fun a => (sn a).1, loc_n1 ε0 h p, loc_n2 ε0 h,
    fun ξ => ((h.rok ξ).cut _).add (h.ok.cut _), fun ξ y z => ?_, loc_tied h, le_trans (sum_le_sum fun ξ _ => ?_) h.unl, fun y z => ?_⟩
  · congr 1; funext x
    rw [chi_more h, show (more μ J S).log = μ.log from rfl, WP_sub, WP_add]; abel
  · rcases or2 (.inl z) with a | a
    · exact ⟨(cut_ne a).1, fun p hp => (h.rs ξ y (cut_ne a).2).2 p (an _ _ hp)⟩
    · exact ⟨(cut_ne a).1.1, fun p hp e => (mem_sdiff.1 (cut_ne a).1.2).2 (mem_image.2 ⟨p, hp, e⟩)⟩
  · have z : ∀ u, cut (fun y => ξ ∉ A.locs Λ (more μ J S) y.2.2) (A.FN Λ μ J S ξ u) = 0 := fun u => funext fun y => by_contra fun n =>
      (cut_ne n).1 (mem_sdiff.1 (proj_ne (cut_ne n).2).1.1).1
    rw [chi_more h, ← sub_sub_eq_add_sub, cut_sub, cut_sub, z, z, sub_zero, sub_zero]
    exact cut_mono fun y _ a b => a (locs_more _ b)
  · have := h.cnt y z
    have := hp y.2.2
    have := w y.2.2
    have := Nat.le_mul_of_pos_left (#(J y.2.2)) π.iota_pos
    have := card_union_le (μ.Q y.2.2) (J y.2.2)
    have := card_union_le (μ.S y.2.2) (S y.2.2)
    have := card_union_le ((μ.S y.2.2).image cl \ A.out (μ.log y.2.2)) ((S y.2.2).image cl \ A.out (μ.log y.2.2))
    simp only [more, image_union, union_sdiff_distrib, Pic.weight] at *
    omega
end locate
variable (rd : π.Reads O J S J' S') (iso : ∀ f, (O f)ᴴ * O f = 1)
  (keep : ∀ f m' m, O f m' m ≠ 0 → μ'.log m' = μ.log m ∧ μ'.Q m' = μ.Q m ∧ μ'.S m' = μ.S m)
  (w : ∀ m, π.weight cl (A.out (μ.log m)) (J m) (S m) ≤ k)
include rd keep
lemma mem_eq {x y} (p : π.hat (cl := cl) O x y ≠ 0) : μ'.log x.2.2 = μ.log y.2.2 ∧ μ'.Q x.2.2 = μ.Q y.2.2 ∧ μ'.S x.2.2 = μ.S y.2.2 := by
  obtain ⟨-, -, f, g⟩ := π.hat_ne rd p
  exact keep f _ _ g
lemma locs_eq {x y} (p : π.hat (cl := cl) O x y ≠ 0) : A.locs Λ μ' x.2.2 = A.locs Λ μ y.2.2 := by
  rw [locs, locs, (mem_eq rd keep p).2.1, (mem_eq rd keep p).2.2]
lemma In_hat (ξ) (u : Ix C cl Y M → ℂ) : A.In μ'.log ξ (π.hat O *ᵥ u) = π.hat O *ᵥ A.In μ.log ξ u :=
  cut_mulVec fun x y p _ => by rw [(mem_eq rd keep p).1]
include iso w
/-- what a step does to vectors u whose norms are bounded, and to the parts on histories that have located ξ -/
lemma carry (s : η ≤ 1 / 1000) (room : j + k ≤ π.n0) (h0 : T' ≤ Λ.T0) (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2)
    (u : ι → Ix C cl Y M → ℂ) (ok : ∀ ξ, A.Ok μ.log j (u ξ)) (nu : ∑ ξ, nn (u ξ) ≤ n) {X2 : ℝ}
    (main : nf (fun x => A.WP μ.log x (u x.1) - b1 x - b2 x) ≤ X2) :
    nf (fun x => A.WP μ'.log x (π.hat O *ᵥ u x.1) - π.hat O *ᵥ b1 x - π.hat O *ᵥ b2 x) ≤ X2 + k * (4.2 * √η * √n) ∧
    (∀ b : ι × T → Ix C cl Y M → ℂ, (∀ x y, b x y ≠ 0 → x.1 ∈ A.locs Λ μ y.2.2) →
      ∀ x y, (π.hat O *ᵥ b x) y ≠ 0 → x.1 ∈ A.locs Λ μ' y.2.2) ∧
    (∑ x, nn (π.hat O *ᵥ b1 x) + ε * wt (fun y => T' - #(A.locs Λ μ' y.2.2)) (π.hat O *ᵥ v) ≤ ε * T' ∨ ε < 0) ∧
    ∀ y, (π.hat O *ᵥ v) y ≠ 0 → #(μ'.Q y.2.2) + #(μ'.S y.2.2) ≤ T' ∧
      #(μ'.Q y.2.2) + #((μ'.S y.2.2).image cl \ A.out (μ'.log y.2.2)) ≤ jc := by
  refine ⟨?_, fun b hb x y z => ?_, (le_or_gt 0 ε).imp (fun ε0 => le_trans ?_ h.n1) id, fun y z => ?_⟩
  · have a := WP_step rd iso (fun f m' m z => (keep f m' m z).1) w s room u ok nu
    have b := (nf_le fun x => (π.nn_hat iso _).le).trans main
    refine le_trans (le_of_eq ?_) ((nf_add _ _).trans (add_le_add b a))
    congr 1; funext x; simp only [mulVec_sub]; abel
  · obtain ⟨y', p, q⟩ := mulVec_ne z
    rw [locs_eq rd keep p]; exact hb x y' q
  · simp only [π.nn_hat iso]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (wt_lin (fun u => (π.nn_hat iso u).le) (fun y z => ?_) fun x y p _ => by
      rw [locs_eq rd keep p]) ε0)
    exact sub_nonneg.2 (Nat.cast_le.2 (locs_card h0 (h.cnt y z)).1)
  · obtain ⟨y', p, q⟩ := mulVec_ne z
    obtain ⟨a, b, c⟩ := mem_eq rd keep p
    rw [a, b, c]; exact h.cnt y' q
/-- a step on points of Q -/
lemma Inv2.blind (ε0 : 0 ≤ ε) (s : η ≤ 1 / 1000) (room : j + k ≤ π.n0) (h0 : T' ≤ Λ.T0) (hn : jq + jc ≤ n)
    (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) (sub : ∀ m, J m ⊆ μ.Q m ∧ S m ⊆ μ.S m) :
    A.Inv2 Λ μ' (j + k) jq jc T' (X + k * (4.2 * √η * √n)) Lr β (π.hat O *ᵥ v) (fun ξ => π.hat O *ᵥ r ξ)
      (fun x => π.hat O *ᵥ b1 x) fun x => π.hat O *ᵥ b2 x := by
  have k1 := fun f m' m z => (keep f m' m z).1
  have Beq : ∀ m c c', π.Near (J m) c c' → Λ.B (μ.Q m) c' = Λ.B (μ.Q m) c := fun m c c' nr => by
    rw [← Λ.Bp_call _ _ _ (sub m).1, ← Λ.Bp_call _ _ c (sub m).1, Λ.Bp_eq _ _ _ _ nr]
  have Fh : ∀ ξ u, A.Fq Λ μ' ξ (π.hat O *ᵥ u) = π.hat O *ᵥ A.Fq Λ μ ξ u := fun ξ u =>
    Λ.proj_hat rd μ.Q μ'.Q ξ (fun f m' m c c' g nr => by
      obtain ⟨a, b, d⟩ := keep f m' m g
      simp only [EF, locs, a, b, d, Beq m c c' nr, and_self]) (fun c m e p hp => ⟨(e.far p hp).1, by
      rw [Λ.Bp_call _ _ _ (sub m).1]; exact (e.far p hp).2, fun x => e.2.1 (mem_image.2 ⟨p, mem_union_right _ ((sub m).2 x), hp⟩)⟩) u
  have e : ∀ ξ, A.chi Λ μ' (π.hat O *ᵥ v) (fun ξ => π.hat O *ᵥ r ξ) ξ = π.hat O *ᵥ A.chi Λ μ v r ξ := fun ξ => by
    simp only [chi, Fh, In_hat rd keep, mulVec_add, mulVec_sub]
  obtain ⟨c1, c2, c3, c4⟩ := carry rd iso keep w s room h0 h (A.chi Λ μ v r) (h.ok.chi h.rok)
    ((norms h0 h.norm h.cnt h.unl).trans (by exact_mod_cast hn)) h.main
  refine ⟨h.ok.step rd k1 w, (π.nn_hat iso v).trans_le h.norm, by simpa only [e] using c1, c2 _ h.s1, c2 _ h.s2,
    c3.resolve_right (not_lt.2 ε0), by simpa only [π.nn_hat iso] using h.n2, fun ξ => (h.rok ξ).step rd k1 w, fun ξ y z => ?_,
    (wt_lin (fun u => (π.nn_hat iso u).le) (fun _ _ => Nat.cast_nonneg _) fun x y p _ => ?_).trans h.tied,
    le_trans (le_of_eq (sum_congr rfl fun ξ _ => ?_)) h.unl, c4⟩
  · obtain ⟨y', p, q⟩ := mulVec_ne z
    rw [locs_eq rd keep p, (mem_eq rd keep p).2.1, Beq _ _ _ (π.hat_ne rd p).2.1]; exact h.rs ξ y' q
  · rw [(mem_eq rd keep p).2.1, Beq _ _ _ (π.hat_ne rd p).2.1]
  · rw [e, cut_mulVec (E := fun y => ξ ∉ A.locs Λ μ y.2.2) fun x y p _ => by rw [locs_eq rd keep p], π.nn_hat iso]
/-- a query, after the end of a run -/
lemma Inv2.query (ε0 : 0 ≤ ε) (s : η ≤ 1 / 1000) (room : j + k ≤ π.n0) (h0 : T' ≤ Λ.T0) (hn : jq + k + jc ≤ n)
    (h : A.Inv2 Λ μ j jq jc T' X 0 β v (fun _ => 0) b1 fun _ => 0) {o : ℕ} (ho : ∀ m, π.iota * #(J m) ≤ o) :
    A.Inv2 Λ μ' (j + k) (jq + k) jc T' (X + 2 * √(ε * k) + k * (4.2 * √η * √n)) 0 (β + o) (π.hat O *ᵥ v) (fun _ => 0)
      (fun x => π.hat O *ᵥ b1 x) fun _ => 0 := by
  have k1 := fun f m' m z => (keep f m' m z).1
  have ok' := h.ok.step rd k1 w
  have nv' := (π.nn_hat iso v).trans_le h.norm
  have gen : ∀ {M : Type} [Fintype M] (μ : Mem M L Pt Cu) (J : M → Finset Pt) (S : M → Finset Cu) (v : Ix C cl Y M → ℂ), nn v ≤ 1 →
      (∀ y, v y ≠ 0 → #(Λ.Bp (μ.Q y.2.2) (J y.2.2) y.1 \ Λ.B (μ.Q y.2.2) y.1) + #((S y.2.2).image cl \ A.out (μ.log y.2.2)) ≤ k) →
      let r := fun ξ => cut (fun y => ∃ p ∈ Λ.Bp (μ.Q y.2.2) (J y.2.2) y.1 ∪ S y.2.2, cl p = ξ) v
      ∑ ξ, nn (A.Fq Λ μ ξ (r ξ)) ≤ k ∧ nf (fun x => A.WP μ.log x (A.Fq Λ μ x.1 (r x.1))) ≤ √(ε * k) ∧
      ∀ ξ, A.chi Λ μ v r ξ = A.In μ.log ξ v - proj ξ (fun c m => (¬ ∃ p ∈ Λ.Bp (μ.Q m) (J m) c ∪ S m, cl p = ξ) ∧ A.EF Λ μ ξ c m)
        (fun c m => Λ.z (μ.Q m) c ξ) v := by
    intro M _ μ J S v nv c r
    have a : ∑ ξ, nn (A.Fq Λ μ ξ (r ξ)) ≤ k := by
      refine (sum_le_sum fun ξ _ => proj_le).trans ?_
      simp only [r, cut_cut]
      refine (cut_sum' (b := k) id (fun y => (Λ.Bp (μ.Q y.2.2) (J y.2.2) y.1 \ Λ.B (μ.Q y.2.2) y.1).image cl ∪
        ((S y.2.2).image cl \ A.out (μ.log y.2.2))) fun y z => ⟨(card_union_le _ _).trans ((add_le_add card_image_le le_rfl).trans
          (c y z)), fun ξ ⟨e, p, hp, d⟩ => ?_, fun _ _ _ _ e => e⟩).trans (mul_le_of_le_one_right (by positivity) nv)
      rcases mem_union.1 hp with x | x
      · exact mem_union_left _ (mem_image.2 ⟨p, mem_sdiff.2 ⟨x, (e.far p d).2⟩, d⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_image.2 ⟨p, x, d⟩, e.1⟩)
    refine ⟨a, Real.sqrt_le_sqrt ((WP_proj ε0 μ.Q (fun ξ c m e => e.far) r).trans (mul_le_mul_of_nonneg_left a ε0)), fun ξ => ?_⟩
    rw [chi, ← cut_proj, Fq, Fq, proj_cut fun _ _ => Iff.rfl, eq_sub_of_add_eq' (cut_add_not _ _)]; abel
  obtain ⟨g1, g2, g3⟩ := gen μ J S v h.norm fun y z => le_trans (add_le_add (Λ.few _ _ j _ _ (h.ok y z).2.1
    (by have := J_le w y.2.2; omega) fun _ _ _ => rfl) le_rfl) (w _)
  obtain ⟨-, g5, g6⟩ := gen μ' J' S' (π.hat O *ᵥ v) nv' fun y z => by
    obtain ⟨y', p, q⟩ := mulVec_ne z
    obtain ⟨-, nr, f, g⟩ := π.hat_ne rd p
    rw [(keep f _ _ g).1, (keep f _ _ g).2.1, (rd.keep f _ _ g).1, (rd.keep f _ _ g).2]
    exact le_trans (add_le_add (Λ.few _ _ j _ _ (h.ok y' q).2.1 (by have := J_le w y'.2.2; omega) nr) le_rfl) (w _)
  set r := fun ξ => cut (fun y => ∃ p ∈ Λ.Bp (μ.Q y.2.2) (J y.2.2) y.1 ∪ S y.2.2, cl p = ξ) v
  set r' := fun ξ => cut (fun y => ∃ p ∈ Λ.Bp (μ'.Q y.2.2) (J' y.2.2) y.1 ∪ S' y.2.2, cl p = ξ) (π.hat O *ᵥ v)
  have e : ∀ ξ, A.chi Λ μ' (π.hat O *ᵥ v) r' ξ = π.hat O *ᵥ A.chi Λ μ v r ξ := fun ξ => by
    rw [g3, g6, In_hat rd keep, mulVec_sub, Λ.proj_hat rd μ.Q μ'.Q ξ
      (E := fun c m => (¬ ∃ p ∈ Λ.Bp (μ.Q m) (J m) c ∪ S m, cl p = ξ) ∧ A.EF Λ μ ξ c m) (fun f m' m c c' g nr => by
      obtain ⟨a, b, d⟩ := keep f m' m g
      refine ⟨b, ?_⟩
      simp only [EF, locs, a, b, d, (rd.keep f _ _ g).1, (rd.keep f _ _ g).2, ← Λ.Bp_eq _ _ _ _ nr]
      refine and_congr_right fun x => and_congr_right fun _ => and_congr_right fun _ => ⟨fun _ p hp e => x ⟨p, mem_union_left _
        (Λ.sub _ _ _ hp), e⟩, fun _ p hp e => x ⟨p, mem_union_left _ (Λ.Bp_eq _ _ _ _ nr ▸ Λ.sub _ _ _ hp), e⟩⟩)
      fun c m e p hp => ⟨(e.2.far p hp).1, fun x => e.1 ⟨p, mem_union_left _ x, hp⟩, fun x => e.1 ⟨p, mem_union_right _ x, hp⟩⟩]
  have ul : ∑ ξ, nn (cut (fun y => ξ ∉ A.locs Λ μ y.2.2) (A.chi Λ μ v r ξ)) ≤ (jq + k : ℕ) := by
    simp only [chi_orth _ r, sum_add_distrib]; push_cast; exact add_le_add h.unl g1
  have z0 : ∀ {M : Type} [Fintype M] (μ : Mem M L Pt Cu) v r ξ, A.chi Λ μ v r ξ = A.chi Λ μ v (fun _ => 0) ξ + A.Fq Λ μ ξ (r ξ) :=
    fun μ v r ξ => by simp only [chi, Fq, proj_zero, add_zero]
  obtain ⟨c1, c2, c3, c4⟩ := carry rd iso keep w s room h0 h (A.chi Λ μ v r) (h.ok.chi fun ξ => h.ok.cut _)
    ((norms h0 h.norm h.cnt ul).trans (by exact_mod_cast hn)) (X2 := X + √(ε * k)) (by
      refine le_trans (le_of_eq ?_) ((nf_add _ _).trans (add_le_add h.main g2))
      congr 1; funext x; rw [z0 μ v r, WP_add]; abel)
  refine ⟨ok', nv', ?_, c2 _ h.s1, fun _ _ z => absurd rfl z, c3.resolve_right (not_lt.2 ε0), by simp [nn],
    fun _ _ z => absurd rfl z, fun _ _ z => absurd rfl z, ?_, le_trans (sum_le_sum fun ξ _ => ?_) ul, c4⟩
  · refine le_trans (le_of_eq ?_) ((nf_sub _ _).trans ((add_le_add c1 g5).trans_eq (by ring)))
    congr 1; funext x; rw [← e, z0 μ' _ r', WP_add, mulVec_zero]; abel
  · refine le_trans (wt_mono (g' := fun y => #(Λ.Bp (μ'.Q y.2.2) (J' y.2.2) y.1)) fun y _ => Nat.cast_le.2 (card_le_card (Λ.sub _ _ _)))
      ((wt_lin (g := fun y => #(Λ.Bp (μ.Q y.2.2) (J y.2.2) y.1)) (fun u => (π.nn_hat iso u).le) (fun _ _ => Nat.cast_nonneg _)
        fun x y p _ => ?_).trans (le_trans ?_ (add_le_add h.tied (mul_le_of_le_one_right (Nat.cast_nonneg o) h.norm))))
    · obtain ⟨-, nr, f, g⟩ := π.hat_ne rd p
      rw [(keep f _ _ g).2.1, (rd.keep f _ _ g).1, Λ.Bp_eq _ _ _ _ nr]
    · rw [← wt_const, ← wt_add]
      refine wt_mono fun y z => ?_
      have := (Λ.few (μ.Q y.2.2) _ j _ _ (h.ok y z).2.1 (by have := J_le w y.2.2; omega) fun _ _ _ => rfl).trans (ho y.2.2)
      rw [← card_sdiff_add_card_eq_card (Λ.sub _ (J y.2.2) y.1), add_comm]
      exact_mod_cast add_le_add le_rfl this
  · refine le_trans (le_add_of_nonneg_right (nn0 _)) ((chi_orth ξ r').symm.trans_le ?_)
    rw [e, cut_mulVec (E := fun y => ξ ∉ A.locs Λ μ y.2.2) fun x y p _ => by rw [locs_eq rd keep p], π.nn_hat iso]
end QueryPcd.Ana
