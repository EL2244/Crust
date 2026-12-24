import GyreHelped.Proof.Handoff
import Common.Tools.Mean
/-! # The packed hand-off: Private

The real hand-off is a map of the uniform streams, and the simulator a map of its uniform draws (the honest messages, the
streams and the draw of the law of uniform values with a fixed sum). Both maps are affine, so each law is uniform on the
map's image, and the claim is that the two images are equal.

* Every real outcome is simulated: take the true messages, the true streams and the true honest shares. The honest shares
  add up to the lanes' values less the coordinator's and the corrupt signers' shares, by **Correct**, so the law of
  uniform values with that sum returns them unchanged.
* Every simulated outcome is real. Keep the streams that the adversary sees. For each honest signer but the first, choose
  its streams from the honest senders so that its shares are the simulated ones: the map from those streams to the shares
  is onto, since a polynomial of degree below the number of senders that vanishes at the corrupt senders can take any
  values at the `k` lane points when at least `k` senders are honest. Choose the first honest signer's streams so that each
  honest sender's message is the simulated one. Then the views agree, and the first signer's share agrees as well, since
  both outcomes' honest shares have the same sum. -/noncomputable section
namespace GyreHelped.Handoff
open Classical Finset Function Common
open scoped BigOperators ENNReal Polynomial

section Private
variable {m k T : ℕ} (P : Points m k) (H' Hc : Finset (Fin m)) (Sc : Finset (Fin T))

/-- The real hand-off as a function of the streams. -/
def realOut (v : Fin m → Fq) (r : Fin m → Fin T → Fq) : View m T × (Fin T → Fin k → Fq) :=
  ((fun a => if a ∈ H' then message v r a else 0, fun a j => if a ∈ Hc ∨ j ∈ Sc then r a j else 0),
    fun j s => if j ∈ Sc then 0 else signerShare P H' r j s)

/-- The simulated view, from the honest messages and the streams. -/
def simView (v msgs : Fin m → Fq) (rc : Fin m → Fin T → Fq) : View m T :=
  (fun a => if a ∈ H' then (if a ∈ Hc then v a - ∑ j, rc a j else msgs a) else 0,
    fun a j => if a ∈ Hc ∨ j ∈ Sc then rc a j else 0)

/-- What the honest signers' shares add up to, given the view. -/
def target (lanes : Fin k → Fq) (view : View m T) : Fin k → Fq :=
  fun s => lanes s - coordShare P H' view.1 s - ∑ j ∈ Sc, signerShare P H' view.2 j s

/-- The values that the law of uniform values with a fixed sum gives from the draw `p`. -/
def fillOut {Γ : Type} [AddCommGroup Γ] (J : Finset (Fin T)) (t : Γ) (p : Fin T → Γ) : Fin T → Γ :=
  fun j => if j ∈ J then p j + (if J.min = (j : WithTop (Fin T)) then t - ∑ i ∈ J, p i else 0) else 0

/-- The simulator as a function of its draws. -/
def simOut (v : Fin m → Fq) (lanes : Fin k → Fq)
    (z : (Fin m → Fq) × (Fin m → Fin T → Fq) × (Fin T → Fin k → Fq)) : View m T × (Fin T → Fin k → Fq) :=
  (simView H' Hc Sc v z.1 z.2.1, fillOut (univ \ Sc) (target P H' Sc lanes (simView H' Hc Sc v z.1 z.2.1)) z.2.2)

theorem real_eq (v : Fin m → Fq) : real P H' Hc Sc v = (unif _).map (realOut P H' Hc Sc v) := rfl

theorem ideal_eq (v : Fin m → Fq) (lanes : Fin k → Fq) :
    ideal P H' Hc Sc v lanes = (unif _).map (simOut P H' Hc Sc v lanes) := by
  simp only [unif_prod, PMF.map_bind, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun msgs => congrArg (PMF.bind _) (funext fun rc => ?_))
  show PMF.bind (PMF.map _ (unif _)) _ = _
  rw [PMF.bind_map]
  rfl

/-! ### Both maps are affine -/

theorem coordShare_affine (u1 u2 u3 : Fin m → Fq) (s : Fin k) :
    coordShare P H' (u1 + u2 - u3) s = coordShare P H' u1 s + coordShare P H' u2 s - coordShare P H' u3 s := by
  simp only [coordShare, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem signerShare_affine (r1 r2 r3 : Fin m → Fin T → Fq) (j : Fin T) (s : Fin k) :
    signerShare P H' (r1 + r2 - r3) j s =
      signerShare P H' r1 j s + signerShare P H' r2 j s - signerShare P H' r3 j s := by
  simp only [signerShare, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem target_affine (lanes : Fin k → Fq) (w1 w2 w3 : View m T) :
    target P H' Sc lanes (w1 + w2 - w3) =
      target P H' Sc lanes w1 + target P H' Sc lanes w2 - target P H' Sc lanes w3 := by
  funext s
  simp only [target, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub,
    coordShare_affine, signerShare_affine, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem fillOut_affine {Γ : Type} [AddCommGroup Γ] (J : Finset (Fin T)) (t1 t2 t3 : Γ) (p1 p2 : Fin T → Γ) :
    fillOut J (t1 + t2 - t3) (p1 + p2) = fillOut J t1 p1 + fillOut J t2 p2 - fillOut J t3 0 := by
  funext j
  simp only [fillOut, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_add_distrib, Finset.sum_const_zero]
  split_ifs <;> abel

theorem simView_affine (v : Fin m → Fq) (x1 x2 : Fin m → Fq) (y1 y2 : Fin m → Fin T → Fq) :
    simView H' Hc Sc v (x1 + x2) (y1 + y2) = simView H' Hc Sc v x1 y1 + simView H' Hc Sc v x2 y2 - simView H' Hc Sc v 0 0 := by
  ext a
  · simp only [simView, Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_add_distrib,
      Finset.sum_const_zero]
    split_ifs <;> ring
  · simp only [simView, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    split_ifs <;> ring

theorem simOut_affine (v : Fin m → Fq) (lanes : Fin k → Fq) :
    ∀ x y, simOut P H' Hc Sc v lanes (x + y) = simOut P H' Hc Sc v lanes x + simOut P H' Hc Sc v lanes y -
      simOut P H' Hc Sc v lanes 0 := by
  rintro ⟨x1, y1, p1⟩ ⟨x2, y2, p2⟩
  simp only [simOut, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero, simView_affine, target_affine, fillOut_affine,
    Prod.mk_sub_mk]

theorem realOut_affine (v : Fin m → Fq) :
    ∀ x y, realOut P H' Hc Sc v (x + y) = realOut P H' Hc Sc v x + realOut P H' Hc Sc v y - realOut P H' Hc Sc v 0 := by
  intro x y
  ext a
  · simp only [realOut, message, Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
      Finset.sum_add_distrib, Finset.sum_const_zero]
    split_ifs <;> ring
  · simp only [realOut, Prod.snd_add, Prod.snd_sub, Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply]
    split_ifs <;> ring
  · simp only [realOut, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply]
    split_ifs
    · ring
    · have := signerShare_affine P H' x y 0 a ‹_›
      simp only [sub_zero] at this
      rw [this]

/-! ### The law of uniform values with a fixed sum -/

theorem min_eq_iff {J : Finset (Fin T)} (hJ : J.Nonempty) (j : Fin T) :
    J.min = (j : WithTop (Fin T)) ↔ J.min' hJ = j := by
  rw [← Finset.coe_min' hJ, WithTop.coe_inj]

theorem fillOut_zero {Γ : Type} [AddCommGroup Γ] {J : Finset (Fin T)} (t : Γ) (p : Fin T → Γ) {j : Fin T}
    (hj : j ∉ J) : fillOut J t p j = 0 := by
  simp [fillOut, hj]

theorem fillOut_ne {Γ : Type} [AddCommGroup Γ] {J : Finset (Fin T)} (hJ : J.Nonempty) (t : Γ) (p : Fin T → Γ)
    {j : Fin T} (hj : j ∈ J) (hm : j ≠ J.min' hJ) : fillOut J t p j = p j := by
  simp only [fillOut, hj, if_true, min_eq_iff hJ]
  rw [if_neg (Ne.symm hm), add_zero]

theorem fillOut_sum {Γ : Type} [AddCommGroup Γ] {J : Finset (Fin T)} (hJ : J.Nonempty) (t : Γ) (p : Fin T → Γ) :
    ∑ j ∈ J, fillOut J t p j = t := by
  have e : ∀ j ∈ J, fillOut J t p j = p j + if J.min' hJ = j then t - ∑ i ∈ J, p i else 0 := by
    intro j hj
    simp only [fillOut, hj, if_true, min_eq_iff hJ]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.min'_mem J hJ)]
  abel

theorem fillOut_self {Γ : Type} [AddCommGroup Γ] (J : Finset (Fin T)) (t : Γ) (w : Fin T → Γ)
    (hw : ∀ j ∉ J, w j = 0) (hs : ∑ j ∈ J, w j = t) : fillOut J t w = w := by
  funext j
  by_cases hj : j ∈ J
  · simp [fillOut, hj, hs]
  · simp [fillOut, hj, hw j hj]

theorem fill_unique {Γ : Type} [AddCommGroup Γ] {J : Finset (Fin T)} (hJ : J.Nonempty) (w w' : Fin T → Γ)
    (hw : ∀ j ∉ J, w j = 0) (hw' : ∀ j ∉ J, w' j = 0) (hs : ∑ j ∈ J, w j = ∑ j ∈ J, w' j)
    (ho : ∀ j ∈ J, j ≠ J.min' hJ → w j = w' j) : w = w' := by
  funext j
  by_cases hj : j ∈ J
  · by_cases hm : j = J.min' hJ
    · have h0 := Finset.min'_mem J hJ
      have hr : ∑ i ∈ J.erase (J.min' hJ), w i = ∑ i ∈ J.erase (J.min' hJ), w' i :=
        Finset.sum_congr rfl fun i hi => ho i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      rw [← Finset.add_sum_erase J w h0, ← Finset.add_sum_erase J w' h0, hr] at hs
      rw [hm]
      exact add_right_cancel hs
    · exact ho j hj hm
  · rw [hw j hj, hw' j hj]

/-! ### The honest shares add up to the target -/

theorem real_sum (v : Fin m → Fq) (lanes : Fin k → Fq)
    (hcor : ∀ (r : Fin m → Fin T → Fq) (s : Fin k), coordShare P H' (message v r) s + ∑ j, signerShare P H' r j s = lanes s)
    (r : Fin m → Fin T → Fq) :
    ∑ j ∈ univ \ Sc, (realOut P H' Hc Sc v r).2 j = target P H' Sc lanes (realOut P H' Hc Sc v r).1 := by
  funext s
  have h1 := hcor r s
  have h2 : ∑ j ∈ univ \ Sc, signerShare P H' r j s + ∑ j ∈ Sc, signerShare P H' r j s =
      ∑ j, signerShare P H' r j s := Finset.sum_sdiff (subset_univ Sc)
  have hc : coordShare P H' (fun a => if a ∈ H' then message v r a else 0) s = coordShare P H' (message v r) s :=
    Finset.sum_congr rfl fun a ha => by simp [ha]
  have hs : ∑ j ∈ Sc, signerShare P H' (fun a j => if a ∈ Hc ∨ j ∈ Sc then r a j else 0) j s =
      ∑ j ∈ Sc, signerShare P H' r j s :=
    Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun a _ => by simp [hj]
  have hl : ∑ j ∈ univ \ Sc, (if j ∈ Sc then 0 else signerShare P H' r j s) =
      ∑ j ∈ univ \ Sc, signerShare P H' r j s :=
    Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_sdiff.1 hj).2
  simp only [Finset.sum_apply, realOut, target, hc, hs, hl]
  linear_combination h1 + h2

/-! ### The two maps have the same image -/

/-- With at least `k` honest senders, the honest senders' values reach any values of one signer's shares. -/
theorem lagrange_onto (hk : k ≤ (H' \ Hc).card) (w : Fin k → Fq) :
    ∃ y : Fin m → Fq, (∀ a ∈ Hc, y a = 0) ∧ ∀ s, ∑ a ∈ H', lagrange P H' s a * y a = w s := by
  let pts : {a // a ∈ H' ∩ Hc} ⊕ Fin k → Fq := Sum.elim (fun a => P.helper a) P.lane
  have hpts : Injective pts := by
    rintro (a | s) (a' | s') h <;> simp only [pts, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (P.helper_inj h))
    · exact absurd h (P.apart _ _)
    · exact absurd h.symm (P.apart _ _)
    · rw [P.lane_inj h]
  obtain ⟨p, hp, he⟩ := exists_poly pts hpts (Sum.elim 0 w)
  have hcard : Fintype.card ({a // a ∈ H' ∩ Hc} ⊕ Fin k) ≤ H'.card := by
    have := Finset.card_sdiff_add_card_inter H' Hc
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  have hdeg : p.degree < H'.card := lt_of_lt_of_le hp (by exact_mod_cast hcard)
  have hz : ∀ s, ∀ a ∈ H', lagrange P H' s a * (if a ∈ Hc then 0 else p.eval (P.helper a)) =
      lagrange P H' s a * p.eval (P.helper a) := by
    intro s a ha
    split_ifs with h
    · have := he (Sum.inl ⟨a, Finset.mem_inter.2 ⟨ha, h⟩⟩)
      simp only [pts, Sum.elim_inl, Pi.zero_apply] at this
      rw [this]
    · rfl
  refine ⟨fun a => if a ∈ Hc then 0 else p.eval (P.helper a), fun a ha => if_pos ha, fun s => ?_⟩
  rw [Finset.sum_congr rfl (hz s), lagrange_sum P H' p hdeg s]
  simpa [pts] using he (Sum.inr s)

theorem range_eq (v : Fin m → Fq) (lanes : Fin k → Fq)
    (hcor : ∀ (r : Fin m → Fin T → Fq) (s : Fin k), coordShare P H' (message v r) s + ∑ j, signerShare P H' r j s = lanes s)
    (hk : k ≤ (H' \ Hc).card) (hS : (univ \ Sc).Nonempty) :
    Set.range (realOut P H' Hc Sc v) = Set.range (simOut P H' Hc Sc v lanes) := by
  ext o
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨(message v r, r, (realOut P H' Hc Sc v r).2), ?_⟩
    have hview : simView H' Hc Sc v (message v r) r = (realOut P H' Hc Sc v r).1 := by
      ext a
      · simp only [simView, realOut, message]
        split_ifs <;> rfl
      · rfl
    have hw : ∀ j ∉ univ \ Sc, (realOut P H' Hc Sc v r).2 j = 0 := by
      intro j hj
      simp only [Finset.mem_sdiff, mem_univ, true_and, not_not] at hj
      funext s
      simp [realOut, hj]
    simp only [simOut, hview]
    rw [fillOut_self _ _ _ hw (real_sum P H' Hc Sc v lanes hcor r)]
  · rintro ⟨⟨μ, ρ, p⟩, rfl⟩
    obtain ⟨j0, hj0⟩ : ∃ j0, j0 = (univ \ Sc).min' hS := ⟨_, rfl⟩
    have hj0S : j0 ∉ Sc := by rw [hj0]; exact (Finset.mem_sdiff.1 (Finset.min'_mem _ hS)).2
    let w : Fin T → Fin k → Fq := fun j s => p j s - ∑ a ∈ H', lagrange P H' s a * (if a ∈ Hc then ρ a j else 0)
    let y : Fin T → Fin m → Fq := fun j => Classical.choose (lagrange_onto P H' Hc hk (w j))
    have hy0 : ∀ j, ∀ a ∈ Hc, y j a = 0 := fun j => (Classical.choose_spec (lagrange_onto P H' Hc hk (w j))).1
    have hyw : ∀ j s, ∑ a ∈ H', lagrange P H' s a * y j a = w j s :=
      fun j => (Classical.choose_spec (lagrange_onto P H' Hc hk (w j))).2
    let r1 : Fin m → Fin T → Fq := fun a j => if a ∈ Hc ∨ j ∈ Sc then ρ a j else if j = j0 then 0 else y j a
    let r : Fin m → Fin T → Fq := fun a j => r1 a j + (if a ∉ Hc ∧ j = j0 then v a - μ a - ∑ j', r1 a j' else 0)
    have hvis : ∀ a j, a ∈ Hc ∨ j ∈ Sc → r a j = ρ a j := by
      intro a j h
      have hn : ¬ (a ∉ Hc ∧ j = j0) := by
        rintro ⟨ha, rfl⟩
        rcases h with h | h
        · exact ha h
        · exact hj0S h
      simp only [r, r1, if_pos h, if_neg hn, add_zero]
    have hrow : ∀ a ∉ Hc, ∑ j, r a j = v a - μ a := by
      intro a ha
      simp only [r, Finset.sum_add_distrib, ha, not_false_eq_true, true_and, Finset.sum_ite_eq', mem_univ, if_true]
      ring
    have hview : (realOut P H' Hc Sc v r).1 = simView H' Hc Sc v μ ρ := by
      ext a
      · simp only [realOut, simView, message]
        split_ifs with h1 h2
        · rw [Finset.sum_congr rfl fun j _ => hvis a j (Or.inl h2)]
        · rw [hrow a h2]
          ring
        · rfl
      · simp only [realOut, simView]
        split_ifs with h
        · exact hvis _ _ h
        · rfl
    have hshare : ∀ j ∈ univ \ Sc, j ≠ (univ \ Sc).min' hS → (realOut P H' Hc Sc v r).2 j = p j := by
      intro j hj hm
      have hjS : j ∉ Sc := (Finset.mem_sdiff.1 hj).2
      rw [← hj0] at hm
      funext s
      have e : ∀ a, r a j = (if a ∈ Hc then ρ a j else 0) + y j a := by
        intro a
        by_cases ha : a ∈ Hc
        · simp [r, r1, ha, hy0 j a ha]
        · simp [r, r1, ha, hjS, hm]
      simp only [realOut, if_neg hjS, signerShare, e, mul_add, Finset.sum_add_distrib, hyw, w]
      ring
    refine ⟨r, Prod.ext hview ?_⟩
    show (realOut P H' Hc Sc v r).2 = fillOut (univ \ Sc) (target P H' Sc lanes (simView H' Hc Sc v μ ρ)) p
    apply fill_unique hS
    · intro j hj
      simp only [Finset.mem_sdiff, mem_univ, true_and, not_not] at hj
      funext s
      simp [realOut, hj]
    · intro j hj
      exact fillOut_zero _ _ hj
    · rw [real_sum P H' Hc Sc v lanes hcor r, fillOut_sum hS, hview]
    · intro j hj hm
      rw [hshare j hj hm, fillOut_ne hS _ _ hj hm]

end Private

/-- **Private** (the claim of `GyreHelped.Handoff.Private`): the real hand-off has the law of the simulator. -/
theorem private_law : Private := by
  intro m k T n P H' Hc Sc c hn hk hS
  rw [real_eq, ideal_eq]
  exact map_unif_eq_of_range _ _ (realOut_affine P H' Hc Sc _) (simOut_affine P H' Hc Sc _ _)
    (range_eq P H' Hc Sc _ _ (fun r s => shares_sum P H' c r hn s) hk hS)
end GyreHelped.Handoff
