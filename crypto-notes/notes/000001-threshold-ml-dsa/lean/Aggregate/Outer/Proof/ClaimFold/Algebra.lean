import Aggregate.Outer.Statement.ClaimFold

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.ClaimFold

section Helpers

variable {E : Type} [Field E] {ι : Type}

theorem ncard_le_natDegree {p : E[X]} (hp : p ≠ 0) {S : Set E} (hS : ∀ x ∈ S, p.eval x = 0) :
    S.ncard ≤ p.natDegree := by
  have hsub : S ⊆ ↑p.roots.toFinset := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hS x hx
  calc S.ncard ≤ (↑p.roots.toFinset : Set E).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = p.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

def PolyIn (k : ι) (d : ℕ) (F : (ι → E) → E) : Prop :=
  ∀ x : ι → E, ∃ p : E[X], p.natDegree ≤ d ∧ ∀ t, F (Function.update x k t) = p.eval t

theorem PolyIn.mul {k : ι} {d e : ℕ} {F G : (ι → E) → E} (hF : PolyIn k d F)
    (hG : PolyIn k e G) : PolyIn k (d + e) fun y => F y * G y := by
  intro x
  obtain ⟨p, hp, hpe⟩ := hF x
  obtain ⟨q, hq, hqe⟩ := hG x
  exact ⟨p * q, Polynomial.natDegree_mul_le.trans (add_le_add hp hq), fun t => by
    simp only [hpe, hqe, Polynomial.eval_mul]⟩

theorem PolyIn.const_mul {k : ι} {d : ℕ} {F : (ι → E) → E} (c : E) (hF : PolyIn k d F) :
    PolyIn k d fun y => c * F y := by
  intro x
  obtain ⟨p, hp, hpe⟩ := hF x
  exact ⟨C c * p, (Polynomial.natDegree_C_mul_le _ _).trans hp, fun t => by
    simp only [hpe, Polynomial.eval_mul, Polynomial.eval_C]⟩

theorem polyIn_sum {k : ι} {d : ℕ} {α : Type} (s : Finset α) {F : α → (ι → E) → E}
    (hF : ∀ a, PolyIn k d (F a)) : PolyIn k d fun y => ∑ a ∈ s, F a y := by
  intro x
  choose p hp hpe using fun a => hF a x
  exact ⟨∑ a ∈ s, p a, Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => hp a, fun t => by
    simp only [hpe, Polynomial.eval_finsetSum]⟩

theorem eqOn_comm (S : Finset ι) (a b : ι → E) : eqOn S a b = eqOn S b a :=
  Finset.prod_congr rfl fun k _ => by ring

theorem polyIn_eqOn (S : Finset ι) (a : ι → E) (k : ι) : PolyIn k 1 fun y => eqOn S a y := by
  intro x
  by_cases hk : k ∈ S
  · refine ⟨C (∏ k' ∈ S.erase k, (1 + a k' + x k')) * (C (1 + a k) + X), ?_, fun t => ?_⟩
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ Polynomial.natDegree_X_le)
      rw [Polynomial.natDegree_C]
      exact Nat.zero_le _
    · have hrest : ∏ k' ∈ S.erase k, (1 + a k' + Function.update x k t k') =
          ∏ k' ∈ S.erase k, (1 + a k' + x k') :=
        Finset.prod_congr rfl fun k' hk' => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]
      simp only [eqOn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [← Finset.mul_prod_erase S _ hk, hrest, Function.update_self, mul_comm]
  · refine ⟨C (eqOn S a x), by simp, fun t => ?_⟩
    simp only [eqOn, Polynomial.eval_C]
    refine Finset.prod_congr rfl fun k' hk' => ?_
    rw [Function.update_of_ne fun h : k' = k => hk (h ▸ hk')]

theorem polyIn_weight {J : ℕ} (S : Finset ι) (γ : E) (P : Fin J → ι → E) (k : ι) :
    PolyIn k 1 (weight S γ P) :=
  polyIn_sum univ fun j => (polyIn_eqOn S (P j) k).const_mul (γ ^ (j : ℕ))

theorem polyIn_extension [Fintype ι] (f : (ι → Bool) → E) (k : ι) : PolyIn k 1 (extension f) := by
  have h : extension f = fun x => ∑ y : ι → Bool, f y * eqOn univ (fun k => bit (y k)) x := by
    funext x
    exact Finset.sum_congr rfl fun y _ => by rw [eqOn_comm]
  rw [h]
  exact polyIn_sum univ fun y => (polyIn_eqOn univ _ k).const_mul (f y)

theorem polyIn_cubeSum {k : ι} {d : ℕ} {F : (ι → E) → E} (hF : PolyIn k d F) :
    ∀ ks : List ι, PolyIn k d (cubeSum F ks)
  | [] => hF
  | k' :: ks => by
    intro x
    by_cases hk : k' = k
    · subst hk
      refine ⟨C (cubeSum F ks (Function.update x k' 0) + cubeSum F ks (Function.update x k' 1)),
        by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun t => ?_⟩
      simp only [cubeSum, Function.update_idem, Polynomial.eval_C]
    · obtain ⟨p0, hp0, he0⟩ := polyIn_cubeSum hF ks (Function.update x k' 0)
      obtain ⟨p1, hp1, he1⟩ := polyIn_cubeSum hF ks (Function.update x k' 1)
      refine ⟨p0 + p1, (Polynomial.natDegree_add_le _ _).trans (max_le hp0 hp1), fun t => ?_⟩
      simp only [cubeSum, Polynomial.eval_add]
      have hc : ∀ b : E, Function.update (Function.update x k t) k' b =
          Function.update (Function.update x k' b) k t := fun b =>
        Function.update_comm (β := fun _ => E) (Ne.symm hk) t b x
      rw [hc, hc, he0, he1]

theorem exists_round_poly [Fintype ι] {J : ℕ} (S : Finset ι) (f : (ι → Bool) → E) (γ : E)
    (P : Fin J → ι → E) (k : ι) (ks : List ι) (Q : ι → E) :
    ∃ p : E[X], p.natDegree ≤ 2 ∧ (∀ r, truth S f γ P ks (Function.update Q k r) = p.eval r) ∧
      truth S f γ P (k :: ks) Q = p.eval 0 + p.eval 1 := by
  obtain ⟨p, hp, hpe⟩ :=
    polyIn_cubeSum ((polyIn_weight S γ P k).mul (polyIn_extension f k)) ks Q
  refine ⟨p, hp, hpe, ?_⟩
  rw [← hpe 0, ← hpe 1]
  rfl

theorem cubeSum_congr {F G : (ι → E) → E} : ∀ (ks : List ι) (x : ι → E),
    (∀ y : ι → E, (∀ k, k ∉ ks → y k = x k) → F y = G y) → cubeSum F ks x = cubeSum G ks x
  | [], x, h => h x fun _ _ => rfl
  | k :: ks, x, h => by
    have step : ∀ b : E, cubeSum F ks (Function.update x k b) =
        cubeSum G ks (Function.update x k b) := fun b =>
      cubeSum_congr ks _ fun y hy => h y fun k' hk' => by
        rw [List.mem_cons, not_or] at hk'
        rw [hy k' hk'.2, Function.update_of_ne hk'.1]
    simp only [cubeSum, step]

theorem cubeSum_const_mul (c : E) (F : (ι → E) → E) : ∀ (ks : List ι) (x : ι → E),
    cubeSum (fun y => c * F y) ks x = c * cubeSum F ks x
  | [], _ => rfl
  | k :: ks, x => by simp only [cubeSum, cubeSum_const_mul c F ks, mul_add]

theorem cubeSum_sum {α : Type} (s : Finset α) (F : α → (ι → E) → E) :
    ∀ (ks : List ι) (x : ι → E),
      cubeSum (fun y => ∑ a ∈ s, F a y) ks x = ∑ a ∈ s, cubeSum (F a) ks x
  | [], _ => rfl
  | k :: ks, x => by simp only [cubeSum, cubeSum_sum s F ks, Finset.sum_add_distrib]

theorem PolyIn.interp [CharP E 2] {k : ι} {F : (ι → E) → E} (hF : PolyIn k 1 F) (x : ι → E)
    (t : E) : F (Function.update x k t) =
      (1 + t) * F (Function.update x k 0) + t * F (Function.update x k 1) := by
  obtain ⟨p, hp, hpe⟩ := hF x
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hev : ∀ r, p.eval r = p.coeff 0 + p.coeff 1 * r := fun r => by
    rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hpe, hpe, hpe, hev, hev, hev]
  linear_combination (-(t * p.coeff 0)) * h2

theorem cubeSum_eq_mul [CharP E 2] {G : (ι → E) → E} (hG : ∀ k, PolyIn k 1 G) (p : ι → E) :
    ∀ (ks : List ι), ks.Nodup → ∀ x : ι → E,
      cubeSum (fun y => eqOn ks.toFinset p y * G y) ks x =
        G fun k => if k ∈ ks then p k else x k
  | [], _, x => by simp [cubeSum, eqOn]
  | k :: ks, hnd, x => by
    obtain ⟨hk, hnd'⟩ := List.nodup_cons.1 hnd
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have step : ∀ b : E,
        cubeSum (fun y => eqOn (k :: ks).toFinset p y * G y) ks (Function.update x k b) =
          (1 + p k + b) * G (Function.update (fun k' => if k' ∈ ks then p k' else x k') k b) := by
      intro b
      have hpt : (fun k' => if k' ∈ ks then p k' else Function.update x k b k') =
          Function.update (fun k' => if k' ∈ ks then p k' else x k') k b := by
        funext k'
        by_cases hk' : k' = k
        · subst hk'
          simp [hk]
        · simp [Function.update_of_ne hk']
      rw [← hpt, ← cubeSum_eq_mul hG p ks hnd' (Function.update x k b), ← cubeSum_const_mul]
      refine cubeSum_congr ks _ fun y hy => ?_
      have hyk : y k = b := by rw [hy k hk, Function.update_self]
      unfold eqOn
      rw [List.toFinset_cons, Finset.prod_insert (by simpa using hk), hyk, mul_assoc]
    have hpt : (fun k' => if k' ∈ k :: ks then p k' else x k') =
        Function.update (fun k' => if k' ∈ ks then p k' else x k') k (p k) := by
      funext k'
      by_cases hk' : k' = k
      · subst hk'
        simp
      · simp [hk']
    simp only [cubeSum]
    rw [step 0, step 1, hpt, (hG k).interp _ (p k)]
    linear_combination (G (Function.update (fun k' => if k' ∈ ks then p k' else x k') k 1)) * h2

theorem fill_of_some {R : Type} {fix : ι → Option Bool} (c : Bool → R) (x : Free fix → R) {k : ι}
    {b : Bool} (hb : fix k = some b) : fill fix c x k = c b := by
  simp [fill, hb]

theorem fill_free {R : Type} {fix : ι → Option Bool} (c : Bool → R) (x : Free fix → R)
    (k : Free fix) : fill fix c x k.1 = x k := by
  simp [fill, k.2]

theorem held_fill (fix : ι → Option Bool) (x : Free fix → E) : Held fix (fill fix bit x) :=
  fun _ _ hb => fill_of_some bit x hb

end Helpers

theorem many_gamma : GammaStmt := by
  intro E _ _ ι _ J f P v hj
  obtain ⟨j₀, hj₀⟩ := hj
  let p : E[X] := ∑ j : Fin J, C (v j - extension f (P j)) * X ^ (j : ℕ)
  have hcoef : p.coeff j₀ = v j₀ - extension f (P j₀) := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j₀]
    · rw [if_pos rfl]
    · intro b _ hb
      exact if_neg fun h => hb (Fin.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hp : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero, eq_comm, sub_eq_zero] at hcoef
    exact hj₀ hcoef.symm
  have hdeg : p.natDegree ≤ J - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := j.isLt
    omega
  refine (ncard_le_natDegree hp fun γ hγ => ?_).trans hdeg
  have hγ' : ∑ j : Fin J, γ ^ (j : ℕ) * v j = ∑ j : Fin J, γ ^ (j : ℕ) * extension f (P j) := hγ
  simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hγ'
  exact (Finset.sum_congr rfl fun j _ => by ring).trans hγ'

theorem many_cube : CubeStmt := by
  intro E _ _ ι _ J f S fix ord P γ hshape hheld
  obtain ⟨hnd, hord, hS⟩ := hshape
  have hsome : ∀ k, k ∉ ord → ∃ b, fix k = some b := fun k hk =>
    Option.ne_none_iff_exists'.1 fun h => hk ((hord k).2 h)
  have hfun : (fun y => weight S γ P y * extension f y) =
      fun y => ∑ j : Fin J, γ ^ (j : ℕ) * (eqOn S (P j) y * extension f y) := by
    funext y
    simp only [weight, batch, Finset.sum_mul, mul_assoc]
  rw [truth, hfun, cubeSum_sum, batch]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cubeSum_const_mul]
  congr 1
  have hpt : (fun k => if k ∈ ord then P j k else fill fix bit (fun _ => (0 : E)) k) = P j := by
    funext k
    split_ifs with hk
    · rfl
    · obtain ⟨b, hb⟩ := hsome k hk
      rw [fill_of_some bit _ hb, hheld j k b hb]
  have hcube := cubeSum_eq_mul (polyIn_extension f) (P j) ord hnd (fill fix bit fun _ => 0)
  rw [hpt] at hcube
  rw [← hcube]
  refine cubeSum_congr ord _ fun y hy => ?_
  congr 1
  refine Finset.prod_subset (fun k hk => hS k ((hord k).1 (List.mem_toFinset.1 hk))) ?_
  intro k _ hk
  have hk' : k ∉ ord := fun h => hk (List.mem_toFinset.2 h)
  obtain ⟨b, hb⟩ := hsome k hk'
  rw [hy k hk', fill_of_some bit _ hb, hheld j k b hb, add_assoc, CharTwo.add_self_eq_zero,
    add_zero]

theorem many_round : RoundStmt := by
  intro E _ _ _ ι _ J f S γ P k ks Q claim c0 c2 hne
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  obtain ⟨p, hpd, hpe, hsum⟩ := exists_round_poly S f γ P k ks Q
  let h : E[X] := C c0 + C (claim + c2) * X ^ 1 + C c2 * X ^ 2
  have hh : ∀ r, h.eval r = nextClaim claim c0 c2 r := fun r => by
    simp only [h, nextClaim, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hD : h - p ≠ 0 := by
    intro h0
    apply hne
    rw [hsum, ← sub_eq_zero.1 h0, hh, hh, nextClaim, nextClaim]
    linear_combination (-(c0 + c2)) * h2
  have hdeg : (h - p).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hpd)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]
        exact Nat.zero_le _
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
    · exact Polynomial.natDegree_C_mul_X_pow_le _ _
  refine (ncard_le_natDegree hD fun r hr => ?_).trans hdeg
  rw [Polynomial.eval_sub, hh, ← hpe r, sub_eq_zero]
  exact hr

theorem many_last : LastStmt := by
  intro E _ ι _ J f S γ P Q claim v hne hchk hold
  have hv : extension f Q = v := hold
  apply hne
  change claim = weight S γ P Q * extension f Q
  rw [← hchk, hv, mul_comm]

theorem sum_reindex {E α β : Type} [AddCommMonoid E] {_ : Fintype α} {_ : Fintype β} (e : α → β)
    (he : Function.Injective e) {f : α → E} {g : β → E} (hoff : ∀ i ∉ Set.range e, g i = 0)
    (hon : ∀ i, f i = g (e i)) : ∑ i, f i = ∑ j, g j :=
  Fintype.sum_of_injective e he f g hoff hon

section Apart

variable {E : Type} [Field E] [CharP E 2] {ι : Type} [Fintype ι] (fix : ι → Option Bool)
  [Fintype (Free fix)]

theorem eqOn_apart (a b : ι → E) (ha : Held fix a) (hb : Held fix b) :
    eqOn univ a b = eqOn univ (fun k : Free fix => a k) fun k => b k := by
  unfold eqOn
  symm
  refine Fintype.prod_of_injective (Subtype.val : Free fix → ι) Subtype.val_injective _ _ ?_
    fun _ => rfl
  intro k hk
  have hne : fix k ≠ none := fun h => hk ⟨⟨k, h⟩, rfl⟩
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
  rw [ha k c hc, hb k c hc, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem extension_apart (f : (ι → Bool) → E) (x : ι → E) (hx : Held fix x) :
    extension f x = extension (subcube fix f) fun k : Free fix => x k := by
  unfold extension
  symm
  refine sum_reindex (fill fix (id : Bool → Bool)) ?_ ?_ ?_
  · intro y₁ y₂ h
    funext k
    rw [← fill_free id y₁ k, ← fill_free id y₂ k, h]
  · intro y hy
    have hoff : ∃ k b, fix k = some b ∧ y k ≠ b := by
      by_contra hcon
      refine hy ⟨fun k => y k.1, funext fun k => ?_⟩
      by_cases hk : fix k = none
      · exact fill_free id (fun k : Free fix => y k.1) ⟨k, hk⟩
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hk
        rw [fill_of_some id _ hb]
        by_contra hne
        exact hcon ⟨k, b, hb, fun h => hne h.symm⟩
    obtain ⟨k, b, hb, hyk⟩ := hoff
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
    have h11 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [hx k b hb]
    cases b <;> cases hy' : y k <;> simp_all [bit]
  · intro y
    have hheld : Held fix fun k => (bit (fill fix id y k) : E) := fun k b hb =>
      congrArg bit (fill_of_some id y hb)
    rw [eqOn_apart fix x _ hx hheld]
    simp only [subcube, fill_free]

omit [CharP E 2] [Fintype ι] [Fintype (Free fix)] in
theorem update_fill [inst : DecidableEq (Free fix)] (Q : Free fix → E) (k : Free fix) (r : E) :
    Function.update (fill fix bit Q) k.1 r = fill fix bit (Function.update Q k r) := by
  funext k'
  by_cases h : k' = k.1
  · subst h
    rw [Function.update_self, fill_free, Function.update_self]
  · rw [Function.update_of_ne h]
    by_cases hk : fix k' = none
    · have hne : (⟨k', hk⟩ : Free fix) ≠ k := fun he => h (congrArg Subtype.val he)
      rw [fill_free bit Q ⟨k', hk⟩, fill_free bit _ ⟨k', hk⟩, Function.update_of_ne hne]
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hk
      rw [fill_of_some bit _ hb, fill_of_some bit _ hb]

theorem rounds_apart [Fintype E] {J : ℕ} (P : Fin J → ι → E) (hP : ∀ j, Held fix (P j)) (γ : E) :
    ∀ (ks : List (Free fix)) (Q : Free fix → E) (claim : E),
      rounds univ γ P (ks.map Subtype.val) (fill fix bit Q) claim =
        (rounds univ γ (fun j (k : Free fix) => P j k) ks Q claim).map
          fun o => (fill fix bit o.1, o.2)
  | [], Q, claim => by
    have hw : weight univ γ P (fill fix bit Q) =
        weight univ γ (fun j (k : Free fix) => P j k) Q := by
      unfold weight
      congr 1
      funext j
      rw [eqOn_apart fix (P j) _ (hP j) (held_fill fix Q)]
      simp only [fill_free]
    simp only [List.map_nil, rounds, Prot.map, Prot.bind, hw]
    congr 1
    funext v
    unfold Prot.check
    split_ifs <;> rfl
  | k :: ks, Q, claim => by
    simp only [List.map_cons, rounds, chalE, Prot.map, Prot.bind]
    congr 1
    funext c
    congr 1
    funext r
    rw [update_fill fix (inst := fun a b => Classical.propDecidable (a = b)) Q k r,
      rounds_apart P hP γ ks]
    rfl

end Apart

theorem many_apart : ApartStmt := by
  intro E _ _ _ ι _ fix
  refine ⟨extension_apart fix, eqOn_apart fix, fun J ord P v hP => ?_⟩
  have h0 : fill (fun _ : Free fix => (none : Option Bool)) bit (fun _ => (0 : E)) =
      fun _ => 0 := by
    funext k
    simp [fill]
  simp only [foldTree, chalE, Prot.map, Prot.bind]
  congr 1
  funext γ
  unfold afterGamma
  rw [h0]
  exact rounds_apart fix P hP γ ord (fun _ => 0) _

end Aggregate.Iop.ClaimFold
