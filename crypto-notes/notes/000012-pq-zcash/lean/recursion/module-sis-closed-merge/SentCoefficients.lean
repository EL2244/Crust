import LaneMaskInjectivity
/-! Lemma 14 for the coefficients that are sent (each round omits its linear coefficient), and what
it gives for linear claims on the readings that are not free. -/
open Polynomial Finset
namespace LaneMaskMaps
variable {F : Type*} [Field F] {Λ : Type*} [Fintype Λ] {d l : ℕ}

/-- the d coefficients sent in a round: those of 1, X^2, .., X^d -/
def sent (d l : ℕ) : (Fin l → F[X]) →ₗ[F] (Fin l → Fin d → F) where
  toFun m i k := (m i).coeff (if (k : ℕ) = 0 then 0 else k + 1)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- a chain from 0 of polynomials of degree ≤ d whose sent coefficients vanish is zero -/
lemma sent_zero (hd : 0 < d) : ∀ (l : ℕ) (m : Fin l → F[X]) (r : Fin l → F) (f : F),
    chain l 0 m r f → (∀ i, (m i).natDegree ≤ d) → sent d l m = 0 → m = 0
  | 0, _, _, _, _, _, _ => Subsingleton.elim _ _
  | l + 1, m, r, f, h, hg, hs => by
    have e : m 0 = C ((m 0).coeff 1) * X := by
      ext k
      rw [coeff_C_mul_X]; split_ifs with h1
      · rw [h1]
      · rcases k with _ | _ | k
        · simpa [sent] using congrFun (congrFun hs 0) ⟨0, hd⟩
        · exact absurd rfl h1
        · by_cases hk : k + 1 < d
          · simpa [sent] using congrFun (congrFun hs 0) ⟨k + 1, hk⟩
          · exact coeff_eq_zero_of_natDegree_lt (by have := hg 0; omega)
    have e0 : m 0 = 0 := by
      have h1 := h.1
      rw [e] at h1 ⊢
      simp only [eval_mul, eval_C, eval_X, mul_zero, mul_one, zero_add] at h1
      rw [h1]; simp
    have h2 := h.2
    rw [e0, eval_zero] at h2
    have := sent_zero hd l _ _ _ h2 (fun i => hg i.succ) (funext fun i => congrFun hs i.succ)
    funext i
    exact Fin.cases e0 (fun i => congrFun this i) i

/-- the sum of the mask over the cube -/
def maskSum (sp : Fin d → Λ) (l : ℕ) : (Λ → Row l → F) →ₗ[F] F where
  toFun a := ∑ b : Row l, G (fun e => a (sp e)) fun j => bit (b j)
  map_add' a b := by simp [G, mle, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [G, mle, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- what the verifier is shown: the mask's sum, d coefficients a round, the lanes' values -/
noncomputable def viewSent (sp : Fin d → Λ) (oth : (Fin l → F) → (Λ → Row l → F) → Fin l → F[X])
    (γ : F) (r : Fin l → F) (a : Λ → Row l → F) : F × (Fin l → Fin d → F) × (Λ → F) :=
  ((view sp oth γ r a).1, sent d l (view sp oth γ r a).2.1, (view sp oth γ r a).2.2)

theorem fixed_r_sent (hd : 0 < d) (sp : Fin d → Λ) (a0 : Λ → Row l → F)
    (oth : (Fin l → F) → (Λ → Row l → F) → Fin l → F[X]) (r : Fin l → F) (hr : ∀ i, r i ≠ 1)
    (O : (Λ → Row l → F) →ₗ[F] (Fin l → F[X]))
    (hO : ∀ a ∈ Coset sp a0, ∀ a' ∈ Coset sp a0, oth r a - oth r a' = O (a - a'))
    (s : Finset F) (hs : ∀ γ ∈ s, ¬ Set.InjOn (viewSent sp oth γ r) (Coset sp a0)) :
    s.card ≤ d * l := by
  let K : Submodule F (Λ → Row l → F) := Ker sp r ⊓ LinearMap.ker (maskSum sp l)
  have hT : Function.Injective (((sent d l).comp (maskL sp r)).domRestrict K) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ok := mask_ok l (fun e => a.1 (sp e)) r
    have h0 : (∑ b : Row l, G (fun e => a.1 (sp e)) fun j => bit (b j)) = 0 := a.2.2
    rw [h0] at ok
    have := (injective_iff_map_eq_zero _).1 (mask_inj sp hr) ⟨a.1, a.2.1⟩
      (sent_zero hd l _ _ _ ok.1 ok.2 ha)
    have e : a.1 = 0 := congrArg (fun x : Ker sp r => x.1) this
    exact Subtype.ext e
  refine (pencil _ (((sent d l).comp O).domRestrict K) hT s fun γ hγ => ?_).trans
    ((Submodule.finrank_mono inf_le_left).trans (finrank_ker sp hr))
  have h := hs γ hγ
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨a, ha, a', ha', hv, hne⟩ := h
  simp only [viewSent, view, Prod.mk.injEq] at hv
  refine ⟨⟨a - a', ⟨fun lam row h => by simp [ha lam row h, ha' lam row h], fun lam => ?_⟩, ?_⟩,
    fun h => hne (sub_eq_zero.1 (congrArg Subtype.val h)), ?_⟩
  · have := sub_eq_zero.2 (congrFun hv.2.2 lam)
    simpa [mle, sub_mul, Finset.sum_sub_distrib] using this
  · exact (map_sub (maskSum sp l) a a').trans (sub_eq_zero.2 hv.1)
  · simp only [LinearMap.domRestrict_apply, LinearMap.comp_apply, map_sub (maskL sp r)]
    rw [← hO a ha a' ha', ← map_smul, ← map_add]
    have h2 : sent d l (oth r a + γ • maskL sp r a) = sent d l (oth r a' + γ • maskL sp r a') := hv.2.1
    rw [← sub_eq_zero, ← map_sub] at h2
    rw [← h2, smul_sub]; congr 1; abel

open Classical in
lemma count_sent [Fintype F] (hd : 0 < d) (sp : Fin d → Λ) (a0 : Λ → Row l → F)
    (oth : (Fin l → F) → (Λ → Row l → F) → Fin l → F[X])
    (O : (Fin l → F) → (Λ → Row l → F) →ₗ[F] (Fin l → F[X]))
    (hO : ∀ r, ∀ a ∈ Coset sp a0, ∀ a' ∈ Coset sp a0, oth r a - oth r a' = O r (a - a')) :
    (univ.filter fun p : F × (Fin l → F) =>
      ¬ Set.InjOn (viewSent sp oth p.1 p.2) (Coset sp a0)).card ≤ (d * l + l) * Fintype.card F ^ l := by
  set B := univ.filter fun p : F × (Fin l → F) =>
      ¬ Set.InjOn (viewSent sp oth p.1 p.2) (Coset sp a0)
  rw [← Finset.card_filter_add_card_filter_not (s := B) (fun p => ∀ i, p.2 i ≠ 1), add_mul]
  refine add_le_add ?_ ?_
  · have : Fintype.card F ^ l = (univ : Finset (Fin l → F)).card := by simp
    rw [this]
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd) (by simp) _ fun r _ => ?_
    set S := (B.filter fun p => ∀ i, p.2 i ≠ 1).filter fun p => p.2 = r with hS
    rcases S.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · simp [h]
    have hr : ∀ i, r i ≠ 1 := by
      simp only [hS, mem_filter] at hp
      rw [← hp.2]; exact hp.1.2
    rw [← Finset.card_image_of_injOn (f := Prod.fst)]
    · refine fixed_r_sent hd sp a0 oth r hr (O r) (hO r) _ fun γ hγ => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
      simp only [hS, B, mem_filter] at hp
      rw [← hp.2]; exact hp.1.1.2
    · intro p hp q hq h
      simp only [hS, coe_filter, Set.mem_setOf_eq] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
  · calc _ ≤ (univ.biUnion fun i : Fin l =>
            univ.filter fun p : F × (Fin l → F) => p.2 i = 1).card := by
          refine card_le_card fun p hp => ?_
          have := (mem_filter.1 hp).2
          push Not at this
          simpa using this
      _ ≤ ∑ _i : Fin l, Fintype.card F ^ l :=
          card_biUnion_le.trans (sum_le_sum fun i _ => card_one i)
      _ = _ := by simp

/-- Lemma 14. O r is the linear part of the other claims' messages. One set of at most (d.l + l)|F|^l pairs
(gamma, r) holds the exceptions for every table a0 of fixed readings and every affine part. -/
theorem readings_injective [Fintype F] (hd : 0 < d) (sp : Fin d → Λ)
    (O : (Fin l → F) → (Λ → Row l → F) →ₗ[F] (Fin l → F[X])) :
    ∃ Bad : Finset (F × (Fin l → F)), Bad.card ≤ (d * l + l) * Fintype.card F ^ l ∧
      ∀ (a0 : Λ → Row l → F) (oth : (Fin l → F) → (Λ → Row l → F) → Fin l → F[X]),
        (∀ r, ∀ a ∈ Coset sp a0, ∀ a' ∈ Coset sp a0, oth r a - oth r a' = O r (a - a')) →
        ∀ γ r, (γ, r) ∉ Bad → Set.InjOn (viewSent sp oth γ r) (Coset sp a0) := by
  classical
  refine ⟨_, count_sent hd sp 0 (fun r a => O r a) O (fun r a _ a' _ => (map_sub _ _ _).symm),
    fun a0 oth hO γ r hp a ha a' ha' hv => ?_⟩
  have h : Set.InjOn (viewSent sp (fun r a => O r a) γ r) (Coset sp 0) := by simpa using hp
  have v : ∀ oth a, viewSent sp oth γ r a =
      (maskSum sp l a, sent d l (oth r a + γ • maskL sp r a), fun lam => mle (a lam) r) := fun _ _ => rfl
  simp only [v, Prod.mk.injEq] at hv
  refine sub_eq_zero.1 (h (fun lam row hf => by simp [ha lam row hf, ha' lam row hf]) (fun _ _ _ => rfl) ?_)
  simp only [v, Prod.mk.injEq, map_zero, smul_zero, add_zero]
  refine ⟨by rw [map_sub, hv.1, sub_self], ?_, funext fun lam => ?_⟩
  · rw [← hO r a ha a' ha', ← sub_eq_zero.2 hv.2.1, ← map_sub, map_sub (maskL sp r), smul_sub]
    congr 1; abel
  · have := sub_eq_zero.2 (congrFun hv.2.2 lam)
    simpa [mle, sub_mul, Finset.sum_sub_distrib] using this

/-- the summand of linear claims with a table of weights ω -/
def H {R : Type*} [CommRing R] (ω a : Λ → Row l → R) (x : Fin l → R) : R :=
  ∑ lam, mle (ω lam) x * mle (a lam) x

lemma H_cons {R : Type*} [CommRing R] (ω a : Λ → Row (l + 1) → R) (x0 : R) (x : Fin l → R) :
    H ω a (Fin.cons x0 x) =
      H (fun e b => (1 - x0) * ω e (Fin.cons false b) + x0 * ω e (Fin.cons true b))
        (fun e b => (1 - x0) * a e (Fin.cons false b) + x0 * a e (Fin.cons true b)) x := by
  simp only [H, mle_cons]

lemma claim_ok : ∀ (l : ℕ) (ω a : Λ → Row l → F) (r : Fin l → F),
    chain l (∑ b, ∑ lam, ω lam b * a lam b)
      (msg l (H (fun e row => C (ω e row)) fun e row => C (a e row)) r) r (H ω a r) ∧
    ∀ i, (msg l (H (fun e row => C (ω e row)) fun e row => C (a e row)) r i).natDegree ≤ 2
  | 0, ω, a, r => ⟨by simp [chain, H, mle], fun i => i.elim0⟩
  | l + 1, ω, a, r => by
    have ih := claim_ok l (fun e b => (1 - r 0) * ω e (Fin.cons false b) + r 0 * ω e (Fin.cons true b))
      (fun e b => (1 - r 0) * a e (Fin.cons false b) + r 0 * a e (Fin.cons true b)) (Fin.tail r)
    have ht : (fun x => H (fun e row => C (ω e row)) (fun e row => C (a e row)) (Fin.cons (C (r 0)) x)) =
        H (fun e b => C ((1 - r 0) * ω e (Fin.cons false b) + r 0 * ω e (Fin.cons true b)))
          fun e b => C ((1 - r 0) * a e (Fin.cons false b) + r 0 * a e (Fin.cons true b)) := by
      funext x; rw [H_cons]; simp
    have h0 : msg (l + 1) (H (fun e row => C (ω e row)) fun e row => C (a e row)) r 0 =
        ∑ b : Row l, ∑ e, ((1 - X) * C (ω e (Fin.cons false b)) + X * C (ω e (Fin.cons true b))) *
          ((1 - X) * C (a e (Fin.cons false b)) + X * C (a e (Fin.cons true b))) := by
      simp only [msg, Fin.cons_zero, H_cons]
      simp only [H, mle_bit]
    refine ⟨⟨?_, ?_⟩, fun i => Fin.cases ?_ (fun i => ?_) i⟩
    · rw [h0, ← (Fin.consEquiv (fun _ : Fin (l + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, add_comm]
      simp [eval_finset_sum, Fin.consEquiv]
    · rw [h0]
      have e := H_cons ω a (r 0) (Fin.tail r)
      rw [Fin.cons_self_tail] at e
      rw [e]
      simp only [msg, Fin.tail_cons, ht]
      convert ih.1 using 1
      simp [eval_finset_sum, mul_comm (r 0)]
    · rw [h0]
      refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
      compute_degree
    · simp only [msg, Fin.cons_succ, ht]
      exact ih.2 i

/-- Let the other claims be linear, with weights ω that vanish on the free readings. Outside one set of
exceptions, and for gamma ≠ 0, the free readings are in bijection with the transcripts that pass the checks.
That set of transcripts depends on the fixed readings a0 only through the claimed sum. -/
theorem mask_hides [Fintype F] (hd : 2 ≤ d) (sp : Fin d → Λ) (hsp : Function.Injective sp)
    (ω : Λ → Row l → F) (hω : ∀ lam row, Free sp lam row → ω lam row = 0) :
    ∃ Bad : Finset (F × (Fin l → F)), Bad.card ≤ (d * l + l) * Fintype.card F ^ l ∧
      ∀ (a0 : Λ → Row l → F) γ r, (γ, r) ∉ Bad → γ ≠ 0 →
        Set.BijOn (view sp (fun r a => msg l (H (fun e row => C (ω e row)) fun e row => C (a e row)) r) γ r)
          (Coset sp a0)
          (Chk sp (∑ b, ∑ lam, ω lam b * a0 lam b) (fun v => ∑ lam, mle (ω lam) r * v lam) γ r) := by
  obtain ⟨Bad, h1, h2⟩ := readings_injective (F := F) (l := l) (by omega : 0 < d) sp
    (laneL fun lam => mle fun row => C (ω lam row))
  refine ⟨Bad, h1, fun a0 γ r hp hγ => onto sp hsp a0 _ _ _ γ hγ r
    (fun a _ i => ((claim_ok l ω a r).2 i).trans hd) (fun a ha => ?_) fun a ha a' ha' e => ?_⟩
  · have e : ∀ b lam, ω lam b * a0 lam b = ω lam b * a lam b := fun b lam => by
      by_cases hf : Free sp lam b
      · simp [hω lam b hf]
      · rw [ha lam b hf]
    simp only [e]
    exact (claim_ok l ω a r).1
  · refine h2 a0 _ (fun r a _ a' _ => (map_sub (laneL (fun lam => mle fun row => C (ω lam row)) r) a a').symm)
      γ r hp ha ha' ?_
    exact congrArg (fun v : F × (Fin l → F[X]) × (Λ → F) => (v.1, sent d l v.2.1, v.2.2)) e

/-- the challenge γ = 0 is a real exception: with no other claims the messages show nothing,
and one lane has two free readings but one value -/
theorem gamma_zero_not_injective (r : Fin 2 → F) :
    ¬ Set.InjOn (view (d := 1) (Λ := Unit) (fun _ => ()) (fun _ _ => 0) 0 r) (Coset (fun _ : Fin 1 => ()) 0) := by
  intro h
  have key : Function.Injective fun x : Fin 3 → F =>
      (![x 0 + x 1 + x 2, x 0 * ((1 - r 0) * (1 - r 1)) + x 1 * (r 0 * (1 - r 1)) + x 2 * ((1 - r 0) * r 1)] :
        Fin 2 → F) := by
    intro x y e
    let t : (Fin 3 → F) → Unit → Row 2 → F := fun x _ b =>
      if b 0 then (if b 1 then 0 else x 1) else if b 1 then x 2 else x 0
    have hc : ∀ x, t x ∈ Coset (fun _ : Fin 1 => ()) (0 : Unit → Row 2 → F) := fun x lam row hf => by
      have : row 0 = true ∧ row 1 = true := by
        by_contra hn
        apply hf
        rcases h0 : row 0 <;> rcases h1 : row 1
        · left; funext j; fin_cases j <;> assumption
        · right; refine ⟨⟨0, rfl⟩, 1, funext fun j => ?_⟩; fin_cases j <;> simp [h0, h1]
        · right; refine ⟨⟨0, rfl⟩, 0, funext fun j => ?_⟩; fin_cases j <;> simp [h0, h1]
        · exact absurd ⟨h0, h1⟩ hn
      simp [t, this]
    have su : ∀ g : Row 2 → F, ∑ b, g b = g ![false, false] + g ![true, false] + g ![false, true]
        + g ![true, true] := fun g => by
      rw [← (finTwoArrowEquiv Bool).symm.sum_comp]
      simp [Fintype.sum_prod_type, finTwoArrowEquiv]; ring
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have := h (hc x) (hc y) (by
      simp only [view, G, Fin.sum_univ_one, Fin.val_zero, pow_zero, prod_const_one, one_mul, mle_bit,
        zero_smul, Prod.mk.injEq, true_and]
      refine ⟨?_, funext fun _ => ?_⟩
      · rw [su, su]; simpa [t] using e0
      · unfold mle; rw [su, su]; simpa [t] using e1)
    funext i; fin_cases i
    · simpa [t] using congrFun (congrFun this ()) ![false, false]
    · simpa [t] using congrFun (congrFun this ()) ![true, false]
    · simpa [t] using congrFun (congrFun this ()) ![false, true]
  let φ : (Fin 3 → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun x => ![x 0 + x 1 + x 2,
        x 0 * ((1 - r 0) * (1 - r 1)) + x 1 * (r 0 * (1 - r 1)) + x 2 * ((1 - r 0) * r 1)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  have := LinearMap.finrank_le_finrank_of_injective (f := φ) key
  simp at this
end LaneMaskMaps
#print axioms LaneMaskMaps.readings_injective
#print axioms LaneMaskMaps.mask_hides
#print axioms LaneMaskMaps.gamma_zero_not_injective
