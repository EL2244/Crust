import Mathlib
set_option linter.deprecated false
open Polynomial Finset
namespace LaneMaskMaps

abbrev Row (l : ℕ) := Fin l → Bool

section defs
variable {R : Type*} [CommRing R]
def bit (b : Bool) : R := if b then 1 else 0
/-- multilinear extension of a table on the cube -/
def mle {l : ℕ} (f : Row l → R) (x : Fin l → R) : R :=
  ∑ row, f row * ∏ j, if row j then x j else 1 - x j
/-- the mask term sum_e prod_i (1-X_i)^e a_e~(X) -/
def G {d l : ℕ} (a : Fin d → Row l → R) (x : Fin l → R) : R :=
  ∑ e, (∏ i, (1 - x i) ^ e.val) * mle (a e) x

lemma mle_cons {l : ℕ} (f : Row (l + 1) → R) (x0 : R) (x : Fin l → R) :
    mle f (Fin.cons x0 x) =
      mle (fun b => (1 - x0) * f (Fin.cons false b) + x0 * f (Fin.cons true b)) x := by
  unfold mle
  rw [← (Fin.consEquiv (fun _ : Fin (l + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ c : Bool, (Fin.consEquiv (fun _ : Fin (l + 1) => Bool)) (c, b) = Fin.cons c b :=
    fun _ => rfl
  simp only [e, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp
  ring

lemma mle_bit {l : ℕ} (f : Row l → R) (b : Row l) : mle f (fun j => bit (b j)) = f b := by
  unfold mle
  rw [Finset.sum_eq_single b]
  · rw [Finset.prod_eq_one, mul_one]
    intro j _; cases h : b j <;> simp [bit, h]
  · intro c _ hc
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    rw [Finset.prod_eq_zero (mem_univ j), mul_zero]
    cases h : b j <;> cases h' : c j <;> simp_all [bit]
  · simp

lemma mle_smul {l : ℕ} (c : R) (f : Row l → R) (x : Fin l → R) :
    mle (fun b => c * f b) x = c * mle f x := by
  simp [mle, Finset.mul_sum, mul_assoc]

lemma G_cons {d l : ℕ} (a : Fin d → Row (l + 1) → R) (x0 : R) (x : Fin l → R) :
    G a (Fin.cons x0 x) = G (fun e b => (1 - x0) ^ e.val *
      ((1 - x0) * a e (Fin.cons false b) + x0 * a e (Fin.cons true b))) x := by
  unfold G
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mle_cons, mle_smul, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring
end defs

variable {F : Type*} [Field F]

/-- sumcheck round messages of g (given by its evaluation in F[X]) at coins r:
round i sends sum_b g(r_<i, X, b) -/
noncomputable def msg : ∀ l : ℕ, ((Fin l → F[X]) → F[X]) → (Fin l → F) → Fin l → F[X]
  | 0, _, _ => Fin.elim0
  | l + 1, g, r => Fin.cons (∑ b : Row l, g (Fin.cons X fun j => bit (b j)))
      (msg l (fun x => g (Fin.cons (C (r 0)) x)) (Fin.tail r))

/-- row 0 or a unit row -/
def AtMostOneTrue {l : ℕ} (row : Row l) : Prop := ∀ i j, row i = true → row j = true → i = j

lemma atMostOneTrue_cons_false {l : ℕ} {b : Row l} (h : AtMostOneTrue (Fin.cons false b : Row (l + 1))) : AtMostOneTrue b :=
  fun i j hi hj => Fin.succ_injective _ (h i.succ j.succ (by simpa using hi) (by simpa using hj))

lemma atMostOneTrue_cons_true {l : ℕ} {b : Row l} (h : AtMostOneTrue (Fin.cons true b : Row (l + 1))) :
    b = fun _ => false := by
  funext j
  by_contra hj
  exact (Fin.succ_ne_zero j) (h j.succ 0 (by simpa using hj) (by simp))

lemma indep {d : ℕ} (β : Fin d → F) (h : ∑ e, (1 - X : F[X]) ^ e.val * C (β e) = 0) : β = 0 := by
  have h2 := congrArg (fun f => f.comp (1 - X)) h
  simp only [Polynomial.sum_comp, mul_comp, pow_comp, sub_comp, one_comp, X_comp, C_comp,
    zero_comp, sub_sub_cancel] at h2
  funext e
  have h3 := congrArg (fun f => f.coeff e.val) h2
  simp only [finset_sum_coeff, coeff_mul_C, coeff_X_pow, coeff_zero] at h3
  rw [Finset.sum_eq_single e] at h3
  · simpa using h3
  · intro c _ hc
    rw [if_neg (fun h => hc (Fin.ext h.symm)), zero_mul]
  · simp

/-- the case without other claims: zero messages and zero lane values force zero readings -/
theorem plain {d : ℕ} : ∀ (l : ℕ) (a : Fin d → Row l → F) (r : Fin l → F),
    (∀ e row, ¬ AtMostOneTrue row → a e row = 0) → (∀ i, r i ≠ 1) →
    msg l (G fun e row => C (a e row)) r = 0 → (∀ e, mle (a e) r = 0) → a = 0
  | 0, a, r, _, _, _, hv => by
    funext e row
    have := hv e
    simp only [mle, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one] at this
    convert this using 2
  | l + 1, a, r, hs, hr, hm, hv => by
    have hy : 1 - r 0 ≠ 0 := sub_ne_zero.2 (hr 0).symm
    set a' : Fin d → Row l → F := fun e b => (1 - r 0) ^ e.val *
      ((1 - r 0) * a e (Fin.cons false b) + r 0 * a e (Fin.cons true b)) with ha'
    have htrue : ∀ e b, b ≠ (fun _ => false) → a e (Fin.cons true b) = 0 :=
      fun e b hb => hs e _ fun h => hb (atMostOneTrue_cons_true h)
    have h0 := congrFun hm 0
    have h1 : msg l (G fun e row => C (a' e row)) (Fin.tail r) = 0 := by
      funext i
      have := congrFun hm i.succ
      simp only [msg, Fin.cons_succ, G_cons] at this
      simpa [ha'] using this
    have ih : a' = 0 := by
      refine plain l a' (Fin.tail r) ?_ (fun i => hr i.succ) h1 ?_
      · intro e b hb
        have hb0 : b ≠ fun _ => false := by
          rintro rfl; exact hb fun i j hi => by simp at hi
        simp [ha', htrue e b hb0, hs e _ fun h => hb (atMostOneTrue_cons_false h)]
      · intro e
        have := hv e
        rw [← Fin.cons_self_tail r, mle_cons] at this
        rw [ha']; simp only []
        rw [mle_smul, this, mul_zero]
    have hrun : ∀ e b, (1 - r 0) * a e (Fin.cons false b) + r 0 * a e (Fin.cons true b) = 0 := by
      intro e b
      have := congrFun (congrFun ih e) b
      simpa [ha', hy] using this
    have hfalse : ∀ e b, b ≠ (fun _ => false) → a e (Fin.cons false b) = 0 := by
      intro e b hb
      have := hrun e b
      simpa [htrue e b hb, hy] using this
    simp only [msg, Fin.cons_zero, G_cons, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single (fun _ => false)] at h0
    · unfold G at h0
      simp only [mle_bit] at h0
      set p := fun e => a e (Fin.cons false fun _ => false) with hp
      set q := fun e => a e (Fin.cons true fun _ => false) with hq
      have h4 : (C (r 0) - X) * ∑ e, (1 - X : F[X]) ^ e.val * C (p e - q e) = 0 := by
        rw [← h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have := congrArg C (hrun e fun _ => false)
        simp only [map_add, map_mul, map_sub, map_one, map_zero] at this
        simp only [bit, Bool.false_eq_true, if_false, sub_zero, one_pow, Finset.prod_const_one,
          one_mul, map_sub, hp, hq]
        linear_combination (-(1 - X : F[X]) ^ e.val) * this
      have hne : (C (r 0) - X : F[X]) ≠ 0 := by
        rw [← neg_sub, neg_ne_zero]; exact X_sub_C_ne_zero _
      have h5 := indep _ ((mul_eq_zero.1 h4).resolve_left hne)
      have hpq : ∀ e, p e = 0 ∧ q e = 0 := by
        intro e
        have e1 : p e - q e = 0 := congrFun h5 e
        have e2 : (1 - r 0) * p e + r 0 * q e = 0 := hrun e _
        constructor
        · linear_combination e2 + r 0 * e1
        · linear_combination e2 - (1 - r 0) * e1
      funext e row
      rw [← Fin.cons_self_tail row]
      by_cases hb : Fin.tail row = fun _ => false
      · rw [hb]; cases row 0
        · exact (hpq e).1
        · exact (hpq e).2
      · cases row 0
        · exact hfalse e _ hb
        · exact htrue e _ hb
    · intro b _ hb
      unfold G
      simp [mle_bit, hfalse _ b hb, htrue _ b hb]
    · simp

/-- pencil lemma: T injective => gamma T + O is injective but for dim K values of gamma -/
theorem pencil {K W : Type*} [AddCommGroup K] [Module F K] [FiniteDimensional F K]
    [AddCommGroup W] [Module F W] (T O : K →ₗ[F] W) (hT : Function.Injective T) (s : Finset F)
    (hs : ∀ γ ∈ s, ∃ v, v ≠ 0 ∧ γ • T v + O v = 0) : s.card ≤ Module.finrank F K := by
  classical
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hT)
  set E : Module.End F K := -(L ∘ₗ O) with hE
  rw [← E.charpoly_natDegree]
  refine le_trans (Finset.card_le_card (t := E.charpoly.roots.toFinset) fun γ hγ => ?_)
    ((Multiset.toFinset_card_le _).trans (card_roots' _))
  obtain ⟨v, hv, h⟩ := hs γ hγ
  rw [Multiset.mem_toFinset, mem_roots E.charpoly_monic.ne_zero,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv⟩
  rw [Module.End.mem_eigenspace_iff]
  have h2 := congrArg L h
  have h3 : L (T v) = v := by simpa using LinearMap.congr_fun hL v
  rw [map_add, map_smul, h3, map_zero] at h2
  simp only [hE, LinearMap.neg_apply, LinearMap.comp_apply]
  exact (eq_neg_of_add_eq_zero_left h2).symm

lemma msg_add : ∀ (l : ℕ) (g h : (Fin l → F[X]) → F[X]) (r : Fin l → F),
    msg l (fun x => g x + h x) r = msg l g r + msg l h r
  | 0, _, _, _ => Subsingleton.elim _ _
  | l + 1, g, h, r => by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [msg, Finset.sum_add_distrib]
    · simp only [msg, Fin.cons_succ, Pi.add_apply]
      exact congrFun (msg_add l _ _ _) i

lemma msg_smul (c : F) : ∀ (l : ℕ) (g : (Fin l → F[X]) → F[X]) (r : Fin l → F),
    msg l (fun x => C c * g x) r = c • msg l g r
  | 0, _, _ => Subsingleton.elim _ _
  | l + 1, g, r => by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [msg, Finset.mul_sum, smul_eq_C_mul]
    · simp only [msg, Fin.cons_succ, Pi.smul_apply]
      exact congrFun (msg_smul c l _ _) i

variable {Λ : Type*} [Fintype Λ] {d l : ℕ}

/-- free positions: row 0 of every lane; the unit rows of the d special lanes sp 0..sp (d-1) -/
def Free (sp : Fin d → Λ) (lam : Λ) (row : Row l) : Prop :=
  row = (fun _ => false) ∨ ((∃ e, sp e = lam) ∧ ∃ k, row = fun j => decide (j = k))

omit [Fintype Λ] in
lemma Free.at_most_one_true {sp : Fin d → Λ} {lam : Λ} {row : Row l} (h : Free sp lam row) : AtMostOneTrue row := by
  rcases h with rfl | ⟨_, k, rfl⟩
  · intro i j hi; simp at hi
  · intro i j hi hj; simp at hi hj; rw [hi, hj]

/-- messages of the mask term, linear in the table of readings -/
noncomputable def maskL (sp : Fin d → Λ) (r : Fin l → F) :
    (Λ → Row l → F) →ₗ[F] (Fin l → F[X]) where
  toFun a := msg l (G fun e row => C (a (sp e) row)) r
  map_add' a b := by
    rw [← msg_add]; congr 1; funext x
    simp [G, mle, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    rw [RingHom.id_apply, ← msg_smul]; congr 1; funext x
    simp only [G, mle, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- free-supported tables with zero lane values at r -/
def Ker (sp : Fin d → Λ) (r : Fin l → F) : Submodule F (Λ → Row l → F) where
  carrier := {a | (∀ lam row, ¬ Free sp lam row → a lam row = 0) ∧ ∀ lam, mle (a lam) r = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ => by simp [mle]⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun lam row h => by simp [ha lam row h, hb lam row h], fun lam => ?_⟩
    have := congrArg₂ (· + ·) (ha' lam) (hb' lam)
    simpa [mle, add_mul, Finset.sum_add_distrib] using this
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨fun lam row h => by simp [ha lam row h], fun lam => ?_⟩
    have := mle_smul c (a lam) r
    rw [ha' lam, mul_zero] at this
    exact this

lemma row0 {f : Row l → F} {r : Fin l → F} (hr : ∀ i, r i ≠ 1)
    (hf : ∀ row, row ≠ (fun _ => false) → f row = 0) (hv : mle f r = 0) : f = 0 := by
  unfold mle at hv
  rw [Finset.sum_eq_single (fun _ => false) (fun b _ hb => by simp [hf b hb]) (by simp)] at hv
  have hp : (∏ j, if (fun _ : Fin l => false) j = true then r j else 1 - r j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => by simpa using sub_ne_zero.2 (hr j).symm
  funext row
  by_cases h : row = fun _ => false
  · rw [h]; exact (mul_eq_zero.1 hv).resolve_right hp
  · exact hf row h

omit [Fintype Λ] in
lemma ker_zero {sp : Fin d → Λ} {r : Fin l → F} (hr : ∀ i, r i ≠ 1) {a : Λ → Row l → F}
    (ha : a ∈ Ker sp r) (h : ∀ e k, a (sp e) (fun j => decide (j = k)) = 0) : a = 0 := by
  funext lam
  refine row0 hr (fun row h0 => ?_) (ha.2 lam)
  by_cases hf : Free sp lam row
  · rcases hf with h1 | ⟨⟨e, rfl⟩, k, rfl⟩
    · exact absurd h1 h0
    · exact h e k
  · exact ha.1 _ _ hf

omit [Fintype Λ] in
lemma finrank_ker (sp : Fin d → Λ) {r : Fin l → F} (hr : ∀ i, r i ≠ 1) :
    Module.finrank F (Ker sp r) ≤ d * l := by
  let π : Ker sp r →ₗ[F] (Fin d × Fin l → F) :=
    { toFun := fun a ek => a.1 (sp ek.1) fun j => decide (j = ek.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact Subtype.ext (ker_zero hr a.2 fun e k => congrFun ha (e, k))
  simpa using LinearMap.finrank_le_finrank_of_injective hπ

omit [Fintype Λ] in
lemma mask_inj (sp : Fin d → Λ) {r : Fin l → F} (hr : ∀ i, r i ≠ 1) :
    Function.Injective ((maskL sp r).domRestrict (Ker sp r)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have := plain l (fun e => a.1 (sp e)) r (fun e row h => a.2.1 _ _ fun hf => h hf.at_most_one_true) hr ha
    (fun e => a.2.2 _)
  exact Subtype.ext (ker_zero hr a.2 fun e k => congrFun (congrFun this e) _)

/-- what is shown: (mask sum, round messages, lane values at r).
oth r a = the other claims' part of the round messages. -/
noncomputable def view (sp : Fin d → Λ) (oth : (Fin l → F) → (Λ → Row l → F) → Fin l → F[X])
    (γ : F) (r : Fin l → F) (a : Λ → Row l → F) : F × (Fin l → F[X]) × (Λ → F) :=
  (∑ b : Row l, G (fun e => a (sp e)) fun j => bit (b j),
   oth r a + γ • msg l (G fun e row => C (a (sp e) row)) r,
   fun lam => mle (a lam) r)

/-- a agrees with a0 off the free positions -/
def Coset (sp : Fin d → Λ) (a0 : Λ → Row l → F) : Set (Λ → Row l → F) :=
  {a | ∀ lam row, ¬ Free sp lam row → a lam row = a0 lam row}

lemma card_one [Fintype F] [DecidableEq F] (i : Fin l) :
    (univ.filter fun p : F × (Fin l → F) => p.2 i = 1).card ≤ Fintype.card F ^ l := by
  have : Fintype.card F ^ l = (univ : Finset (Fin l → F)).card := by simp
  rw [this]
  refine Finset.card_le_card_of_injOn (fun p => Function.update p.2 i p.1) (by simp) ?_
  intro p hp q hq h
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp hq
  have h1 : p.1 = q.1 := by simpa using congrFun h i
  refine Prod.ext h1 (funext fun j => ?_)
  by_cases hj : j = i
  · rw [hj, hp, hq]
  · simpa [Function.update_of_ne hj] using congrFun h j

/-- the round messages of lane claims with weight polynomials w, linear in the readings -/
noncomputable def laneL (w : Λ → (Fin l → F[X]) → F[X]) (r : Fin l → F) :
    (Λ → Row l → F) →ₗ[F] (Fin l → F[X]) where
  toFun a := msg l (fun x => ∑ lam, w lam x * mle (fun row => C (a lam row)) x) r
  map_add' a b := by
    rw [← msg_add]; congr 1; funext x
    simp [mle, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    rw [RingHom.id_apply, ← msg_smul]; congr 1; funext x
    simp only [mle, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### The shown map is onto the space cut out by the verifier's checks -/

/-- the verifier's sumcheck chain: start claim c, messages m, coins r, final value f -/
def chain : ∀ l : ℕ, F → (Fin l → F[X]) → (Fin l → F) → F → Prop
  | 0, c, _, _, f => c = f
  | l + 1, c, m, r, f => (m 0).eval 0 + (m 0).eval 1 = c ∧
      chain l ((m 0).eval (r 0)) (Fin.tail m) (Fin.tail r) f

lemma chain_lin (γ : F) : ∀ (l : ℕ) (c c' : F) (m m' : Fin l → F[X]) (r : Fin l → F) (f f' : F),
    chain l c m r f → chain l c' m' r f' → chain l (c + γ * c') (m + γ • m') r (f + γ * f')
  | 0, _, _, _, _, _, _, _, h, h' => by simp only [chain] at *; rw [h, h']
  | l + 1, c, c', m, m', r, f, f', h, h' => by
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, eval_add, eval_smul, smul_eq_mul]
      linear_combination h.1 + γ * h'.1
    · simp only [Pi.add_apply, Pi.smul_apply, eval_add, eval_smul, smul_eq_mul]
      exact chain_lin γ l _ _ _ _ _ _ _ h.2 h'.2

lemma chain_unique : ∀ (l : ℕ) (c c' : F) (m m' : Fin l → F[X]) (r : Fin l → F) (f : F),
    chain l c m r f → chain l c' m' r f → (∀ i k, (m i).coeff (k + 1) = (m' i).coeff (k + 1)) →
    c = c' ∧ m = m'
  | 0, _, _, _, _, _, _, h, h', _ => ⟨h.trans h'.symm, Subsingleton.elim _ _⟩
  | l + 1, c, c', m, m', r, f, h, h', hc => by
    obtain ⟨h1, h2⟩ := chain_unique l _ _ _ _ _ _ h.2 h'.2 fun i k => hc i.succ k
    have e : m 0 - m' 0 = C ((m 0 - m' 0).coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp [hc 0 k, coeff_C_succ]
    have e2 := congrArg (eval (r 0)) e
    rw [eval_sub, h1, sub_self, eval_C] at e2
    rw [← e2, map_zero, sub_eq_zero] at e
    refine ⟨by rw [← h.1, ← h'.1, e], ?_⟩
    rw [← Fin.cons_self_tail m, ← Fin.cons_self_tail m', e, h2]

lemma G_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : Fin d → Row l → R)
    (x : Fin l → R) : φ (G a x) = G (fun e row => φ (a e row)) (fun j => φ (x j)) := by
  simp [G, mle, apply_ite φ]

lemma eval_msg0 (a : Fin d → Row (l + 1) → F) (t : F) (b : Row l) :
    (G (fun e row => C (a e row)) (Fin.cons X fun j => bit (b j))).eval t
      = G a (Fin.cons t fun j => bit (b j)) := by
  rw [← coe_evalRingHom, G_map]
  congr 1
  · simp
  · funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · cases h : b j <;> simp [bit, h]

lemma mask_ok : ∀ (l : ℕ) (a : Fin d → Row l → F) (r : Fin l → F),
    chain l (∑ b : Row l, G a fun j => bit (b j)) (msg l (G fun e row => C (a e row)) r) r (G a r)
    ∧ ∀ i, (msg l (G fun e row => C (a e row)) r i).natDegree ≤ d
  | 0, a, r => ⟨by
      simp only [chain, Finset.univ_unique, Finset.sum_singleton]
      congr 1; exact Subsingleton.elim _ _, fun i => i.elim0⟩
  | l + 1, a, r => by
    set a' : Fin d → Row l → F := fun e b => (1 - r 0) ^ e.val *
      ((1 - r 0) * a e (Fin.cons false b) + r 0 * a e (Fin.cons true b)) with ha'
    have ih := mask_ok l a' (Fin.tail r)
    have ht : (fun x => G (fun e row => C (a e row)) (Fin.cons (C (r 0)) x))
        = G fun e row => C (a' e row) := by
      funext x; rw [G_cons]; simp [ha']
    refine ⟨⟨?_, ?_⟩, fun i => Fin.cases ?_ (fun i => ?_) i⟩
    · simp only [msg, Fin.cons_zero, eval_finset_sum, eval_msg0]
      rw [← (Fin.consEquiv (fun _ : Fin (l + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun b _ => ?_ <;> congr 1 <;> funext j <;>
        refine Fin.cases ?_ (fun j => ?_) j <;> simp [bit]
    · simp only [msg, Fin.cons_zero, Fin.tail_cons, eval_finset_sum, eval_msg0, ht]
      have e : G a r = G a' (Fin.tail r) := by
        conv_lhs => rw [← Fin.cons_self_tail r, G_cons]
      rw [e]
      simp only [G_cons]
      exact ih.1
    · simp only [msg, Fin.cons_zero, G_cons]
      refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
      unfold G
      refine natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
      rw [mle_bit]
      have e1 : (∏ i, (1 - bit (b i) : F[X]) ^ e.val) = C (∏ i, (1 - bit (b i)) ^ e.val) := by
        simp [map_prod, bit, apply_ite C]
      rw [e1]
      refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      have hY : (1 - X : F[X]).natDegree ≤ 1 := by compute_degree
      have h1 : ((1 - X : F[X]) ^ e.val).natDegree ≤ e.val := by
        simpa using natDegree_pow_le_of_le e.val hY
      have h2 : ((1 - X : F[X]) * C (a e (Fin.cons false b)) + X * C (a e (Fin.cons true b))).natDegree
          ≤ 1 := by compute_degree
      have := e.2
      omega
    · simp only [msg, Fin.cons_succ, ht]
      exact ih.2 i

/-- views passing the verifier's checks: degree ≤ d, chain from c0 + gamma.sum to the final value
computed from the lane values -/
def Chk (sp : Fin d → Λ) (c0 : F) (φ : (Λ → F) → F) (γ : F) (r : Fin l → F) :
    Set (F × (Fin l → F[X]) × (Λ → F)) :=
  {v | (∀ i, (v.2.1 i).natDegree ≤ d) ∧ chain l (c0 + γ * v.1) v.2.1 r
    (φ v.2.2 + γ * ∑ e, (∏ i, (1 - r i) ^ e.val) * v.2.2 (sp e))}

/-- If the other claims are true for all free readings (degree ≤ d, chain from the fixed c0 to
phi(lane values)), gamma ≠ 0, lanes sp distinct and the view is injective, then every view
passing the checks has exactly one preimage. -/
theorem onto [Fintype F] (sp : Fin d → Λ) (hsp : Function.Injective sp) (a0 : Λ → Row l → F)
    (oth : (Fin l → F) → (Λ → Row l → F) → Fin l → F[X]) (c0 : F) (φ : (Λ → F) → F)
    (γ : F) (hγ : γ ≠ 0) (r : Fin l → F)
    (hdeg : ∀ a ∈ Coset sp a0, ∀ i, (oth r a i).natDegree ≤ d)
    (hch : ∀ a ∈ Coset sp a0, chain l c0 (oth r a) r (φ fun lam => mle (a lam) r))
    (hinj : Set.InjOn (view sp oth γ r) (Coset sp a0)) :
    Set.BijOn (view sp oth γ r) (Coset sp a0) (Chk sp c0 φ γ r) := by
  classical
  have hmaps : Set.MapsTo (view sp oth γ r) (Coset sp a0) (Chk sp c0 φ γ r) := by
    intro a ha
    have hm := mask_ok l (fun e => a (sp e)) r
    refine ⟨fun i => ?_, chain_lin γ l _ _ _ _ _ _ _ (hch a ha) hm.1⟩
    exact natDegree_add_le_of_degree_le (hdeg a ha i) ((natDegree_smul_le _ _).trans (hm.2 i))
  refine ⟨hmaps, hinj, ?_⟩
  let P := (Λ → F) × (Fin d × Fin l → F)
  let π : F × (Fin l → F[X]) × (Λ → F) → P :=
    fun v => (v.2.2, fun ek => (v.2.1 ek.2).coeff (ek.1.val + 1))
  have hπ : Set.InjOn π (Chk sp c0 φ γ r) := by
    rintro ⟨σ, m, v⟩ h ⟨σ', m', v'⟩ h' he
    have e1 : v = v' := congrArg Prod.fst he
    subst e1
    obtain ⟨h1, h2⟩ := chain_unique l _ _ m m' r _ h.2 h'.2 fun i k => by
      by_cases hk : k < d
      · exact congrFun (congrArg Prod.snd he) (⟨k, hk⟩, i)
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h.1 i) (by omega)),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h'.1 i) (by omega))]
    have h3 : σ = σ' := mul_left_cancel₀ hγ (add_left_cancel h1)
    rw [h3, h2]
  let ι : P → (Λ → Row l → F) := fun u lam row =>
    if row = (fun _ => false) then u.1 lam else
    if h : ∃ ek : Fin d × Fin l, sp ek.1 = lam ∧ row = fun j => decide (j = ek.2)
      then u.2 h.choose else a0 lam row
  have hι : ∀ u, ι u ∈ Coset sp a0 := by
    intro u lam row hf
    simp only [ι]
    rw [if_neg fun h => hf (Or.inl h), dif_neg]
    rintro ⟨ek, h1, h2⟩
    exact hf (Or.inr ⟨⟨_, h1⟩, _, h2⟩)
  have hιi : Function.Injective ι := by
    intro u u' h
    refine Prod.ext (funext fun lam => ?_) (funext fun ek => ?_)
    · simpa [ι] using congrFun (congrFun h lam) fun _ => false
    · have h1 := congrFun (congrFun h (sp ek.1)) fun j => decide (j = ek.2)
      have hn : (fun j => decide (j = ek.2)) ≠ fun _ => false := fun h => by
        simpa using congrFun h ek.2
      have hex : ∃ ek' : Fin d × Fin l, sp ek'.1 = sp ek.1 ∧
          (fun j => decide (j = ek.2)) = fun j => decide (j = ek'.2) := ⟨ek, rfl, rfl⟩
      have hc : hex.choose = ek := by
        obtain ⟨g1, g2⟩ := hex.choose_spec
        refine Prod.ext (hsp g1) ?_
        have := congrFun g2 ek.2
        simp only [decide_true, true_eq_decide_iff] at this
        exact this.symm
      simp only [ι] at h1
      rw [if_neg hn, if_neg hn, dif_pos hex, dif_pos hex, hc] at h1
      exact h1
  have hs : Function.Surjective fun u => π (view sp oth γ r (ι u)) :=
    Finite.surjective_of_injective fun u u' h =>
      hιi (hinj (hι u) (hι u') (hπ (hmaps (hι u)) (hmaps (hι u')) h))
  intro v hv
  obtain ⟨u, hu⟩ := hs (π v)
  exact ⟨ι u, hι u, hπ (hmaps (hι u)) hv hu⟩

end LaneMaskMaps
#print axioms LaneMaskMaps.plain
#print axioms LaneMaskMaps.pencil
#print axioms LaneMaskMaps.mask_ok
#print axioms LaneMaskMaps.onto
