import Sylvanite.Proof.Math.Protocol.Omu.IdealInv
import Sylvanite.Proof.Math.Oracle.Hidden
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Protocol.Select
/-! The bets of the ideal game are valid. -/
open ENNReal Matrix
namespace Sylvanite
open Hidden Privacy

theorem Params.card_Mu (P : Params) : Fintype.card P.Mu = P.l := by
  rw [← Nat.card_eq_fintype_card, ← P.card_rootsOfUnity]
  exact (Nat.card_congr ((rootsOfUnityEquivNthRoots P.F P.l).trans
    (Equiv.subtypeEquivRight fun x => Polynomial.mem_nthRoots (Nat.pos_of_ne_zero P.l_ne_zero)))).symm

/-- Fixing one hidden entry first. -/
theorem Hidden.Valid.of_split {J : Type} {M : J → Type} [Fintype J] [DecidableEq J]
    [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)] {ρ : Part M} {φ : (∀ j, M j) → Prop} {w : ℝ≥0∞}
    (j : J) (hj : ρ j = none) (ψ : M j → (∀ j, M j) → Prop)
    (h : ∀ ω v, φ (Function.update ω j v) → ψ v ω) (hψ : ∀ v, Valid ρ (ψ v) w) : Valid ρ φ w := by
  rw [Valid, pr_eq_ex, ex_update j, ex_comm]
  refine ex_le_of_le _ fun v _ => le_trans ?_ (hψ v)
  rw [← pr_eq_ex]
  exact Pr_mono _ fun ω _ e => h _ _ (fill_update hj ω v ▸ e)

namespace Suite
variable {S : Suite} {ρ : Part S.JM} {ε₁ εT : ℝ≥0∞}

theorem valid_sym (q : S.SymQ) (hq : ρ (.sym q) = none) {φ : S.Ω → Prop}
    (h : ∀ ω, Cons ρ ω → ∀ v v' : S.P.Mu, φ (Function.update ω (.sym q) v) →
      φ (Function.update ω (.sym q) v') → v = v') : Valid ρ φ (S.P.l : ℝ≥0∞)⁻¹ := by
  have := Valid.of_unique (J.sym q) hq h
  rwa [show Fintype.card (S.JM (.sym q)) = S.P.l from S.P.card_Mu] at this

theorem symb_fill {h m j} (hj : ¬ (m.1 j ≠ 0 ∧ ρ (.sym (h, m.2 j / m.1 j)) = none)) (ω ω' : S.Ω) :
    symb (fill ρ ω) h m j = symb (fill ρ ω') h m j := by
  unfold symb
  split_ifs with h0
  · rfl
  · rw [fill_of_ne_none (fun e => hj ⟨h0, e⟩) ω ω']

theorem symb_ne_zero {h m j} {ω : S.Ω} (hz : symb ω h m j ≠ 0) (ω' : S.Ω) : symb ω' h m j ≠ 0 := by
  unfold symb at hz ⊢
  split_ifs at hz ⊢ with h0
  · exact hz
  · exact mul_ne_zero (by simpa using h0) (S.P.ne_zero_of_pow_l (ω' (.sym _) : S.P.Mu).2)

theorem symb_update (ω : S.Ω) (h m j) (a : S.P.F) (v v' : S.P.Mu) :
    symb (Function.update ω (.sym (h, a)) v) h m j = symb (Function.update ω (.sym (h, a)) v') h m j
      * if decide (m.1 j ≠ 0 ∧ m.2 j / m.1 j = a) then (v : S.P.F) / v' else 1 := by
  unfold symb
  by_cases h0 : m.1 j = 0
  · simp [h0]
  by_cases ha : m.2 j / m.1 j = a
  · have := S.P.ne_zero_of_pow_l v'.2
    subst ha; simp only [h0, if_false, Function.update_self]; simp [h0]; field_simp
  · simp [ha]

theorem dichotomy (hl : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l) : Dichotomy S := by
  intro ρ h m v hF
  simp only [Fixed, not_forall] at hF
  obtain ⟨ω₀, ω₁, hne⟩ := hF
  have key : ∀ (u u' : S.P.Mu) (e : ℕ), Nat.Coprime e S.P.l → ((u : S.P.F) / u') ^ e = 1 →
      u = u' := fun u u' e he h1 => by
    have h2 : ((u : S.P.F) / u') ^ S.P.l = 1 := by rw [div_pow, u.2, u'.2, div_one]
    have := pow_gcd_eq_one.2 ⟨h1, h2⟩
    rw [he, pow_one, div_eq_one_iff_eq (S.P.ne_zero_of_pow_l u'.2)] at this
    exact Subtype.ext this
  by_cases h1 : (keyAt h m (fill ρ ω₀)).1 = (keyAt h m (fill ρ ω₁)).1
  · obtain ⟨γ, hγ⟩ := Function.ne_iff.1 fun h2 => hne (Prod.ext h1 h2)
    simp only [keyAt] at hγ
    have hnz : ∀ ω, S.P.fold (fun j => symb ω h m (S.P.chk j)) γ ≠ 0 := fun ω => by
      refine Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ fun h0 => hγ ?_
      have z : ∀ ω', S.P.fold (fun j => symb ω' h m (S.P.chk j)) γ = 0 := fun ω' =>
        Finset.prod_eq_zero hj (by
          beta_reduce; rw [of_not_not fun hz => symb_ne_zero (ω := ω') hz ω h0]; exact zero_pow (by positivity))
      rw [z, z]
    obtain ⟨j, hj, hj'⟩ : ∃ j : Fin S.P.nChk, j.val / S.P.f = γ.val ∧ m.1 (S.P.chk j) ≠ 0 ∧
        ρ (.sym (h, m.2 (S.P.chk j) / m.1 (S.P.chk j))) = none := by
      by_contra hc
      refine hγ (Finset.prod_congr rfl fun j hj => ?_)
      beta_reduce; rw [symb_fill fun e => hc ⟨j, (Finset.mem_filter.1 hj).2, e⟩]
    obtain rfl : S.P.grpOf j = γ := Fin.ext hj
    refine valid_sym _ hj'.2 fun ω _ u u' e e' => ?_
    have := congrFun (congrArg Prod.snd (e.trans e'.symm)) (S.P.grpOf j)
    simp only [keyAt] at this
    rw [funext fun i => symb_update ω h m (S.P.chk i) _ u u', S.P.fold_mul, S.P.fold_bits,
      mul_eq_left₀ (hnz _)] at this
    refine key u u' _ (hl _ ?_ ?_) this
    · exact Finset.sum_pos (fun _ _ => by positivity)
        ⟨_, (S.P.mem_bitSet _ j).2 (by simpa using hj'.1)⟩
    · refine Nat.geomSum_lt le_rfl fun k hk => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
      exact Nat.mod_lt _ S.P.hf
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    have hj : m.1 (S.P.main i) ≠ 0 ∧ ρ (.sym (h, m.2 (S.P.main i) / m.1 (S.P.main i))) = none :=
      of_not_not fun e => hi (symb_fill e _ _)
    refine valid_sym _ hj.2 fun ω _ u u' e e' => ?_
    have := congrFun (congrArg Prod.fst (e.trans e'.symm)) i
    simp only [keyAt, symb, hj.1, if_false, Function.update_self] at this
    exact Subtype.ext (mul_left_cancel₀ (by simpa using hj.1) this)

open Classical in
theorem validT (hS : S.H.Spread ε₁ εT) {n : ℕ} (kid : S.H.Kid) (tag : S.H.Tag)
    (hn : {t | ρ (.ht kid t) ≠ none}.ncard ≤ n) :
    Valid ρ (fun ω => ρ (.ht kid tag) = none ∧ ∃ t h, ρ (.ht kid t) ≠ none ∧
      S.H.toH (ω (.ht kid tag)) = some h ∧ S.H.toH (ω (.ht kid t)) = some h) (n * εT) := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at hn
  by_cases h0 : ρ (.ht kid tag) = none
  swap; · exact .of_not fun ω _ h => h0 h.1
  refine (Valid.finset (w := εT) (φ := fun t ω => ∃ h, S.H.toH (ω (.ht kid tag)) = some h ∧
    S.H.toH (ω (.ht kid t)) = some h) (Finset.univ.filter fun t => ρ (.ht kid t) ≠ none)
    fun t ht => ?_).mono (fun ω _ ⟨_, t, h, a, b⟩ => ⟨t, by simpa using a, h, b⟩) (by gcongr)
  have ht := (Finset.mem_filter.1 ht).2
  have hne : t ≠ tag := fun e => ht (e ▸ h0)
  have he : S.P.e ≠ 0 := fun e => hne ((hS.untagged e).elim _ _)
  refine .of_point _ h0 fun ω => ?_
  have hj : J.ht kid t ≠ J.ht kid tag := by simp [hne]
  simp only [Function.update_self, Function.update_of_ne hj]
  let i : Fin S.P.e := ⟨0, Nat.pos_of_ne_zero he⟩
  refine le_trans (Pr_mono _ fun r _ ⟨h, a, b⟩ => ⟨h, a, ?_⟩)
    (hS.h (Pi.single i 1) (((S.H.toH (fill ρ ω (.ht kid t))).getD 0) i) (by simp))
  simp [b]

open Classical in
theorem validX (hS : S.H.Spread ε₁ εT) {n : ℕ} (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input)
    (hn : {i | ρ (.h1 kid tag i) ≠ none}.ncard ≤ n) :
    Valid ρ (fun ω => ρ (.h1 kid tag input) = none ∧ ∃ i, ρ (.h1 kid tag i) ≠ none ∧
      S.H.toX (ω (.h1 kid tag input)) = S.H.toX (ω (.h1 kid tag i))) (n * ε₁) := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at hn
  by_cases h0 : ρ (.h1 kid tag input) = none
  swap; · exact .of_not fun ω _ h => h0 h.1
  refine (Valid.finset (w := ε₁) (φ := fun i ω => S.H.toX (ω (.h1 kid tag input))
    = S.H.toX (ω (.h1 kid tag i))) (Finset.univ.filter fun i => ρ (.h1 kid tag i) ≠ none)
    fun i hi => ?_).mono (fun ω _ ⟨_, i, a, b⟩ => ⟨i, by simpa using a, b⟩) (by gcongr)
  have hi := (Finset.mem_filter.1 hi).2
  have hj : J.h1 kid tag i ≠ J.h1 kid tag input := fun e => hi (by cases e; exact h0)
  refine .of_point _ h0 fun ω => ?_
  simp only [Function.update_self, Function.update_of_ne hj]
  exact hS.x _

theorem valid2 (r : S.H.RT) (x F : S.P.F) :
    Valid ρ (fun ω => ∃ h, S.H.toH r = some h ∧ ρ (.sym (h, x)) = none ∧
      ((ω (.sym (h, x)) : S.P.Mu) : S.P.F) = F) (S.P.l : ℝ≥0∞)⁻¹ := by
  by_cases hh : ∃ h, S.H.toH r = some h ∧ ρ (.sym (h, x)) = none
  swap; · exact .of_not fun ω _ ⟨h, a, b, _⟩ => hh ⟨h, a, b⟩
  obtain ⟨h, a, b⟩ := hh
  refine valid_sym _ b fun ω _ v v' ⟨h1, a1, _, e⟩ ⟨h2, a2, _, e'⟩ => ?_
  cases a.symm.trans a1; cases a.symm.trans a2
  simp only [Function.update_self] at e e'
  exact Subtype.ext (e.trans e'.symm)

theorem validCheck (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input) (out : S.H.Out)
    (q : S.SymQ) (hq : ρ (.sym q) = none) :
    Valid ρ (fun ω => ρ (.h2 kid tag input (ω (.sym q) : S.P.Mu)) = none ∧
      ω (.h2 kid tag input (ω (.sym q) : S.P.Mu)) = out) (Fintype.card S.H.Out : ℝ≥0∞)⁻¹ := by
  refine Valid.of_split (J.sym q) hq (fun (v : S.P.Mu) ω => ρ (.h2 kid tag input v) = none ∧
    ω (.h2 kid tag input v) = out) (fun ω v h => ?_) fun v => ?_
  · rw [Function.update_self] at h
    rwa [Function.update_of_ne (by simp)] at h
  · by_cases h0 : ρ (.h2 kid tag input (v : S.P.Mu)) = none
    · refine Valid.of_unique (J.h2 kid tag input (v : S.P.Mu)) h0 fun ω _ a b ha hb => ?_
      rw [Function.update_self] at ha hb
      exact ha.2.trans hb.2.symm
    · exact .of_not fun ω _ h => h0 h.1

theorem validHc (hD : Dichotomy S) (h m) (v : S.Key) :
    Valid ρ (fun ω => ¬ Fixed ρ (keyAt h m) ∧ keyAt h m ω = v) (S.P.l : ℝ≥0∞)⁻¹ := by
  by_cases hF : Fixed ρ (keyAt h m)
  · exact .of_not fun ω _ a => a.1 hF
  · exact (hD ρ h m v hF).mono (fun _ _ a => a.2) le_rfl

theorem validHon (hD : Dichotomy S) {h m} (hF : ¬ Fixed ρ (keyAt h m)) (L : Log S.HQ S.HR)
    (kid : S.H.Kid) (tag : S.H.Tag) (ct : S.P.Ct) :
    Valid ρ (fun ω => L.get (.hc kid tag ct (keyAt h m ω).1 (keyAt h m ω).2) ≠ none)
      (pend L kid tag ct * (S.P.l : ℝ≥0∞)⁻¹) := by
  classical
  refine (Valid.list (w := (S.P.l : ℝ≥0∞)⁻¹)
    (φ := fun x ω => x.1 = .hc kid tag ct (keyAt h m ω).1 (keyAt h m ω).2)
    (L.filter fun x => ∃ y c, x.1 = .hc kid tag ct y c) fun x hx => ?_).mono
    (fun ω _ a => ?_) (by rw [pend, List.countP_eq_length_filter])
  · obtain ⟨y, c, e⟩ : ∃ y c, x.1 = .hc kid tag ct y c := by simpa using (List.mem_filter.1 hx).2
    refine (hD ρ h m (y, c) hF).mono (fun ω _ a => ?_) le_rfl
    rw [e] at a
    simp only [HQ.hc.injEq] at a
    exact Prod.ext a.2.2.2.1.symm a.2.2.2.2.symm
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 a
    exact ⟨_, List.mem_filter.2 ⟨Log.mem_of_get hr, by simp⟩, rfl⟩

theorem validBets (hS : S.H.Spread ε₁ εT)
    (hl : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l) : ValidBets S ε₁ εT where
  t _ _ kid tag := validT hS kid tag
  x _ _ kid tag input := validX hS kid tag input
  h2 _ := valid2
  check _ kid tag input out h x := validCheck kid tag input out (h, x)
  hc _ := validHc (dichotomy hl)
  hon _ _ _ L kid tag ct hF := validHon (dichotomy hl) hF L kid tag ct

end Suite
end Sylvanite
