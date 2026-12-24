import LowerBounds.Generic.Dispersed.Proof.Plan
/-! # Lemma 3 for one set of known tokens

The wrap key and the data are additive in `w` and the tokens. Each target is reached by a shift that vanishes at the known
places, so the image of the uniform distribution is uniform. -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact Polynomial
open scoped ENNReal

/-- A map under which each shift of the value is a shift of the argument keeps the uniform distribution. -/
theorem unif_map_of_shifts {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B] (L : A → B)
    (h : ∀ b, ∃ a₀, ∀ a, L (a + a₀) = L a + b) : (unif A).map L = unif B := by
  refine ext_mean fun g => ?_
  have one : ∀ b, mean (unif A) (fun a => g (L a)) = mean (unif A) fun a => g (L a + b) := fun b => by
    obtain ⟨a₀, e⟩ := h b
    rw [← mean_unif_equiv (Equiv.addRight a₀)]
    exact congrArg _ (funext fun a => congrArg g (e a))
  rw [mean_map, ← mean_const (unif B) (mean (unif A) fun a => g (L a)), funext one, mean_comm]
  exact (congrArg _ (funext fun a => mean_unif_equiv (Equiv.addLeft (L a)) g)).trans (mean_const _ _)

namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F)

omit [Fintype F] in
theorem phi_add (t t' : Fin ω.N → Key F) (x : F) : ω.phi (t + t') x = ω.phi t x + ω.phi t' x := by
  funext b
  have : (fun i => (t + t') i b) = (fun i => t i b) + fun i => t' i b := rfl
  rw [Pi.add_apply, phi, phi, phi, this, map_add, eval_add]
omit [Fintype F] in
theorem wrapKey_add (w w' : Key F) (t t' : Fin ω.N → Key F) :
    ω.wrapKey (w + w') (t + t') = ω.wrapKey w t + ω.wrapKey w' t' := by
  unfold wrapKey; split_ifs; exacts [rfl, ω.phi_add ..]
omit [Fintype F] in
theorem helper_add (w w' : Key F) (t t' : Fin ω.N → Key F) (A : Finset (Fin ω.N)) :
    ω.helper (w + w') (t + t') A = ω.helper w t A + ω.helper w' t' A := by
  funext e
  simp only [helper, Pi.add_apply]
  split_ifs
  · rw [sum_add_distrib]; abel
  · rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [phi_add]; abel

omit [Field F] [Fintype F] in
theorem point_inj (hN : ω.N ≤ 255) : Injective fun i : Fin ω.N => ω.point i := fun i j h => by
  have := congrArg Fin.val (ω.byte.symm.injective h)
  simp only [Fin.ofNat] at this
  exact Fin.ext (by omega)
omit [Fintype F] in
theorem point_ne_zero (h : ω.Sized) (i : Fin ω.N) : ω.point i ≠ 0 := fun e => by
  have := congrArg Fin.val ((ω.byte.symm_apply_eq.1 e).trans h.2.2)
  have := h.2.1
  simp only [Fin.ofNat, Fin.val_zero] at *
  omega
omit [Field F] [Fintype F] in
theorem card_first (h : ω.T ≤ ω.N) : #{i : Fin ω.N | i.val < ω.T} = ω.T := by
  rw [Fin.card_filter_val_lt]; omega

omit [Fintype F] in
/-- `Φ` is each polynomial of degree under `T` through the tokens of the first `T` parties. -/
theorem phi_eq (h : ω.Sized) (t : Fin ω.N → Key F) (b : Fin 32) (Ψ : F[X]) (hd : Ψ.degree < ω.T)
    (he : ∀ i : Fin ω.N, i.val < ω.T → Ψ.eval (ω.point i) = t i b) (x : F) : ω.phi t x b = Ψ.eval x := by
  rw [phi, ← Lagrange.eq_interpolate_of_eval_eq _ (ω.point_inj h.2.1).injOn (by rwa [ω.card_first h.1])
    fun i hi => he i (by simpa using hi)]

omit [Fintype F] in
/-- Each wrap key with each list of data comes from tokens that vanish at the known places. -/
theorem reach (h : ω.Sized) (known : Fin ω.N → Finset (Fin ω.N) → Prop) (hk : ¬ ω.Covers known) (wk : Key F)
    (y : {A // ω.Names A} → Fin ω.extra → Key F) : ∃ t : Fin ω.N → Finset (Fin ω.N) → Key F,
      (∀ i A, known i A → t i A = 0) ∧ ω.wrapKey wk (t · ∅) = wk ∧ ∀ A : {A // ω.Names A}, ω.helper wk (t · A) A = y A := by
  cases hn : ω.named with
  | true =>
    have e1 : ω.extra = 1 := by simp [extra, hn]
    have free : ∀ A : {A // ω.Names A}, ∃ i ∈ A.1, ¬ known i A.1 := fun A => by
      by_contra hc
      push Not at hc
      exact hk ⟨A.1, by simpa [Names, hn] using A.2, by simpa [hn] using hc⟩
    choose c hc hc' using free
    refine ⟨fun i A => if hA : ω.Names A then if i = c ⟨A, hA⟩ then y ⟨A, hA⟩ ⟨0, by omega⟩ - wk else 0 else 0,
      fun i A hi => ?_, by simp [wrapKey, hn], fun A => funext fun e => ?_⟩
    · beta_reduce
      split_ifs with h1 h2
      exacts [absurd (h2 ▸ hi) (hc' ⟨A, h1⟩), rfl, rfl]
    · obtain rfl : e = ⟨0, by omega⟩ := Fin.ext (by omega)
      simp only [helper, hn, if_true, dif_pos A.2, sum_ite_eq', if_pos (hc A)]
      abel
  | false =>
    have e1 : ω.extra = ω.N - ω.T := by simp [extra, hn]
    have n0 : ω.Names ∅ := by simp [Names, hn]
    let R : Finset (Fin ω.N) := {i | known i ∅}
    have hR : #R < ω.T := by
      by_contra hc
      exact hk ⟨R, by omega, by simp [hn, R]⟩
    let c : Fin ω.N → Key F := fun i => if hi : ω.T ≤ i.val then y ⟨∅, n0⟩ ⟨i - ω.T, by omega⟩ else 0
    let pt : Option (Fin ω.N) → F := fun o => o.elim 0 fun i => ω.point i
    have hpt : Injective pt := by
      rintro (_ | i) (_ | j) e
      exacts [rfl, absurd e.symm (ω.point_ne_zero h j), absurd e (ω.point_ne_zero h i),
        congrArg some (ω.point_inj h.2.1 e)]
    let Ψ : Fin 32 → F[X] := fun b => Lagrange.interpolate (insertNone R) pt fun o => o.elim (wk b) fun i => c i b
    have hd : ∀ b, (Ψ b).degree < ω.T := fun b =>
      (Lagrange.degree_interpolate_lt _ hpt.injOn).trans_le (by rw [card_insertNone]; exact_mod_cast hR)
    have h0 : ∀ b, (Ψ b).eval 0 = wk b := fun b =>
      Lagrange.eval_interpolate_at_node (i := none) _ hpt.injOn (by simp)
    have hi : ∀ b, ∀ i ∈ R, (Ψ b).eval (ω.point i) = c i b := fun b i hi =>
      Lagrange.eval_interpolate_at_node (i := some i) _ hpt.injOn (by simpa using hi)
    let t : Fin ω.N → Key F := fun i b => if i.val < ω.T then (Ψ b).eval (ω.point i) else c i b - (Ψ b).eval (ω.point i)
    have hphi : ∀ x b, ω.phi t x b = (Ψ b).eval x := fun x b =>
      ω.phi_eq h t b _ (hd b) (fun i hi => (if_pos hi).symm) x
    refine ⟨fun i A => if A = ∅ then t i else 0, fun i A hk' => ?_, ?_, fun A => funext fun e => funext fun b => ?_⟩
    · beta_reduce
      split_ifs with hA
      · subst hA
        funext b
        have := hi b i (by simpa [R] using hk')
        simp only [t, this, Pi.zero_apply]
        split_ifs with h1
        · simp only [c, dif_neg (not_le.2 h1), Pi.zero_apply]
        · exact sub_self _
      · rfl
    · funext b
      simp only [wrapKey, hn, if_true]
      exact (hphi 0 b).trans (h0 b)
    · obtain ⟨A, hA⟩ := A
      obtain rfl : A = ∅ := by simpa [Names, hn] using hA
      have he := e.isLt
      have hs : ({i : Fin ω.N | i.val = ω.T + e.val} : Finset _) = {⟨ω.T + e.val, by omega⟩} := by
        ext i; simp [Fin.ext_iff]
      simp only [helper, hn, if_true, hs, sum_singleton, Pi.add_apply, Bool.false_eq_true, if_false]
      rw [show ω.phi (fun i => t i) = ω.phi t from rfl, hphi]
      simp only [t, c, if_neg (show ¬ ω.T + e.val < ω.T by omega), dif_pos (show ω.T ≤ ω.T + e.val by omega),
        Nat.add_sub_cancel_left]
      ring
end Wrap

theorem hidden : Hidden := by
  intro S F _ _ ω h known fixed hk
  refine unif_map_of_shifts _ fun b => ?_
  obtain ⟨t₀, h0, h1, h2⟩ := ω.reach h known hk b.1 b.2
  refine ⟨(b.1, t₀), fun a => ?_⟩
  have e : ∀ A, (fun i => if known i A then fixed i A else (a.2 + t₀) i A) =
      (fun i => if known i A then fixed i A else a.2 i A) + (t₀ · A) := fun A => funext fun i => by
    simp only [Pi.add_apply]
    split_ifs with hi
    exacts [by rw [h0 i A hi, add_zero], rfl]
  refine Prod.ext ?_ (funext fun A => ?_)
  · show ω.wrapKey (a.1 + b.1) (fun i => if known i ∅ then fixed i ∅ else (a.2 + t₀) i ∅) = _
    rw [e, ω.wrapKey_add, h1]; rfl
  · show ω.helper (a.1 + b.1) (fun i => if known i A then fixed i A else (a.2 + t₀) i A) A = _
    rw [e, ω.helper_add, h2]; rfl

end LowerBounds.Generic.Dispersed
