import Faest.Proof.IdealOw
/-! The theorem `IdealPRG`. -/
namespace Faest.Ideal.Pk
open Prog hiding pure bind
open Ow
variable {κ n : Nat} {α : Type}

/-- Entries under `k` do not matter until `k` is called. -/
theorem until_key {F : α → Rat} (h0 : ∀ a, 0 ≤ F a) (h1 : ∀ a, F a ≤ 1) {k : BitVec κ} {u : Tab κ n} (hu : ∀ e ∈ u, e.k = k)
    (P : Pr κ n α) : ∀ t ks, ev (fun a _ => F a) P t ks ≤ ev (fun a _ => F a) P (t ++ u) ks + ev (fun _ l => ind (k ∈ l)) P t ks := by
  induction P using Pr.ind with
  | h1 a => intro t ks; have := ind_nonneg (k ∈ ks); simp only [ev]; grind
  | h2 j f ih => intro t ks; simp only [ev]; rw [← avg_add]; exact avg_mono fun i => ih i t ks
  | h3 c f ih =>
    intro t ks
    by_cases hk : k = c.key
    · have a := ev_le' (g := fun a _ => F a) (fun a _ => h1 a) (.query (.inr c) f) t ks
      have b := le_ev (g := fun a _ => F a) (.query (.inr c) f) (t ++ u) ks fun a _ => h0 a
      have : 1 ≤ ev (fun _ l => ind (k ∈ l)) (.query (.inr c) f) t ks :=
        le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => le_ev _ _ _ fun a l => by
          rw [ind_true (by simp [hk])]; exact Rat.le_refl
      grind
    · simp only [ev]
      rw [aes_lazy_append fun e he h => hk ((hu e he).symm.trans h), expect_bind]
      simp only [expect_pure]
      rw [← expect_add]
      exact expect_mono _ fun r => ih _ _ _

theorem aes_side {F : α → Rat} (h0 : ∀ a, 0 ≤ F a) (h1 : ∀ a, F a ≤ 1) {K : List (BitVec κ)} (hK : K.Nodup)
    (xs : List (BitVec n)) (B : List (BitVec n) → Pr κ n α) {p : Nat} (hB : ∀ ys, (B ys).Keys (fun _ => []) p) :
    lsum K (fun k => icm fun E' => icm fun E => ((B (xs.map (E'.enc k))).given E).expect F) ≤
      lsum K (fun k => icm fun E => ((B (xs.map (E.enc k))).given E).expect F) + p := by
  have a (k : BitVec κ) : (icm fun E' => icm fun E => ((B (xs.map (E'.enc k))).given E).expect F) ≤
      (icm fun E => ((B (xs.map (E.enc k))).given E).expect F) +
        (reveal (0 : BitVec κ) xs []).expect fun r => ev (fun _ l => ind (k ∈ l)) (B r.1) [] [] := by
    have e := aes_reveal_key k 0 xs [] fun ys => ev (fun _ l => ind (k ∈ l)) (B ys) [] []
    simp only [aes_tab, List.map_nil] at e
    rw [← e, ← cexp_nil, ← cexp_nil, cexp_reveal WF.nil k xs fun ys E => ((B ys).given E).expect F,
      cexp_reveal WF.nil k xs fun ys _ => icm fun E => ((B ys).given E).expect F, ← expect_add]
    refine expect_mono_on (all_reveal WF.nil k xs) fun r ⟨w, _, u, h2, _, h3⟩ => ?_
    rw [List.append_nil] at h2
    rw [cexp_const w, ← cexp_nil, cexp_ev _ _ _ [] WF.nil, cexp_ev _ _ _ [] w]
    exact until_key h0 h1 (u := r.2) (fun e he => (h3 e (h2 ▸ he)).1) _ [] []
  refine Rat.le_trans (lsum_mono fun k _ => a k) ?_
  rw [lsum_add, ← expect_lsum]
  refine Rat.add_le_add_left.2 (expect_le _ fun r => ?_)
  rw [ev_lsum]
  exact ev_le (out := fun _ => []) (fun a l h => Rat.le_trans (count_le hK l) (Rat.natCast_le_natCast.2 h)) _ _ _ (hB _)

theorem em_ratio {F : α → Rat} (h0 : ∀ a, 0 ≤ F a) {K : List (BitVec n)} (hK : K.Nodup) {x0 : BitVec κ} {y} {p : Nat}
    (hp : p < 2 ^ n) (P : Pr κ n α) : ∀ t ks r, WF t → P.CallsAt x0 r → cnt x0 t + r ≤ p →
      (2 ^ n - cnt x0 t) * ((K.length - 2 * p) * ((2 : Rat) ^ n - p)⁻¹) * ev (fun a _ => F a) P t ks ≤
        lsum K fun k => ind (Alive x0 y t k) * ev (fun a _ => F a) P (t ++ [planted x0 y k]) ks := by
  have hp' := cast_lt hp
  have nn (P : Pr κ n α) (t ks) := le_ev (g := fun a _ => F a) P t ks fun a _ => h0 a
  induction P using Pr.ind with
  | h1 a =>
    intro t ks r ht _ hr
    simp only [ev]
    rw [lsum_mul_right]
    refine Rat.mul_le_mul_of_nonneg_right (Rat.le_trans ?_ (le_mass hK t)) (h0 a)
    have hi : (cnt x0 t : Rat) ≤ p := Rat.natCast_le_natCast.2 (by omega)
    have hM := mass_le (x0 := x0) (y := y) hK WF.nil
    rw [mass_nil, show cnt x0 ([] : Tab κ n) = 0 from rfl] at hM
    have hN : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
    generalize (cnt x0 t : Rat) = i at *
    generalize (K.length : Rat) = M at *
    generalize (2 : Rat) ^ n = N at *
    have a := Rat.mul_nonneg (show 0 ≤ p - i by grind) (show 0 ≤ 2 * N - M by push_cast at hM; grind)
    have := cross (a := (N - i) * (M - 2 * p)) (b := M - 2 * i) (c := N - p) (d := 1) (by grind) (by decide) (by grind)
    rw [show (1 : Rat)⁻¹ = 1 by decide +kernel] at this
    grind
  | h2 j f ih =>
    intro t ks r ht hc hr
    simp only [ev, ← avg_mul_left, ← avg_lsum]
    exact avg_mono fun i => ih i t ks r ht (hc i) hr
  | h3 c f ih =>
    intro t ks r' ht hc hr
    obtain ⟨r, hd, hc'⟩ := callsAt_query hc
    simp only [ev]
    refine Rat.le_trans ?_ (lsum_mono (f := fun k => ind (Alive x0 y t k) * (ind (¬Hits x0 y c k) *
      (lazyE c (t ++ [planted x0 y k])).expect fun r => ev (fun a _ => F a) (f r.1) r.2 (c.key :: ks))) fun k _ =>
      Rat.mul_le_mul_of_nonneg_left (by
        have := Rat.mul_le_mul_of_nonneg_right (ind_le_one (¬Hits x0 y c k)) (expect_nonneg
          (lazyE c (t ++ [planted x0 y k])) fun r => nn (f r.1) r.2 (c.key :: ks))
        rwa [Rat.one_mul] at this) (ind_nonneg _))
    by_cases hk : find c t ≠ none ∨ c.key ≠ x0
    · rw [lsum_congr (g := fun k => (lazyE c t).expect fun s => ind (Alive x0 y t k) *
        ev (fun a _ => F a) (f s.1) (s.2 ++ [planted x0 y k]) (c.key :: ks)) fun k _ => by
          by_cases ha : Alive x0 y t k
          · rw [other_term ht hk ha, expect_mul_left]
          · rw [expect_mul_left, ind_false ha, Rat.zero_mul, Rat.zero_mul], ← expect_lsum, ← expect_mul_left]
      refine expect_mono_on (all_lazyE ht c) fun s hs => ?_
      have := ih s.1 s.2 (c.key :: ks) r hs.1 (hc' _)
      rcases hs.2.2 with h2 | ⟨h1, -, h2⟩
      · rw [h2] at this ⊢; exact this (by omega)
      · have hk : (mk c s.1).k ≠ x0 := by rw [Ideal.mk_k]; exact hk.resolve_left fun h => h h1
        have e : Alive x0 y s.2 = Alive x0 y t := by
          funext k; rw [h2, alive_cons]; simp [hk]
        have e2 : cnt x0 s.2 = cnt x0 t := by rw [h2, cnt_cons, ite_eq_right hk]; rfl
        rw [e, e2] at this; exact this (by omega)
    · have hf : find c t = none := Classical.byContradiction fun h => hk (.inl h)
      have hx : c.key = x0 := Classical.byContradiction fun h => hk (.inr h)
      obtain rfl : r' = r + 1 := hd.elim (·.2) fun h => absurd hx h.1
      simp only [fresh_term ht hf hx]
      rw [lsum_div, lsum_comm, expect_lazyE_fresh ht hf]
      have e3 := lsum_mono (l := unusedG n (used c t)) fun a ha => by
        have e : cnt x0 (mk c a :: t) = cnt x0 t + 1 := by rw [cnt_cons, Ideal.mk_k, ite_eq_left hx]
        have := ih a _ (c.key :: ks) r (wf_mk ht hf (mem_unusedG.1 ha)) (hc' _) (by omega)
        rw [e] at this
        exact this
      rw [lsum_mul_left] at e3
      have h1 : ((cnt x0 t + 1 : Nat) : Rat) < 2 ^ n := cast_lt (by omega)
      push_cast at h1 e3
      refine Rat.le_trans (aes_le_of_eq ?_) (div_le_div_right' (by grind) e3)
      rw [hx]
      have i1 := Rat.mul_inv_cancel ((2 : Rat) ^ n - cnt x0 t) (by grind)
      have i2 := Rat.mul_inv_cancel ((2 : Rat) ^ n - (cnt x0 t + 1)) (by grind)
      simp only [Rat.div_def]
      generalize ((2 : Rat) ^ n - cnt x0 t)⁻¹ = v at *
      generalize ((2 : Rat) ^ n - (cnt x0 t + 1))⁻¹ = v' at *
      generalize ((2 : Rat) ^ n - cnt x0 t) = a at *
      generalize ((2 : Rat) ^ n - (cnt x0 t + 1)) = a' at *
      generalize lsum _ _ = S
      generalize (_ * _⁻¹ : Rat) = w
      rw [show a * w * (S * v) = w * S * (a * v) by grind, show a' * w * S * v' = w * S * (a' * v') by grind, i1, i2]

theorem em_side {F : α → Rat} (h0 : ∀ a, 0 ≤ F a) (h1 : ∀ a, F a ≤ 1) {K : List (BitVec n)} (hK : K.Nodup)
    (hM : (K.length : Rat) = 3 / 4 * 2 ^ n) {p : Nat} (hp : p < 2 ^ n) (x0 : BitVec κ) (B : BitVec n → Pr κ n α)
    (hB : ∀ y, (B y).CallsAt x0 p) :
    lsum K (fun k => icm fun E' => icm fun E => ((B (E'.enc x0 k ^^^ k)).given E).expect F) ≤
      lsum K (fun k => icm fun E => ((B (E.enc x0 k ^^^ k)).given E).expect F) + K.length * (5 * p / (3 * (2 ^ n - p))) := by
  have al (y k) : Alive x0 y ([] : Tab κ n) k := fun _ h => absurd h List.not_mem_nil
  have w (y k) : WF [planted x0 y k] := wf_planted WF.nil (al y k)
  rw [lsum_congr fun k _ => icm_planted x0 k fun y E => ((B y).given E).expect F,
    lsum_congr fun k _ => icm_planted x0 k fun y _ => icm fun E => ((B y).given E).expect F,
    ← avg_lsum, ← avg_lsum, ← avg_const (α := BitVec n) (_ * (_ / _)), ← avg_add]
  refine avg_mono fun y => ?_
  have b := em_ratio h0 hK (x0 := x0) (y := y) hp (B y) [] [] p WF.nil (hB y) (by simp [cnt])
  simp only [ind_true (al _ _), Rat.one_mul, List.nil_append, show cnt x0 ([] : Tab κ n) = 0 from rfl] at b
  simp only [cexp_const (w _ _), cexp_ev _ _ _ [] (w _ _)]
  rw [← cexp_nil, cexp_ev _ _ _ [] WF.nil, lsum_const]
  have e0 := le_ev (g := fun a _ => F a) (B y) [] [] fun a _ => h0 a
  have e1 := ev_le' (g := fun a _ => F a) (fun a _ => h1 a) (B y) [] []
  have hp' := cast_lt hp
  have e3 : (3 * ((2 : Rat) ^ n - p))⁻¹ = 1 / 3 * ((2 : Rat) ^ n - p)⁻¹ := by
    rw [Rat.inv_mul_rev, Rat.mul_comm, show (3 : Rat)⁻¹ = 1 / 3 by decide +kernel]
  have e4 := Rat.mul_inv_cancel ((2 : Rat) ^ n - p) (by grind)
  have e5 := Rat.le_of_lt (Rat.inv_pos.2 (show 0 < (2 : Rat) ^ n - p by grind))
  have hN : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  rw [Rat.div_def, e3, hM]
  rw [hM] at b
  push_cast at b
  generalize lsum K _ = S at *
  generalize ev _ _ _ _ = V at *
  generalize ((2 : Rat) ^ n - p)⁻¹ = u at *
  generalize (2 : Rat) ^ n = N at *
  have q := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hN) (Rat.natCast_nonneg (a := p))) e5)
    (show 0 ≤ 1 - V by grind)
  have : N * V * ((N - p) * u) = N * V := by rw [e4, Rat.mul_one]
  grind

theorem em_cast' {F : α → Rat} (h0 : ∀ a, 0 ≤ F a) (h1 : ∀ a, F a ≤ 1) {l nx ny : Nat} (e1 : nx = l) (e2 : ny = l)
    (hl : 2 ≤ l) {p : Nat} (hp : p < 2 ^ l) (x : BitVec nx) (B : BitVec ny → Pr l nx α)
    (hB : ∀ y, (B y).CallsAt (x.setWidth _) p) :
    let G (E : Cipher l nx) (k : BitVec l) : BitVec ny := (E.enc (x.setWidth _) (k.setWidth _) ^^^ k.setWidth _).setWidth _
    lsum (keyList l) (fun k => icm fun E' => icm fun E => ((B (G E' k)).given E).expect F) ≤
      lsum (keyList l) (fun k => icm fun E => ((B (G E k)).given E).expect F) +
        (keyList l).length * (5 * p / (3 * (2 ^ l - p))) := by
  subst e1; subst e2
  simp only [BitVec.setWidth_eq] at hB ⊢
  exact em_side h0 h1 (keyList_nodup hl) (keyList_length hl) hp x B hB

/-- From the bound for each `x` and both outcomes to the statement. -/
theorem within (C : Ctx) (hl : 2 ≤ C.P.lam) (G : Cipher C.P.lam C.P.nx → BitVec C.P.nx → C.Key → BitVec C.P.ny)
    (B : PK C.P → Pr C.P.lam C.P.nx Bool) {a : Rat}
    (h : ∀ F : Bool → Rat, (∀ b, 0 ≤ F b) → (∀ b, F b ≤ 1) → ∀ x,
      lsum (keyList C.P.lam) (fun k => icm fun E' => icm fun E => ((B ⟨x, G E' x k⟩).given E).expect F) ≤
        lsum (keyList C.P.lam) (fun k => icm fun E => ((B ⟨x, G E x k⟩).given E).expect F) + (keyList C.P.lam).length * a) :
    let pr (E' E : Cipher C.P.lam C.P.nx) := ({ C with owf := G E' }.keyGen.bind fun kp => (B kp.2).given E).prob
    let d := icm (fun E => pr E E) - icm fun E' => icm (pr E')
    d ≤ a ∧ -d ≤ a := by
  have hM : (0 : Rat) < (keyList C.P.lam).length := by
    rw [keyList_length hl]; exact Rat.mul_pos (by decide +kernel) (Rat.pow_pos (by decide))
  have key (F : Bool → Rat) (h0 : ∀ b, 0 ≤ F b) (h1 : ∀ b, F b ≤ 1) :
      (icm fun E' => icm fun E => ({ C with owf := G E' }.keyGen.bind fun kp => (B kp.2).given E).expect F) ≤
        (icm fun E => ({ C with owf := G E }.keyGen.bind fun kp => (B kp.2).given E).expect F) + a := by
    simp only [expect_bind, keyGen_eq, Rat.div_def, Rat.mul_comm _ (_ : Rat)⁻¹, icm, expect_avg_comm, expect_mul_left,
      expect_lsum]
    erw [expect_avg_comm, expect_avg_comm]
    rw [← avg_const (α := BitVec C.P.nx) a, ← avg_add]
    refine avg_mono fun x => ?_
    simp only [expect_mul_left, expect_lsum]
    have := Rat.mul_le_mul_of_nonneg_left (h F h0 h1 x) (Rat.le_of_lt (Rat.inv_pos.2 hM))
    rw [Rat.mul_add, ← Rat.mul_assoc, Rat.mul_comm _ ((keyList _).length : Rat), Rat.mul_inv_cancel _ (by grind),
      Rat.one_mul] at this
    exact this
  have k1 := key (fun b => if b then 1 else 0) (fun b => by cases b <;> decide) fun b => by cases b <;> decide
  have k2 := key (fun b => 1 + -1 * if b then 1 else 0) (fun b => by cases b <;> decide +kernel)
    fun b => by cases b <;> decide +kernel
  simp only [expect_add, expect_mul_left, expect_const, icm] at k1 k2
  simp only [Prog.prob, icm]
  constructor <;> grind

end Faest.Ideal.Pk

namespace Faest
open Ideal Ideal.Ow

theorem idealPRG : IdealPRG := fun s T b B p => by
  have hx : 2 ≤ s.params.lam ∧ (s.params.em = true → s.params.nx = s.params.lam ∧ s.params.ny = s.params.lam) := by
    clear B T; cases s <;> decide
  generalize s.owf.beta = β
  have hP : (faest s T b).P = s.params := rfl
  rw [← hP] at hx
  generalize faest s T b = C at *
  dsimp only
  split
  · rename_i hs
    intro hB hp
    refine Pk.within C hx.1 (fun E => C.owfOf β E.enc) B fun F h0 h1 x => ?_
    simp only [Ctx.owfOf, hs, ite_true]
    exact Pk.em_cast' h0 h1 (hx.2 hs).1 (hx.2 hs).2 hx.1 hp x (fun y => B ⟨x, y⟩) fun _ => hB _
  · rename_i hs
    intro hB
    refine Pk.within C hx.1 (fun E => C.owfOf β E.enc) B fun F h0 h1 x => ?_
    have := Pk.aes_side h0 h1 (keyList_nodup hx.1) (aes_pts β x) (fun ys => B ⟨x, ofBits _ (bitsL ys)⟩) fun _ => hB _
    have hN : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
    have e : ((keyList C.P.lam).length : Rat) * (4 * p / (3 * 2 ^ C.P.lam)) = p := by
      have := Rat.mul_inv_cancel (3 * (2 : Rat) ^ C.P.lam) (by grind)
      rw [keyList_length hx.1, Rat.div_def (4 * _)]
      generalize (3 * (2 : Rat) ^ C.P.lam)⁻¹ = v at *
      rw [show 3 / 4 * 2 ^ C.P.lam * (4 * (p : Rat) * v) = p * (3 * 2 ^ C.P.lam * v) by grind, this, Rat.mul_one]
    simpa only [Ctx.owfOf, hs, ite_false, Bool.false_eq_true, aes_pts, List.map_map, Function.comp_def, e] using this

end Faest
