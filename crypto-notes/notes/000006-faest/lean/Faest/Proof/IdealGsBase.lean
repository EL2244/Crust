import Faest.Proof.IdealBase
import Faest.Proof.AvgReg
/-! Conditioning the ideal cipher on its values at a set of points, for many keys at once. -/
namespace Faest.Ideal.Gs
open Prog hiding pure bind
variable {κ n : Nat}

/-- All entries have their input in `P`. -/
def Within (t : Tab κ n) (P : List (BitVec n)) : Prop := ∀ e ∈ t, e.x ∈ P

theorem exists_agrees {t : Tab κ n} (h : WF t) : ∃ E, Valid E ∧ Agrees E t := by
  refine Classical.byContradiction fun hn => ?_
  have h1 := wt_pos h
  have h2 : wt t ≤ 0 := expect_le_on all_valid fun E hE => by
    rw [ind_false fun hA => hn ⟨E, hE, hA⟩]; exact Rat.le_refl
  grind

theorem cexp_ask {t : Tab κ n} (h : WF t) (k x) (f : BitVec n → Cipher κ n → Rat) :
    cexp t (fun E => f (E.enc k x) E) = (lazyE ⟨true, k, x⟩ t).expect fun r => cexp r.2 (f r.1) :=
  cexp_step h ⟨true, k, x⟩ f

/-- Fix the values at the pairs in `U`. -/
theorem cexp_fix {t : Tab κ n} (h : WF t) (U : List (BitVec κ × BitVec n)) {F G : Cipher κ n → Rat}
    (hFG : ∀ t' E₀, WF t' → (∀ e ∈ t', e ∈ t ∨ (e.k, e.x) ∈ U) → (∀ e ∈ t, e ∈ t') → Valid E₀ → Agrees E₀ t' →
      (∀ E, Agrees E t' → ∀ u ∈ U, E.enc u.1 u.2 = E₀.enc u.1 u.2) → cexp t' F ≤ cexp t' G) :
    cexp t F ≤ cexp t G := by
  induction U generalizing t with
  | nil =>
    obtain ⟨E, hE, hA⟩ := exists_agrees h
    exact hFG t E h (fun e he => .inl he) (fun _ he => he) hE hA fun _ _ _ hu => nomatch hu
  | cons u U ih =>
    rw [cexp_ask h u.1 u.2 fun _ => F, cexp_ask h u.1 u.2 fun _ => G]
    refine expect_mono_on (all_lazyE h _) fun r ⟨hw, hf, hr⟩ => ih hw fun t' E₀ hw' h1 h2 hE hA h3 => ?_
    have sub : ∀ e ∈ t, e ∈ r.2 := fun e he => by
      rcases hr with hr | ⟨-, -, hr⟩ <;> rw [hr]
      · exact he
      · exact List.mem_cons_of_mem _ he
    refine hFG t' E₀ hw' (fun e he => ?_) (fun e he => h2 e (sub e he)) hE hA fun E hEA v hv => ?_
    · rcases h1 e he with h1 | h1
      · rcases hr with hr | ⟨-, -, hr⟩ <;> rw [hr] at h1
        · exact .inl h1
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h1
      · exact .inr (List.mem_cons_of_mem _ h1)
    · rcases List.mem_cons.1 hv with rfl | hv
      · obtain ⟨e, he, hk, hx, -⟩ := find_some hf
        simp only [ite_true] at hk hx
        rw [← hk, ← hx, hEA e (h2 e he), hA e (h2 e he)]
      · exact h3 E hEA v hv

theorem cnt_le_within {t : Tab κ n} (h : WF t) {P : List (BitVec n)} (hP : Within t P) (k) : cnt k t ≤ P.length := by
  have h1 := lsum_le_of_subset (used_nodup h ⟨false, k, 0⟩) (l₂ := P) (f := fun _ => 1) (fun a ha => by
    simp only [used, List.mem_map, List.mem_filter] at ha
    obtain ⟨e, ⟨he, -⟩, rfl⟩ := ha
    exact hP e he) fun _ _ => by decide
  rw [lsum_const, lsum_const, used_length, Rat.mul_one, Rat.mul_one] at h1
  exact Rat.natCast_le_natCast.1 h1

theorem ratio_le {N a b : Rat} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b < N) : N / (N - a) ≤ N / (N - b) ∧ 1 ≤ N / (N - b) := by
  have h1 : 0 < N - b := by grind
  have h2 : 0 < N - a := by grind
  have i1 := Rat.inv_pos.2 h1
  have i2 := Rat.inv_pos.2 h2
  have x := Rat.mul_inv_cancel (N - b) (by grind)
  have y := Rat.mul_inv_cancel (N - a) (by grind)
  have hN : 0 ≤ N := by grind
  constructor
  · have : (N - a)⁻¹ ≤ (N - b)⁻¹ := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt i1) (Rat.le_of_lt i2)) (show 0 ≤ b - a by grind)
      have e : (N - b)⁻¹ * (N - a)⁻¹ * (b - a) = (N - b)⁻¹ - (N - a)⁻¹ := by grind
      rw [e] at this; grind
    simpa only [Rat.div_def] using Rat.mul_le_mul_of_nonneg_left this hN
  · have := Rat.mul_nonneg (show 0 ≤ b by grind) (Rat.le_of_lt i1)
    rw [Rat.div_def]; grind

theorem cast_lt_pow {m : Nat} (hn : m < 2 ^ n) : (m : Rat) < 2 ^ n := by
  have := Rat.natCast_lt_natCast.2 hn
  simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using this

theorem one_le_ratio {m : Nat} (hn : m < 2 ^ n) : (1 : Rat) ≤ 2 ^ n / (2 ^ n - m) :=
  (ratio_le Rat.natCast_nonneg Rat.le_refl (cast_lt_pow hn)).2

/-- Values at new pairs are almost independent and uniform. -/
theorem cexp_win {t : Tab κ n} (h : WF t) {P : List (BitVec n)} (hP : Within t P) {m : Nat} (hm : P.length ≤ m)
    (hn : m < 2 ^ n) {U : List (BitVec κ × BitVec n)} (hU : U.Nodup) (hUP : ∀ u ∈ U, u.2 ∈ P)
    (hf : ∀ e ∈ t, (e.k, e.x) ∉ U) {F : List (BitVec n) → Rat} (hF : ∀ l, 0 ≤ F l) :
    cexp t (fun E => F (U.map fun u => E.enc u.1 u.2)) ≤
      (2 ^ n / (2 ^ n - m)) ^ U.length * (mapList (fun _ => bits n) U : Prog Sig.empty _).expect F := by
  induction U generalizing t F with
  | nil =>
    simp only [List.map_nil, cexp_const h, List.length_nil, Rat.pow_zero, Rat.one_mul, mapList, expect_pure]
    exact Rat.le_refl
  | cons u U ih =>
    have hU' := List.nodup_cons.1 hU
    have hc : find ⟨true, u.1, u.2⟩ t = none := find_none.2 fun e he hk hx => hf e he (by
      simp only [ite_true] at hk hx; rw [hk, hx]; exact List.mem_cons_self ..)
    have hl : (used ⟨true, u.1, u.2⟩ t).length ≤ m := by
      rw [used_length]; exact Nat.le_trans (cnt_le_within h hP _) hm
    have γ1 := one_le_ratio hn
    have γp : (0 : Rat) ≤ (2 ^ n / (2 ^ n - m)) ^ U.length := Rat.pow_nonneg (by grind)
    have e := cexp_ask h u.1 u.2 fun a E => F (a :: U.map fun u => E.enc u.1 u.2)
    simp only [List.map_cons]
    rw [e, lazyE, hc]
    simp only [expect_bind, expect_pure, mapList, expect_bits]
    have g0 (a) : 0 ≤ (mapList (fun _ => bits n) U : Prog Sig.empty _).expect fun l => F (a :: l) :=
      expect_nonneg _ fun _ => hF _
    refine Rat.le_trans (expect_mono_on (all_permStep (by omega)) (g := fun a => (2 ^ n / (2 ^ n - m)) ^ U.length *
      (mapList (fun _ => bits n) U : Prog Sig.empty _).expect fun l => F (a :: l)) fun a ha => ?_) ?_
    · refine ih (wf_mk h hc ha) (fun e he => ?_) hU'.2 (fun v hv => hUP v (List.mem_cons_of_mem _ hv))
        (fun e he hm => ?_) (F := fun l => F (a :: l)) fun _ => hF _
      · rcases List.mem_cons.1 he with rfl | he
        · exact hUP u (List.mem_cons_self ..)
        · exact hP e he
      · rcases List.mem_cons.1 he with rfl | he
        · exact hU'.1 hm
        · exact hf e he (List.mem_cons_of_mem _ hm)
    · refine Rat.le_trans (expect_permStep_le (by omega) fun a => Rat.mul_nonneg γp (g0 a)) ?_
      rw [avg_mul_left, List.length_cons, Rat.pow_succ]
      have r := (ratio_le (N := 2 ^ n) Rat.natCast_nonneg (Rat.natCast_le_natCast.2 hl) (cast_lt_pow hn)).1
      have := Rat.mul_le_mul_of_nonneg_right r (Rat.mul_nonneg γp (avg_nonneg g0))
      grind

theorem mapList_const_map {S : Sig} {α β γ : Type} (p : Prog S γ) (e : α → β) (l : List α) :
    mapList (fun _ => p) (l.map e) = mapList (fun _ => p) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, mapList, ih]

theorem cexp_moment_list {P : List (BitVec n)} {m : Nat} (hm : P.length ≤ m)
    (hn : m < 2 ^ n) {Q : List (BitVec n)} (hQ : Q.Nodup) (hQP : ∀ x ∈ Q, x ∈ P)
    (A : BitVec κ → List (BitVec n) → Bool) {p z : Rat} (hz : 1 ≤ z)
    (hA : ∀ k, (mapList (fun _ => bits n) Q : Prog Sig.empty _).expect (fun l => ind (A k l = true)) ≤ p)
    (ks : List (BitVec κ)) (hks : ks.Nodup) {t : Tab κ n} (h : WF t) (hP : Within t P)
    (hf : ∀ e ∈ t, e.k ∈ ks → e.x ∉ Q) :
    cexp t (fun E => z ^ ks.countP fun k => A k (Q.map (E.enc k))) ≤
      (1 + (z - 1) * (2 ^ n / (2 ^ n - m)) ^ Q.length * p) ^ ks.length := by
  have γp : (0 : Rat) ≤ (2 ^ n / (2 ^ n - m)) ^ Q.length := Rat.pow_nonneg (by have := one_le_ratio hn; grind)
  have p0 : 0 ≤ p := Rat.le_trans (expect_nonneg _ fun _ => ind_nonneg _) (hA 0)
  generalize hγ : ((2 : Rat) ^ n / (2 ^ n - m)) ^ Q.length = γ at *
  have c0 : 0 ≤ 1 + (z - 1) * γ * p := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ z - 1 by grind) γp) p0; grind
  induction ks generalizing t with
  | nil => simp only [List.countP_nil, Rat.pow_zero, cexp_const h, List.length_nil]; exact Rat.le_refl
  | cons k ks ih =>
    have hk := List.nodup_cons.1 hks
    have w0 (l) : 0 ≤ 1 + (z - 1) * ind (A k l = true) := by
      have := Rat.mul_nonneg (show 0 ≤ z - 1 by grind) (ind_nonneg (A k l = true)); grind
    have e1 : (fun E : Cipher κ n => z ^ (k :: ks).countP fun k => A k (Q.map (E.enc k))) = fun E =>
        (fun l (E : Cipher κ n) => (1 + (z - 1) * ind (A k l = true)) * z ^ ks.countP fun k => A k (Q.map (E.enc k)))
          (Q.map (E.enc k)) E := by
      funext E
      rw [List.countP_cons]
      by_cases hA : A k (Q.map (E.enc k)) = true
      · simp only [hA, ite_true, ind_true, Rat.pow_succ]; grind
      · rw [ite_eq_right hA]; simp only [ind_false hA]; grind
    have e2 := cexp_reveal h k Q fun l _ => 1 + (z - 1) * ind (A k l = true)
    have cp := Rat.pow_nonneg (n := ks.length) c0
    rw [e1, cexp_reveal h k Q fun l (E : Cipher κ n) =>
      (1 + (z - 1) * ind (A k l = true)) * z ^ ks.countP fun k => A k (Q.map (E.enc k))]
    refine Rat.le_trans (expect_mono_on (all_reveal h k Q) (g := fun r => (1 + (z - 1) * γ * p) ^ ks.length *
      cexp r.2 fun _ => 1 + (z - 1) * ind (A k r.1 = true)) fun r ⟨hw, _, u, hu, _, hu'⟩ => ?_) ?_
    · rw [cexp_mul_left, cexp_const hw, Rat.mul_comm]
      refine Rat.mul_le_mul_of_nonneg_right (ih hk.2 hw (fun e he => ?_) fun e he hek => ?_) (w0 _)
      · rw [hu] at he
        rcases List.mem_append.1 he with he | he
        · exact hQP _ (hu' e he).2
        · exact hP e he
      · rw [hu] at he
        rcases List.mem_append.1 he with he | he
        · exact absurd ((hu' e he).1 ▸ hek) hk.1
        · exact hf e he (List.mem_cons_of_mem _ hek)
    · rw [expect_mul_left, ← e2, cexp_add, cexp_mul_left, cexp_const h, List.length_cons, Rat.pow_succ]
      refine Rat.mul_le_mul_of_nonneg_left ?_ cp
      have w := cexp_win h hP hm hn (U := Q.map fun x => (k, x)) (nodup_map_of_inj hQ fun a b h => (Prod.mk.inj h).2)
        (fun u hu => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu; exact hQP x hx)
        (fun e he hm => by
          obtain ⟨x, hx, h'⟩ := List.mem_map.1 hm
          obtain ⟨h1, h2⟩ := Prod.mk.inj h'
          exact hf e he (h1 ▸ List.mem_cons_self ..) (h2 ▸ hx))
        (F := fun l => ind (A k l = true)) fun _ => ind_nonneg _
      simp only [List.map_map, List.length_map, mapList_const_map, hγ, Function.comp_def] at w
      have w2 := Rat.le_trans w (Rat.mul_le_mul_of_nonneg_left (hA k) γp)
      have := Rat.mul_le_mul_of_nonneg_left w2 (show 0 ≤ z - 1 by grind)
      grind

/-- The number of keys for which an event at new points holds: exponential moment. -/
theorem cexp_moment {t : Tab κ n} (h : WF t) {P : List (BitVec n)} (hP : Within t P) {m : Nat} (hm : P.length ≤ m)
    (hn : m < 2 ^ n) {Q : List (BitVec n)} (hQ : Q.Nodup) (hQP : ∀ x ∈ Q, x ∈ P) (hf : ∀ e ∈ t, e.x ∉ Q)
    (A : BitVec κ → List (BitVec n) → Bool) {p z : Rat} (hz : 1 ≤ z)
    (hA : ∀ k, (mapList (fun _ => bits n) Q : Prog Sig.empty _).expect (fun l => ind (A k l = true)) ≤ p) :
    cexp t (fun E => z ^ (Enum.elems : List (BitVec κ)).countP fun k => A k (Q.map (E.enc k))) ≤
      (1 + (z - 1) * (2 ^ n / (2 ^ n - m)) ^ Q.length * p) ^ 2 ^ κ := by
  have := cexp_moment_list hm hn hQ hQP A hz hA Enum.elems Enum.nodup h hP fun e he _ => hf e he
  rwa [show (Enum.elems : List (BitVec κ)).length = 2 ^ κ from card_bitVec κ] at this

/-- `(1 + x)^N ≤ e^(N x) ≤ (2 + N x) / (2 − N x)` -/
theorem pow_le_pade {x : Rat} (hx : 0 ≤ x) (N : Nat) (h : N * x < 2) : (1 + x) ^ N ≤ (2 + N * x) / (2 - N * x) := by
  have key : (1 + x) ^ N * (2 - N * x) ≤ 2 + N * x := by
    induction N with
    | zero => simp; grind
    | succ N ih =>
      have hN : (0 : Rat) ≤ N * x := Rat.mul_nonneg Rat.natCast_nonneg hx
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at *
      have ih := ih (by grind)
      have hp : 0 ≤ (1 + x) ^ N := Rat.pow_nonneg (by grind)
      rw [Rat.pow_succ, Rat.add_mul (N : Rat) 1 x, Rat.one_mul] at *
      generalize (1 + x) ^ N = a at *
      generalize (N : Rat) * x = y at *
      have d : 0 < 2 - y := by grind
      have s1 := Rat.mul_le_mul_of_nonneg_right ih
        (Rat.mul_nonneg (show 0 ≤ 1 + x by grind) (show 0 ≤ 2 - (y + x) by grind))
      have s2 := Rat.mul_nonneg hx (show 0 ≤ y * y + 2 * x + x * y by
        have := Rat.mul_nonneg hN hN; have := Rat.mul_nonneg hx hN; grind)
      refine Rat.le_of_mul_le_mul_right (c := 2 - y) ?_ d
      grind
  have d : 0 < 2 - N * x := by grind
  refine Rat.le_of_mul_le_mul_right (c := 2 - N * x) ?_ d
  rwa [Rat.div_mul_cancel (by grind)]

theorem one_add_mul_le {x : Rat} (hx : 0 ≤ x) (m : Nat) : 1 + m * x ≤ (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + x by grind)
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) hx) hx
    rw [Rat.pow_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind

theorem slack : ((2 : Rat) ^ 128 / (2 ^ 128 - (2 ^ 22 : Nat))) ^ 32 ≤ 1 + 1 / 2 ^ 100 := by decide +kernel

end Faest.Ideal.Gs
