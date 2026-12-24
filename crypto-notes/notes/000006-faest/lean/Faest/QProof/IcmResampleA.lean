import Faest.QProof.IcmPot
/-! The potential along a run on a state that depends on the cipher. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal
variable {S : Sig} {κ n m d : Nat} {α σ : Type} {H : Fn m} {h : Handler S Sig.empty σ}

theorem runC_null {Gc Gq : Orc σ κ n} {K : α → σ → QState d → Rat} (hK : ∀ a s, K a s (fun _ => 0) = 0)
    (B : CP S κ n m d α) (s) : runC H h Gc Gq B s (fun _ => 0) K = 0 := by
  induction B generalizing s with
  | pure a => exact hK a s
  | unif j k ih => simp only [runC, ih, avg_zero]
  | query q k ih =>
    cases q with
    | ask q => simp only [runC, ih, expect_const]
    | call c => exact ih _ s
    | super u => exact ih () s
  | gate U _ k ih =>
    have : applyGate U (fun _ => 0) = fun _ => 0 := by funext i; simp [applyGate_eq, lsum_zero]
    simp only [runC, this, ih]
  | measure b k ih =>
    have : ∀ v, cut b v (fun _ => 0) = fun _ => 0 := fun v => by funext i; simp [cut]
    simp only [runC, this, ih, Rat.add_zero]
  | qquery x put _ k ih => exact ih s

theorem split_part {f : BitVec n → QState d → Rat} (hf : ∀ r, f r (fun _ => 0) = 0) (c : CipherQ κ n)
    (Ψ : CState κ n d) (E) : f (E.answer c) (Ψ E) = lsum Enum.elems fun r => f r (part c r Ψ E) := by
  have e : ∀ r, f r (part c r Ψ E) = ind (r = E.answer c) * f (E.answer c) (Ψ E) := fun r => by
    by_cases e : E.answer c = r
    · have : part c r Ψ E = Ψ E := by funext w; simp [part, e]
      rw [this, ind_true e.symm, e, Rat.one_mul]
    · have : part c r Ψ E = fun _ => 0 := by funext w; simp [part, e]
      rw [this, hf, ind_false fun k => e k.symm, Rat.zero_mul]
  simp only [e, lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.one_mul]

theorem nn_nonneg' (Ψ : CState κ n d) : 0 ≤ nn Ψ := expect_nonneg _ fun _ => qnorm_nonneg _

theorem step_le {x y P P' N N' a e g : Rat} (ha : 0 ≤ a) (he : 0 ≤ e) (hg : 0 ≤ g) (hP : P' ≤ P) (hN : N' ≤ N)
    (k : x ≤ y + a * (P' + e * N') + g * N') : x ≤ y + a * (P + e * N) + g * N := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hN he
  have h2 := Rat.mul_le_mul_of_nonneg_left (show P' + e * N' ≤ P + e * N by grind) ha
  have h3 := Rat.mul_le_mul_of_nonneg_left hN hg
  grind

theorem joint {K0 K1 : Cipher κ n → α → σ → QState d → Rat} (z0 : ∀ E a s, K0 E a s (fun _ => 0) = 0)
    (z1 : ∀ E a s, K1 E a s (fun _ => 0) = 0) {a b g : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (leaf : ∀ x s (R : Rec κ n) (Ψ : CState κ n d), icm (fun E => K0 E x s (Ψ E)) ≤
      icm (fun E => K1 E x s (Ψ E)) + a * pot R Ψ + (b + g * R.length) * nn Ψ)
    (B : CP S κ n m d α) {q c : Nat} (hB : B.Calls q c) (s) (R : Rec κ n) (Ψ : CState κ n d) :
    icm (fun E => runC H h (ans E) (ans E) B s (Ψ E) (K0 E)) ≤ icm (fun E => runC H h (ans E) (ans E) B s (Ψ E) (K1 E)) +
      a * (pot R Ψ + q * (8 / (2 ^ κ * 2 ^ n)) * nn Ψ) + (b + g * (R.length + c)) * nn Ψ := by
  have he : (0 : Rat) ≤ 8 / (2 ^ κ * 2 ^ n) :=
    Rat.le_of_lt (div_pos' (by decide) (Rat.mul_pos (Rat.pow_pos (by decide)) (Rat.pow_pos (by decide))))
  generalize hε : (8 : Rat) / (2 ^ κ * 2 ^ n) = ε at he ⊢
  have hq : ∀ q : Nat, 0 ≤ (q : Rat) * ε := fun q => Rat.mul_nonneg Rat.natCast_nonneg he
  have hc : ∀ (l c : Nat), 0 ≤ b + g * ((l : Rat) + c) := fun l c => by
    have := Rat.mul_nonneg hg (Rat.add_nonneg (Rat.natCast_nonneg (a := l)) (Rat.natCast_nonneg (a := c))); grind
  obtain ⟨h1, h2⟩ := hB
  induction B generalizing s R Ψ q c with
  | pure x =>
    have := leaf x s R Ψ
    have h3 := Rat.mul_nonneg ha (Rat.mul_nonneg (hq q) (nn_nonneg' Ψ))
    have h4 := Rat.mul_nonneg (Rat.mul_nonneg hg (Rat.natCast_nonneg (a := c))) (nn_nonneg' Ψ)
    simp only [runC]; grind
  | unif j k ih =>
    simp only [runC, icm, expect_avg_comm]
    have := avg_mono fun i => ih i s R Ψ (h1 i) (h2 i)
    simpa only [avg_add, avg_const, icm] using this
  | query u k ih =>
    cases u with
    | ask u =>
      simp only [runC, icm]
      rw [expect_comm, expect_comm (idealCipher κ n)]
      have := expect_mono (h u s) fun r => ih r.1 r.2 R Ψ (h1 r.1) (h2 r.1)
      simpa only [expect_add, expect_const, icm] using this
    | call u =>
      obtain ⟨c1, h2⟩ := h2
      obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have e0 := fun E => split_part (f := fun r ψ => runC H h (ans E) (ans E) (k r) s ψ (K0 E))
        (fun r => runC_null (z0 E) _ _) u Ψ E
      have e1 := fun E => split_part (f := fun r ψ => runC H h (ans E) (ans E) (k r) s ψ (K1 E))
        (fun r => runC_null (z1 E) _ _) u Ψ E
      have e2 : nn Ψ = lsum Enum.elems fun r => nn (part u r Ψ) := by
        simp only [nn, icm, ← expect_lsum]
        exact congrArg _ (funext fun E => split_part (f := fun _ ψ => qnorm ψ) (fun _ => qnorm_zero) u Ψ E)
      have := lsum_mono (l := Enum.elems) fun r _ => ih r s (point u r :: R) (part u r Ψ) (h1 r) (h2 r)
      simp only [lsum_add, lsum_mul_left, ← e2, icm, ← expect_lsum, ← e0, ← e1, List.length_cons,
        Nat.add_sub_cancel] at this
      have h5 := Rat.mul_le_mul_of_nonneg_left (pot_call (R := R) (Ψ := Ψ) u) ha
      simp only [runC, icm]
      simp only [Rat.natCast_add] at this ⊢
      grind
    | super u =>
      obtain ⟨c1, h1⟩ := h1
      obtain ⟨q, rfl⟩ : ∃ c', q = c' + 1 := ⟨q - 1, by omega⟩
      have := ih () s R (fun E => sup u E.answer (Ψ E)) (h1 ()) (h2 ())
      have e : nn (fun E => sup u E.answer (Ψ E)) = nn Ψ := by simp only [nn, qn_sup]
      have h5 := Rat.mul_le_mul_of_nonneg_left (pot_super (R := R) (Ψ := Ψ) u) ha
      rw [hε] at h5
      simp only [e, Nat.add_sub_cancel] at this
      simp only [runC, Rat.natCast_add]
      grind
  | gate U hU k ih =>
    exact step_le ha (hq q) (hc _ _) (pot_map (g := applyGate U) (gate_short hU))
      (expect_mono _ fun E => hU _) (ih s R (fun E => applyGate U (Ψ E)) h1 h2)
  | measure t k ih =>
    have k1 := ih true s R (fun E => cut t true (Ψ E)) (h1 _) (h2 _)
    have k0 := ih false s R (fun E => cut t false (Ψ E)) (h1 _) (h2 _)
    have e := pot_cut (R := R) (Ψ := Ψ) t
    have e2 : nn (fun E => cut t true (Ψ E)) + nn (fun E => cut t false (Ψ E)) = nn Ψ := by
      simp only [nn, icm, ← expect_add, qnorm_cut]
    simp only [runC, icm, expect_add] at k1 k0 ⊢
    rw [← e, ← e2]; grind
  | qquery x put hk k ih =>
    simp only [QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h1 h2
    exact step_le ha (hq q) (hc _ _)
      (pot_map (g := fun ψ w => ψ (put (H (x w)) w)) fun ψ χ => Std.le_of_eq (qnorm_put hk H (qsub ψ χ)))
      (expect_mono _ fun E => Std.le_of_eq (qnorm_put hk H _)) (ih s R (fun E w => Ψ E (put (H (x w)) w)) h1 h2)

end Faest.QI
