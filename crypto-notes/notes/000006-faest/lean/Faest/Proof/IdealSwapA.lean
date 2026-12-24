import Faest.Proof.IdealCore
import Faest.Proof.MuPrpIdeal
import Faest.Proof.TreeMuMath
/-! Forgetting the log, and distinct blocks against independent blocks. -/
namespace Faest.Ideal.Swap
open Prog hiding pure bind
variable {κ : Nat} {S : Sig} {α β σ : Type} {H : Handler S (ChalSig κ) σ} {I : σ → Prop} {wrong isCall : S.Q → Bool}
  {ν b n : Nat}

theorem logged_forget (D : Draw) (P : Prog (ChalSig κ) β) (l) (g : β → Rat) :
    (P.simulate (logged D) l).expect (fun r => g r.1) = (P.lift (S := ChalSig κ) fun c => D c.2).expect g := by
  induction P generalizing l with
  | pure a => rfl
  | unif m k ih => simp only [simulate_unif, lift_unif, expect_unif, ih]
  | query q k ih => simp only [simulate_query, lift_query, logged, expect_bind, expect_pure, ih]

theorem world_forget (D : Draw) (B : Prog (S.cipher κ 128) α) (s t cs) (g : α → Rat) :
    (B.simulate (world H D) (s, t, cs)).expect (fun r => g r.1) =
      (B.simulate (withLazy (plain H D)) (s, t)).expect fun r => g r.1 := by
  induction B generalizing s t cs with
  | pure a => rfl
  | unif m k ih => simp only [simulate_unif, expect_unif, ih]
  | query q k ih =>
    cases q with
    | inl q =>
      simp only [simulate_query, world, withLazy, expect_bind, expect_pure, ih]
      exact logged_forget D (H q s) [] fun r =>
        ((k r.1).simulate (withLazy (plain H D)) (r.2, t)).expect fun r => g r.1
    | inr c => simp only [simulate_query, world, withLazy, expect_bind, expect_pure, ih]

theorem exists_of_all {P : α → Prop} {p : Prog Sig.empty α} (h : All P p) : ∃ a, P a := by
  induction p with
  | pure a => exact ⟨a, h⟩
  | unif m k ih => exact ih 0 (h 0)
  | query q _ _ => exact nomatch q

abbrev size (l : List (Chal κ)) : Nat := (l.flatMap (·.ins)).length

theorem size_mono (D : Draw) (P : Prog (ChalSig κ) β) (l) :
    All (fun r => size l ≤ size r.2 ∧ l.length ≤ r.2.length) (P.simulate (logged D) l) :=
  all_simulate (I := fun l' => size l ≤ size l' ∧ l.length ≤ l'.length) (fun q s hs => all_bind.2 (all_of_forall (fun ys => by
    simp only [all_pure, size, List.flatMap_cons, List.length_append, List.length_cons] at *; omega) _)) P
    ⟨Nat.le_refl _, Nat.le_refl _⟩

def ratio (n : Nat) : Rat := if n < 2 ^ 128 then 2 ^ 128 / (2 ^ 128 - n) else 1

theorem cast_lt {n : Nat} (h : n < 2 ^ 128) : (n : Rat) < 2 ^ 128 := by
  have := Rat.natCast_lt_natCast.2 h; rwa [Rat.natCast_pow] at this

theorem one_le_ratio (n : Nat) : 1 ≤ ratio n := by
  unfold ratio; split
  · exact (pi_ratio_le (Nat.le_refl _) (cast_lt ‹_›)).2
  · exact Rat.le_refl

theorem draw_le {xs : List Block} (hx : xs.Nodup) (hn : xs.length ≤ n) (h : xs.length = 0 ∨ n < 2 ^ 128)
    {g : List Block → Rat} (hg : ∀ ys, 0 ≤ g ys) :
    (drawPerm xs).expect g ≤ ratio n ^ xs.length * (drawUnif xs).expect g := by
  rcases h with h | h
  · obtain rfl := List.length_eq_zero_iff.1 h
    exact pi_one_le_mul (pi_one_le_pow (one_le_ratio n) _) (hg _)
  · have := pi_perm_list id h xs [] (by simpa using hx) (fun _ _ => rfl) (by simpa using hn) g hg
    simpa only [drawPerm, drawUnif, ratio, ite_eq_left h, expect_bind, expect_pure, id] using this

abbrev Small (n : Nat) (P : Prog (ChalSig κ) β) : Prop :=
  P.AtMost (S := ChalSig κ) (fun c => !(decide c.2.Nodup && decide (c.2.length ≤ n))) 0

theorem small_query {q : (ChalSig κ).Q} {k : List Block → Prog (ChalSig κ) β} (h : Small n (.query q k)) :
    q.2.Nodup ∧ q.2.length ≤ n ∧ ∀ r, Small n (k r) := by
  have ⟨h1, h2⟩ := atMost_query.1 h
  have : (!(decide q.2.Nodup && decide (q.2.length ≤ n))) = false := by
    cases e : (!(decide q.2.Nodup && decide (q.2.length ≤ n)))
    · rfl
    · exact absurd (h1 e) (by decide)
  rw [this] at h2
  simp at this
  exact ⟨this.1, this.2, h2⟩

theorem pow_add' (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem call_le (P : Prog (ChalSig κ) β) (hP : Small n P) (l) (j : Nat) (hj : j = 0 ∨ n < 2 ^ 128)
    (h : All (fun r => size r.2 ≤ size l + j) (P.simulate (logged drawUnif) l)) {g} (hg : ∀ r, 0 ≤ g r) :
    (P.simulate (logged drawPerm) l).expect g ≤ ratio n ^ j * (P.simulate (logged drawUnif) l).expect g := by
  induction P generalizing l j with
  | pure a => exact pi_one_le_mul (pi_one_le_pow (one_le_ratio n) _) (hg _)
  | unif m k ih =>
    simp only [simulate_unif, expect_unif, ← avg_mul_left]
    exact avg_mono fun i => ih i (hP i) l j hj (h i)
  | query q k ih =>
    have ⟨h1, h2, h3⟩ := small_query hP
    simp only [simulate_query, logged, bind_assoc', pure_bind', expect_bind, all_bind] at h ⊢
    have e (ys) : size (⟨q.1, q.2, ys⟩ :: l : List (Chal κ)) = q.2.length + size l := by simp [size]
    have hl : q.2.length ≤ j := by
      obtain ⟨ys, hy⟩ := exists_of_all h
      obtain ⟨r, hr, hr', -⟩ := exists_of_all (hy.and (size_mono drawUnif _ _))
      rw [e] at hr'; omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
    refine Rat.le_trans (draw_le h1 h2 (by omega) fun _ => expect_nonneg _ hg) ?_
    rw [pow_add', Rat.mul_assoc, ← expect_mul_left _ (ratio n ^ i)]
    refine Rat.mul_le_mul_of_nonneg_left (expect_mono_on h fun ys hy => ih ys (h3 ys) _ i (by omega) ?_)
      (Rat.le_trans (by decide) (pi_one_le_pow (one_le_ratio n) _))
    exact hy.mono fun r hr => by rw [e]; omega

theorem asks_inl {P : S.Q → Bool} {q : S.Q} {k : S.R q → Prog (S.cipher κ 128) α} {m}
    (h : Asks (Prog.query (S := S.cipher κ 128) (.inl q) k) P m) :
    (P q = true → 1 ≤ m) ∧ ∀ r, (k r).Asks P (if P q then m - 1 else m) := atMost_query.1 h

theorem asks_inr {P : S.Q → Bool} {c} {k : Block → Prog (S.cipher κ 128) α} {m}
    (h : Asks (Prog.query (S := S.cipher κ 128) (.inr c) k) P m) (r) : (k r).Asks P m := (atMost_query.1 h).2 r

theorem asks_zero {P : S.Q → Bool} {q : S.Q} {k : S.R q → Prog (S.cipher κ 128) α}
    (h : Asks (Prog.query (S := S.cipher κ 128) (.inl q) k) P 0) : P q = false ∧ ∀ r, (k r).Asks P 0 := by
  have ⟨h1, h2⟩ := asks_inl h
  cases e : P q
  · exact ⟨rfl, by simpa [e] using h2⟩
  · exact absurd (h1 e) (by decide)

theorem world_le (h : Sized H I wrong isCall ν b n) (B : Prog (S.cipher κ 128) α) (hB : B.Asks wrong 0) (m : Nat)
    (hq : B.Asks isCall m) (hm : b * m = 0 ∨ n < 2 ^ 128) (s t cs) (hs : I s) {g} (hg : ∀ r, 0 ≤ g r) :
    (B.simulate (world H drawPerm) (s, t, cs)).expect g ≤
      ratio n ^ (b * m) * (B.simulate (world H drawUnif) (s, t, cs)).expect g := by
  have one (j) := pi_one_le_pow (one_le_ratio n) j
  induction B generalizing m s t cs with
  | pure a => exact pi_one_le_mul (one _) (hg _)
  | unif j k ih =>
    simp only [simulate_unif, expect_unif, ← avg_mul_left]
    exact avg_mono fun i => ih i (hB i) m (hq i) hm s t cs hs
  | query q k ih =>
    cases q with
    | inr c =>
      simp only [simulate_query, world, expect_bind, expect_pure]
      rw [← expect_mul_left]
      exact expect_mono _ fun r => ih r.1 (asks_inr hB _) m (asks_inr hq _) hm _ _ _ hs
    | inl q =>
      have ⟨w, hB'⟩ := asks_zero hB
      have ⟨c1, c2⟩ := asks_inl hq
      have ha := h.all drawUnif q s w hs
      obtain ⟨j, m', e, hk, hj⟩ : ∃ j m', b * m = j + b * m' ∧ (∀ r, (k r).Asks isCall m') ∧
          All (fun r => size r.2 ≤ size ([] : List (Chal κ)) + j) (call H drawUnif q s) := by
        cases e : isCall q
        · refine ⟨0, m, by omega, by simpa [e] using c2, ha.mono fun r hr => ?_⟩
          have : r.2 = [] := by simpa [e] using hr.2.2.1
          simp [this]
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (c1 e)
          exact ⟨b, m', by rw [Nat.mul_succ]; omega, by simpa [e] using c2, ha.mono fun r hr => by
            simpa [size] using hr.2.2.2⟩
      simp only [simulate_query, world, expect_bind, expect_pure]
      refine Rat.le_trans (call_le (H q s) (h.small q s w hs) [] j (by omega) hj fun _ => expect_nonneg _ hg) ?_
      rw [e, pow_add', Rat.mul_assoc, ← expect_mul_left _ (ratio n ^ (b * m'))]
      exact Rat.mul_le_mul_of_nonneg_left (expect_mono_on ha fun r hr =>
        ih _ (hB' _) m' (hk _) (by omega) _ _ _ hr.1) (Rat.le_trans (by decide) (one _))

theorem ratio_le {qs : Nat} (hn : qs * b * n < 2 ^ 128) : ratio n ^ (b * qs) ≤ Ctx.gammaHidden b n qs := by
  have hc := cast_lt hn
  have hp : 0 < 1 - ((qs * b * n : Nat) : Rat) / 2 ^ 128 := by grind
  have hb : ratio n ^ (b * qs) * (1 - ((qs * b * n : Nat) : Rat) / 2 ^ 128) ≤ 1 := by
    by_cases h : n < 2 ^ 128
    · have hn' := cast_lt h
      have h0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
      have e1 : (2 ^ 128 - n : Rat) * (2 ^ 128 - n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
      have := bernoulli (ρ := ratio n) (x := n / 2 ^ 128) (by grind) (by have := one_le_ratio n; grind)
        (by simp only [ratio, ite_eq_left h, Rat.div_def]; grind) (b * qs)
      have e3 : ((b * qs : Nat) : Rat) * (n / 2 ^ 128) = ((qs * b * n : Nat) : Rat) / 2 ^ 128 := by
        push_cast; grind
      rwa [e3] at this
    · have : qs * b = 0 := by
        rcases Nat.eq_zero_or_pos (qs * b) with h0 | h0
        · exact h0
        · have := Nat.mul_le_mul_right n h0; omega
      rw [Nat.mul_comm b, this]; simp; grind
  unfold Ctx.gammaHidden
  generalize 1 - ((qs * b * n : Nat) : Rat) / 2 ^ 128 = y at *
  have hy : 0 < y⁻¹ := Rat.inv_pos.2 hp
  have e4 : y * y⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt hy)
  rw [Rat.mul_assoc, e4, Rat.mul_one] at this
  rw [Rat.div_def 1]; exact this

end Faest.Ideal.Swap
