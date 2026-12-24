import Moulin.Proof.Intervals
import Moulin.Statement.Select
/-! # The two sets split the admitted cells

Each loop is read by the distance from the top cell. The 61 cells from the top down are admitted. -/
noncomputable section
namespace Moulin.Select
open Classical Intervals
variable {ρ : Row} {v : Fp}

theorem cells_spec (go : ℕ → List ℕ → Prop) {a : ℕ} (ha : a < 120) : ∀ n k J, k + n ≤ 100 → ∃ d ≤ n,
    (cells ρ v go n (down a k, J)).1 = down a (k + d) ∧ (cells ρ v go n (down a k, J)).2.length = J.length + d ∧
    (∀ x, x ∈ (cells ρ v go n (down a k, J)).2 ↔ x ∈ J ∨ ∃ i, k ≤ i ∧ i < k + d ∧ x = down a i) ∧
    (∀ i, k ≤ i → i < k + d → Admitted ρ v (down a i)) ∧
    (d < n → ¬ (go (down a (k + d)) (cells ρ v go n (down a k, J)).2 ∧ Admitted ρ v (down a (k + d)))) ∧
    (∀ i, k ≤ i → i < k + d → ∃ J' : List ℕ, J'.length + k = J.length + i ∧ go (down a i) J')
  | 0, k, J, _ => ⟨0, le_rfl, rfl, rfl, fun x => ⟨.inl, fun h => h.elim id fun ⟨_, _, _, _⟩ => by omega⟩,
      fun _ _ _ => by omega, fun h => by omega, fun _ _ _ => by omega⟩
  | n + 1, k, J, h => by
    rw [cells]
    split
    · next c =>
      have e : down (down a k) 1 = down a (k + 1) := by unfold down; omega
      obtain ⟨d, hd, h1, h2, h3, h4, h5, h6⟩ := cells_spec go ha n (k + 1) (down a k :: J) (by omega)
      have s : k + (d + 1) = k + 1 + d := by omega
      dsimp only at c ⊢
      rw [e]
      refine ⟨d + 1, by omega, s ▸ h1, by rw [h2, List.length_cons]; omega, fun x => ?_, fun i i1 i2 => ?_,
        fun l => s ▸ h5 (by omega), fun i i1 i2 => ?_⟩
      · rw [h3, List.mem_cons]
        constructor
        · rintro ((rfl | m) | ⟨i, i1, i2, rfl⟩)
          exacts [.inr ⟨k, le_rfl, by omega, rfl⟩, .inl m, .inr ⟨i, by omega, by omega, rfl⟩]
        · rintro (m | ⟨i, i1, i2, rfl⟩)
          · exact .inl (.inr m)
          · rcases Nat.eq_or_lt_of_le i1 with rfl | l
            exacts [.inl (.inl rfl), .inr ⟨i, l, by omega, rfl⟩]
      · rcases Nat.eq_or_lt_of_le i1 with rfl | l
        exacts [c.2, h4 i l (by omega)]
      · rcases Nat.eq_or_lt_of_le i1 with rfl | p
        · exact ⟨J, rfl, c.1⟩
        · obtain ⟨J', l, g⟩ := h6 i p (by omega)
          exact ⟨J', by rw [List.length_cons] at l; omega, g⟩
    · next c => exact ⟨0, by omega, rfl, rfl, fun x => ⟨.inl, fun h => h.elim id fun ⟨_, _, _, _⟩ => by omega⟩,
        fun _ _ _ => by omega, fun _ => c, fun _ _ _ => by omega⟩
theorem octets_spec {a : ℕ} (ha : a < 120) : ∀ n k J, k + 8 * n ≤ 100 → ∃ d ≤ n,
    (octets ρ v n (down a k, J)).1 = down a (k + 8 * d) ∧ (octets ρ v n (down a k, J)).2.length = J.length + d ∧
    (∀ x, x ∈ (octets ρ v n (down a k, J)).2 ↔ x ∈ J ∨ ∃ i < d, x = down a (k + 8 * i) / 8) ∧
    (∀ i, k ≤ i → i < k + 8 * d → Admitted ρ v (down a i)) ∧
    (d < n → ¬ ∀ i < 8, Admitted ρ v (down a (k + 8 * d + i)))
  | 0, k, J, _ => ⟨0, le_rfl, rfl, rfl, fun x => ⟨.inl, fun h => h.elim id fun ⟨_, _, _⟩ => by omega⟩,
      fun _ _ _ => by omega, fun h => by omega⟩
  | n + 1, k, J, h => by
    have e (i) (hi : i ≤ 8) : down (down a k) i = down a (k + i) := by unfold down; omega
    rw [octets]
    split
    · next c =>
      obtain ⟨d, hd, h1, h2, h3, h4, h5⟩ := octets_spec ha n (k + 8) (down a k / 8 :: J) (by omega)
      have s (d) : k + 8 * (d + 1) = k + 8 + 8 * d := by omega
      dsimp only at c ⊢
      rw [e 8 le_rfl]
      refine ⟨d + 1, by omega, s d ▸ h1, by rw [h2, List.length_cons]; omega, fun x => ?_, fun i i1 i2 => ?_,
        fun l => s d ▸ h5 (by omega)⟩
      · rw [h3, List.mem_cons]
        constructor
        · rintro ((rfl | m) | ⟨i, i1, rfl⟩)
          exacts [.inr ⟨0, by omega, rfl⟩, .inl m, .inr ⟨i + 1, by omega, by rw [s]⟩]
        · rintro (m | ⟨_ | i, i1, rfl⟩)
          exacts [.inl (.inr m), .inl (.inl rfl), .inr ⟨i, by omega, by rw [s]⟩]
      · by_cases l : i < k + 8
        · have := c (i - k) (by omega)
          rwa [e _ (by omega), show k + (i - k) = i by omega] at this
        · exact h4 i (by omega) (by omega)
    · next c => exact ⟨0, by omega, rfl, rfl, fun x => ⟨.inl, fun h => h.elim id fun ⟨_, _, _⟩ => by omega⟩,
        fun _ _ _ => by omega, fun _ h' => c fun i hi => by dsimp only; rw [e i hi.le]; exact h' i hi⟩
theorem eighth {a : ℕ} (ha : a < 120) (h : ∀ i < 7, down a i % 8 ≠ 7) : down a 7 % 8 = 7 := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  unfold down at *
  omega
variable [W : Fact (Wide ρ)]
theorem top_run (v : Fp) : top ρ v < 120 ∧ ∀ k ≤ 60, Admitted ρ v (down (top ρ v) k) := by
  have hx : v.val < 16476570255361 := ZMod.val_lt v
  have key : top ρ v < 120 ∧ Admitted ρ v (top ρ v) ∧ ¬ Admitted ρ v ((top ρ v + 1) % 120) := by
    unfold top
    cases h : (List.range 120).find? fun a => decide (Admitted ρ v a ∧ ¬ Admitted ρ v ((a + 1) % 120)) with
    | none =>
      obtain ⟨a, ha, h1, h2⟩ := free_top (ρ := ρ) v
      exact absurd (decide_eq_true ⟨h1 ha, fun m => h2 fun _ => m⟩) (List.find?_eq_none.1 h a (List.mem_range.2 ha))
    | some a =>
      have hp := List.find?_some h
      exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), of_decide_eq_true hp⟩
  obtain ⟨ha, h1, h2⟩ := key
  have R := run v.val _ hx ha ((adm_iff v ha).1 h1) fun m => h2 ((adm_iff v (Nat.mod_lt _ (by norm_num))).2 m)
  exact ⟨ha, fun k hk => (adm_iff v (Nat.mod_lt _ (by norm_num))).2 (R k hk).1⟩
/-- The walk takes m cells, then n octets, then l cells. -/
theorem shape (v : Fp) : ∃ m n l, m + l ≤ 7 ∧ n ≤ 7 ∧ 55 ≤ m + 8 * n + l ∧ 6 ≤ n ∧ down (top ρ v) m % 8 = 7 ∧
    (select ρ v).1.length = m + l ∧ (select ρ v).2.length = n ∧
    (∀ x, x ∈ (select ρ v).1 ↔ ∃ i, (i < m ∨ m + 8 * n ≤ i ∧ i < m + 8 * n + l) ∧ x = down (top ρ v) i) ∧
    (∀ x, x ∈ (select ρ v).2 ↔ ∃ i < n, x = down (top ρ v) (m + 8 * i) / 8) ∧
    ∀ i < m + 8 * n + l, Admitted ρ v (down (top ρ v) i) := by
  obtain ⟨ha, R⟩ := top_run (ρ := ρ) v
  have z : down (top ρ v) 0 = top ρ v := by unfold down; omega
  obtain ⟨m, hm, a1, a2, a3, a4, a5, a6⟩ := cells_spec (ρ := ρ) (v := v) (fun j _ => j % 8 ≠ 7) ha 7 0 [] (by omega)
  obtain ⟨n, hn, b1, b2, b3, b4, b5⟩ := octets_spec (ρ := ρ) (v := v) ha 7 m [] (by omega)
  obtain ⟨l, hl, c1, c2, c3, c4, c5, c6⟩ := cells_spec (ρ := ρ) (v := v) (fun _ J => J.length < 7) ha 7 (m + 8 * n)
    (cells ρ v (fun j _ => j % 8 ≠ 7) 7 (down (top ρ v) 0, [])).2 (by omega)
  rw [zero_add] at a1 a3 a4 a5 a6
  rw [List.length_nil, zero_add] at a2 b2
  have e : select ρ v = ((cells ρ v (fun _ J => J.length < 7) 7 (down (top ρ v) (m + 8 * n),
      (cells ρ v (fun j _ => j % 8 ≠ 7) 7 (down (top ρ v) 0, [])).2)).2, (octets ρ v 7 (down (top ρ v) m, [])).2) := by
    rw [← b1, ← a1, z]; rfl
  have m7 : down (top ρ v) m % 8 = 7 := by
    by_cases h : m < 7
    · exact not_not.1 fun n7 => a5 h ⟨n7, R m (by omega)⟩
    · rw [show m = 7 by omega] at a6 ⊢
      exact eighth ha fun i hi => (a6 i (Nat.zero_le _) hi).choose_spec.2
  have n6 : 6 ≤ n ∧ (n = 6 → 6 ≤ m) := by
    constructor
    · by_contra h; exact b5 (by omega) fun i hi => R _ (by omega)
    · intro h; by_contra h'; exact b5 (by omega) fun i hi => R _ (by omega)
  rw [a2] at c2 c6
  have ml : m + l ≤ 7 := by
    rcases Nat.eq_zero_or_pos l with rfl | p
    · omega
    · obtain ⟨J', h1, h2⟩ := c6 (m + 8 * n + l - 1) (by omega) (by omega)
      clear c3 a3 b3 a6 c6 a5 b5 c5
      omega
  have tot : 55 ≤ m + 8 * n + l := by
    by_contra h
    exact c5 (by omega) ⟨by rw [c2]; omega, R _ (by omega)⟩
  refine ⟨m, n, l, ml, hn, tot, n6.1, m7, by rw [e, c2], by rw [e, b2], fun x => ?_, fun x => ?_, fun i hi => ?_⟩
  · rw [e, c3, a3]
    constructor
    · rintro ((h | ⟨i, -, h, rfl⟩) | ⟨i, h1, h2, rfl⟩)
      exacts [absurd h List.not_mem_nil, ⟨i, .inl h, rfl⟩, ⟨i, .inr ⟨h1, h2⟩, rfl⟩]
    · rintro ⟨i, h | h, rfl⟩
      exacts [.inl (.inr ⟨i, Nat.zero_le _, h, rfl⟩), .inr ⟨i, h.1, h.2, rfl⟩]
  · rw [e, b3]; simp
  · by_cases h1 : i < m
    · exact a4 i (Nat.zero_le _) h1
    · by_cases h2 : i < m + 8 * n
      exacts [b4 i (by omega) h2, c4 i (by omega) hi]
theorem holds (v : Fp) : (∀ d j, j < 120 → Opens ρ v d j → Admitted ρ v j) ∧
    (∀ d d' j, Opens ρ v d j → Opens ρ v d' j → d = d') ∧ (select ρ v).1.length ≤ 7 ∧ (select ρ v).2.length ≤ 7 ∧
    ∀ i < 55, ∃ d, Opens ρ v d (down (top ρ v) i) := by
  obtain ⟨m, n, l, ml, hn, tot, n6, m7, l1, l2, s1, s2, adm⟩ := shape (ρ := ρ) v
  have ha := (top_run (ρ := ρ) v).1
  have o0 (j) : Opens ρ v 0 j ↔ j ∈ (select ρ v).1 := by rw [Opens, if_pos rfl]
  have o1 (j) : Opens ρ v 1 j ↔ j / 8 ∈ (select ρ v).2 := by rw [Opens, if_neg (by decide)]
  generalize top ρ v = a at *
  have both (j) (h0 : Opens ρ v 0 j) (h1 : Opens ρ v 1 j) : False := by
    obtain ⟨i, hi, rfl⟩ := (s1 _).1 ((o0 j).1 h0)
    obtain ⟨i', hi', e⟩ := (s2 _).1 ((o1 _).1 h1)
    clear s1 s2 adm o0 o1 h0 h1
    unfold down at *
    omega
  refine ⟨fun d j hj h => ?_, fun d d' j h h' => ?_, by omega, by omega, fun i hi => ?_⟩
  · fin_cases d
    · obtain ⟨i, hi, rfl⟩ := (s1 _).1 ((o0 j).1 h)
      exact adm i (by omega)
    · obtain ⟨i, hi, e⟩ := (s2 _).1 ((o1 j).1 h)
      have := adm (m + 8 * i + (7 - j % 8)) (by omega)
      rwa [show down a (m + 8 * i + (7 - j % 8)) = j by clear s1 s2 adm o0 o1 both h this; unfold down at *; omega] at this
  · fin_cases d <;> fin_cases d'
    exacts [rfl, (both j h h').elim, (both j h' h).elim, rfl]
  · by_cases h : i < m ∨ m + 8 * n ≤ i
    · exact ⟨0, (o0 _).2 ((s1 _).2 ⟨i, by omega, rfl⟩)⟩
    · exact ⟨1, (o1 _).2 ((s2 _).2 ⟨(i - m) / 8, by omega, by clear s1 s2 adm o0 o1 both; unfold down at *; omega⟩)⟩
theorem split : Claim := fun ρ hρ =>
  have : Fact (Wide ρ) := ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl <;> norm_num [Wide, Row.small, Row.large]⟩
  ⟨⟨⟨Opens ρ, fun v => (holds v).1, fun v => (holds v).2.1, fun v =>
    have ⟨d, h⟩ := (holds (ρ := ρ) v).2.2.2.2 0 (by norm_num)
    ⟨d, _, Nat.mod_lt _ (by norm_num), h⟩⟩, rfl⟩, fun v => (holds v).2.2⟩
end Moulin.Select
