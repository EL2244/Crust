import Mathlib
namespace RankKraft

def Path {X} (R : X → X → Prop) : Nat → X → Prop
  | 0, _ => True
  | n + 1, y => ∃ x, R x y ∧ Path R n x

theorem rank_iff_no_path {X} (R : X → X → Prop) (G : Nat) : (∀ x, ¬ Path R G x) ↔ ∃ ρ : X → Fin G, ∀ x y, R x y → ρ x < ρ y := by
  classical
  constructor
  · intro h
    have sp : ∀ x, Path R (Nat.findGreatest (Path R · x) G) x := fun x => Nat.findGreatest_spec (P := (Path R · x)) (Nat.zero_le G) trivial
    have lt : ∀ x, Nat.findGreatest (Path R · x) G < G := fun x =>
      lt_of_le_of_ne (Nat.findGreatest_le G) fun e => h x (e ▸ sp x)
    refine ⟨fun x => ⟨_, lt x⟩, fun x y r => ?_⟩
    exact Nat.le_findGreatest (P := (Path R · y)) (lt x) ⟨x, r, sp x⟩
  · rintro ⟨ρ, h⟩ x p
    have : ∀ n x, Path R n x → n ≤ (ρ x).val := by
      intro n
      induction n with
      | zero => intro _ _; omega
      | succ n ih => rintro y ⟨x, r, p⟩; have := ih x p; have : (ρ x).val < (ρ y).val := h x y r; omega
    have := this G x p; have := (ρ x).isLt; omega

theorem climb (ρ : Nat → Nat) (n : Nat) (h : ∀ s, 1 ≤ s → 2 * s ≤ n → ρ s < ρ (2 * s)) : ∀ k, 2 ^ k ≤ n → ρ 1 + k ≤ ρ (2 ^ k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih => intro q; rw [pow_succ'] at q ⊢; have := ih (by omega); have := h (2 ^ k) (Nat.two_pow_pos k) q; omega

theorem rank_log_floor (G n : Nat) (hn : n ≠ 0) (ρ : Nat → Fin G) (h : ∀ s, 1 ≤ s → 2 * s ≤ n → ρ s < ρ (2 * s)) : Nat.log 2 n < G := by
  have := climb (fun s => (ρ s).val) n h _ (Nat.pow_log_le_self 2 hn)
  have := (ρ (2 ^ Nat.log 2 n)).isLt; omega

theorem rank_product_floor (G n K : Nat) (hn : n ≠ 0) (ρ : Nat → Nat → Fin G) (h : ∀ a s, a ≤ K → 1 ≤ s → 2 * s ≤ n → ρ s a < ρ (2 * s) a)
    (c : ∀ a s, a < K → 1 ≤ s → s ≤ n → ρ s a < ρ 1 (a + 1)) : (K + 1) * (Nat.log 2 n + 1) ≤ G := by
  have up : ∀ a, a ≤ K → (ρ 1 a).val + Nat.log 2 n ≤ (ρ (2 ^ Nat.log 2 n) a).val := fun a ha =>
    climb (fun s => (ρ s a).val) n (fun s => h a s ha) _ (Nat.pow_log_le_self 2 hn)
  have : ∀ a, a ≤ K → a * (Nat.log 2 n + 1) ≤ (ρ 1 a).val := by
    intro a
    induction a with
    | zero => intro _; omega
    | succ a ih =>
      intro q
      have := ih (by omega); have := up a (by omega)
      have : (ρ (2 ^ Nat.log 2 n) a).val < (ρ 1 (a + 1)).val := c a _ (by omega) (Nat.two_pow_pos _) (Nat.pow_log_le_self 2 hn)
      rw [Nat.add_mul]; omega
  have := this K le_rfl; have := up K le_rfl; have := (ρ (2 ^ Nat.log 2 n) K).isLt
  rw [Nat.add_mul]; omega

/-- the bound of theorem rank_product_floor is met by a (log n + 1) + log s -/
theorem product_tight (n K : Nat) : let ρ := fun s a => a * (Nat.log 2 n + 1) + Nat.log 2 s
    (∀ a s, a ≤ K → s ≤ n → ρ s a < (K + 1) * (Nat.log 2 n + 1)) ∧ (∀ a s, 1 ≤ s → ρ s a < ρ (2 * s) a) ∧ (∀ a s s', s ≤ n → ρ s a < ρ s' (a + 1)) := by
  intro ρ
  refine ⟨fun a s ha hs => ?_, fun a s hs => ?_, fun a s s' hs => ?_⟩
  · have := Nat.log_mono_right (b := 2) hs; have := Nat.mul_le_mul_right (Nat.log 2 n + 1) ha
    simp only [ρ]; rw [Nat.add_mul]; omega
  · have : Nat.log 2 (2 * s) = Nat.log 2 s + 1 := by rw [Nat.mul_comm]; exact Nat.log_mul_base (by omega) (by omega)
    simp only [ρ]; omega
  · have := Nat.log_mono_right (b := 2) hs
    simp only [ρ]; rw [Nat.add_mul]; omega

theorem no_back {X} {G} (R : X → X → Prop) (h : ∀ x, ¬ Path R G x) (x y : X) (a : R x y) : ¬ R y x := fun b => by
  obtain ⟨ρ, r⟩ := (rank_iff_no_path R G).1 h
  exact absurd (r x y a) (not_lt.2 (r y x b).le)

/-! arity q: k slots, each an input of generation at most r or one step over q slots a generation lower; a release at g + 1 is Fit q q A g -/
inductive Fit (q : Nat) : Nat → Multiset Nat → Nat → Prop
  | nil (k r) : Fit q k 0 r
  | asis (k A r x) : x ≤ r → Fit q k A r → Fit q (k + 1) (x ::ₘ A) r
  | step (k A B r) : Fit q q B r → Fit q k A (r + 1) → Fit q (k + 1) (B + A) (r + 1)

theorem Fit.need {q k A r} (hq : 1 ≤ q) (h : Fit q k A r) : (∀ x ∈ A, x ≤ r) ∧ (A.map (q ^ ·)).sum ≤ k * q ^ r := by
  induction h with
  | nil => simp
  | asis k A r x hx _ ih =>
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hy with rfl | m
      · exact hx
      · exact ih.1 y m
    · have := Nat.pow_le_pow_right hq hx; have := ih.2
      rw [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul]; omega
  | step k A B r _ _ iB iA =>
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases Multiset.mem_add.1 hy with m | m
      · have := iB.1 y m; omega
      · exact iA.1 y m
    · have b := iB.2; have := iA.2
      rw [← pow_succ'] at b
      rw [Multiset.map_add, Multiset.sum_add, Nat.add_mul]; omega

theorem Fit.inv {q k A r} (h : Fit q k A r) : A = 0 ∨ ∃ k' A1 A2, k = k' + 1 ∧ A = A1 + A2 ∧ Fit q k' A2 r ∧ ∀ n C, Fit q n C r → Fit q (n + 1) (A1 + C) r := by
  cases h with
  | nil => exact .inl rfl
  | asis k A r x hx h => exact .inr ⟨k, {x}, A, rfl, by simp, h, fun n C c => by simpa using Fit.asis n C r x hx c⟩
  | step k A B r hB h => exact .inr ⟨k, B, A, rfl, rfl, h, fun n C c => Fit.step n C B r hB c⟩

theorem Fit.cut {q r m} : ∀ n A, Fit q (m + n) A r → ∃ A1 A2, A = A1 + A2 ∧ Fit q n A1 r ∧ Fit q m A2 r := by
  intro n
  induction n with
  | zero => intro A h; exact ⟨0, A, by simp, .nil _ _, h⟩
  | succ n ih =>
    intro A h
    rcases h.inv with rfl | ⟨k', A1, A2, e, rfl, f, g⟩
    · exact ⟨0, 0, rfl, .nil _ _, .nil _ _⟩
    · obtain rfl : k' = m + n := by omega
      obtain ⟨B1, B2, rfl, x, y⟩ := ih A2 f
      exact ⟨A1 + B1, B2, (add_assoc _ _ _).symm, g n B1 x, y⟩

theorem Fit.group {q r} : ∀ k A, Fit q (k * q) A r → Fit q k A (r + 1) := by
  intro k
  induction k with
  | zero =>
    intro A h
    rcases h.inv with rfl | ⟨k', _, _, e, _⟩
    · exact .nil _ _
    · omega
  | succ k ih =>
    intro A h
    rw [Nat.add_mul, Nat.one_mul] at h
    obtain ⟨A1, A2, rfl, x, y⟩ := Fit.cut q A h
    exact .step k A2 A1 r x (ih A2 y)

theorem Fit.top {q r} (hq : 1 ≤ q) (low : ∀ k (A : Multiset Nat), (∀ x ∈ A, x < r) → (A.map (q ^ ·)).sum ≤ k * q ^ r → Fit q k A r) :
    ∀ k (A : Multiset Nat), (∀ x ∈ A, x ≤ r) → (A.map (q ^ ·)).sum ≤ k * q ^ r → Fit q k A r := by
  intro k
  induction k with
  | zero =>
    intro A l s
    by_cases m : r ∈ A
    · obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem m
      have : 0 < q ^ r := Nat.pow_pos hq
      rw [Multiset.map_cons, Multiset.sum_cons] at s; omega
    · exact low 0 A (fun x hx => lt_of_le_of_ne (l x hx) fun e => m (e ▸ hx)) s
  | succ k ih =>
    intro A l s
    by_cases m : r ∈ A
    · obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem m
      rw [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul] at s
      exact .asis k A' r r le_rfl (ih A' (fun x hx => l x (by simp [hx])) (by omega))
    · exact low _ A (fun x hx => lt_of_le_of_ne (l x hx) fun e => m (e ▸ hx)) s

theorem Fit.enough {q} (hq : 1 ≤ q) : ∀ r k (A : Multiset Nat), (∀ x ∈ A, x ≤ r) → (A.map (q ^ ·)).sum ≤ k * q ^ r → Fit q k A r := by
  intro r
  induction r with
  | zero =>
    refine Fit.top hq fun k A l _ => ?_
    obtain rfl : A = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by have := l x hx; omega
    exact .nil _ _
  | succ r ih =>
    refine Fit.top hq fun k A l s => Fit.group k A (ih _ A (fun x hx => by have := l x hx; omega) ?_)
    rw [pow_succ', ← Nat.mul_assoc] at s; exact s

/-- Kraft at arity q: a release at generation g + 1 exists iff all inputs are lower and sum q^(g_i) <= q^(g+1) -/
theorem kraftQ {q} (hq : 1 ≤ q) (A : Multiset Nat) (g : Nat) : Fit q q A g ↔ (∀ x ∈ A, x ≤ g) ∧ (A.map (q ^ ·)).sum ≤ q ^ (g + 1) := by
  rw [pow_succ']
  exact ⟨Fit.need hq, fun h => Fit.enough hq g q A h.1 h.2⟩

#print axioms rank_iff_no_path
#print axioms no_back
#print axioms rank_log_floor
#print axioms rank_product_floor
#print axioms product_tight
#print axioms kraftQ
end RankKraft
