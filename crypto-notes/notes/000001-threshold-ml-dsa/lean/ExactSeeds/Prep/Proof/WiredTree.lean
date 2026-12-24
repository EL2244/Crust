import ExactSeeds.Prep.Proof.WiredCount
/-! # Written counts, prefixes and offsets -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open Sorter (Layout blocks node offset)
open Sizes (sortRounds treeSize convSize)
open scoped BigOperators

variable {V A : Type} {W : World V A} {τ τ' m : ℕ} {z : W.Ω → ℕ → ℕ → Bit}
/-- The rows hold the prefixes at the `n` nodes of the top level, and at all nodes of the levels below. -/
def Grown (W : World V A) (τ : ℕ) (z : W.Ω → ℕ → ℕ → Bit) : List (ℕ × ℕ) → ℕ → List (ℕ → ℕ → Row V A) → Prop
  | [], _, _ => True
  | (m, c) :: L, n, pre :: rest => (∀ u < n, ∀ k ≤ m, Flat W τ 19 (pre u k) fun ω =>
      Sorter.prefixes (fun _ => c) (fun k => node (z ω) L (m * u + k)) k) ∧ Grown W τ z L (n * m) rest
  | _ :: _, _, [] => False
theorem Grown.le {L n rest} (h : Grown W τ z L n rest) (le : τ ≤ τ') : Grown W τ' z L n rest := by
  induction L generalizing n rest with
  | nil => trivial
  | cons x L ih =>
    cases rest with
    | nil => exact h
    | cons pre rest => exact ⟨fun u hu k hk => (h.1 u hu k hk).le, ih h.2⟩
theorem grow_ok {leaf : ℕ → Row V A} (L : List (ℕ × ℕ)) (n : ℕ) (h : ∀ b < n * blocks L, Flat W τ 19 (leaf b) (z · b))
    (le : 19 ≤ W.cap) : Builds W (grow leaf L n) fun r => let e := τ + (L.map (·.1 - 1)).sum
      (∀ u < n, Flat W e (if L.head?.any (2 ≤ ·.1) then 1 else 19) (r.1 u) fun ω => node (z ω) L u) ∧ Grown W e z L n r.2 := by
  induction L generalizing n with
  | nil => exact .pure ⟨fun u hu => h u (by simpa [blocks] using hu), trivial⟩
  | cons x L ih =>
    obtain ⟨m, c⟩ := x
    refine (ih (n * m) fun b hb => h b (hb.trans_eq (mul_assoc ..))).bind fun low hl =>
      (Builds.upTo n fun u hu => prefixes_ok (m := 19) (fun _ => c) (z := fun ω k => node (z ω) L (m * u + k)) m
        (fun k hk => (hl.1 _ ?_).le ⟨le_rfl, by split_ifs <;> omega⟩) (by omega)).bind fun pre hp =>
      .pure ⟨fun u hu => (hp u hu m le_rfl).le ⟨by simp; omega, ?_⟩,
        fun u hu k hk => (hp u hu k hk).le ⟨by simp; omega, by split_ifs <;> omega⟩, hl.2.le (by simp)⟩
    · calc m * u + k < m * (u + 1) := by rw [mul_add]; omega
        _ ≤ n * m := (Nat.mul_le_mul_left _ hu).trans_eq (mul_comm ..)
    · simp only [List.head?_cons, Option.any_some, decide_eq_true_eq]
      split_ifs <;> omega
theorem grow_cost (leaf : ℕ → Row V A) (L : List (ℕ × ℕ)) (n : ℕ) : Costs (grow leaf L n) (n • treeSize id L) := by
  induction L generalizing n with
  | nil => exact Costs.pure.mono zero_le
  | cons x L ih =>
    obtain ⟨m, c⟩ := x
    refine ((ih (n * m)).bind fun _ => (Costs.upTo n fun _ => prefixes_cost _ _ m).last).mono (le_of_eq ?_)
    rw [treeSize, sum_const, card_range, smul_add, mul_smul, add_comm]
    rfl
theorem descend_ok (L : List (ℕ × ℕ)) {rest n t} (cap : ℕ → ℕ) {o : ℕ → Row V A} {y : W.Ω → ℕ → ℕ → Bit}
    (hg : Grown W τ z L n rest) (ho : ∀ u < n, Flat W τ t (o u) (y · u)) (le : 1 ≤ t ∧ t ≤ 19 ∧ 19 ≤ W.cap) :
    Builds W (descend L rest n cap o) fun r => ∀ b < n * blocks L,
      Flat W (τ + L.length) t (r b) fun ω => offset (z ω) (cap (b / blocks L)) b L (y ω (b / blocks L)) := by
  induction L generalizing τ rest n cap o y with
  | nil =>
    rw [show descend [] rest n cap o = pure o by cases rest <;> rfl]
    refine .pure fun b hb => ?_
    simpa [blocks, offset] using ho b (by simpa [blocks] using hb)
  | cons x L ih =>
    obtain ⟨m, c⟩ := x
    cases rest with
    | nil => exact hg.elim
    | cons pre rest =>
      refine (Builds.upTo n fun u hu => Builds.upTo (m - 1) fun k hk =>
        conv_ok (cap u) (ho u hu) (hg.1 u hu (k + 1) (by omega)) (τ + 1)).bind fun x hx =>
        (ih (τ := τ + 1) _ (y := fun ω v => if v % m = 0 then y ω (v / m) else Sorter.conv (cap (v / m)) (y ω (v / m))
          (Sorter.prefixes (fun _ => c) (fun k => node (z ω) L (m * (v / m) + k)) (v % m))) (hg.2.le (Nat.le_succ _))
          fun v hv => ?_).imp fun r hr b hb => ?_
      · have lt : v / m < n := Nat.div_lt_of_lt_mul (hv.trans_eq (mul_comm ..))
        have pos : v % m < m := Nat.mod_lt _ (Nat.pos_of_mul_pos_left hv.pos)
        by_cases e : v % m = 0
        · simp only [if_pos e]
          exact (ho _ lt).le
        · have := hx _ lt (v % m - 1) (by omega)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero e)] at this
          simp only [if_neg e]
          exact this.le
      · have := hr b (hb.trans_eq (mul_assoc ..).symm)
        rw [show b / blocks ((m, c) :: L) = b / blocks L / m by rw [Nat.div_div_eq_div_mul, mul_comm]; rfl]
        exact this.le (by simp; omega)
theorem sum_div {α : Type} [AddCommMonoid α] (g : ℕ → α) (n m : ℕ) : ∑ v ∈ range (n * m), g (v / m) = ∑ u ∈ range n, m • g u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, sum_congr rfl fun x hx => congrArg g (show (n * m + x) / m = n from ?_),
      sum_const, card_range]
    rw [mul_comm, Nat.mul_add_div (mem_range.1 hx).pos, Nat.div_eq_of_lt (mem_range.1 hx), add_zero]
theorem descend_cost (L : List (ℕ × ℕ)) (rest n) (cap : ℕ → ℕ) (o : ℕ → Row V A) :
    Costs (descend L rest n cap o) (∑ u ∈ range n, treeSize (fun _ => cap u) L) := by
  induction L generalizing rest n cap o with
  | nil => cases rest <;> exact Costs.pure.mono zero_le
  | cons x L ih =>
    obtain ⟨m, c⟩ := x
    cases rest with
    | nil => exact Costs.pure.mono zero_le
    | cons pre rest =>
      refine ((Costs.below n fun u => Costs.upTo (m - 1) fun _ => conv_cost (cap u) _ _).bind fun _ => ih _ _ _ _).mono (le_of_eq ?_)
      rw [sum_div (fun u => treeSize (fun _ => cap u) L), ← sum_add_distrib]
      rfl

/-- A bound on the terms in an entry of an offset or of the total. -/
def thick (T : Layout) : ℕ := if T.inner.head?.any (2 ≤ ·.1) then 1 else 19
theorem offsets_ok (T : Layout) {φ : Row V A} {f : W.Ω → ℕ → Bit} (hφ : Flat W τ 1 φ f) (le : 19 ≤ W.cap := by omega) :
    Builds W (offsets T φ) fun c => let o := τ + (sortRounds T - 10)
      (∀ b < T.size, Flat W o 19 (c.leaf b) fun ω => T.leaf (f ω) b) ∧
      (∀ b ≤ T.size, Flat W o (thick T) (c.before b) fun ω => T.before (f ω) b) ∧
        Flat W o (thick T) c.total fun ω => T.total (f ω) := by
  have t : 1 ≤ thick T ∧ thick T ≤ 19 := by
    unfold thick
    split_ifs <;> omega
  let e := τ + 3 + (T.inner.map (·.1 - 1)).sum + T.starts.length
  have time : τ + (sortRounds T - 10) = e + T.inner.length := by simp only [sortRounds, e]; omega
  rw [time]
  refine (Builds.upTo T.size fun b _ => count_ok T.block (f := fun ω t => f ω (8 * b + t)) (fun _ _ => hφ _) le).bind fun leaf a =>
    (grow_ok (z := fun ω => T.leaf (f ω)) T.inner (T.starts.length + 1) a le).bind fun tree g =>
    (prefixes_ok (m := thick T) T.late (z := fun ω => node (T.leaf (f ω)) T.inner) _ g.1 (by omega)).bind fun root p => ?_
  have root' (k) (hk : k ≤ T.starts.length + 1) : Flat W e (thick T) (root k) fun ω => T.root (f ω) k :=
    (p k hk).le ⟨by omega, by split_ifs <;> omega⟩
  refine (descend_ok (τ := e) (t := thick T) T.inner (fun k => min (T.slots - 1) (T.late k))
    (y := fun ω k => if k = 0 then Sorter.unit else Sorter.conv (min (T.slots - 1) (T.late k)) Sorter.unit (T.root (f ω) k))
    (g.2.le (Nat.le_add_right ..)) (fun k hk => ?_) (by omega)).bind fun o d => ?_
  · by_cases h : k = 0
    · simp only [if_pos h]
      exact flat_unit
    · simp only [if_neg h]
      exact (root' k hk.le).capped _
  have total : Flat W (e + T.inner.length) (thick T) _ fun ω => T.total (f ω) := (root' _ le_rfl).le
  refine .pure ⟨fun b hb => (a b hb).le, fun b _ => ?_, total⟩
  by_cases h : b < T.size
  · simp only [Layout.before, if_pos h]
    exact d b h
  · simp only [Layout.before, if_neg h]
    exact total
theorem offsets_cost (T : Layout) (φ : Row V A) : Costs (offsets T φ) (T.size • (11, 11) +
    ∑ k ∈ range (T.starts.length + 1), (treeSize id T.inner + treeSize (fun _ => min (T.slots - 1) (T.late k)) T.inner) +
    ∑ k ∈ range T.starts.length, convSize (T.late (k + 1))) := by
  refine ((Costs.upTo _ fun _ => count_cost _ _).bind fun _ => (grow_cost _ _ _).bind fun _ => (prefixes_cost _ _ _).bind fun _ =>
    (descend_cost _ _ _ _ _).last).mono (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_range, Nat.add_sub_cancel]
  abel
end ExactSeeds.Prep.Wiring
