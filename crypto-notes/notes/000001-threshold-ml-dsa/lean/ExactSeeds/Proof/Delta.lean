import ExactSeeds.Proof.DeltaTail
/-! # The chance of an overflow: general facts, the union bound for a tree, and the design's figure -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset
open scoped BigOperators

theorem rate_eq {n : ℕ} (σ : Sorting n) (r : ℝ) : σ.rate r = setMass r σ.Over := by
  simp only [Sorting.rate, setMass, setWeight, Fintype.card_fin]

theorem rate_nonneg {n : ℕ} (σ : Sorting n) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ σ.rate r := by
  rw [rate_eq]; exact setMass_nonneg h0 h1 _

theorem rate_le_one {n : ℕ} (σ : Sorting n) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : σ.rate r ≤ 1 := by
  rw [rate_eq]; exact setMass_le_one h0 h1 _

theorem delta_nonneg (σ : Slots) : 0 ≤ σ.delta :=
  add_nonneg (add_nonneg (rate_nonneg _ (by norm_num) (by norm_num)) (rate_nonneg _ (by norm_num) (by norm_num)))
    (rate_nonneg _ (by norm_num) (by norm_num))

/-- A part with at most `c` slots overflows at least as often as it has more than `c` near places. -/
theorem tail_le_rate {n c : ℕ} (σ : Sorting n) (hc : σ.slots ≤ c) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    tail (n * 256) c r ≤ σ.rate r := by
  have h := setMass_gt r (univ : Finset (Fin (n * 256))) c
  rw [card_univ, Fintype.card_fin] at h
  rw [rate_eq, ← h]
  exact setMass_mono h0 h1 fun S hS => σ.full S (hc.trans_lt (by simpa using hS))

theorem card_fin_filter (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    #{i : Fin N | p i.val} = #{i ∈ range N | p i} := by
  rw [card_filter, card_filter, Fin.sum_univ_eq_sum_range (fun i => if p i then 1 else 0) N]

/-- An aligned block has as many places as its size. -/
theorem card_block {N s u : ℕ} (hs : s ∣ N) (hu : u < N / s) : #{i : Fin N | i.val / s = u} = s := by
  have hpos : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hu
  obtain ⟨t, rfl⟩ := hs
  rw [Nat.mul_div_cancel_left _ hpos] at hu
  rw [card_fin_filter (s * t) fun i => i / s = u]
  have hle : s * u + s ≤ s * t := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hu
  have : {i ∈ range (s * t) | i / s = u} = Ico (s * u) (s * u + s) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico, Nat.div_eq_iff hpos]
    rw [mul_comm u s]
    omega
  rw [this, Nat.card_Ico]
  omega

theorem card_start {N s : ℕ} (hs : s ≤ N) : #{i : Fin N | i.val < s} = s := by
  rw [card_fin_filter N fun i => i < s]
  have : {i ∈ range N | i < s} = range s := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [this, card_range]

/-- The chance that more than `c` members of the random set meet a test that `m` places meet. -/
theorem setMass_filter {N m : ℕ} (r : ℝ) (p : Fin N → Prop) [DecidablePred p] (c : ℕ) (hm : #{i | p i} = m) :
    setMass r (fun S : Finset (Fin N) => c < #{i ∈ S | p i}) = tail m c r := by
  rw [← hm, ← setMass_gt]
  congr 1
  funext S
  congr 2
  ext i
  simp

/-- The union bound over the blocks of one size. -/
theorem setMass_blocks {N s : ℕ} (c : ℕ) (hs : s ∣ N) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    setMass r (fun S : Finset (Fin N) => ∃ u, c < #{i ∈ S | i.val / s = u}) ≤ (N / s : ℕ) * tail s c r := by
  have h := setMass_list h0 h1 (List.range (N / s)) (fun u (S : Finset (Fin N)) => c < #{i ∈ S | i.val / s = u})
    (fun _ => tail s c r) fun u hu => (setMass_filter r _ c (card_block hs (List.mem_range.1 hu))).le
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul] at h
  refine le_trans (setMass_mono h0 h1 fun S ⟨u, hu⟩ => ⟨u, ?_, hu⟩) h
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt hu)
  rw [List.mem_range, ← (mem_filter.1 hi).2]
  exact Nat.div_lt_div_of_lt_of_dvd hs i.2

/-- **The union bound for a tree,** over the whole, the aligned blocks and the starts. -/
theorem rate_tree_le {n J : ℕ} (pos : 0 < J) (nodes starts : List (ℕ × ℕ))
    (hn : ∀ x ∈ nodes, x.1 ∣ n * 256) (hs : ∀ x ∈ starts, x.1 ≤ n * 256) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (tree n J pos nodes starts).rate r ≤ tail (n * 256) J r +
      ((nodes.map fun x => ((n * 256 / x.1 : ℕ) : ℝ) * tail x.1 x.2 r).sum + (starts.map fun x => tail x.1 x.2 r).sum) := by
  have a := setMass_gt r (univ : Finset (Fin (n * 256))) J
  rw [card_univ, Fintype.card_fin] at a
  have b := setMass_list h0 h1 nodes (fun x (S : Finset (Fin (n * 256))) => ∃ u, x.2 < #{i ∈ S | i.val / x.1 = u}) _
    fun x hx => setMass_blocks x.2 (hn x hx) h0 h1
  have c := setMass_list h0 h1 starts (fun x (S : Finset (Fin (n * 256))) => x.2 < #{i ∈ S | i.val < x.1})
    (fun x => tail x.1 x.2 r) fun x hx => (setMass_filter r _ x.2 (card_start (hs x hx))).le
  rw [rate_eq, ← a]
  refine le_trans (setMass_mono h0 h1 (Q := fun S => J < #(S ∩ univ) ∨
    (∃ x ∈ nodes, ∃ u, x.2 < #{i ∈ S | i.val / x.1 = u}) ∨ ∃ x ∈ starts, x.2 < #{i ∈ S | i.val < x.1})
    fun S hS => by rw [inter_univ]; exact hS) ?_
  exact (setMass_or h0 h1 _ _).trans (add_le_add le_rfl ((setMass_or h0 h1 _ _).trans (add_le_add b c)))

/-- The union bound for a tree on `N` places, in units of `2^-100`. -/
def treeUp (a b N J : ℕ) (nodes starts : List (ℕ × ℕ)) : ℕ :=
  tailUp a b N J + ((nodes.map fun x => N / x.1 * tailUp a b x.1 x.2).sum + (starts.map fun x => tailUp a b x.1 x.2).sum)

theorem sum_map_le_div {α : Type} (l : List α) (f : α → ℝ) (g : α → ℕ) (d : ℝ) (h : ∀ x, f x ≤ g x / d) :
    (l.map f).sum ≤ ((l.map g).sum : ℕ) / d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (h x) ih

theorem rate_tree_le_up {n J a b : ℕ} (pos : 0 < J) (nodes starts : List (ℕ × ℕ)) (hb : 0 < b) (hab : a ≤ b)
    (hn : ∀ x ∈ nodes, x.1 ∣ n * 256) (hs : ∀ x ∈ starts, x.1 ≤ n * 256) :
    (tree n J pos nodes starts).rate (a / b) ≤ treeUp a b (n * 256) J nodes starts / 2 ^ 100 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine (rate_tree_le pos nodes starts hn hs (by positivity) ((div_le_one hb').2 (by exact_mod_cast hab))).trans ?_
  rw [treeUp, Nat.cast_add, Nat.cast_add, add_div, add_div]
  refine add_le_add (tail_le_tailUp hb hab _ _) (add_le_add (sum_map_le_div _ _ _ _ fun x => ?_)
    (sum_map_le_div _ _ _ _ fun x => tail_le_tailUp hb hab _ _))
  rw [Nat.cast_mul (n * 256 / x.1), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (tail_le_tailUp hb hab _ _) (Nat.cast_nonneg _)

theorem low_rate_le : design.low.rate (631 / 523383) ≤ 283368314 / 2 ^ 100 := by
  have h := rate_tree_le_up (n := 6) (J := 26) (a := 631) (b := 523383) (by decide)
    [(8, 8), (16, 9), (32, 11), (64, 12), (256, 17)] [(256, 17), (512, 20), (768, 23), (1024, 25), (1280, 26)]
    (by decide) (by decide) (by decide) (by decide)
  have e : treeUp 631 523383 (6 * 256) 26 [(8, 8), (16, 9), (32, 11), (64, 12), (256, 17)]
    [(256, 17), (512, 20), (768, 23), (1024, 25), (1280, 26)] = 283368314 := by decide +kernel
  rw [e] at h
  exact_mod_cast h

theorem kept_rate_le : design.kept.rate (631 / 1048183) ≤ 109342981 / 2 ^ 100 := by
  have h := rate_tree_le_up (n := 3) (J := 17) (a := 631) (b := 1048183) (by decide)
    [(8, 7), (16, 8), (32, 10), (64, 11), (256, 14)] [(256, 14), (512, 17)]
    (by decide) (by decide) (by decide) (by decide)
  have e : treeUp 631 1048183 (3 * 256) 17 [(8, 7), (16, 8), (32, 10), (64, 11), (256, 14)] [(256, 14), (512, 17)] =
    109342981 := by decide +kernel
  rw [e] at h
  exact_mod_cast h

theorem fresh_rate_le : design.fresh.rate (631 / 1048183) ≤ 258253907 / 2 ^ 100 := by
  have h := rate_tree_le_up (n := 2) (J := 15) (a := 631) (b := 1048183) (by decide)
    [(8, 7), (16, 8), (32, 9), (128, 12)] [(128, 12), (256, 14), (384, 15)]
    (by decide) (by decide) (by decide) (by decide)
  have e : treeUp 631 1048183 (2 * 256) 15 [(8, 7), (16, 8), (32, 9), (128, 12)] [(128, 12), (256, 14), (384, 15)] =
    258253907 := by decide +kernel
  rw [e] at h
  exact_mod_cast h

theorem designDelta : DesignDelta := by
  refine ⟨delta_nonneg _, ?_⟩
  refine (add_le_add (add_le_add low_rate_le kept_rate_le) fresh_rate_le).trans ?_
  norm_num
end ExactSeeds.Proof
