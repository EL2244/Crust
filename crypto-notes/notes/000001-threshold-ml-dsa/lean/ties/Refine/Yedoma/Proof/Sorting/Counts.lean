import Refine.Yedoma.Proof.Sorting.Runs
import Refine.Yedoma.Proof.Sorting.Lanes
/-! # Counts of nodes, their sums and their prefixes -/
namespace Refine.Yedoma.Proof.Sorting
open Finset
open _root_.ExactSeeds.Sorter (Row conv prefixes)
open _root_.ExactSeeds.Proof.Sorter
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n k L : ℕ}

/-- The row of the node in lane o. -/
def rowAt (V : Reading σ W S) (c : Counts W) (o : ℕ) : Row :=
  fun k => if k < c.len then V.val c.wire ((c.start + k * c.stride) * c.outer + o) else 0
/-- The vector has just the entries of all nodes, and the numbers are small. -/
structure Ok (V : Reading σ W S) (u : V.World) (c : Counts W) : Prop where
  has : V.Has u c.wire (c.len * c.stride * c.outer)
  start : c.start < c.stride
  len : 1 ≤ c.len ∧ c.len ≤ 32
  outer : 0 < c.outer ∧ c.outer ≤ 2 ^ 14
  stride : c.stride ≤ 64
theorem Ok.later {c : Counts W} {t} (h : Ok V u c) (l : V.Later k t u u') : Ok V u' c := { h with has := l.has h.has }
theorem rowAt_lt {c : Counts W} {o e : ℕ} (h : rowAt V c o e = 1) : e < c.len := by
  by_contra hn; simp [rowAt, hn] at h
theorem rowAt_whole (w : W) (outer len o e : ℕ) : rowAt V (.whole w outer len) o e = if e < len then V.val w (e * outer + o) else 0 := by
  simp [rowAt, Counts.whole]
theorem ok_whole {w : W} {outer len : ℕ} (h : V.Has u w (len * outer)) (h1 : 1 ≤ len ∧ len ≤ 32) (h2 : 0 < outer ∧ outer ≤ 2 ^ 14) :
    Ok V u (.whole w outer len) := ⟨by simpa [Counts.whole] using h, by simp [Counts.whole], h1, h2, by simp [Counts.whole]⟩
theorem Ok.child {c : Counts W} {m i O : ℕ} (h : Ok V u c) (ho : c.outer = m * O) (hi : i < m) (hs : c.stride * m ≤ 64) :
    Ok V u (c.child m i) ∧ (c.child m i).outer = O ∧ ∀ o, rowAt V (c.child m i) o = rowAt V c (i * O + o) := by
  have e : c.outer / m = O := by rw [ho, Nat.mul_div_cancel_left _ (by omega)]
  have := h.outer
  have hO : 0 < O := Nat.pos_of_mul_pos_left (ho ▸ this.1)
  refine ⟨⟨?_, lane_lt h.start hi, h.len, ?_, hs⟩, e, fun o => funext fun k => ?_⟩
  · have := h.has
    simp only [Counts.child, e]
    rwa [ho, show c.len * c.stride * (m * O) = c.len * (c.stride * m) * O by ring] at this
  · simp only [Counts.child, e]
    have : O ≤ m * O := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · simp only [rowAt, Counts.child, e]
    rw [ho, show (c.start * m + i + k * (c.stride * m)) * O + o = (c.start + k * c.stride) * (m * O) + (i * O + o) by ring]
/-- An entry is a run within its vector, and holds the entry of the row. -/
theorem Ok.entry {c : Counts W} {zeros : W} {Z i : ℕ} (h : Ok V u c) (hz : V.Is u zeros Z 0) (hZ : c.outer ≤ Z) (hi : i ≤ c.outer) (e : ℕ) :
    (c.entry e i zeros).2.2 = c.outer - i ∧ (∃ N, V.Has u (c.entry e i zeros).1 N ∧ (c.entry e i zeros).2.1 + (c.entry e i zeros).2.2 ≤ N) ∧
    (V.Agrees u → ∀ x < c.outer - i, V.val (c.entry e i zeros).1 ((c.entry e i zeros).2.1 + x) = rowAt V c (i + x) e) := by
  unfold Counts.entry rowAt
  split_ifs with he
  · refine ⟨rfl, ⟨_, h.has, ?_⟩, fun _ x _ => by simp [Nat.add_assoc]⟩
    have : c.start + e * c.stride < c.len * c.stride := by rw [Nat.add_comm]; exact lane_lt he h.start
    have := Nat.mul_le_mul_right c.outer (show c.start + e * c.stride + 1 ≤ _ from this)
    rw [Nat.succ_mul] at this
    simp only; omega
  · exact ⟨rfl, ⟨_, hz.1, by simp only; omega⟩, fun a x hx => by simpa using hz.2 a x (by omega)⟩

theorem conv_comm (cap : ℕ) (a b : Row) : conv cap a b = conv cap b a := by
  funext s
  simp only [conv]
  split_ifs
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [mul_comm, show s + 1 - 1 - i = s - i by omega, show s - (s - i) = i by omega]
  · rfl
theorem conv_unit {cap : ℕ} {c : Counts W} (h : c.len ≤ cap + 1) (o : ℕ) : conv cap ExactSeeds.Sorter.unit (rowAt V c o) = rowAt V c o := by
  funext s
  rw [unit_eq]
  simp only [conv, sum_only_mul _ _ fun i => rowAt V c o (s - i)]
  split_ifs with h1 h2
  · rfl
  · simp at h2
  · simp [rowAt]; omega

theorem dot_holds (hC : Units G V L) {a b : Counts W} {cap : ℕ} (ha : Ok V u a) (hb : Ok V u b) (ho : b.outer = a.outer) (hc : cap ≤ 31)
    (hk : 1152 * a.outer ≤ k * unit L) :
    let cols := min cap (a.len + b.len - 2) + 1
    V.Gives (k + 1) u (G.dot ⟨a.wire, a.start, 0, a.stride⟩ ⟨b.wire, b.start, b.stride, -b.stride⟩ ⟨a.outer, 1, cols, min a.len cols⟩)
      fun w u' => Ok V u' (.whole w a.outer cols) ∧
        V.Each u' a.outer fun o => rowAt V (.whole w a.outer cols) o = conv cap (rowAt V a o) (rowAt V b o) := by
  intro cols
  have := ha.len; have := hb.len; have := ha.outer; have := ha.start; have := hb.start; have := ha.stride; have := hb.stride
  have h1 : cols * a.outer ≤ 32 * 2 ^ 14 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : min a.len cols * a.outer ≤ 32 * 2 ^ 14 := Nat.mul_le_mul (by omega) (by omega)
  have h3 : cols * a.outer ≤ 32 * a.outer := Nat.mul_le_mul_right _ (by omega)
  have h4 : (max 1 cols + 1) * (min a.len cols * a.outer) ≤ 33 * (32 * a.outer) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  refine (hC.dot u _ _ _ _ _ k ha.has hb.has (by simp) (by simp [ho]) ?_ (by simp only; omega)
    (by simp only [Sizes.price, Nat.one_mul]; omega)).imp fun w u' _ h => ⟨?_, ?_⟩
  · refine ⟨by simp; omega, by simp only [lanes, Nat.one_mul]; omega, by simp only [lanes]; omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, abs_neg, Nat.abs_cast, abs_zero]
    omega
  · exact ok_whole (by simpa using h.1) (by omega) ha.outer
  · intro ag o hoo
    funext s
    rw [rowAt_whole]
    split_ifs with hs
    · have e := h.2 ag (s * a.outer + o) (by simpa using lane_lt hs hoo)
      have e' := dotAt_lane V.val ⟨a.wire, a.start, 0, a.stride⟩ ⟨b.wire, b.start, b.stride, -b.stride⟩ ⟨a.outer, 1, cols, min a.len cols⟩
        (a.len * a.stride * a.outer) (b.len * b.stride * b.outer) (r := 0) hs hoo
      simp only [zero_mul, zero_add] at e'
      rw [e, e', conv, if_pos (by omega)]
      have left : ∀ i < a.len, Side.at V.val ⟨a.wire, a.start, 0, a.stride⟩ (a.len * a.stride * a.outer) a.outer 0 i o = rowAt V a o i :=
        fun i hi => by
          rw [at_of (k := a.start + i * a.stride) _ _ (by simp) (by
            rw [Nat.mul_div_cancel _ (by omega), Nat.add_comm]; exact lane_lt hi ha.start), rowAt, if_pos hi]
      have right : ∀ i, Side.at V.val ⟨b.wire, b.start, b.stride, -b.stride⟩ (b.len * b.stride * b.outer) a.outer s i o =
          if i ≤ s then rowAt V b o (s - i) else 0 := fun i => by
        have hd : ((b.len * b.stride * b.outer : ℕ) : ℤ) / (a.outer : ℤ) = b.len * b.stride := by
          rw [ho]; push_cast; rw [Int.mul_ediv_cancel _ (by omega)]
        split_ifs with hi
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
          by_cases hd' : d < b.len
          · rw [at_of (k := b.start + d * b.stride) _ _ (by push_cast; ring) (by
              rw [ho, Nat.mul_div_cancel _ (by omega), Nat.add_comm]; exact lane_lt hd' hb.start), rowAt, Nat.add_sub_cancel_left,
              if_pos hd', ho]
          · simp only [Side.at, hd, rowAt, Nat.add_sub_cancel_left, if_neg hd']
            rw [if_neg]
            have : (b.len : ℤ) * b.stride ≤ d * b.stride := by exact_mod_cast Nat.mul_le_mul_right _ (by omega)
            push_cast; intro h; nlinarith [h.2]
        · simp only [Side.at]
          rw [if_neg]
          have : ((s : ℤ) + 1) * b.stride ≤ i * b.stride := by exact_mod_cast Nat.mul_le_mul_right b.stride (show s + 1 ≤ i by omega)
          intro h; have := h.1; have : (b.start : ℤ) < b.stride := by exact_mod_cast hb.start
          nlinarith
      rw [sum_congr rfl fun i hi => by rw [left i (by have := mem_range.1 hi; omega), right i]]
      simp only [mul_ite, mul_zero]
      rw [← sum_filter, ← sum_subset (s₁ := filter (· ≤ s) (range (min a.len cols))) (s₂ := range (s + 1))]
      · intro i hi; simp at hi ⊢; omega
      · intro i h1 h2
        simp at h1 h2
        simp [rowAt, show ¬ i < a.len by omega]
    · simp only [conv]
      split_ifs
      · refine (sum_eq_zero fun i _ => ?_).symm
        by_cases hi : i < a.len
        · simp [rowAt, show ¬ s - i < b.len by omega]
        · simp [rowAt, hi]
      · rfl

theorem convolve_holds (hC : Units G V L) {a b : Counts W} {cap : ℕ} (ha : Ok V u a) (hb : Ok V u b) (ho : b.outer = a.outer) (hc : cap ≤ 31)
    (hk : 1152 * a.outer ≤ k * unit L) :
    V.Gives (k + 1) u (G.convolve a b cap) fun c u' => Ok V u' c ∧ c.outer = a.outer ∧ c.stride = 1 ∧ c.len = min cap (a.len + b.len - 2) + 1 ∧
      V.Each u' a.outer fun o => rowAt V c o = conv cap (rowAt V a o) (rowAt V b o) := by
  unfold Gates.convolve
  split_ifs
  · exact hC.bind (dot_holds hC ha hb ho hc hk) le_rfl fun w u' _ h => hC.pure ⟨h.1, rfl, rfl, rfl, h.2⟩
  · refine hC.bind (dot_holds hC hb ha ho.symm hc (ho ▸ hk)) le_rfl fun w u' _ h => hC.pure ⟨h.1, ho, rfl, by simp [Counts.whole, Nat.add_comm], ?_⟩
    rw [← ho]
    exact h.2.mono fun o _ e => by rw [e, conv_comm]

/-- The price of a sum on w nodes. -/
theorem priced {d : ℕ} (h : 1152 * n ≤ d * unit L) (w : ℕ) : 1152 * (w * n) ≤ d * w * unit L := by
  rw [Nat.mul_left_comm, Nat.mul_comm d, Nat.mul_assoc]; exact Nat.mul_le_mul_left w h
/-- The prefixes of children with c + 1 entries each, whose rows are R. -/
theorem prefixes_holds (hC : Units G V L) {l : List (Counts W)} {caps : List ℕ} {c O : ℕ} {R : ℕ → ℕ → Row} (hl : 1 ≤ l.length)
    (h : ∀ x ∈ l, Ok V u x ∧ x.outer = O ∧ x.len = c + 1) (hR : V.Each u O fun o => ∀ i (h : i < l.length), rowAt V l[i] o = R o i)
    (h0 : c ≤ caps[0]!) (hc : ∀ i, 0 < i → i < l.length → caps[i]! ≤ 31 ∧ caps[i]! ≤ (if i = 1 then c else caps[i - 1]!) + c)
    (hk : 1152 * O ≤ k * unit L) : V.Gives ((l.length - 1) * (k + 1)) u (G.prefixes l caps) fun out u' => out.length = l.length ∧ ∀ i (h : i < out.length),
      Ok V u' out[i] ∧ out[i].outer = O ∧ (0 < i → out[i].stride = 1) ∧ out[i].len = (if i = 0 then c else caps[i]!) + 1 ∧
      V.Each u' O fun o => rowAt V out[i] o = prefixes (caps[·]!) (R o) (i + 1) := by
  unfold Gates.prefixes
  refine hC.bind (k₁ := 0) (hC.entry hl) (by omega) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  refine ((hC.foldlM (k := k + 1) (fun j (out : List (Counts W)) u' => out.length = j + 1 ∧ ∀ i (h : i < out.length),
      Ok V u' out[i] ∧ out[i].outer = O ∧ (0 < i → out[i].stride = 1) ∧ out[i].len = (if i = 0 then c else caps[i]!) + 1 ∧
      V.Each u' O fun o => rowAt V out[i] o = prefixes (caps[·]!) (R o) (i + 1)) ⟨rfl, ?_⟩ ?_).more (by simp)).imp
      fun out u' _ h => ⟨by rw [h.1]; simp; omega, h.2⟩
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    obtain ⟨h1, h2, h3⟩ := h l[0] (by simp)
    refine ⟨h1, h2, by omega, h3, hR.mono fun o _ e => ?_⟩
    simp only [prefixes, List.getElem_cons_zero, ← e 0 hl]
    rw [conv_unit (by omega)]
  · rintro j hj out u' hl' ⟨len, all⟩
    simp only [List.length_range'] at hj
    simp only [List.getElem_range', Nat.one_mul, show 1 + j - 1 = j by omega]
    refine hC.bind (k₁ := 0) (hC.entry (by omega)) (by omega) ?_
    rintro _ _ _ ⟨rfl, rfl⟩
    refine hC.bind (k₁ := 0) (hC.entry (by omega)) (by omega) ?_
    rintro _ _ _ ⟨rfl, rfl⟩
    obtain ⟨a1, a2, -, a4, a5⟩ := all j (by omega)
    obtain ⟨b1, b2, b3⟩ := h l[1 + j] (by simp)
    obtain ⟨c1, c2⟩ := hc (1 + j) (by omega) (by omega)
    refine hC.bind (convolve_holds hC a1 (b1.later hl') (by rw [a2, b2]) c1 (a2 ▸ hk)) le_rfl fun x u'' hl'' hx => hC.pure ⟨by simp [len], ?_⟩
    intro i hi
    by_cases hi' : i < out.length
    · rw [List.getElem_append_left hi']
      obtain ⟨d1, d2, d3, d4, d5⟩ := all i hi'
      exact ⟨d1.later hl'', d2, d3, d4, hl''.each d5⟩
    · obtain rfl : i = j + 1 := by simp at hi; omega
      rw [List.getElem_append_right (by omega)]
      simp only [len, Nat.sub_self, List.getElem_cons_zero]
      obtain ⟨e1, e2, e3, e4, e5⟩ := hx
      refine ⟨e1, e2.trans a2, fun _ => e3, ?_, ?_⟩
      · rw [e4, a4, b3, if_neg (Nat.succ_ne_zero j), Nat.add_comm j 1]
        simp only [show 1 + j - 1 = j by omega, show 1 + j = 1 ↔ j = 0 by omega] at c2
        generalize (if j = 0 then _ else caps[j]!) = y at c2 ⊢
        omega
      · rw [a2] at e5
        refine (e5.and ((hl''.each a5).and (hl''.each (hl'.each hR)))).mono fun o _ e => ?_
        rw [e.1, e.2.1, e.2.2 (1 + j) (by omega), Nat.add_comm 1 j]
        rfl
end Refine.Yedoma.Proof.Sorting
