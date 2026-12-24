import Refine.GlazeLevers.Statement.Honest
import Refine.GlazeLevers.Proof.Coin.Pure
import Refine.GlazeLevers.Proof.Coin.Tape
import Refine.GlazeLasting.Proof.Coin.Modelled
import Refine.GlazeLasting.Proof.Coin.Honest
/-! # The program is linear, and computes the score -/
noncomputable section
namespace Refine.GlazeLevers
open Glaze (F)
open Finset
open GlazeLasting (getD_map evalAt evalAt_apply)
open _root_.Glaze.Lasting (root)
namespace Layout
variable (L : Layout) (far : ℕ) (q t : ℕ → F)
theorem start_atoms (hL : L.Good) {a a' : ℕ → F} (h : ∀ i < L.atoms, a i = a' i) : L.start a q = L.start a' q := by
  have e : a L.one = a' L.one := h _ (by unfold atoms crossed; omega)
  have low (i) (hi : i < L.sources) : a i = a' i := h i (by unfold atoms crossed one squares; omega)
  unfold start
  dsimp only
  rw [e]
  refine congrArg _ (congrArg₂ _ (congrArg (· ++ _) ?_) ?_)
  · exact List.map_congr_left fun i hi => by rw [low i (List.mem_range.1 hi)]
  · refine List.map_congr_left fun x hx => ?_
    have := List.snd_lt_of_mem_zipIdx hx
    obtain ⟨b1, b2, -⟩ := hL.crosses.2.2 _ (List.fst_mem_of_mem_zipIdx hx)
    rw [low _ b2, low _ (b1.trans b2), h (L.crossed + x.2) (by unfold atoms; omega)]
theorem cells_atoms (hL : L.Good) {a a' : ℕ → F} (h : ∀ i < L.atoms, a i = a' i) {r} (hr : r ≤ L.rounds) : L.cells far a q t r = L.cells far a' q t r := by
  induction r with
  | zero => exact L.start_atoms q hL h
  | succ r ih =>
    rw [cells, cells, ih (by omega)]
    unfold take
    refine List.foldl_ext _ _ _ fun c x hx => ?_
    have := List.snd_lt_of_mem_zipIdx hx
    rw [hL.length_round far hr] at this
    have := served_le (L := L) (r + 1); rw [served_succ hr] at this
    dsimp only
    rw [h L.one (by unfold atoms crossed; omega), h (L.sources + _) (by unfold atoms crossed one squares; omega), h (L.one + 1 + _) (by unfold atoms crossed; omega)]
theorem opens_atoms (hL : L.Good) {a a' : ℕ → F} (h : ∀ i < L.atoms, a i = a' i) {r} (hr : r ≤ L.rounds) : L.opens far a q t r = L.opens far a' q t r := by
  have e := L.opens_length far a q t hL r
  have := served_each hr
  unfold opens at *
  rw [L.cells_atoms far q t hL h hr]
  refine List.map_congr_left fun x hx => ?_
  have := List.snd_lt_of_mem_zipIdx hx
  simp only [List.length_map, List.length_zipIdx] at e
  dsimp only
  rw [h _ (by unfold atoms crossed one squares; omega)]
end Layout

theorem Program.linear : Program.Linear := by
  intro L far q t f1 f2
  refine ⟨fun n a r j => ?_, fun a => ?_⟩
  · let A : ℕ → Fin n → F := fun x i => a i x
    have e (i) : L.opens far (a i) q t r = (L.opens far A q t r).map (LinearMap.proj i : (Fin n → F) →ₗ[F] F) :=
      L.opens_map (LinearMap.proj i : (Fin n → F) →ₗ[F] F) far A q t r
    have e' : L.opens far (∑ i, a i) q t r = (L.opens far A q t r).map (∑ i, LinearMap.proj i : (Fin n → F) →ₗ[F] F) := by
      rw [← L.opens_map]; congr 1; funext x; simp [A, LinearMap.sum_apply]
    simp only [e, e', getD_map, LinearMap.sum_apply]
  · rw [show (fun f : ℕ → F => ∑ i ∈ range L.atoms, f i * a i) = evalAt L.atoms a from funext fun f => (evalAt_apply ..).symm, Layout.formulas, List.map_flatMap]
    refine List.flatMap_congr fun r hr => ?_
    rw [← L.opens_map]
    refine L.opens_atoms far q t ⟨f1, f2⟩ (fun i hi => ?_) (by have := List.mem_range.1 hr; omega)
    simp [evalAt_apply, Pi.single_apply, hi]

namespace Coin
open GlazeLasting.Coin
open GlazeLasting.Layout (value)
variable {L : Layout} {far : ℕ} {a q t : ℕ → F}
theorem apart (far) (h : L.Good) : ∀ w ∈ rounds L.chain L.index L.tree far, w.Pairwise fun x y => ∀ s ∈ y.sum ++ y.squares, s.1 ≠ x.target := fun w hw => by
  obtain ⟨r, hr, e⟩ := round_cells h far hw
  obtain ⟨-, -, -, -, c1, c2, d, -⟩ := id h.1
  have := (cells_all _ (by omega) c1 _ (by simpa using d) L.tree r hr).2
  rw [← e, List.pairwise_map] at this
  exact this.imp fun {x y} n s hs q => n (by rw [Times.cells, Times.cells, ← List.map_append, ← q]; exact List.mem_map_of_mem hs)

theorem round_getD (h : L.Good) (far) {r} (hr : r < L.rounds) : (rounds L.chain L.index L.tree far).getD r [] = products L.chain L.index L.tree far (r + 1 + 1) := by
  rw [← h.length_rounds far] at hr
  rw [List.getD_eq_getElem _ _ hr]
  simp only [rounds_eq, List.getElem_map, List.getElem_range']
  congr 1; omega
section
theorem opened_at (hL : L.Good) {r j} (hr : r ≤ L.rounds) (hj : j < L.each r) :
    ((List.range (L.rounds + 1)).flatMap (L.opens far a q t))[L.served r + j]! = (L.opens far a q t r)[j]! := by
  obtain ⟨k, e⟩ : ∃ k, L.rounds + 1 = r + 1 + k := ⟨L.rounds - r, by omega⟩
  have l1 := L.opens_served far a q t hL hr; have l2 := L.opens_length far a q t hL r
  rw [e, List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    List.getElem!_append_left _ _ _ (by rw [List.length_append]; omega), List.getElem!_append_right _ _ _ (by omega), l1, Nat.add_sub_cancel_left]
variable (hL : L.Good) (h1 : a L.one = 1) (h2 : ∀ m < L.masks, a (L.one + 1 + m) = a (L.sources + m) ^ 2)
  (ht : ∀ j ≤ L.masks, t j = ((List.range (L.rounds + 1)).flatMap (L.opens far a q t))[j]!)
include hL h1 h2 ht in
theorem cells_ideal {r} (hr : r < L.rounds) : L.cells far a q t (r + 1) =
    (products L.chain L.index L.tree far (r + 1 + 1)).foldl (fun c T => Function.update c T.target (prod (L.cells far a q t r) T)) (L.cells far a q t r) := by
  have mem : (rounds L.chain L.index L.tree far).getD r [] ∈ rounds L.chain L.index L.tree far := by
    rw [List.getD_eq_getElem _ _ (by rw [hL.length_rounds]; exact hr)]; exact List.getElem_mem _
  have len := hL.length_round far hr
  have le := Layout.served_le (L := L) (r + 1); rw [Layout.served_succ hr] at le
  rw [← round_getD hL far hr, Layout.cells, Layout.take]
  refine fold_ideal _ (fun j => (oneHalf * t (L.served r + j) * t (L.served r + j)) • a L.one + t (L.served r + j) • a (L.sources + (L.served r + j)) +
    oneHalf • a (L.one + 1 + (L.served r + j))) _ 0 _ (apart far hL _ mem) (fun _ _ _ _ => rfl) fun j hj => ?_
  have e : t (L.served r + j) = value (L.cells far a q t r) ((rounds L.chain L.index L.tree far).getD r [])[j].sum - a (L.sources + (L.served r + j)) := by
    rw [ht _ (by omega), opened_at hL hr.le (by rw [Layout.each, if_pos hr]; omega), Layout.opens, if_pos hr, getElem!_pos _ j (by simpa using hj)]
    simp [Nat.add_assoc]
  simp only [Nat.zero_add, smul_eq_mul, h1, h2 _ (show L.served r + j < L.masks by omega), e]
  linear_combination (-(value (L.cells far a q t r) ((rounds L.chain L.index L.tree far).getD r [])[j].sum - a (L.sources + (L.served r + j))) *
    a (L.sources + (L.served r + j))) * half_two
include hL ht in
theorem last_ideal : t L.masks = value (L.cells far a q t L.rounds) (ending L.chain L.index) - a L.squares := by
  have e := Layout.served_of_le (L := L) le_rfl
  have := opened_at (L := L) (far := far) (a := a) (q := q) (t := t) (j := 0) hL le_rfl (by simp [Layout.each])
  rw [Nat.add_zero (L.served _), e] at this
  rw [ht _ le_rfl, this]
  simp [Layout.opens, e, Layout.squares]

end
/-- The cells after the bits. -/
def bits (L : Layout) (a q : ℕ → F) : ℕ → F := ((List.range L.sources).map (fun i => (L.bitCell i, (oneHalf * (root (q i))⁻¹) • a i + oneHalf • a L.one)) ++
  [(low 0, a L.one), (high 0, a L.one)]).foldl (fun c x => Function.update c x.1 x.2) 0
theorem inv_bits (hL : L.Good) (h1 : a L.one = 1) (hq : ∀ i < L.sources, a i ≠ 0 ∧ q i = a i ^ 2) {b} (hb : b = fun i => decide (root (q i) = a i)) :
    Inv L.chain L.index L.tree far b (digits b L.chain 3) (digits b (L.chain + 3) (L.index - 3)) 0 (bits L a q) := by
  obtain ⟨-, -, -, -, c1, c2, c3, -⟩ := hL.1
  have lo := digits_bits b L.chain (.inl rfl); have hi := digits_bits b (L.chain + 3) (e := L.index - 3) (by omega)
  have s : L.sources = L.chain + L.index := rfl
  intro x hx
  unfold bits
  rw [fold_at (fun x : ℕ × F => x.1) (·.2) (G L.chain L.index L.tree far b (digits b L.chain 3) (digits b (L.chain + 3) (L.index - 3)) 0) x _ 0 fun T hT => ?_, if_pos]
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    have bit (i) (hi : i < L.sources) (e : L.bitCell i = x) : ∃ T : ℕ × F, ((∃ i, i < L.sources ∧ (L.bitCell i, (oneHalf * (root (q i))⁻¹) • a i + oneHalf • a L.one) = T) ∨
      T = (low 0, a L.one) ∨ T = (high 0, a L.one)) ∧ T.1 = x := ⟨_, .inl ⟨i, hi, rfl⟩, e⟩
    have one : ∀ S < 16, rank S ≤ 0 → S = 0 ∨ ∃ e < 4, S = 2 ^ e := by decide
    rcases hx with u | ⟨S, u, rfl, v⟩ | ⟨S, u, rfl, v⟩ | ⟨-, v⟩ | ⟨_, -, -, -, v⟩
    · exact bit x (by omega) (if_pos u)
    · rcases one S (by omega) v with rfl | ⟨e, -, rfl⟩
      · exact ⟨_, .inr (.inl rfl), rfl⟩
      · have : e < 3 := (Nat.pow_lt_pow_iff_right (by omega)).1 (show 2 ^ e < 2 ^ 3 from u)
        exact bit (L.chain + e) (by omega) (by rw [Layout.bitCell, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left])
    · rcases one S (by rcases c3 with e | e <;> rw [e] at u <;> omega) v with rfl | ⟨e, -, rfl⟩
      · exact ⟨_, .inr (.inr rfl), rfl⟩
      · have : e < L.index - 3 := (Nat.pow_lt_pow_iff_right (by omega)).1 u
        exact bit (L.chain + 3 + e) (by omega) (by rw [Layout.bitCell, if_neg (by omega), if_neg (by omega), show L.chain + 3 + e - L.chain - 3 = e by omega])
    · have := joinRound_le L.tree c1 c2; omega
    · omega
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with ⟨i, hi', rfl⟩ | rfl | rfl
    · dsimp only
      rw [h1, bit_ind (hq i hi'), show decide (root (q i) = a i) = b i by rw [hb], Layout.bitCell]
      split
      · have bs : base L.chain i ≤ i := by unfold base; split <;> omega
        have sn (k) : since L.tree 0 k = k := by unfold since; split <;> [simp; (split <;> omega)]
        rw [G, if_pos (by omega), sn]
        exact ind_congr ⟨fun u j v w => by rwa [show j = i by omega], fun u => u i (by omega) le_rfl⟩
      split
      · have : 2 ^ (i - L.chain) < 2 ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [G_low this, ind_congr (lo.2 _ (by omega)), show L.chain + (i - L.chain) = i by omega]
      · have : 2 ^ (i - L.chain - 3) < 2 ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [G_high this, ind_congr (hi.2 _ (by omega)), show L.chain + 3 + (i - L.chain - 3) = i by omega]
    · rw [G_low (by omega), h1, ind_true (Nat.zero_and _)]
    · rw [G_high (by omega), h1, ind_true (Nat.zero_and _)]


def Kinds (n : ℕ) (tree : Bool) (c : List (ℕ × ℕ × ℕ)) : Prop := ∀ x ∈ c,
  (x.2.2 = x.2.1 ∧ x.2.1 = x.1 + 1 ∧ x.2.1 < n ∧ base n x.2.1 + since tree 1 (x.2.1 - base n x.2.1) = x.1) ∨
    (n ≤ x.1 ∧ x.2.1 < n + 3 ∧ x.2.2 = low (2 ^ (x.1 - n) + 2 ^ (x.2.1 - n))) ∨ (n + 3 ≤ x.1 ∧ x.2.2 = high (2 ^ (x.1 - (n + 3)) + 2 ^ (x.2.1 - (n + 3))))
def Rests (n d : ℕ) (tree : Bool) (c : List ℕ) : Prop := (∀ x < n, x ∉ c → since tree 1 (x - base n x) = since tree 0 (x - base n x)) ∧
  (∀ S < 8, rank S ≤ 1 → low S ∉ c → rank S ≤ 0) ∧ ∀ S < 2 ^ (d - 3), rank S ≤ 1 → high S ∉ c → rank S ≤ 0
instance (n tree c) : Decidable (Kinds n tree c) := by unfold Kinds; infer_instance
instance (n d tree c) : Decidable (Rests n d tree c) := by unfold Rests; infer_instance
theorem cross_kinds : ∀ n < 24, 4 ≤ n → ∀ d ∈ [6, 7], ∀ tree, Kinds n tree (crossList n d tree) ∧ Rests n d tree ((crossList n d tree).map (·.2.2)) := by decide +kernel
theorem two_bits : ∀ v < 16, ∀ y < 4, ∀ x < y, 2 ^ x + 2 ^ y < 2 ^ (y + 1) ∧ ((2 ^ x + 2 ^ y) &&& v = 2 ^ x + 2 ^ y ↔ 2 ^ x &&& v = 2 ^ x ∧ 2 ^ y &&& v = 2 ^ y) := by decide +kernel
theorem inv_crossed (hL : L.Good) (h1 : a L.one = 1) (h3 : ∀ x < L.crosses.length, a (L.crossed + x) = a L.crosses[x]!.1 * a L.crosses[x]!.2.1)
    (hq : ∀ i < L.sources, a i ≠ 0 ∧ q i = a i ^ 2) {b} (hb : b = fun i => decide (root (q i) = a i)) :
    Inv L.chain L.index L.tree far b (digits b L.chain 3) (digits b (L.chain + 3) (L.index - 3)) 1 (L.start a q) := by
  have I := inv_bits (far := far) hL h1 hq hb
  obtain ⟨-, -, -, -, c1, c2, c3, -⟩ := hL.1
  have lo := digits_bits b L.chain (.inl rfl); have hi := digits_bits b (L.chain + 3) (e := L.index - 3) (by omega)
  have s : L.sources = L.chain + L.index := rfl
  obtain ⟨k1, k2, k3, k4⟩ := cross_kinds _ (by omega) c1 L.index (by simpa using c3) L.tree
  rw [← L.crosses_eq] at k1 k2 k3 k4
  have h16 : digits b (L.chain + 3) (L.index - 3) < 16 := hi.1.trans_le (by rcases c3 with e | e <;> simp [e])
  generalize digits b L.chain 3 = l at *
  generalize digits b (L.chain + 3) (L.index - 3) = h at *
  intro x hx
  unfold Layout.start
  dsimp only
  rw [List.foldl_append, fold_at (fun x : ℕ × F => x.1) (·.2) (G L.chain L.index L.tree far b l h 1) x _ _ fun T hT => ?_]
  · split
    · rfl
    rename_i no
    have no : x ∉ L.crosses.map (·.2.2) := fun m => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact no ⟨_, List.mem_map.2 ⟨(L.crosses[i], i), List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), rfl⟩, rfl⟩
    show bits L a q x = _
    rcases hx with u | ⟨S, u, rfl, v⟩ | ⟨S, u, rfl, v⟩ | ⟨-, v⟩ | ⟨_, -, -, -, v⟩
    · rw [I _ (.inl u), G, G, if_pos (by omega), if_pos (by omega), k2 x u no]
    · exact (I _ (.inr (.inl ⟨S, u, rfl, k3 S u v no⟩))).trans (G_late (by unfold low; omega) _ _)
    · exact (I _ (.inr (.inr (.inl ⟨S, u, rfl, k4 S u v no⟩)))).trans (G_late (by unfold high; omega) _ _)
    · have := joinRound_le L.tree c1 c2; omega
    · omega
  obtain ⟨⟨⟨u, v, c⟩, i⟩, m, rfl⟩ := List.mem_map.1 hT
  have lt := List.snd_lt_of_mem_zipIdx m
  have e : L.crosses[i]! = (u, v, c) := by rw [List.getElem!_eq_getElem?_getD, List.mem_zipIdx_iff_getElem?.1 m]; rfl
  have m := List.fst_mem_of_mem_zipIdx m
  obtain ⟨b1, b2, -⟩ := hL.crosses.2.2 _ m
  have k := k1 _ m
  dsimp only at lt b1 b2 k ⊢
  have p1 := bit_ind (hq u (by omega)); have p2 := bit_ind (hq v b2)
  rw [show decide (root (q u) = a u) = b u by rw [hb]] at p1; rw [show decide (root (q v) = a v) = b v by rw [hb]] at p2
  have both : ind (b u) * ind (b v) = ind (b u ∧ b v) := by by_cases x : b u <;> by_cases y : b v <;> simp [ind, x, y]
  rw [h3 i (by omega), e, h1]
  refine Eq.trans (by rw [← p1, ← p2]; simp only [smul_eq_mul]; ring) (both.trans ?_)
  rcases k with ⟨rfl, k2, k3, k4⟩ | ⟨k1, k2, rfl⟩ | ⟨k1, rfl⟩
  · rw [G, if_pos (by omega), k4]
    exact ind_congr ⟨fun w j x y => by rcases (by omega : j = u ∨ j = c) with rfl | rfl; exacts [w.1, w.2], fun w => ⟨w u le_rfl (by omega), w c (by omega) le_rfl⟩⟩
  · have z := two_bits l (by omega) (v - L.chain) (by omega) (u - L.chain) (by omega)
    rw [G_low (z.1.trans_le (Nat.pow_le_pow_right (by omega) (by omega) : _ ≤ 2 ^ 3)), ind_congr z.2, lo.2 _ (by omega), lo.2 _ (by omega),
      show L.chain + (u - L.chain) = u by omega, show L.chain + (v - L.chain) = v by omega]
  · have z := two_bits h h16 (v - (L.chain + 3)) (by omega) (u - (L.chain + 3)) (by omega)
    rw [G_high (z.1.trans_le (Nat.pow_le_pow_right (by omega) (by omega) : _ ≤ 2 ^ 4)), ind_congr z.2, hi.2 _ (by omega), hi.2 _ (by omega),
      show L.chain + 3 + (u - (L.chain + 3)) = u by omega, show L.chain + 3 + (v - (L.chain + 3)) = v by omega]
end Coin

open GlazeLasting.Coin in
theorem Program.honest : Program.Honest := by
  intro L far a q t f1 f2 h1 h2 h3 hq ht
  have hL : L.Good := ⟨f1, f2⟩
  obtain ⟨b, hb⟩ : ∃ b, b = fun i => decide (root (q i) = a i) := ⟨_, rfl⟩
  have c := f1.2.2.2.2; have j := joinRound_le L.tree c.1 c.2.1
  have e : L.rounds = max (joinRound L.chain L.tree) 3 - 1 := by rw [← hL.length_rounds 0, Coin.rounds_eq]; simp
  have lo := (digits_bits b L.chain (.inl rfl)).1; have hi := (digits_bits b (L.chain + 3) (e := L.index - 3) (by omega)).1
  have all : ∀ k ≤ L.rounds, GlazeLasting.Coin.Inv L.chain L.index L.tree far b _ _ (k + 1) (L.cells far a q t k) := fun k hk => by
    induction k with
    | zero => exact Coin.inv_crossed hL h1 h3 hq hb
    | succ k ih => rw [Coin.cells_ideal hL h1 h2 ht hk]; exact inv_step ⟨c.1, c.2.1⟩ c.2.2.1 (by omega) lo hi (ih (by omega))
  rw [Coin.last_ideal hL ht, ending_value ⟨c.1, c.2.1⟩ c.2.2.1 (by omega) lo hi (all _ le_rfl) (by omega) (by omega), ← digits_split b _ (by omega), ← hb]
  rfl

/-- Each run on whole values has values t as the claim asks. -/
theorem Program.opened (L : Layout) (hL : L.Good) (far : ℕ) (a q : ℕ → Glaze.F) :
    ∃ t : ℕ → Glaze.F, ∀ j ≤ L.masks, t j = ((List.range (L.rounds + 1)).flatMap (L.opens far a q t))[j]! := by
  have same {t t' : ℕ → Glaze.F} {r} (hr : r ≤ L.rounds) (h : ∀ j < L.served r, t j = t' j) : L.opens far a q t r = L.opens far a q t' r := by
    unfold Layout.opens; rw [L.cells_congr far a q t hL hr h]
  have step : ∀ r ≤ L.rounds + 1, ∃ t : ℕ → Glaze.F, ∀ k < r, ∀ j < L.each k, t (L.served k + j) = (L.opens far a q t k)[j]! := fun r hr => by
    induction r with
    | zero => exact ⟨0, nofun⟩
    | succ r ih =>
      obtain ⟨t, ht⟩ := ih (by omega)
      have mono : ∀ k ≤ r, ∀ m, m ≤ k → L.served m ≤ L.served k := fun k hk m hm => by
        induction hm with
        | refl => rfl
        | step _ ih => exact (ih (by omega)).trans (by rw [Layout.served_succ (by omega)]; omega)
      refine ⟨fun i => if i < L.served r then t i else (L.opens far a q t r)[i - L.served r]!, fun k hk j hj => ?_⟩
      rw [same (t' := t) (by omega) fun i hi => if_pos (hi.trans_le (mono r le_rfl k (by omega)))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with u | rfl
      · have := mono r le_rfl (k + 1) u
        rw [Layout.served_succ (by omega)] at this
        rw [Layout.each, if_pos (by omega)] at hj
        exact (if_pos (by omega)).trans (ht k u j (by rwa [Layout.each, if_pos (by omega)]))
      · exact (if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left])
  obtain ⟨t, ht⟩ := step _ le_rfl
  refine ⟨t, fun j hj => ?_⟩
  have find : ∀ r ≤ L.rounds, j < L.served r + L.each r → ∃ k ≤ r, ∃ i < L.each k, j = L.served k + i := fun r hr => by
    induction r with
    | zero => exact fun h => ⟨0, le_rfl, j, by simpa [Layout.served_zero] using h, by simp [Layout.served_zero]⟩
    | succ r ih =>
      intro h
      by_cases u : j < L.served (r + 1)
      · obtain ⟨k, h1, h2⟩ := ih (by omega) (by rwa [Layout.each, if_pos (by omega), ← Layout.served_succ (by omega)])
        exact ⟨k, by omega, h2⟩
      · exact ⟨r + 1, le_rfl, j - L.served (r + 1), by omega, by omega⟩
  obtain ⟨k, hk, i, hi, rfl⟩ := find _ le_rfl (by rw [Layout.served_of_le le_rfl, Layout.each, if_neg (lt_irrefl _)]; omega)
  rw [Coin.opened_at hL hk hi]; exact ht k (by omega) i hi

end Refine.GlazeLevers
