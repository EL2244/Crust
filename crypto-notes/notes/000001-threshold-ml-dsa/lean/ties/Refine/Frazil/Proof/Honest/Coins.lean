import Refine.Frazil.Proof.Honest.Team
/-! # Sums over K: the coin and its keys -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Refine.SeedEngine.Batch.Proof.Terms (kOf_kBytes kBytes_kOf kOf_xor)
open Common (Bytes)
open Refine.Mldsa (read)

theorem cut_flatMap {α : Type} [Inhabited α] {n : ℕ} (f : α → Bytes) (hf : ∀ x, (f x).length = n) (rest : Bytes) :
    ∀ (l : List α) (i : ℕ), i < l.length → ((l.flatMap f ++ rest).drop (n * i)).take n = f l[i]!
  | a :: l, 0, _ => by simp [List.append_assoc, List.take_left' (hf a)]
  | a :: l, i + 1, h => by
    rw [List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hf a),
      cut_flatMap f hf rest l i (by simpa using h)]
    simp
theorem xor_kBytes (a b : K) : xorBytes (kBytes a) (kBytes b) = kBytes (a + b) := by
  rw [← kBytes_kOf (b := xorBytes _ _) (by simp), kOf_xor (by simp), kOf_kBytes, kOf_kBytes]
theorem zeros_eq : List.replicate 32 (0 : Fin 256) = kBytes 0 := by
  rw [← kBytes_kOf (b := List.replicate 32 0) (by simp), kOf, show number (List.replicate 32 (0 : Fin 256)) = 0 by decide]
  simp [digits]
theorem fold_kBytes {α : Type} (f : α → K) : ∀ (l : List α) (a : K), (l.map fun x => kBytes (f x)).foldl xorBytes (kBytes a) = kBytes (a + (l.map f).sum)
  | [], a => by simp
  | x :: l, a => by rw [List.map_cons, List.foldl_cons, xor_kBytes, fold_kBytes f l, List.map_cons, List.sum_cons, add_assoc]
theorem padded_length (pads : List (Tape × Bool)) (t : List K) : (paddedK pads t).length = 32 * t.length := by
  simp [paddedK, List.length_flatMap, Function.comp_def, Nat.mul_comm]
theorem padded_cut (pads : List (Tape × Bool)) (t : List K) (rest : Bytes) {i : ℕ} (hi : i < t.length) :
    ((paddedK pads t ++ rest).drop (32 * i)).take 32 = kBytes (t[i]! + (pads.map fun x => kOf (read x.1 (32 * i) 32)).sum) := by
  rw [paddedK, cut_flatMap _ (fun _ => kBytes_len _) rest _ i (by simpa using hi)]
  simp [hi]

variable {g all S s d o}
/-- The pads over K drop out of the sum of the terms. -/
theorem xor_padded (h : Team g all S s d o) (use pos : ℕ) (t : ℕ → List K) (rest : ℕ → Bytes) {i : ℕ} (hi : ∀ j ∈ members S, i < (t j).length) :
    xorAt ((rising S).map fun j => paddedK ((o j).pads (s j) use pos) (t j) ++ rest j) (32 * i) 32 = kBytes (∑ j ∈ members S, (t j)[i]!) := by
  let π j l := kOf (read (h.pad use pos j l) (32 * i) 32)
  have e : cutAt ((rising S).map fun j => paddedK ((o j).pads (s j) use pos) (t j) ++ rest j) (32 * i) 32 = (rising S).map fun j =>
      kBytes ((t j)[i]! + (((rising S).filter (· ≠ j)).map fun l => signed (decide (j < l)) (π j l)).sum) := by
    rw [cutAt, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    rw [Function.comp, padded_cut _ _ _ (hi j (mem_iff.1 hj)), h.pads_eq (mem_iff.1 hj), List.map_map]
    simp only [signed_K, Function.comp_def, π]
  rw [xorAt, e, zeros_eq, fold_kBytes, zero_add, sum_rising, Finset.sum_add_distrib,
    cancel S π fun j hj l hl => by simp only [π, h.pad_symm use pos hj hl], add_zero]
theorem fold_append {α : Type} (a b : α → Bytes) {n : ℕ} : ∀ (l : List α) (x y : Bytes), x.length = n → (∀ j ∈ l, (a j).length = n) →
    (l.map fun j => a j ++ b j).foldl xorBytes (x ++ y) = (l.map a).foldl xorBytes x ++ (l.map b).foldl xorBytes y
  | [], _, _, _, _ => rfl
  | j :: l, x, y, hx, h => by
    have e := h j (by simp)
    simp only [List.map_cons, List.foldl_cons]
    rw [show xorBytes (x ++ y) (a j ++ b j) = xorBytes x (a j) ++ xorBytes y (b j) from List.zipWith_append (by rw [hx, e]),
      fold_append a b l _ _ (by simp [hx, e]) fun k hk => h k (by simp [hk])]
theorem xorAt_split (m : List Bytes) (h : ∀ x ∈ m, 32 ≤ x.length) : xorAt m 0 64 = xorAt m (32 * 0) 32 ++ xorAt m (32 * 1) 32 := by
  rw [xorAt, xorAt, xorAt, cutAt, cutAt, cutAt, ← fold_append (n := 32) _ _ m _ _ (by simp) fun x hx => by simpa using h x hx]
  refine congrArg₂ _ (by simp) (List.map_congr_left fun x _ => ?_)
  simp only [Nat.mul_zero, List.drop_zero, Nat.mul_one]
  rw [← List.take_add]
theorem Team.weightK_eq (h : Team g all S s d o) {j : ℕ} (hj : j ∈ members S) (slot : ℕ) :
    (o j).weightK (s j) slot = weight (pointE (deg g.profile)) (slotK g.profile slot) S j := by
  obtain ⟨a, b, c, -⟩ := h.own j hj
  rw [Opened.weightK, a, b, c]
theorem gates_get {α : Type} [Inhabited α] (a b : α) (f : ℕ → List α) (hf : ∀ x, (f x).length = 3) :
    ∀ (l : List ℕ) (i c : ℕ), c < 3 → ∀ x ∈ l[i]?, ([a, b] ++ l.flatMap f)[2 + 3 * i + c]? = (f x)[c]?
  | y :: l, 0, c, hc, x, hx => by
    obtain rfl : y = x := by simpa using hx
    rw [List.getElem?_append_right (by simp), List.flatMap_cons, List.getElem?_append_left (by simp [hf]; omega)]
    congr 1; simp
  | y :: l, i + 1, c, hc, x, hx => by
    have := gates_get a b f hf l i c hc x (by simpa using hx)
    rw [List.getElem?_append_right (by simp; omega)] at this ⊢
    rw [List.flatMap_cons, List.getElem?_append_right (by simp [hf]; omega), ← this]
    congr 1; simp [hf]; omega
  | [], _, _, _, _, hx => by simp at hx

theorem coins_holds : Coins := by
  intro aes g all S s μ coin rid positions digests x value κ
  refine ⟨fun d h => ?_, fun d o shown h hp i l hl => ?_⟩
  · have s0 : 0 < g.profile.slots.val := h.row.1.sizes.2.2.2.2.2.2.1
    let t j : List K := [(ofBatch aes (seedKeys (s j)) rid).pointK (coinAt coin.2 + 2 * 0) 0 0 * (x j).1.weightK (s j) 0,
      (ofBatch aes (seedKeys (s j)) rid).pointK (coinAt coin.2 + 2 * 1) 0 0 * (x j).1.weightK (s j) 0]
    have e : (rising S).map (x · |>.2) = (rising S).map fun j => paddedK ((x j).1.pads (s j) 0 0) (t j) ++ [] :=
      List.map_congr_left fun j _ => (List.append_nil _).symm
    have v : ∀ b, ∑ j ∈ members S, (ofBatch aes (seedKeys (s j)) rid).pointK (coinAt coin.2 + 2 * b) 0 0 * (x j).1.weightK (s j) 0 = κ b := fun b => by
      refine Eq.trans ?_ (h.value (apartE h.row.1 s0) (by omega) (h.sharesK aes rid (coinAt coin.2 + 2 * b) 0 s0))
      exact Finset.sum_congr rfl fun j hj => by rw [h.weightK_eq hj, mul_comm, seedKeys_none (h.alone j hj)]
    rw [xorAt_split _ (by simp [e, padded_length, t]), e, xor_padded h 0 0 t _ (by simp [t]), xor_padded h 0 0 t _ (by simp [t]), ← v 0, ← v 1]
    simp [t]
  · intro gap key
    have s0 : 0 < g.profile.slots.val := h.row.1.sizes.2.2.2.2.2.2.1
    have hi : i < g.profile.t.val := by rw [← h.signers.1]; exact (List.getElem?_eq_some_iff.1 hl).1
    have ml : l ∈ members S := mem_iff.1 (List.mem_of_getElem? hl)
    let y j (b owner : ℕ) := (ofBatch aes (s j).keys rid).pointK b 0 owner
    let gp j b := y j (coinAt coin.2 + 2 * b) 0 + kOf ((shown.drop (32 * b)).take 32)
    have sh : ∀ b owner, Shares _ _ _ S (y · b owner) (value b owner) := fun b owner => h.sharesK aes rid b owner s0
    have sg : ∀ b, Shares _ _ _ S (gp · b) (gap b) := fun b => (sh _ 0).add (.const ..)
    have all := ((sh (coinKeyAt coin.2 l) (2 ^ l)).mono (Nat.le_add_left _ _)).add
      (((sh (coinKeyAt coin.2 l + 2) 0).mul (sg 0)).add ((sh (coinKeyAt coin.2 l + 4) 0).mul (sg 1)))
    have ek : key = kBytes (value (coinKeyAt coin.2 l) (2 ^ l) + (value (coinKeyAt coin.2 l + 2) 0 * gap 0 + value (coinKeyAt coin.2 l + 4) 0 * gap 1)) := by
      let t j : List K := (List.range (s j).share.group.profile.t.val).map fun l =>
        ((o j).points.getD (2 + 3 * l) 0 + ((o j).points.getD (3 + 3 * l) 0 * ((o j).points.getD 0 0 + kOf (((o j).shown.drop (32 * 0)).take 32)) +
          (o j).points.getD (4 + 3 * l) 0 * ((o j).points.getD 1 0 + kOf (((o j).shown.drop (32 * 1)).take 32)))) * (o j).weightK (s j) 0
      have e : ((rising S).map fun j => (o j).coinKeys (s j)) = (rising S).map fun j => paddedK ((o j).pads (s j) 1 0) (t j) ++ [] :=
        List.map_congr_left fun j hj => by simp only [Opened.coinKeys, (h.bare (mem_iff.1 hj)).guarded, false_and, if_false, add_zero, List.append_nil, t]
      rw [← h.value (apartE h.row.1 s0) (by omega) all]
      simp only [key]
      rw [e, xor_padded h 1 0 t _ fun j hj => by simp [t, (h.own j hj).1, hi]]
      refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
      have c := fun c hc => gates_get (y j (coinAt coin.2 + 2 * 0) 0) (y j (coinAt coin.2 + 2 * 1) 0)
        (fun l => [y j (coinKeyAt coin.2 l) (2 ^ l), y j (coinKeyAt coin.2 l + 2) 0, y j (coinKeyAt coin.2 l + 4) 0]) (fun _ => rfl) _ i c hc l hl
      have ep : (o j).points = [y j (coinAt coin.2 + 2 * 0) 0, y j (coinAt coin.2 + 2 * 1) 0] ++ (rising S).flatMap
        fun l => [y j (coinKeyAt coin.2 l) (2 ^ l), y j (coinKeyAt coin.2 l + 2) 0, y j (coinKeyAt coin.2 l + 4) 0] := by
        rw [(hp j hj).1]; simp only [x, starts, seedKeys_none (h.alone j hj)]; rfl
      rw [← ep] at c
      have c0 := c 0 (by omega); have c1 := c 1 (by omega); have c2 := c 2 (by omega)
      have a0 : (o j).points.getD 0 0 = y j (coinAt coin.2 + 2 * 0) 0 := by rw [ep]; rfl
      have a1 : (o j).points.getD 1 0 = y j (coinAt coin.2 + 2 * 1) 0 := by rw [ep]; rfl
      rw [getElem!_pos _ _ (by simp [t, (h.own j hj).1, hi])]
      simp only [t, List.getElem_map, List.getElem_range, a0, a1, (hp j hj).2, h.weightK_eq hj]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, show 3 + 3 * i = 2 + 3 * i + 1 by omega,
        show 4 + 3 * i = 2 + 3 * i + 2 by omega, c1, c2, show 2 + 3 * i = 2 + 3 * i + 0 from rfl, c0, mul_comm]
      rfl
    refine ⟨ek, fun e => ?_⟩
    have g0 : gap 0 = 0 := by simp [gap, e, kOf_kBytes, CharTwo.add_self_eq_zero]
    have g1 : gap 1 = 0 := by simp [gap, e, kOf_kBytes, CharTwo.add_self_eq_zero, List.take_of_length_le]
    rw [ek, g0, g1, mul_zero, mul_zero, add_zero, add_zero]
    simp only [x, starts, seedKeys_none (h.alone l ml), (h.own l ml).1, (h.own l ml).2.1, h.ownK aes rid _ ml, value, withForm, h.row.1.bare.pulls, h.row.1.bare.guarded,
      if_false]

end Refine.Frazil.Honest
