import Honest.Coordinator
import Moulin.JInjA
import Moulin.JBase
import Kem.Facts
/-! Pieces of strings, streams and encrypted shares of responses. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical

theorem drop_flatten_at {n : Nat} (rest : Bytes) : ∀ (k : Nat) {l : List Bytes}, (∀ x ∈ l, x.length = n) → k ≤ l.length →
    (l.flatten ++ rest).drop (n * k) = (l.drop k).flatten ++ rest
  | 0, _, _, _ => by simp
  | k + 1, [], _, hk => by simp at hk
  | k + 1, x :: l, h, hk => by
    have hx : x.length = n := h x (List.mem_cons_self ..)
    rw [List.flatten_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm (n * k), ← List.drop_drop, ← hx, List.drop_left, hx, List.drop_succ_cons]
    exact drop_flatten_at rest k (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by simpa using hk)
/-- Piece number k of a list of strings of n bytes, and what follows them. -/
theorem cut_flatten {l : List Bytes} {n : Nat} (h : ∀ x ∈ l, x.length = n) (pre rest : Bytes) {k : Nat} (hk : k < l.length) :
    cut (pre ++ l.flatten ++ rest) (pre.length + n * k) n = l.getD k [] := by
  unfold cut
  rw [List.append_assoc, ← List.drop_drop, List.drop_left, drop_flatten_at rest k h (Nat.le_of_lt hk), List.drop_eq_getElem_cons hk,
    List.flatten_cons, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have : l[k].length = n := h _ (List.getElem_mem hk)
  rw [← this, List.take_left]
theorem drop_flatten {l : List Bytes} {n : Nat} (h : ∀ x ∈ l, x.length = n) (rest : Bytes) : (l.flatten ++ rest).drop (n * l.length) = rest := by
  rw [drop_flatten_at rest _ h (Nat.le_refl _)]; simp
theorem tags_flat (G : List Place) (f : Place → Bytes) : (G.map fun j => (j, f j)).flatMap (·.2) = (G.map f).flatten := by
  induction G with
  | nil => rfl
  | cons a G ih => simp only [List.map_cons, List.flatMap_cons, List.flatten_cons, ih]
/-- The view tag for j in a sealed message, and what follows the tags and the hashes. -/
theorem cut_tag {G : List Place} {f : Place → Bytes} (h : ∀ j ∈ G, (f j).length = 64) (rest : Bytes) {j : Place} (hj : j ∈ G) :
    cut ((G.map fun j => (j, f j)).flatMap (·.2) ++ rest) (64 * G.idxOf j) 64 = f j := by
  have hl : G.idxOf j < G.length := List.idxOf_lt_length_of_mem hj
  have := cut_flatten (l := G.map f) (n := 64) (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha) [] rest
    (k := G.idxOf j) (by simpa using hl)
  rw [tags_flat]
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at this
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem_idxOf]; rfl
theorem drop_tags {G : List Place} {f : Place → Bytes} (h : ∀ j ∈ G, (f j).length = 64) {hh : List Bytes} (h' : ∀ x ∈ hh, x.length = 64) (c : Bytes) :
    ((G.map fun j => (j, f j)).flatMap (·.2) ++ hh.flatten ++ c).drop (64 * G.length + 64 * hh.length) = c := by
  have := drop_flatten (l := G.map f) (n := 64) (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha) (hh.flatten ++ c)
  rw [List.length_map] at this
  rw [tags_flat, List.append_assoc, ← List.drop_drop, this, drop_flatten h']
theorem getD_bytesOf {n : Nat} (y : Fin n → Fin 256) (k : Fin n) : (bytesOf y).getD k 0 = (y k).val := by
  unfold bytesOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp)]
  simp
theorem yAt_bytes (y : Y) (rest : Bytes) : yAt (bytesOf y ++ rest) 0 = y := by
  funext k
  unfold yAt
  have hl : k.val < (bytesOf y).length := by rw [length_bytesOf]; exact k.isLt
  rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_left hl, ← List.getD_eq_getElem?_getD, getD_bytesOf]
  exact Fin.ext (Nat.mod_eq_of_lt (y k).isLt)
theorem yAt_drop (b : Bytes) (o : Nat) : yAt b o = yAt (b.drop o) 0 := by
  funext k
  simp only [yAt, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.zero_add]
theorem yAt_flat (l : List Y) (pre rest : Bytes) {k : Nat} (hk : k < l.length) :
    yAt (pre ++ flatY l ++ rest) (pre.length + 64 * k) = l.getD k fun _ => 0 := by
  have e : flatY l = (l.map bytesOf).flatten := by unfold flatY; rw [List.flatMap_def]
  have hk' : k < (l.map bytesOf).length := by simpa using hk
  rw [yAt_drop, List.append_assoc, ← List.drop_drop, List.drop_left, e,
    drop_flatten_at (n := 64) rest k (fun x hx => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact length_bytesOf a) (Nat.le_of_lt hk'),
    List.drop_eq_getElem_cons hk', List.flatten_cons, List.append_assoc, List.getElem_map, yAt_bytes, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, Option.getD_some]
/-- A stream cancels. -/
theorem xor_cancel {a s : Bytes} (h : a.length ≤ s.length) : xorB (xorB a s) s = a ∧ (xorB a s).length = a.length := by
  unfold xorB
  induction a generalizing s with
  | nil => simp
  | cons x a ih =>
    cases s with
    | nil => simp at h
    | cons y s =>
      have := ih (s := s) (by simpa using h)
      simp only [List.zipWith_cons_cons, List.length_cons, this.1, this.2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, and_self]
theorem length_take (b : Big) (n : Nat) : (b.take n).length = n := by
  simp [Big.take, tab]
theorem octs_take (b : Big) (n : Nat) : Octs n (b.take n) := by
  refine ⟨length_take b n, fun x hx => ?_⟩
  simp only [Big.take, tab, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  unfold Big.byte; split
  · exact Fin.isLt _
  · omega
theorem xor_bytes {a b : Bytes} (ha : ∀ x ∈ a, x < 256) (hb : ∀ x ∈ b, x < 256) : ∀ x ∈ xorB a b, x < 256 := by
  unfold xorB
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      intro z hz
      rw [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Nat.xor_lt_two_pow (n := 8) (ha x (List.mem_cons_self ..)) (hb y (List.mem_cons_self ..))
      · exact ih (fun w hw => ha w (List.mem_cons_of_mem _ hw)) (fun w hw => hb w (List.mem_cons_of_mem _ hw)) z hz
theorem octs_xor {n : Nat} {a b : Bytes} (ha : Octs n a) (hb : Octs n b) : Octs n (xorB a b) := by
  refine ⟨?_, xor_bytes ha.2 hb.2⟩
  unfold xorB; rw [List.length_zipWith, ha.1, hb.1, Nat.min_self]
theorem octs_sumOf {l : List Bytes} (h : ∀ x ∈ l, Octs 64 x) : Octs 64 (sumOf l) := by
  unfold sumOf
  induction l with
  | nil => exact ⟨List.length_replicate .., fun x hx => by rw [List.eq_of_mem_replicate hx]; omega⟩
  | cons a l ih => exact octs_xor (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem xor_comm (a b : Bytes) : xorB a b = xorB b a := by
  unfold xorB
  rw [List.zipWith_comm]
  congr 1; funext x y; exact Nat.xor_comm ..
/-- The value modulo q at place n of an opened encrypted share of a response. -/
theorem encResp_read {z : List Fq} {n : Nat} (hn : n < z.length) : (nat (num (cut (encRespText z) (64 + 3 * n) 3)) : Fq) = z.getD n 0 ∧
    (encRespText z).take 64 = List.replicate 64 0 ∧ (encRespText z).length = 64 + 3 * z.length := by
  have e : encRespText z = List.replicate 64 0 ++ (z.map fun y => le 3 y.val).flatten := by
    unfold encRespText; rw [List.flatMap_def]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have := cut_flatten (l := z.map fun y => le 3 y.val) (n := 3)
      (fun x hx => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact length_le ..) (List.replicate 64 0) [] (k := n) (by simpa using hn)
    rw [List.append_nil, List.length_replicate] at this
    rw [e, this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    simp only [Option.map_some, Option.getD_some]
    have h3 := valQ_lt z[n]
    rw [num_le, Nat.mod_eq_of_lt (by omega)]
    exact Zp.ext (by rw [nat, Zp.val_ofNat]; exact Nat.mod_eq_of_lt (Zp.val_lt _))
  · rw [e]; exact List.take_left' (List.length_replicate ..)
  · show (List.replicate 64 0 ++ encQ z).length = _
    rw [List.length_append, List.length_replicate, length_encQ]
theorem octs_ek {seed : Bytes} : Octs 1184 (Kem.keyGen seed).1 := ⟨Kem.length_ek seed, Kem.ek_bytes seed⟩
theorem octs_ct (ek : Bytes) (m : Fin 32 → Fin 256) : Octs 1088 (encI ek m).1 := ⟨Kem.length_cipher _ _, Kem.cipher_bytes _ _⟩
end Threshold.Moulin.Hon
