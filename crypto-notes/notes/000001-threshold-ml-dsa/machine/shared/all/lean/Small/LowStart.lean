import Small.LowE
/-! The start of an entry: tables and inputs in memory. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

theorem load_of_bytes {m : Array Nat} : ∀ {n a v : Nat}, (∀ j < n, rd m (a + j) % 256 = v >>> (8 * j) % 256) → v < 2 ^ (8 * n) → load m a n = v
  | 0, _, v, _, h => by simp only [Nat.mul_zero, Nat.pow_zero] at h; simp only [load]; omega
  | n + 1, a, v, h, hv => by
    have h0 : rd m a % 256 = v % 256 := h 0 (by omega)
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add] at hv
    rw [load, h0, load_of_bytes (v := v / 256) (fun j hj => ?_) (by omega)]
    · omega
    · rw [Nat.add_assoc, Nat.add_comm 1, h (j + 1) (by omega), show 8 * (j + 1) = 8 + 8 * j by omega, Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow v 8]
theorem getD_chunks (f : Nat → Nat → Nat) (k : Nat) : ∀ (l : List Nat) (i j : Nat), i < l.length → j < k →
    (l.flatMap fun v => (List.range k).map (f v)).getD (i * k + j) 0 = f (l.getD i 0) j
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | v :: l, 0, j, _, hj => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hj]
  | v :: l, i + 1, j, hi, hj => by
    have := getD_chunks f k l i j (by simpa using hi) hj
    rw [List.flatMap_cons, List.getD_cons_succ, ← this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [Nat.succ_mul]; omega)]
    congr 2
    simp [Nat.succ_mul]; omega
theorem holds_table {s : Ir.St} {code off : Nat} {B : Bytes} {T : Table} (hi : inside (s.read ++ s.write) code B.length = true)
    (hb : bytes s.mem code B.length = B) (h1 : ∀ v ∈ T.data.toList, v < T.w.lim)
    (h2 : (B.drop off).take (T.data.size * nb T.w) = encode T.w T.data.toList) (h3 : off + T.data.size * nb T.w ≤ B.length) :
    Holds s (code + off) T.w T.data := by
  refine ⟨inside_sub hi (by omega) (by omega), fun i hi => load_of_bytes (fun j hj => ?_) ?_⟩
  · have le : i * nb T.w + nb T.w ≤ T.data.size * nb T.w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have e := getD_chunks (fun v k => v >>> (8 * k) % 256) (nb T.w) T.data.toList i j (by simpa using hi) hj
    rw [← getD_toList (a := T.data), ← e, ← encode, ← h2, shl_sh, show code + off + i * nb T.w + j = code + (off + (i * nb T.w + j)) by omega,
      ← bytes_getD (n := B.length) (by omega), hb]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
    rw [if_pos (by omega)]
  · rw [nb_bits, rd_of_lt hi]; exact h1 _ (by simp)
theorem tabAt_of {C : Cfg} {c : Call} {m : State} {ins} (hr : c.Ready m ins) {T : Table}
    (h : ∀ off, C.tab.lookup (key T.name) = some off → (∀ v ∈ T.data.toList, v < T.w.lim) ∧
      (c.I.bytes.drop off).take (T.data.size * nb T.w) = encode T.w T.data.toList ∧ off + T.data.size * nb T.w ≤ c.I.bytes.length) :
    TabAt C c.P.code ⟨fun _ => 0, m.mem, c.rights.read, [], 0⟩ T := fun off ho =>
  holds_table (inside_left (inside_self (r := (c.P.code, c.I.bytes.length)) List.mem_cons_self)) hr.image.1 (h off ho).1 (h off ho).2.1 (h off ho).2.2
theorem holds_bytes {s : Ir.St} {a : Nat} {B : Bytes} (hi : inside (s.read ++ s.write) a B.length = true)
    (hb : bytes s.mem a B.length = B) : Holds s a .u8 B.toArray := by
  refine ⟨by simpa [nb, sh] using hi, fun i hi => ?_⟩
  have hi : i < B.length := by simpa using hi
  rw [rd_toArray, ← hb, bytes_getD hi]
  exact load_one
theorem passed_eq : ∀ (ps : List Arr) (z : List (Nat × Nat)),
    ((ps.zip z).flatMap fun (p, a, n) => if p.size.isSome then [a] else [a, n]) = passed z ps
  | [], z => by cases z <;> rfl
  | _ :: _, [] => rfl
  | p :: ps, (a, n) :: z => by
    rw [List.zip_cons_cons, List.flatMap_cons, passed_eq ps z, passed]
    by_cases h : p.size.isSome = true <;> simp [h]
theorem entry_apart (g : Head) (ins : List Bytes) : Apart (g.writable · = true)
    (inner g (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) ⟨#[], (ins.map (·.toArray)).toArray⟩)
    (entered g [] ⟨#[], (ins.map (·.toArray)).toArray⟩) := by
  have e1 : inner g (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) ⟨#[], (ins.map (·.toArray)).toArray⟩ =
      ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length g.locals := by simp [inner]
  have e2 : entered g [] ⟨#[], (ins.map (·.toArray)).toArray⟩ = g.frame [] (ins.map (·.toArray)) := by simp [entered, Head.frame]
  rw [e1, e2]
  let ρ : Places := ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length g.locals
  let m := g.frame [] (ins.map (·.toArray))
  have hat : ∀ a, ρ.at a = ⟨a, 0, (m.arr a).size⟩ ∨ ρ.at a = ⟨0, 0, 0⟩ ∧ m.arr a = #[] := fun a => by
    rw [frame_arr, List.getD_eq_getElem?_getD]
    rcases at_parts (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) ins.length g.locals a with ⟨r, h1, h2⟩ | ⟨k, x, rfl, h1, h2⟩ | ⟨h1, h2⟩
    · have ha : a < ins.length := by simpa using (List.getElem?_eq_some_iff.1 h1).1
      refine .inl (h2.trans ?_)
      simp [ha] at h1
      simp [← h1, List.getElem?_append_left, ha]
    · exact .inl (h2.trans (by simp [List.getElem?_append_right, h1]))
    · exact .inr ⟨h2, by rw [List.getElem?_eq_none (by simpa using h1)]; rfl⟩
  have hm : Apart (g.writable · = true) ρ m := by
    refine ⟨fun a => ?_, fun a c b i _ n x y => ?_⟩
    · rcases hat a with e | ⟨e, -⟩ <;> rw [e]
      · exact Nat.le_of_eq (Nat.zero_add _)
      · exact Nat.zero_le _
    · rcases hat a with e | ⟨e, -⟩ <;> rw [e] at x <;> rcases hat c with e' | ⟨e', -⟩ <;> rw [e'] at y <;>
        simp only [Region.has] at x y <;> omega
  exact hm
theorem six {α : Type} {l : List α} (h : l.length = 6) : ∃ a b c d e f, l = [a, b, c, d, e, f] :=
  match l, h with
  | [a, b, c, d, e, f], _ => ⟨a, b, c, d, e, f, rfl⟩

end Small
