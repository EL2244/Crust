import Ogive.Proof.Circuit.Base
/-! # The run in layers -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
namespace Circuit
variable {J : ℕ} {C : Circuit}

/-- The products in the string of a gate. -/
def cross (C : Circuit) (i : Fin 3) (led held : Store J) (t : ℕ) : Bits J := ((C.gates.getD t []).map fun p =>
  p.1.piece i led * p.2.piece i led + p.1.piece i led * p.2.piece (i + 2) held + p.1.piece (i + 2) held * p.2.piece i led).sum
theorem term_eq (i : Fin 3) (led held : Store J) (t : ℕ) : C.term i led held t = led.blind t + held.blind t + C.cross i led held t := rfl
theorem cross_congr {i : Fin 3} {led held led' held' : Store J} {t : ℕ} (a : led.bit = led'.bit) (b : held.bit = held'.bit)
    (h : Gate.Reads (fun u => led.z u = led'.z u ∧ held.z u = held'.z u) (C.gates.getD t [])) : C.cross i led held t = C.cross i led' held' t := by
  have m {P Q : ℕ → Prop} (e : ∀ u, P u → Q u) {w : Wire} (h : w.Reads P) : w.Reads Q := by
    induction w with
    | gate t => exact e t h
    | add x y hx hy => exact ⟨hx h.1, hy h.2⟩
    | _ => trivial
  unfold cross
  rw [List.map_congr_left fun p hp => by
    rw [Wire.piece_congr a (m (fun _ => And.left) (h p hp).1), Wire.piece_congr a (m (fun _ => And.left) (h p hp).2),
      Wire.piece_congr b (m (fun _ => And.right) (h p hp).1), Wire.piece_congr b (m (fun _ => And.right) (h p hp).2)]]
theorem term_congr {i : Fin 3} {led held led' held' : Store J} {t : ℕ} (a : led.bit = led'.bit) (a' : led.blind = led'.blind) (b : held.bit = held'.bit)
    (b' : held.blind = held'.blind) (h : Gate.Reads (fun u => led.z u = led'.z u ∧ held.z u = held'.z u) (C.gates.getD t [])) :
    C.term i led held t = C.term i led' held' t := by rw [term_eq, term_eq, a', b', cross_congr a b h]

/-- The stores after m layers. -/
def after (C : Circuit) (net : Net J) (s : Fin 3 → C.Streams J) (m : ℕ) : Places J :=
  (List.range' 1 m).foldl (C.round net) fun i => (⟨ext (s i).1, ext (s i).2, 0⟩, ⟨ext (s (i + 2)).1, ext (s (i + 2)).2, 0⟩)
variable {net : Net J} {s : Fin 3 → C.Streams J}
theorem after_succ (m : ℕ) : C.after net s (m + 1) = C.round net (C.after net s m) (m + 1) := by
  rw [after, List.range'_concat, List.foldl_concat, one_mul, add_comm 1 m]; rfl
theorem after_streams (m : ℕ) (i : Fin 3) : let x := C.after net s m i
    x.1.bit = ext (s i).1 ∧ x.1.blind = ext (s i).2 ∧ x.2.bit = ext (s (i + 2)).1 ∧ x.2.blind = ext (s (i + 2)).2 := by
  induction m with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ m ih => rw [after_succ]; exact ih
theorem after_zero (m : ℕ) (i : Fin 3) {t : ℕ} (h : C.layer t = 0 ∨ m < C.layer t) : (C.after net s m i).1.z t = 0 ∧ (C.after net s m i).2.z t = 0 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [after_succ]
    simp only [round, fill, if_neg (show C.layer t ≠ m + 1 by omega)]
    exact ih (by omega)
theorem after_stable {m M : ℕ} (h : m ≤ M) (i : Fin 3) {t : ℕ} (ht : C.layer t ≤ m) :
    (C.after net s M i).1.z t = (C.after net s m i).1.z t ∧ (C.after net s M i).2.z t = (C.after net s m i).2.z t := by
  induction M, h using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ M h ih =>
    rw [after_succ]
    simp only [round, fill, if_neg (show C.layer t ≠ M + 1 by omega)]
    exact ih
theorem after_cut {m M : ℕ} (h : m ≤ M) (i : Fin 3) : (C.after net s m i).1.z = C.cut m (C.after net s M i).1.z := funext fun t => by
  unfold cut; split_ifs with ht
  exacts [(after_stable h i ht).1.symm, (after_zero m i (.inr (not_le.1 ht))).1]
end Circuit

theorem settles : Settles := by
  intro C ord J net s
  show C.Settled net s (C.after net s C.depth)
  have st := fun i => Circuit.after_streams (net := net) (s := s) C.depth i
  refine ⟨fun i => (st i).1, fun i => (st i).2.1, fun i => (st i).2.2.1, fun i => (st i).2.2.2, fun i t => ?_, fun i t => ?_⟩ <;> split_ifs with ht
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ord.layer_pos ht).ne'
    have le : m + 1 ≤ C.depth := hm.ge.trans (C.layer_le t)
    have st' := Circuit.after_streams (net := net) (s := s) m i
    rw [(Circuit.after_stable le i hm.le).1, Circuit.after_succ]
    simp only [Circuit.round, Circuit.fill, if_pos hm, Circuit.term_eq, (st i).2.1, (st i).2.2.2, st'.2.1, st'.2.2.2]
    rw [Circuit.cross_congr (st'.1.trans (st i).1.symm) (st'.2.2.1.trans (st i).2.2.1.symm) (ord.lower ht fun u hu =>
      (Circuit.after_stable (Nat.le_of_succ_le le) i (by omega)).imp .symm .symm)]
  · exact (Circuit.after_zero _ i (.inl (ord.layer_zero (not_lt.1 ht)))).1
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ord.layer_pos ht).ne'
    have le : m + 1 ≤ C.depth := hm.ge.trans (C.layer_le t)
    rw [(Circuit.after_stable le i hm.le).2, hm, ← funext fun l => Circuit.after_cut le l, Circuit.after_succ]
    simp only [Circuit.round, Circuit.fill, if_pos hm]
  · exact (Circuit.after_zero _ i (.inl (ord.layer_zero (not_lt.1 ht)))).2
end Ogive.Wires
