import MoulinProg.SReadA
/-! Lists of entries and of tags in a string of bytes. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Rd
theorem has_rows {a : Vec} {F : Nat → Bytes} {len : Nat → Nat} {x : Nat} : ∀ n, (∀ j, j < n → (F j).length = len j) →
    ((List.range n).flatMap F).length = sumN n len ∧
      (Has a x ((List.range n).flatMap F) ↔ x ≤ a.size ∧ ∀ j, j < n → Has a (x + sumN j len) (F j))
  | 0, _ => ⟨rfl, by rw [List.range_zero, List.flatMap_nil, has_nil]; exact ⟨fun h => ⟨h, nofun⟩, And.left⟩⟩
  | n + 1, h => by
    obtain ⟨l, e⟩ := has_rows n fun j hj => h j (by omega)
    rw [flatMap_range_succ, List.length_append, l, h n (by omega), Has.append, e, l, forall_lt_succ']
    exact ⟨rfl, and_assoc⟩
def pl (j : Nat) : Place := Fin.ofNat 256 j
theorem pl_val {j : Nat} (h : j < 256) : (pl j).val = j := Nat.mod_eq_of_lt h
theorem pl_fin (j : Place) : pl j.val = j := Fin.ext (pl_val j.isLt)
theorem ids_eq : ids = (List.range 256).map pl := by
  apply List.ext_getElem
  · simp [ids]
  · intro i h1 h2
    simp only [ids, List.getElem_finRange, List.getElem_map, List.getElem_range]
    exact Fin.ext (pl_val (by simpa using h2)).symm
theorem flatMap_filter {α : Type} (l : List α) (p : α → Bool) (G : α → Bytes) :
    (l.filter p).flatMap G = l.flatMap fun j => if p j then G j else [] := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [List.filter_cons, h, ih]
theorem length_filter (p : Place → Bool) (n : Nat) : (((List.range n).map pl).filter p).length = sumN n fun j => bit (p (pl j) = true) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih, sumN_succ]; by_cases h : p (pl n) <;> simp [h, bit]
/-- A list of items G j for the places with p j, each after its place, and their number before them. -/
def items (p : Place → Bool) (G : Place → Bytes) : Bytes := Moulin.le 2 (ids.filter p).length ++ (ids.filter p).flatMap fun j => j.val :: G j
theorem has_items {a : Vec} (b : Bnd a 256) {p : Place → Bool} {G : Place → Bytes} {Q : Nat → Prop} [DecidablePred Q] {len : Nat → Nat} {o : Nat}
    (hq : ∀ j, j < 256 → (p (pl j) = true ↔ Q j)) (h0 : ∀ j, j < 256 → ¬ Q j → len j = 0) (h1 : ∀ j, j < 256 → Q j → len j = 1 + (G (pl j)).length) :
    (items p G).length = 2 + sumN 256 len ∧ (Has a o (items p G) ↔ (o + 2 ≤ a.size ∧ Num.le a.toList o 2 = sumN 256 fun j => bit (Q j)) ∧
      (∀ j, j < 256 → o + 2 + sumN j len ≤ a.size) ∧
      ∀ j, j < 256 → Q j → (o + 2 + sumN j len < a.size ∧ rd a (o + 2 + sumN j len) = j) ∧ Has a (o + 2 + sumN j len + 1) (G (pl j))) := by
  have c : (ids.filter p).length = sumN 256 fun j => bit (Q j) := by
    rw [ids_eq, length_filter]; exact sumN_same fun j hj => bit_congr (hq j hj)
  have cb : (sumN 256 fun j => bit (Q j)) ≤ 256 * 1 := sumN_bound fun _ _ => bit_le
  have r := has_rows (a := a) (x := o + 2) (len := len) (F := fun j => if p (pl j) then (pl j).val :: G (pl j) else []) 256 fun j hj => by
    by_cases h : Q j
    · rw [if_pos ((hq j hj).2 h), h1 j hj h, List.length_cons]; omega
    · rw [if_neg fun e => h ((hq j hj).1 e), h0 j hj h]; rfl
  rw [items, flatMap_filter, c, ids_eq, List.flatMap_map, List.length_append, length_le, Has.append, length_le, has_le b (by omega)]
  refine ⟨congrArg _ r.1, and_congr_right fun e => r.2.trans ⟨fun h => ⟨fun j hj => Nat.le_trans (Nat.le_add_right ..) (h.2 j hj).1, fun j hj s => ?_⟩,
    fun h => ⟨e.1, fun j hj => ?_⟩⟩⟩
  · have := h.2 j hj
    rwa [if_pos ((hq j hj).2 s), has_cons, pl_val hj] at this
  · by_cases s : Q j
    · rw [if_pos ((hq j hj).2 s), has_cons, pl_val hj]; exact h.2 j hj s
    · rw [if_neg fun e => s ((hq j hj).1 e), has_nil]; exact h.1 j hj

/-- The lengths in an array of pairs, the room of an entry, and the place of its body. -/
def pairAt (a : Vec) (j : Nat) : Nat × Nat := (rd a (2 * j), rd a (2 * j + 1))
def cell (n : Nat × Nat) : Nat := if n.1 + n.2 = 0 then 0 else 9 + lenP n.1 + 3 * n.2
def lenE (g : Nat → Nat × Nat) (j : Nat) : Nat := 2 + sumN j fun k => cell (g k)
def bodyAt (g : Nat → Nat × Nat) (o j : Nat) : Nat := o + lenE g j + if (g j).1 + (g j).2 = 0 then 0 else 9
def SegE (a : Vec) (o : Nat) (g : Nat → Nat × Nat) : Prop := ∃ e : Place → E2E.Vec, (∀ j, (e j).Len (g j.val)) ∧ Has a o (encE e)
theorem encE_eq (e : Place → E2E.Vec) : encE e = items (fun j => decide ((e j).p ≠ [] ∨ (e j).q ≠ [])) fun j => encV (e j) := rfl
theorem encE_facts {a : Vec} (b : Bnd a 256) {e : Place → E2E.Vec} {g : Nat → Nat × Nat} (o : Nat) (h : ∀ j, (e j).Len (g j.val)) :
    (encE e).length = lenE g 256 ∧ (Has a o (encE e) ↔ (o + 2 ≤ a.size ∧ Num.le a.toList o 2 = sumN 256 fun j => bit ((g j).1 + (g j).2 ≠ 0)) ∧
      (∀ j, j < 256 → o + lenE g j ≤ a.size) ∧ ∀ j, j < 256 → (g j).1 + (g j).2 ≠ 0 →
        (o + lenE g j < a.size ∧ rd a (o + lenE g j) = j) ∧ Has a (o + lenE g j + 1) (encV (e (pl j)))) := by
  have hl : ∀ j, j < 256 → (e (pl j)).Len (g j) := fun j hj => by have := h (pl j); rwa [pl_val hj] at this
  have := has_items b (o := o) (p := fun j => decide ((e j).p ≠ [] ∨ (e j).q ≠ [])) (G := fun j => encV (e j)) (Q := fun j => (g j).1 + (g j).2 ≠ 0)
    (len := fun k => cell (g k)) (fun j hj => by
      rw [decide_eq_true_iff, ← (hl j hj).1, ← (hl j hj).2, ← List.length_pos_iff, ← List.length_pos_iff]; omega)
    (fun j _ s => if_pos (Decidable.not_not.1 s)) fun j hj s => by rw [length_encV (hl j hj)]; simp only [cell, if_neg s]; omega
  rw [encE_eq]
  simp only [lenE, ← Nat.add_assoc]
  exact this
theorem encE_hasV {a : Vec} (b : Bnd a 256) {e : Place → E2E.Vec} {g : Nat → Nat × Nat} {o : Nat} (h : ∀ j, (e j).Len (g j.val))
    (H : Has a o (encE e)) (j : Place) : HasV a (bodyAt g o j.val) (e j) := by
  have F := (encE_facts b o h).2.1 H
  unfold bodyAt
  split
  · next z =>
    have l := h j
    have := F.2.1 j.val j.isLt
    have e1 : (e j).p = [] := List.eq_nil_of_length_eq_zero (by rw [l.1]; omega)
    have e2 : (e j).q = [] := List.eq_nil_of_length_eq_zero (by rw [l.2]; omega)
    rw [HasV, e1, e2]
    exact ⟨has_nil.2 this, has_nil.2 this⟩
  · next z =>
    have := hasV_of (F.2.2 j.val j.isLt z).2
    rwa [pl_fin] at this
theorem segE_iff {a : Vec} (b : Bnd a 256) {g : Nat → Nat × Nat} {o : Nat} (h : ∀ j, j < 256 → o + lenE g (j + 1) ≤ a.size) :
    SegE a o g ↔ (∀ j, j < 256 → (g j).1 + (g j).2 ≠ 0 → rd a (o + lenE g j) = j ∧ SegV a (o + lenE g j + 1) (g j) 0 16291530649) ∧
      Num.le a.toList o 2 = sumN 256 fun j => bit ((g j).1 + (g j).2 ≠ 0) := by
  have st : ∀ j, lenE g (j + 1) = lenE g j + cell (g j) := fun j => by simp only [lenE, sumN_succ]; omega
  refine ⟨fun ⟨e, he, H⟩ => ?_, fun ⟨H, c⟩ => ?_⟩
  · have F := (encE_facts b o he).2.1 H
    refine ⟨fun j hj s => ⟨(F.2.2 j hj s).1.2, e (pl j), ?_, (F.2.2 j hj s).2, fun x _ => ⟨Nat.zero_le _, valP_lt x⟩⟩, F.1.2⟩
    have := he (pl j); rwa [pl_val hj] at this
  · have ex : ∀ j : Place, ∃ v : E2E.Vec, v.Len (g j.val) ∧ ((g j.val).1 + (g j.val).2 ≠ 0 → Has a (o + lenE g j.val + 1) (encV v)) := fun j => by
      by_cases s : (g j.val).1 + (g j.val).2 = 0
      · exact ⟨.nil, ⟨by show 0 = _; omega, by show 0 = _; omega⟩, fun t => absurd s t⟩
      · obtain ⟨v, hv, e, _⟩ := (H j.val j.isLt s).2
        exact ⟨v, hv, fun _ => e⟩
    obtain ⟨F, hF⟩ := Classical.skolem.1 ex
    refine ⟨F, fun j => (hF j).1, (encE_facts b o fun j => (hF j).1).2.2
      ⟨⟨?_, c⟩, fun j hj => ?_, fun j hj s => ⟨⟨?_, (H j hj s).1⟩, ?_⟩⟩⟩
    · have := h 0 (by omega); unfold lenE at this; omega
    · have := h j hj; rw [st] at this; omega
    · have := h j hj; rw [st, cell, if_neg s] at this; omega
    · have := (hF (pl j)).2
      rw [pl_val hj] at this
      exact this s

def lenT (t : Nat → Nat) (j : Nat) : Nat := 2 + sumN j fun k => if t k = 0 then 0 else 33
def tagAt (t : Nat → Nat) (o j : Nat) : Nat := o + lenT t j + if t j = 0 then 0 else 1
def TagsFit (t : Nat → Nat) (g : Place → Bytes) : Prop := ∀ j : Place, if t j.val ≠ 0 then Octs 32 (g j) else g j = []
def SegT (a : Vec) (o : Nat) (t : Nat → Nat) : Prop := ∃ g, TagsFit t g ∧ Has a o (encT g)
theorem encT_facts {a : Vec} (b : Bnd a 256) {g : Place → Bytes} {t : Nat → Nat} (o : Nat) (h : TagsFit t g) :
    (encT g).length = lenT t 256 ∧ (Has a o (encT g) ↔ (o + 2 ≤ a.size ∧ Num.le a.toList o 2 = sumN 256 fun j => bit (t j ≠ 0)) ∧
      (∀ j, j < 256 → o + lenT t j ≤ a.size) ∧ ∀ j, j < 256 → t j ≠ 0 →
        (o + lenT t j < a.size ∧ rd a (o + lenT t j) = j) ∧ Has a (o + lenT t j + 1) (g (pl j))) := by
  have hl : ∀ j, j < 256 → if t j ≠ 0 then Octs 32 (g (pl j)) else g (pl j) = [] := fun j hj => by have := h (pl j); rwa [pl_val hj] at this
  have := has_items b (o := o) (p := fun j => decide (g j ≠ [])) (G := g) (Q := fun j => t j ≠ 0) (len := fun k => if t k = 0 then 0 else 33)
    (fun j hj => by
      have := hl j hj
      rw [decide_eq_true_iff]
      by_cases s : t j ≠ 0
      · rw [if_pos s] at this; exact ⟨fun _ => s, fun _ e => by have := this.1; rw [e] at this; cases this⟩
      · rw [if_neg s] at this; exact ⟨fun e => absurd this e, fun e => absurd e s⟩)
    (fun j _ s => if_pos (Decidable.not_not.1 s)) fun j hj s => by have := hl j hj; rw [if_pos s] at this; rw [this.1]; exact if_neg s
  simp only [lenT, ← Nat.add_assoc]
  exact this
theorem encT_has {a : Vec} (b : Bnd a 256) {g : Place → Bytes} {t : Nat → Nat} {o : Nat} (h : TagsFit t g) (H : Has a o (encT g)) (j : Place) :
    Has a (tagAt t o j.val) (g j) := by
  have F := (encT_facts b o h).2.1 H
  have l := h j
  unfold tagAt
  split
  · next z => rw [if_neg (by omega)] at l; rw [l]; exact has_nil.2 (F.2.1 j.val j.isLt)
  · next z => have := (F.2.2 j.val j.isLt z).2; rwa [pl_fin] at this
theorem has_cut {a : Vec} {o n : Nat} (b : Bnd a 256) (h : o + n ≤ a.size) : Octs n (cut a.toList o n) ∧ Has a o (cut a.toList o n) := by
  have l : (cut a.toList o n).length = n := by simp [cut]; omega
  exact ⟨⟨l, fun x hx => b.mem (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩, by rw [Has, l]; exact ⟨h, rfl⟩⟩
theorem segT_iff {a : Vec} (b : Bnd a 256) {t : Nat → Nat} {o : Nat} (h : ∀ j, j < 256 → o + lenT t (j + 1) ≤ a.size) :
    SegT a o t ↔ (∀ j, j < 256 → t j ≠ 0 → rd a (o + lenT t j) = j) ∧ Num.le a.toList o 2 = sumN 256 fun j => bit (t j ≠ 0) := by
  have st : ∀ j, lenT t (j + 1) = lenT t j + if t j = 0 then 0 else 33 := fun j => by simp only [lenT, sumN_succ]; omega
  refine ⟨fun ⟨g, hg, H⟩ => ?_, fun ⟨H, c⟩ => ?_⟩
  · have F := (encT_facts b o hg).2.1 H
    exact ⟨fun j hj s => (F.2.2 j hj s).1.2, F.1.2⟩
  · have room : ∀ j, j < 256 → t j ≠ 0 → o + lenT t j + 1 + 32 ≤ a.size := fun j hj s => by have := h j hj; rw [st, if_neg s] at this; omega
    have fit : TagsFit t fun j => if t j.val ≠ 0 then cut a.toList (o + lenT t j.val + 1) 32 else [] := fun j => by
      by_cases s : t j.val ≠ 0
      · simp only [if_pos s]; exact (has_cut b (room _ j.isLt s)).1
      · simp only [if_neg s]
    refine ⟨_, fit, (encT_facts b o fit).2.2 ⟨⟨?_, c⟩, fun j hj => ?_, fun j hj s => ⟨⟨?_, H j hj s⟩, ?_⟩⟩⟩
    · have := h 0 (by omega); unfold lenT at this; omega
    · have := h j hj; rw [st] at this; omega
    · have := room j hj s; omega
    · simp only [pl_val hj, if_pos s]; exact (has_cut b (room j hj s)).2
theorem lenE_mono (g : Nat → Nat × Nat) {i j : Nat} (h : i ≤ j) : lenE g i ≤ lenE g j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [lenE, sumN_split]; omega
theorem lenT_mono (t : Nat → Nat) {i j : Nat} (h : i ≤ j) : lenT t i ≤ lenT t j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [lenT, sumN_split]; omega
end Rd
end Threshold.JPf
