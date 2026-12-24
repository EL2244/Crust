import Small.TopDef
/-! Parts of a binary. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

def spell (n v : Nat) : Bytes := (List.range n).map fun k => v >>> (8 * k) % 256
theorem length_spell (n v : Nat) : (spell n v).length = n := by simp [spell]
theorem spell_succ (n v : Nat) : spell (n + 1) v = v % 256 :: spell n (v / 256) := by
  unfold spell
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg _ (List.map_congr_left fun k _ => ?_)
  show v >>> (8 * (k + 1)) % 256 = _
  rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow v 8]
theorem pow_succ8 (n : Nat) : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
  rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
theorem fold_spell (n v : Nat) : (spell n v).foldr (fun b a => b + 256 * a) 0 = v % 2 ^ (8 * n) := by
  induction n generalizing v with
  | zero => simp [spell, Nat.mod_one]
  | succ n ih => rw [spell_succ, List.foldr_cons, ih, pow_succ8, Nat.mod_mul]
theorem spell_add (a b v : Nat) : spell (a + b) v = spell a v ++ spell b (v / 2 ^ (8 * a)) := by
  induction a generalizing v with
  | zero => simp [spell]
  | succ a ih => rw [Nat.add_right_comm, spell_succ, spell_succ, ih, pow_succ8, Nat.div_div_eq_div_mul]; rfl
theorem spell_mod (n v : Nat) : spell n (v % 2 ^ (8 * n)) = spell n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [spell_succ, spell_succ, pow_succ8, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]
theorem lim_nb (w : W) : w.lim = 2 ^ (8 * nb w) := by cases w <;> rfl
theorem spell_encode (w : W) (l : List Nat) (h : ∀ x ∈ l, x < w.lim) :
    spell (l.length * nb w) (l.foldr (fun x a => x + w.lim * a) 0) = encode w l := by
  induction l with
  | nil => simp [spell, encode]
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have p : 0 < w.lim := by omega
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, spell_add, List.foldr_cons, ← spell_mod, ← lim_nb, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt hx, Nat.zero_add, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem unpack_cons (p : Nat × Nat) (l : List (Nat × Nat)) : unpack (p :: l) = spell p.1 p.2 ++ unpack l := rfl
theorem length_unpack (l : List (Nat × Nat)) : (unpack l).length = (l.map (·.1)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [unpack_cons, List.length_append, length_spell, ih, List.map_cons, List.sum_cons]
theorem unpack_lt (parts : List (Nat × Nat)) : ∀ b ∈ unpack parts, b < 256 := fun b hb => by
  obtain ⟨p, -, hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
  exact Nat.mod_lt _ (by decide)
theorem unpack_drop {l : List (Nat × Nat)} {k n v : Nat} (h : l[k]? = some (n, v)) :
    ∃ rest, (unpack l).drop ((l.take k).map (·.1)).sum = spell n v ++ rest ∧ ((l.take k).map (·.1)).sum + n ≤ (unpack l).length := by
  induction l generalizing k with
  | nil => cases h
  | cons p l ih =>
    cases k with
    | zero => cases h; exact ⟨unpack l, rfl, by simp [unpack_cons, length_spell]⟩
    | succ k =>
      obtain ⟨rest, a, b⟩ := ih (k := k) h
      refine ⟨rest, ?_, ?_⟩
      · rw [List.take_succ_cons, List.map_cons, List.sum_cons, unpack_cons, ← a, ← List.drop_drop, List.drop_left' (length_spell _ _)]
      · rw [List.take_succ_cons, List.map_cons, List.sum_cons, unpack_cons, List.length_append, length_spell]; omega

variable {D : Data} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))}
theorem part_take {k n v m : Nat} (h : D.parts[k]? = some (n, v)) (hm : m ≤ n) :
    (D.image.bytes.drop (D.off k)).take m = spell m v ∧ D.off k + n ≤ D.image.bytes.length := by
  obtain ⟨rest, a, b⟩ := unpack_drop h
  refine ⟨?_, b⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  show ((unpack D.parts).drop _).take m = _
  rw [show (unpack D.parts).drop (D.off k) = _ from a, spell_add, List.append_assoc, List.take_left' (length_spell _ _)]
theorem window_part {k n v : Nat} (h : D.parts[k]? = some (n, v)) (hv : v < 2 ^ (8 * n)) :
    window D.image (D.off k) n = v ∧ D.off k + n ≤ D.image.bytes.length := by
  obtain ⟨a, b⟩ := part_take h (Nat.le_refl n)
  exact ⟨by rw [window, a, fold_spell, Nat.mod_eq_of_lt hv], b⟩
theorem lookup_map {β γ : Type} (f : β → γ) (l : List (Nat × β)) (k : Nat) :
    (l.map fun t => (t.1, f t.2)).lookup k = (l.lookup k).map f := by
  induction l with
  | nil => rfl
  | cons t l ih => obtain ⟨a, b⟩ := t; simp only [List.map_cons, List.lookup_cons, ih]; split <;> rfl
theorem table_of {t : Table} (h : D.tabOk t = true) : ∀ off, (D.cfg vec).tab.lookup (key t.name) = some off →
    (∀ v ∈ t.data.toList, v < t.w.lim) ∧ (D.image.bytes.drop off).take (t.data.size * nb t.w) = encode t.w t.data.toList ∧
      off + t.data.size * nb t.w ≤ D.image.bytes.length := fun off e => by
  obtain ⟨k, e1, rfl⟩ := Option.map_eq_some_iff.1 ((lookup_map D.off D.tabs _).symm.trans e)
  unfold Data.tabOk at h
  rw [e1, Option.bind_some] at h
  split at h
  case h_2 => cases h
  rename_i n v e2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨a, b⟩ := part_take e2 h1
  refine ⟨h2, ?_, by omega⟩
  rw [a, ← spell_mod, h3, ← spell_encode _ _ h2, Array.length_toList]
theorem code_of {α : Type} {k : Nat} {f : Nat → Nat → Nat → Option α} {x : α} (h : D.code k f = some x) :
    ∃ n v, f (D.off k) n v = some x ∧ window D.image (D.off k) n = v ∧ D.off k + n ≤ D.image.bytes.length ∧
      (D.T.pushes = true ∨ D.off k % 4 = 0) ∧ ∀ h ∈ D.image.hooks, h.1 ≤ D.off k ∨ D.off k + n ≤ h.1 + D.T.span := by
  unfold Data.code at h
  split at h
  case h_2 => cases h
  rename_i n v e
  rw [force_eq] at h
  split at h
  case isFalse => cases h
  rename_i g
  obtain ⟨a, b⟩ := window_part e g.1
  exact ⟨n, v, h, a, b, g.2.1, fun y hy => by simpa using List.all_eq_true.1 g.2.2 y hy⟩

end Small
