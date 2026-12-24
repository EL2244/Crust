import Refine.MoulinUnaided.Proof.GatherSum
/-! # The coordinator's round, on the side of the specification -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical

theorem places_nodup (ps : Parties) (s : Side) : (ps.places s).Nodup := by
  cases s <;> simp [Parties.places, List.nodup_range, List.nodup_range']
theorem places_all {ps : Parties} {s : Side} {j} (h : j ∈ ps.places s) : j ∈ ps.places .all := by
  cases s <;> simp [Parties.places] at h ⊢ <;> omega
theorem places_all_iff {ps : Parties} {j} : j ∈ ps.places .all ↔ j < (ps.places .all).length := by simp [Parties.places]
theorem places_le {ps : Parties} (h : ps.Fine) (s : Side) : (ps.places s).length ≤ 256 := by
  obtain ⟨h1, h2, -⟩ := h
  cases s <;> simp [Parties.places] <;> omega
theorem all_getElem (ps : Parties) {j} (h : j < (ps.places .all).length) : (ps.places .all)[j] = j := by simp [Parties.places]
theorem sender_of {fs : List Field} {f} (hf : f ∈ fs) {ps : Parties} {j} (hj : j ∈ ps.places f.src) : j ∈ ps.places (senders fs) := by
  cases fs with
  | nil => simp at hf
  | cons a fs =>
    simp only [senders]
    split
    · rename_i h
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hj
      · rwa [← h f hf]
    · exact places_all hj
theorem mem_others {ps : Parties} {s : Side} {j k} : k ∈ ps.others s j ↔ k ≠ j ∧ k ∈ ps.places s :=
  (places_nodup ps s).mem_erase_iff
theorem others_le {ps : Parties} (h : ps.Fine) (s : Side) (j) : (ps.others s j).length ≤ 256 :=
  List.length_erase_le.trans (places_le h s)

/-- The fields that the coordinator sums. -/
def Field.Sums (f : Field) : Prop := match f.route with | .summed | .products .. => True | _ => False
theorem Field.Sums.sent {f : Field} {ps j} (h : f.Sums) (hf : f.Fine ps) (hj : j ∈ ps.places f.src) : f.sent ps j = f.entry := by
  have e : f.newEntry = f.entry := hf.2.2.2.1 (by unfold Field.Sums at h; unfold Field.Lists; split at h <;> simp_all)
  unfold Field.Sums at h
  unfold Field.sent Field.entryOf
  rw [if_pos hj, e, ite_self]
  split <;> simp_all
theorem sent_nil {f : Field} {ps j} (hj : j ∉ ps.places f.src) : f.sent ps j = [] := if_neg hj
theorem sane_len {l : List Form} (h : ∀ v ∈ l, v.Sane) : len l ≤ l.length * 2 ^ 33 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    obtain ⟨h1, -, h3, -⟩ := h v List.mem_cons_self
    have := Nat.mul_le_mul h1 h3
    rw [len_cons, List.length_cons, Form.len]; omega
theorem Field.Fine.entrySize {f : Field} {ps} (hf : f.Fine ps) (j) :
    (∀ v ∈ f.entryOf ps j, v.Sane) ∧ len (f.entryOf ps j) ≤ 2 ^ 41 := by
  have s : ∀ v ∈ f.entryOf ps j, v.Sane := fun v hv => hf.2.2.1 v (by unfold Field.entryOf at hv; split at hv <;> simp [hv])
  have l : (f.entryOf ps j).length ≤ 256 := by unfold Field.entryOf; split; exacts [hf.2.1, hf.1]
  exact ⟨s, (sane_len s).trans (by omega)⟩

namespace Gather
variable {g : Gather} {j : ℕ} {y : Bytes}
/-- The round once place j has sent y. -/
def put (g : Gather) (j : ℕ) (y : Bytes) : Gather := { g with came := Function.update g.came j (some y) }
theorem piece_none (h : g.came j = none) (i) : g.piece i j = [] := by rw [piece, cut_getD, h]; simp
theorem piece_put {k} (h : k ≠ j) (i) : (g.put j y).piece i k = g.piece i k := by simp [piece, put, h]
theorem piece_eq (h : g.came j = some y) {i} (hi : i < g.fields.length) : g.piece i j =
    (y.drop ((g.fields.map fun f => len (f.sent g.parties j)).take i).sum).take (len (g.fields[i].sent g.parties j)) := by
  rw [piece, cut_getD, h]; simp [List.getD_eq_getElem?_getD, hi]
theorem piece_unsent {i} (hi : i < g.fields.length) (hj : j ∉ g.parties.places g.fields[i].src) : g.piece i j = [] := by
  rw [piece, cut_getD]; simp [List.getD_eq_getElem?_getD, hi, sent_nil hj]
theorem piece_fits (h : g.came j = some y) (hy : Fits (g.fields.flatMap (·.sent g.parties j)) y) {i} (hi : i < g.fields.length) :
    Fits (g.fields[i].sent g.parties j) (g.piece i j) := by
  simpa [piece, h] using fits_piece (·.sent g.parties j) g.fields hy i hi
/-- What place j adds to number n of vector k in field i. -/
def term (g : Gather) (i : ℕ) (f : Field) (k : ℕ) (v : Form) (n j : ℕ) : ℕ :=
  (v.read ((cut (f.entry.map Form.len) (g.piece i j)).getD k [])).getD n 0
theorem read_nil (v : Form) (n) : (v.read []).getD n 0 = 0 := by
  by_cases h : n < v.count <;> simp [Form.read, unpack, List.getD_eq_getElem?_getD, h]
theorem term_none (h : g.came j = none) (i f k v n) : g.term i f k v n j = 0 := by
  simp [term, piece_none h, cut_getD, -List.getD_eq_getElem?_getD, read_nil]
theorem sum_length (i f k v) : (g.sum i f k v).length = v.count := by simp [sum]
theorem sum_eq (i f k v) : g.sum i f k v = List.ofFn fun n : Fin v.count =>
    if v.modulus = 0 then ((g.parties.places f.src).map (g.term i f k v n)).sum
    else ((g.parties.places f.src).map (g.term i f k v n)).sum % v.modulus := rfl
theorem sum_empty (h : ∀ j, g.came j = none) (i f k v) : g.sum i f k v = List.replicate v.count 0 := by
  rw [sum_eq]
  refine List.ext_getElem (by simp) fun n _ _ => ?_
  simp [show ∀ n, g.term i f k v n = fun _ => 0 from fun n => funext fun j => term_none (h j) ..]
theorem sum_unsent {i f k v} (hj : j ∉ g.parties.places f.src) : (g.put j y).sum i f k v = g.sum i f k v := by
  rw [sum_eq, sum_eq]
  have : ∀ n, ((g.put j y).parties.places f.src).map ((g.put j y).term i f k v n) =
      (g.parties.places f.src).map (g.term i f k v n) := fun n =>
    List.map_congr_left fun a ha => by rw [term, piece_put (k := a) (by rintro rfl; exact hj ha)]; rfl
  simp only [this]
theorem sum_put {i f k v} (h : g.came j = none) (hj : j ∈ g.parties.places f.src) : (g.put j y).sum i f k v =
    bump v (g.sum i f k v) (v.read ((cut (f.entry.map Form.len) ((g.put j y).piece i j)).getD k [])) := by
  have : ∀ n, (((g.put j y).parties.places f.src).map ((g.put j y).term i f k v n)).sum =
      ((g.parties.places f.src).map (g.term i f k v n)).sum + (g.put j y).term i f k v n j := fun n => by
    have p := List.perm_cons_erase hj
    show ((g.parties.places f.src).map _).sum = _
    rw [(p.map _).sum_eq, (p.map (g.term i f k v n)).sum_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      term_none h, zero_add, add_comm]
    congr 2
    exact List.map_congr_left fun a ha => by rw [term, piece_put (mem_others.1 ha).1]; rfl
  refine List.ext_getElem (by simp [sum_length, bump]) fun n h1 _ => ?_
  have hn : n < v.count := by simpa [sum_length] using h1
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, bump_getD _ _ _ hn, List.getD_eq_getElem _ _ h1,
    List.getD_eq_getElem (g.sum i f k v) _ (by simpa [sum_length])]
  simp only [sum_eq, List.getElem_ofFn, this]
  split <;> simp [term]
theorem sum_mod {i f k v x} (hx : x ∈ g.sum i f k v) : v.modulus = 0 ∨ x < v.modulus := by
  rw [sum_eq, List.mem_ofFn] at hx
  obtain ⟨n, rfl⟩ := hx
  by_cases m : v.modulus = 0
  · exact .inl m
  · exact .inr (by rw [if_neg m]; exact Nat.mod_lt _ (by omega))
theorem sum_lt {i f k v x} (hv : v.Sane) (hx : x ∈ g.sum i f k v) : x < 2 ^ (v.summed (g.parties.places f.src).length).bits := by
  by_cases m : v.modulus = 0
  · rw [sum_eq, List.mem_ofFn] at hx
    obtain ⟨n, rfl⟩ := hx
    simp only [m, if_true, Form.summed, pow_add]
    have each : ∀ a ∈ (g.parties.places f.src).map (g.term i f k v n), a ≤ 2 ^ v.bits - 1 := fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact Nat.le_sub_one_of_lt (getD_lt (fun _ => unpack_lt) (by positivity) _)
    have h1 := List.sum_le_card_nsmul _ _ each
    have h2 := Nat.le_pow_clog (b := 2) (by norm_num) (g.parties.places f.src).length
    rw [List.length_map, smul_eq_mul] at h1
    have h3 : 0 < 2 ^ v.bits := by positivity
    have h4 : 0 < 2 ^ Nat.clog 2 (g.parties.places f.src).length := by positivity
    calc _ ≤ _ := h1
      _ ≤ 2 ^ Nat.clog 2 _ * (2 ^ v.bits - 1) := Nat.mul_le_mul_right _ h2
      _ < _ := by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right (by omega) h4
  · simp only [Form.summed, m, if_false, add_zero]
    exact ((sum_mod hx).resolve_left m).trans_le (hv.2.2.2 m).2
theorem owing_put (hj : j ∈ g.owing) {k} : k ∈ (g.put j y).owing ↔ k ∈ g.owing ∧ k ≠ j := by
  by_cases e : k = j <;> simp [owing, put, e]
end Gather

/-- What the code keeps of field i. -/
def FieldKept (g : Gather) (i : ℕ) (f : Field) (e : alloc.vec.Vec (alloc.vec.Vec U8)) (s : alloc.vec.Vec gather.Sum) : Prop :=
  if f.Sums then e.val = [] ∧ s.val.length = f.entry.length ∧ ∀ k (h : k < s.val.length) (h' : k < f.entry.length),
    SumIs s.val[k] f.entry[k] (g.parties.places f.src).length (g.sum i f k f.entry[k])
  else s.val = [] ∧ owned e.val = (g.parties.places .all).map (g.piece i)
theorem kept_iff {g : Gather} {E : List (alloc.vec.Vec (alloc.vec.Vec U8))} {S : List (alloc.vec.Vec gather.Sum)} (hl : E.length = S.length) :
    List.Forall₂ (fun (x : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec gather.Sum) (y : Field × ℕ) =>
      match y.1.route with
      | .summed | .products .. => x.1.val = [] ∧ List.Forall₂ (fun (s : gather.Sum) (v : Form × ℕ) =>
          (nats s.narrow.val, nats s.wide.val) = if (v.1.summed (g.parties.places y.1.src).length).bits < 64
            then (g.sum y.2 y.1 v.2 v.1, []) else ([], g.sum y.2 y.1 v.2 v.1)) x.2.val y.1.entry.zipIdx
      | _ => x.2.val = [] ∧ owned x.1.val = (g.parties.places .all).map (g.piece y.2)) (E.zip S) g.fields.zipIdx ↔
    E.length = g.fields.length ∧ ∀ i (h : i < E.length) (h' : i < S.length) (h'' : i < g.fields.length),
      FieldKept g i g.fields[i] E[i] S[i] := by
  rw [List.forall₂_iff_get]
  simp only [List.length_zip, hl, min_self, List.length_zipIdx, List.get_eq_getElem, List.getElem_zip, List.getElem_zipIdx, zero_add]
  refine and_congr_right fun _ => ⟨fun h i _ b c => ?_, fun h i b c => ?_⟩
  all_goals
    first | have := h i b c | have := h i (hl ▸ b) b c
    revert this
    unfold FieldKept Field.Sums SumIs
    cases g.fields[i].route <;> simp [List.forall₂_iff_get]
end Refine.MoulinUnaided.Wire
