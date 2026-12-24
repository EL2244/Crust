import Refine.Rime.Proof.Coordinator.Steered
import Refine.Rime.Statement.Gated.Calls
/-! # Bound sessions: how the coordinator removes the gates and hands on the tags -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding Sess Coord
open BoundSessions (unlock)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {S : SignerSet (G φ κ)}

/-! ## Lists and xor -/
omit [Form] in
theorem xor_zero (s : Seed) : xor s 0 = s := funext fun i => Fin.ext (Nat.xor_zero _)
omit [Form] in
theorem xor_turn (s a b : Seed) : xor (xor s a) b = xor (xor s b) a := funext fun i => Fin.ext (by
  simp only [Rime.xor]; rw [Nat.xor_assoc, Nat.xor_comm (a i).val, ← Nat.xor_assoc])
omit [Form] in
theorem unlock_perm (x : Seed) {l l' : List Seed} (h : l.Perm l') : unlock x l = unlock x l' := by
  have : LeftCommutative fun (k s : Seed) => xor s k := ⟨fun a b s => xor_turn s b a⟩
  exact h.foldr_eq x
omit [Form] in
theorem unlock_filter {ι : Type} (x : Seed) (f : ι → Seed) (p : ι → Bool) (h : ∀ j, ¬ p j → f j = 0) :
    ∀ l : List ι, unlock x (l.map f) = unlock x ((l.filter p).map f)
  | [] => rfl
  | a :: l => by
    have ih := unlock_filter x f p h l
    by_cases c : p a
    · rw [List.filter_cons_of_pos c]; exact congrArg (xor · (f a)) ih
    · rw [List.filter_cons_of_neg c, ← ih]; exact (congrArg (xor _) (h a c)).trans (xor_zero _)
omit [Form] in
theorem slice_bytes {n : ℕ} (x : B n) (a m : ℕ) (h : a + m ≤ n) : (B.slice a m x).bytes = (x.bytes.drop a).take m :=
  List.ext_getElem (by simp; omega) fun i h1 _ => by
    have : a + i < n := by simp at h1; omega
    simp [B.bytes, B.slice, this]
theorem beside_eq {l : ℕ} (hl : l < (listOf S.1).length) : beside (listOf S.1)[l] S = (listOf S.1).eraseIdx l := by
  rw [← (listOf_nodup S.1).erase_getElem l hl, (listOf_nodup S.1).erase_eq_filter]
  generalize (listOf S.1)[l] = i
  unfold beside listOf
  rw [List.filter_filter]
  exact List.filter_congr fun j _ => Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq, Finset.mem_erase, Bool.and_eq_true, bne_iff_ne])
theorem beside_len {j : Fin ρ.n} (h : j ∈ S.1) : (beside j S).length = ρ.t - 1 := by
  rw [beside, listOf_length, Finset.card_erase_of_mem h]; exact congrArg (· - 1) S.2
theorem beside_at {l m : ℕ} (hl : l < (listOf S.1).length) (hm : m < (listOf S.1).length) (h : l ≠ m) :
    (beside (listOf S.1)[l] S)[if m < l then m else m - 1]? = some (listOf S.1)[m] := by
  rw [beside_eq hl, List.getElem?_eraseIdx]
  by_cases a : m < l
  · rw [if_pos a, if_pos a]; exact List.getElem?_eq_getElem hm
  · rw [if_neg a, if_neg (by omega), show m - 1 + 1 = m by omega]; exact List.getElem?_eq_getElem hm
theorem value_len {j : Fin ρ.n} (h : j ∈ S.1) (w) : (valueBytes j S w).length = 48 + 80 * (ρ.t - 1) := by
  rw [valueBytes, List.length_append, length_B, row_length, beside_len h]
/-- The tag and gate at the place a of a Reveal value. -/
theorem value_slot {j l : Fin ρ.n} {a : ℕ} (h : (beside j S)[a]? = some l) (w : Seed × (Fin ρ.n → B 80)) (u n : ℕ) (hn : u + n ≤ 80) :
    ((valueBytes j S w).drop (48 + 80 * a + u)).take n = (B.slice u n (w.2 l)).bytes := by
  rw [slice_bytes _ _ _ hn, ← row_slot _ w.2 h, valueBytes, Nat.add_assoc, ← List.drop_drop, List.drop_left' (length_B _),
    List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]
theorem value_of {j : Fin ρ.n} (h : j ∈ S.1) (b : Bytes) (hb : b.length = 48 + 80 * (ρ.t - 1)) :
    valueBytes j S (fix 48 b, fun l => fix 80 ((b.drop 48).drop (80 * (beside j S).idxOf l))) = b := by
  rw [valueBytes, row_of (beside j S) (listOf_nodup _) _ (by rw [List.length_drop, beside_len h]; omega), bytes_fix _ (by omega),
    List.take_append_drop]
theorem cleared_eq (w : Fin ρ.n → Seed × (Fin ρ.n → B 80)) (j : Fin ρ.n) :
    cleared S w j = unlock (w j).1 ((listOf S.1).map fun l => if l = j then 0 else ((w l).2 j).drop 32 48).reverse := by
  have z : B.drop 32 48 (0 : B 80) = 0 := funext fun i => by simp [B.drop, B.slice]
  rw [unlock_perm _ (List.reverse_perm _), cleared, BoundSessions.Masked.gated, ← List.foldr_map (g := fun k s => xor s k)]
  refine (unlock_filter _ _ (· ∈ S.1) (fun l hl => by rw [if_neg (by simp_all), z]) _).trans (congrArg _ (List.map_congr_left fun l hl => ?_))
  have hl : l ∈ S.1 := by simpa using hl
  by_cases e : l = j
  · rw [if_neg (by simp [e]), if_pos e, z]
  · rw [if_pos (by simp [e, hl]), if_neg e]

/-! ## The loops -/
variable {v : Slice (alloc.vec.Vec U8)} {w : Fin ρ.n → Seed × (Fin ρ.n → B 80)}
/-- The strings v are the values f of the members, in order. -/
def Are (S : SignerSet (G φ κ)) (v : List (alloc.vec.Vec U8)) (f : Fin ρ.n → Bytes) : Prop :=
  v.length = ρ.t ∧ ∀ m (hm : m < (listOf S.1).length), bytes (v[m]!).val = f (listOf S.1)[m]
/-- The seed in the clear and the tags that a member gives. -/
def clearBytes (S : SignerSet (G φ κ)) (w : Fin ρ.n → Seed × (Fin ρ.n → B 80)) (j : Fin ρ.n) : Bytes :=
  (cleared S w j).bytes ++ (beside j S).flatMap fun l => (((w j).2 l).take 32).bytes
omit [Form] in
theorem from_bool (b : Bool) : (core.convert.num.FromUsizeBool.from b).val = b.toNat := by cases b <;> rfl
omit [Form] in
theorem take_next {ι : Type} {l : List ι} {i : ℕ} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := (List.take_concat_get' l i h).symm
theorem clear_seed_spec (hρ : ρ ∈ served) (h : Are S v.val fun j => valueBytes j S (w j)) (m : Usize) (hm : m.val < (listOf S.1).length) :
    gate.clear_seed v m ⦃ r => bytes r.val = (cleared S w (listOf S.1)[m.val]).bytes ⦄ := by
  obtain ⟨t2, tn, n5, -⟩ := sizes ρ hρ
  have := big; have ct := count S; have h1 := h.1
  have len (l) (hl : l < (listOf S.1).length) : (v.val[l]!).val.length = 48 + 80 * (ρ.t - 1) := by
    rw [of_bytes (h.2 l hl), value_len (mem_at hl)]
  unfold gate.clear_seed gate.clear_seed_loop gate.GATE
  refine spec_bind (slice_index _ m (by omega)) fun a ha => ?_
  have la := ha ▸ len _ hm
  step as ⟨s, hs, _⟩
  refine spec_bind (to_vec_spec _) fun sd hsd => ?_
  rw [cleared_eq]
  refine index_loop _ (fun i (s : alloc.vec.Vec U8) => bytes s.val = (unlock (w (listOf S.1)[m.val]).1 (((listOf S.1).take i).map fun l =>
    if l = (listOf S.1)[m.val] then 0 else ((w l).2 (listOf S.1)[m.val]).drop 32 48).reverse).bytes) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [hsd, hs, ha, List.slice, List.drop_zero, bytes_take, h.2 _ hm]
    exact List.take_left' (length_B _)
  · intro i it it' s hi e hs
    have hi : i.val < (listOf S.1).length := by simp at hi; omega
    unfold gate.clear_seed_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]
    simp only [bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slice_index _ i (by omega)) fun b hb => ?_
    rw [take_next hi, List.map_append, List.reverse_append]
    have same : (listOf S.1)[i.val] = (listOf S.1)[m.val] ↔ i.val = m.val := (listOf_nodup S.1).getElem_inj_iff
    refine spec_bind (Pₘ := fun r => bytes r.val = xorBytes (bytes s.val) (B.bytes (if (listOf S.1)[i.val] = (listOf S.1)[m.val] then 0 else
      ((w (listOf S.1)[i.val]).2 (listOf S.1)[m.val]).drop 32 48))) ?_ fun r hr => (spec_ok _).2 ⟨_, rfl, by
        show bytes r.val = _; rw [hr, hs, ← bytes_xor]; rfl⟩
    unfold gate.remove_gate gate.PASS gate.GATE
    by_cases c : i.val = m.val
    · rw [if_neg (by scalar_tac), if_pos (same.2 c), hs, ← bytes_xor, xor_zero]; exact (spec_ok _).2 hs
    rw [if_pos (by scalar_tac), if_neg (same.not.2 c)]
    simp only [Std.lift, bind_tc_ok]
    have hz := from_bool (decide (m < i))
    generalize core.convert.num.FromUsizeBool.from _ = z at hz
    have hz : z.val = if m.val < i.val then 1 else 0 := by rw [hz]; split <;> simp [*, UScalar.lt_equiv]
    have lb := hb ▸ len _ hi
    have ld : b.deref.length = 48 + 80 * (ρ.t - 1) := (congrArg List.length (deref_val b)).trans lb
    have ls : s.val.length = 48 := (of_bytes hs).trans (length_B _)
    have at' : 80 * (m.val + z.val) = 48 + 80 * (if m.val < i.val then m.val else m.val - 1) + 32 := by rw [hz]; split <;> omega
    have top : m.val + z.val < ρ.t := by rw [hz]; split <;> omega
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4, _⟩
    step as ⟨u, hu, lu⟩
    have eu : bytes u.val = B.bytes (((w (listOf S.1)[i.val]).2 (listOf S.1)[m.val]).drop 32 48) := by
      rw [B.drop, ← value_slot (beside_at hi hm c) _ 32 48 le_rfl, ← show bytes b.val = valueBytes _ S (w _) from hb ▸ h.2 _ hi, ← at', hu]
      simp [List.slice, bytes_take, bytes_drop, e1, e2, e3, e4]
    exact spec_mono (xor_spec _ _ (by rw [of_bytes eu, length_B]; exact ls.le)) fun r hr => by rw [hr, eu]; rfl
  · intro it it' s e hs
    unfold gate.clear_seed_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [ct, ← h1]; simp)] at hs⟩
theorem clear_values_spec (hρ : ρ ∈ served) (h : Are S v.val fun j => valueBytes j S (w j)) :
    gate.clear_values v ⦃ r => Are S r.val (clearBytes S w) ⦄ := by
  obtain ⟨t2, tn, n5, -⟩ := sizes ρ hρ
  have := big; have ct := count S; have h1 := h.1
  unfold gate.clear_values gate.clear_values_loop
  refine spec_mono (push_loop _ _ (fun m x => ∀ hm : m < (listOf S.1).length, bytes x.val = clearBytes S w (listOf S.1)[m]) ?_ ?_)
    fun r ⟨a, b⟩ => ⟨by simpa [h1] using a, fun m hm => b m (by simp; omega) hm⟩
  · intro m it it' s hm e hl
    have hm : m.val < (listOf S.1).length := by simp at hm; omega
    unfold gate.clear_values_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (Pₘ := fun x => bytes x.val = clearBytes S w (listOf S.1)[m.val]) ?_ fun x hx =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun s' h' => (spec_ok _).2 ⟨_, _, rfl, h', fun _ => hx⟩
    unfold gate.clear_value gate.put_tags gate.put_tags_loop
    refine spec_bind (clear_seed_spec hρ h m hm) fun sd hsd => spec_bind (slice_index _ m (by omega)) fun a ha => ?_
    have ea : bytes a.val = valueBytes (listOf S.1)[m.val] S (w (listOf S.1)[m.val]) := ha ▸ h.2 _ hm
    have la : a.val.length = 48 + 80 * (ρ.t - 1) := by rw [of_bytes ea, value_len (mem_at hm)]
    have lb := beside_len (mem_at hm)
    have ld : a.deref.length = 48 + 80 * (ρ.t - 1) := (congrArg List.length (deref_val a)).trans la
    step as ⟨n, hn, _⟩
    have hn : n.val = ρ.t - 1 := by simp at hn; omega
    refine index_loop _ (fun i (s : alloc.vec.Vec U8) => bytes s.val = (cleared S w (listOf S.1)[m.val]).bytes ++
      ((beside (listOf S.1)[m.val] S).take i).flatMap fun l => (((w (listOf S.1)[m.val]).2 l).take 32).bytes) _ _ _ _ (by simp) (by simpa using hsd) ?_ ?_
    · intro i it it' s hi e hs
      have ls : s.val.length ≤ 48 + 32 * 4 := by
        rw [of_bytes hs, List.length_append, length_B, row_length, List.length_take]; omega
      unfold gate.put_tags_loop.body gate.PASS gate.GATE
      dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨u, hu, lu⟩
      refine spec_bind (extend_spec _ _ (by simp at lu; omega)) fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [take_next (by omega), List.flatMap_append, ← List.append_assoc, ← hs, h', bytes_append, List.flatMap_singleton, B.take,
        ← value_slot (List.getElem?_eq_getElem (by omega)) _ 0 32 (by omega), ← ea, hu]
      simp [List.slice, bytes_take, bytes_drop, e1, e2, e3, e4, e5]
    · intro it it' s e hs
      unfold gate.put_tags_loop.body
      dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hs⟩
  · intro it it' x e
    unfold gate.clear_values_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
theorem clear_length {j : Fin ρ.n} (h : j ∈ S.1) : (clearBytes S w j).length = 48 + 32 * (ρ.t - 1) := by
  rw [clearBytes, List.length_append, length_B, row_length, beside_len h]
theorem put_tags_spec (hρ : ρ ∈ served) (h : Are S v.val (clearBytes S w)) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 20)
    (m : Usize) (hm : m.val < (listOf S.1).length) : coordinator.put_tags out v m ⦃ r => bytes r.val = bytes out.val ++
      (beside (listOf S.1)[m.val] S).flatMap fun l => (tagsFor w (listOf S.1)[m.val] l).bytes ⦄ := by
  obtain ⟨t2, tn, n5, -⟩ := sizes ρ hρ
  have := big; have ct := count S; have h1 := h.1
  unfold coordinator.put_tags coordinator.put_tags_loop
  refine index_loop _ (fun i (s : alloc.vec.Vec U8) => s.val.length ≤ out.val.length + 32 * i ∧ bytes s.val = bytes out.val ++
    ((listOf S.1).take i).flatMap fun l => if l != (listOf S.1)[m.val] then (tagsFor w (listOf S.1)[m.val] l).bytes else []) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨ls, hs⟩
    have hi : i.val < (listOf S.1).length := by simp at hi; omega
    unfold coordinator.put_tags_loop.body coordinator.put_tag
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index _ i (by omega)) fun b hb => ?_
    rw [take_next hi, List.flatMap_append, ← List.append_assoc, ← hs, List.flatMap_singleton]
    have same : (listOf S.1)[i.val] = (listOf S.1)[m.val] ↔ i.val = m.val := (listOf_nodup S.1).getElem_inj_iff
    by_cases c : i.val = m.val
    · rw [if_neg (by scalar_tac), if_neg (by simpa using same.2 c), bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simp⟩
    rw [if_pos (by scalar_tac), if_pos (by simpa using same.not.2 c)]
    simp only [Std.lift, bind_tc_ok, bind_assoc_eq]
    have hz := from_bool (decide (m > i))
    generalize core.convert.num.FromUsizeBool.from _ = z at hz
    have hz : z.val = if m.val < i.val then 0 else 1 := by
      rw [hz]; split
      · rw [decide_eq_false (by scalar_tac)]; rfl
      · rw [decide_eq_true (by scalar_tac)]; rfl
    have eb : bytes b.val = clearBytes S w (listOf S.1)[i.val] := hb ▸ h.2 _ hi
    have lb : b.val.length = 48 + 32 * (ρ.t - 1) := by rw [of_bytes eb, clear_length (mem_at hi)]
    have ld : b.deref.length = 48 + 32 * (ρ.t - 1) := (congrArg List.length (deref_val b)).trans lb
    have at' : m.val - z.val = if m.val < i.val then m.val else m.val - 1 := by rw [hz]; split <;> omega
    have low : z.val ≤ m.val ∧ m.val - z.val < ρ.t - 1 := by rw [hz]; split <;> omega
    step as ⟨i1, e1, _⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨u, hu, lu⟩
    have eu : bytes u.val = (tagsFor w (listOf S.1)[m.val] (listOf S.1)[i.val]).bytes := by
      rw [tagsFor, ← row_slot _ (fun l => ((w (listOf S.1)[i.val]).2 l).take 32) (beside_at hi hm c), ← at',
        ← List.drop_left' (l₂ := List.flatMap _ _) (length_B (cleared S w (listOf S.1)[i.val])), ← clearBytes, ← eb, hu, List.drop_drop]
      simp [List.slice, bytes_take, bytes_drop, e1, e2, e3, e4]
    have l32 : u.val.length = 32 := (of_bytes eu).trans (length_B _)
    exact spec_bind (extend_spec _ _ (by omega)) fun s' h' => (spec_ok _).2 ⟨_, rfl, by simp [h']; omega, by rw [h', bytes_append, eu]⟩
  · rintro it it' s e ⟨-, hs⟩
    unfold coordinator.put_tags_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, List.take_of_length_le (by rw [ct, ← h1]; simp), flatMap_filter, beside_eq hm, ← (listOf_nodup S.1).erase_getElem,
      (listOf_nodup S.1).erase_eq_filter]
theorem tag_requests_spec (hρ : ρ ∈ served) (h : Are S v.val (clearBytes S w)) (q : Slice (alloc.vec.Vec U8)) {f : Fin ρ.n → Bytes}
    (hq : Are S q.val f) (hf : ∀ j, (f j).length ≤ 2 ^ 20) : coordinator.tag_requests q v ⦃ r =>
      Are S r.val fun j => f j ++ (beside j S).flatMap fun l => (tagsFor w j l).bytes ⦄ := by
  have ct := count S; have h1 := hq.1
  unfold coordinator.tag_requests coordinator.tag_requests_loop
  refine index_loop _ (fun i (s : Slice (alloc.vec.Vec U8)) => s.val.length = ρ.t ∧ ∀ m (hm : m < (listOf S.1).length), bytes (s.val[m]!).val =
    f (listOf S.1)[m] ++ if m < i then (beside (listOf S.1)[m] S).flatMap fun l => (tagsFor w (listOf S.1)[m] l).bytes else []) _ _ _ _
    (by simp) ⟨h1, by simpa using hq.2⟩ ?_ ?_
  · rintro i it it' s hi e ⟨ls, hs⟩
    have hi : i.val < (listOf S.1).length := by simp at hi; omega
    unfold coordinator.tag_requests_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    have ea : bytes a.val = f (listOf S.1)[i.val] := by
      have := hs _ hi
      rwa [if_neg (lt_irrefl _), List.append_nil, getElem!_pos s.val _ (by omega), ← ha] at this
    refine spec_bind (put_tags_spec hρ h a (by rw [of_bytes ea]; exact hf _) i hi) fun u hu => (spec_ok _).2 ⟨_, rfl, by simp [hb, ls], fun m hm => ?_⟩
    rw [hb, Slice.set_val_eq, getElem!_pos _ m (by simp; omega), List.getElem_set]
    split_ifs with c d d
    · subst c; rw [hu, ea]
    · omega
    · rw [← getElem!_pos s.val m (by omega), hs m hm, if_pos (by omega)]
    · rw [← getElem!_pos s.val m (by omega), hs m hm, if_neg (by omega)]
  · rintro it it' s e ⟨ls, hs⟩
    unfold coordinator.tag_requests_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ls, fun m hm => by rw [hs m hm, if_pos (by simp; omega)]⟩
/-- misfit gives 0, or the first member whose value has another length. -/
theorem misfit_spec (hρ : ρ ∈ served) (l : Slice U16) (hl : AreParties l.val (listOf S.1)) (hv : v.val.length = ρ.t) :
    gate.misfit l v ⦃ r => Coord.Verdict ρ.t (fun m => (v.val[m]!).val.length + 32 = 80 * ρ.t) (fun m => .Party l.val[m]!) (r = 0#u16) (.Party r) ⦄ := by
  obtain ⟨t2, tn, n5, -⟩ := sizes ρ hρ
  have := big; have ct := count S; have ll := parties_len hl
  unfold gate.misfit gate.misfit_loop
  refine index_loop _ (fun i (r : U16) => Coord.Verdict i (fun m => (v.val[m]!).val.length + 32 = 80 * ρ.t) (fun m => .Party l.val[m]!)
    (r = 0#u16) (.Party r)) _ _ _ _ (by simp) (by simp [Coord.Verdict]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < ρ.t := by simp at hi; omega
    unfold gate.misfit_loop.body gate.gated_len gate.PASS gate.GATE
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, bind_assoc_eq]
    refine spec_bind (slice_index _ i (by omega)) fun a ha => ?_
    step as ⟨i1, e1, _⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e : i3.val + 32 = 80 * ρ.t := by simp at e1 e2 e3; omega
    unfold Coord.Verdict at hr ⊢
    refine spec_ite (fun c => spec_bind (slice_index _ i (by omega)) fun j hj => (spec_ok _).2 ⟨_, rfl, ?_⟩) fun c => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 c
      have p : j.val = _ := hj ▸ party_at hl (show i.val < _ by omega)
      rw [if_neg (by simp only [decide_eq_true_eq]; scalar_tac)]
      exact ⟨_, by omega, by beta_reduce; rw [← ha]; scalar_tac, (if_pos c1).mp hr, by rw [hj]⟩
    · split_ifs at hr ⊢ with z
      · refine fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hr j) fun d => ?_
        beta_reduce; rw [d, ← ha]; simp only [z, Bool.true_and] at c; scalar_tac
      · obtain ⟨j, a, b⟩ := hr
        exact ⟨j, by omega, b⟩
  · intro it it' r e hr
    unfold gate.misfit_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hv] using hr⟩
end Rime.Tie.Gated
