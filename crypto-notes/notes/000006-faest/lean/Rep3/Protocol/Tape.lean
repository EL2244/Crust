import Rep3.Protocol.Strings
/-! The blocks that the steps of a path read from a stream are disjoint. -/
namespace Faest.Rep3.Three
open List (range)
variable {path : List Op} {j : Party} {B r n : Nat} {u : Use}

/-- Where a block starts. -/
def offset (path : List Op) (j : Party) (r : Nat) (u : Use) : Nat := bitsRead (path.take r) j + (opAt path r).start j u

@[simp] theorem length_block (path j σ r u) : (block path j σ r u).length = (opAt path r).need j u := by simp [block, Op.draw]
theorem bitAt_block (path j σ r u n) :
    bitAt (block path j σ r u) n = (decide (n < (opAt path r).need j u) && σ (offset path j r u + n)) := bitAt_range ..

theorem bitsRead_take_succ (path : List Op) (j r) : bitsRead (path.take (r + 1)) j = bitsRead (path.take r) j + (opAt path r).reads j := by
  rw [List.take_add_one, opAt, List.getD_eq_getElem?_getD]
  cases path[r]? <;> simp [bitsRead, -List.map_take]; rfl

theorem bitsRead_take_mono (path : List Op) (j) {s r} (h : s ≤ r) : bitsRead (path.take s) j ≤ bitsRead (path.take r) j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [bitsRead_take_succ]; omega

theorem bitsRead_take_le (path : List Op) (j r) : bitsRead (path.take r) j ≤ bitsRead path j := by
  have := bitsRead_take_mono path j (Nat.le_add_right r path.length)
  rwa [List.take_of_length_le (Nat.le_add_left ..)] at this

theorem offset_add_need (path j r u) : offset path j r u + (opAt path r).need j u ≤ bitsRead (path.take (r + 1)) j := by
  rw [bitsRead_take_succ]; cases u <;> simp only [offset, Op.start, Op.reads] <;> omega

theorem offset_lt (hB : bitsRead path j ≤ B) (h : n < (opAt path r).need j u) : offset path j r u + n < B := by
  have := offset_add_need path j r u; have := bitsRead_take_le path j (r + 1); omega

theorem offset_inj {r' u' n'} (h : n < (opAt path r).need j u) (h' : n' < (opAt path r').need j u')
    (e : offset path j r u + n = offset path j r' u' + n') : r = r' ∧ u = u' ∧ n = n' := by
  have a := offset_add_need path j r u
  have b := offset_add_need path j r' u'
  obtain rfl : r = r' := by
    have := @bitsRead_take_mono path j (r + 1) r'; have := @bitsRead_take_mono path j (r' + 1) r
    simp only [offset] at *; omega
  cases u <;> cases u' <;> simp only [offset, Op.start] at e <;> simp <;> omega

open Classical in
/-- The stream whose blocks are `δ`, cut or padded to their lengths, and which is zero elsewhere. -/
noncomputable def pattern (B : Nat) (path : List Op) (j : Party) (δ : Nat → Use → Bits) : BitVec B :=
  bvOfFn B fun k => ∃ r u n, n < (opAt path r).need j u ∧ k = offset path j r u + n ∧ bitAt (δ r u) n = true

theorem block_pattern (hB : bitsRead path j ≤ B) (δ r u) :
    block path j (pattern B path j δ).getLsbD r u = fit ((opAt path r).need j u) (δ r u) := bits_ext (by simp) fun n h => by
  rw [length_block] at h
  rw [bitAt_block, bitAt_fit, pattern, getLsbD_bvOfFn, Bool.eq_iff_iff]
  simp only [h, offset_lt hB h, decide_true, Bool.true_and, decide_eq_true_eq]
  exact ⟨fun ⟨_, _, _, h', e, x⟩ => by obtain ⟨rfl, rfl, rfl⟩ := offset_inj h h' e; exact x, fun x => ⟨r, u, n, h, rfl, x⟩⟩

theorem block_xor (σ τ : BitVec B) (r u) :
    block path j (σ ^^^ τ).getLsbD r u = block path j σ.getLsbD r u ⊻ block path j τ.getLsbD r u := by
  simp only [block, Op.draw, map_xor, BitVec.getLsbD_xor]

/-- Add `δ` to the blocks of a stream. -/
noncomputable def patch (path : List Op) (j : Party) (δ : Nat → Use → Bits) (σ : BitVec B) : BitVec B := σ ^^^ pattern B path j δ

theorem block_patch (hB : bitsRead path j ≤ B) (δ) (σ : BitVec B) (r u) :
    block path j (patch path j δ σ).getLsbD r u = block path j σ.getLsbD r u ⊻ fit ((opAt path r).need j u) (δ r u) := by
  rw [patch, block_xor, block_pattern hB]

theorem block_patch_nil (hB : bitsRead path j ≤ B) {δ} (σ : BitVec B) (h : δ r u = []) :
    block path j (patch path j δ σ).getLsbD r u = block path j σ.getLsbD r u := by
  rw [block_patch hB, h, xor_zeros (by simp)]

@[simp] theorem patch_patch (δ) (σ : BitVec B) : patch path j δ (patch path j δ σ) = σ := by simp [patch, BitVec.xor_assoc]

/-- Streams with the same blocks that become equal when patched are equal. -/
theorem eq_of_patch {δ δ'} {σ σ' : BitVec B} (e : patch path j δ σ = patch path j δ' σ')
    (h : ∀ r u, block path j σ.getLsbD r u = block path j σ'.getLsbD r u) : σ = σ' := bv_ext fun k _ => by
  by_cases x : ∃ r u n, n < (opAt path r).need j u ∧ k = offset path j r u + n
  · obtain ⟨r, u, n, l, rfl⟩ := x
    simpa only [bitAt_block, l, decide_true, Bool.true_and] using congrArg (bitAt · n) (h r u)
  · have z (δ) : (pattern B path j δ).getLsbD k = false := by
      rw [pattern, getLsbD_bvOfFn, Bool.and_eq_false_iff]
      exact .inr (@decide_eq_false _ (_) fun ⟨r, u, n, a, b, _⟩ => x ⟨r, u, n, a, b⟩)
    simpa only [patch, BitVec.getLsbD_xor, z, Bool.xor_false] using congrArg (·.getLsbD k) e

theorem block_eq_extract (σ : BitVec B) (h : (opAt path r).need j u = n) :
    block path j σ.getLsbD r u = toBits (σ.extractLsb' (offset path j r u) n) := bits_ext (by simp [h]) fun i _ => by
  rw [bitAt_block, bitAt_toBits, BitVec.getLsbD_extractLsb', h]

/-- A block of a uniform stream is uniform. -/
theorem avg_block (hB : bitsRead path j ≤ B) (h : (opAt path r).need j u = n) (f : Bits → Rat) :
    avg (fun σ : BitVec B => f (block path j σ.getLsbD r u)) = avg fun v : BitVec n => f (toBits v) := by
  simp only [block_eq_extract _ h]
  exact Reg.extract _ n (by have := offset_add_need path j r u; have := bitsRead_take_le path j (r + 1); omega) fun v => f (toBits v)

/-! ## Setting the coins -/
variable {c : Party} {known : Party → Stream} {coins : Nat → Bool}

theorem lt_of_random {w G} (h : opAt path r = .random w G) : r < path.length := Nat.lt_of_not_le fun l => by simp [opAt, l] at h
theorem need_of_random {w G} (h : opAt path r = .random w G) (j) : 0 < (opAt path r).need j .main := h ▸ G.size_pos

theorem setCoins_off (σ : BitVec B) (h : ∀ r k G, opAt path r = .random (.coin k) G → n ≠ offset path (c + 2) r .main) :
    (setCoins path c known coins σ).getLsbD n = σ.getLsbD n := by
  rw [setCoins, getLsbD_bvOfFn, List.findSome?_eq_none_iff.2]
  · simpa using fun h => BitVec.lt_of_getLsbD h
  · intro r _; split
    · exact ite_eq_right (h _ _ _ ‹_›)
    · rfl

theorem setCoins_at (hB : bitsRead path (c + 2) ≤ B) (σ : BitVec B) {k G} (h : opAt path r = .random (.coin k) G) :
    (setCoins path c known coins σ).getLsbD (offset path (c + 2) r .main) =
      (coins k ^^ known c (offset path c r .main) ^^ known (c + 1) (offset path (c + 1) r .main)) := by
  have l : offset path (c + 2) r .main < B := offset_lt hB (need_of_random h _)
  rw [setCoins, getLsbD_bvOfFn, decide_eq_true l, Bool.true_and]
  cases e : List.findSome? _ (range path.length) with
  | none => simpa [h, offset, Op.start] using List.findSome?_eq_none_iff.1 e r (List.mem_range.2 (lt_of_random h))
  | some b =>
    obtain ⟨s, _, e⟩ := List.exists_of_findSome?_eq_some e
    split at e
    · rename_i h'
      obtain ⟨x, y⟩ := Option.ite_none_right_eq_some.1 e
      obtain ⟨rfl, _⟩ := offset_inj (need_of_random h (c + 2)) (need_of_random h' _) x
      cases h.symm.trans h'; cases y; rfl
    · cases e

theorem block_setCoins (σ : BitVec B) (h : u = .main → ∀ k G, opAt path r ≠ .random (.coin k) G) :
    block path (c + 2) (setCoins path c known coins σ).getLsbD r u = block path (c + 2) σ.getLsbD r u := bits_ext (by simp) fun n l => by
  rw [length_block] at l
  rw [bitAt_block, bitAt_block, setCoins_off σ fun s k G e x => ?_]
  obtain ⟨rfl, rfl, _⟩ := offset_inj l (need_of_random e _) x
  exact h rfl _ _ e

theorem block_bit {w} (h : opAt path r = .random w .F2) (j σ) : block path j σ r .main = [σ (offset path j r .main)] := by
  simp only [block, offset, h]; rfl

theorem block_setCoins_coin (hB : bitsRead path (c + 2) ≤ B) (σ : BitVec B) {k} (h : opAt path r = .random (.coin k) .F2) :
    block path (c + 2) (setCoins path c known coins σ).getLsbD r .main =
      [coins k] ⊻ block path c (known c) r .main ⊻ block path (c + 1) (known (c + 1)) r .main := by
  simp only [block_bit h, setCoins_at hB σ h]; rfl

end Faest.Rep3.Three
