import Refine.SeedEngineFirm.Proof.Account.Books
import Refine.SeedEngineFirm.Proof.Sheet.Row
/-! # The form of an account -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend)
open Refine.Mldsa (Gives)

/-- Turn i adds g i. -/
theorem sum_loop (body : Span × Usize → Result (ControlFlow (Span × Usize) Usize)) (g : ℕ → ℕ) (n s : Usize)
    (hs : ∀ (i : Usize) it it' (x : Usize), i.val < n.val → nextOf it = ok (some i, it') → x.val + g i.val ≤ s.val + ((List.range n.val).map g).sum →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ x'.val = x.val + g i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val = s.val + ((List.range n.val).map g).sum ⦄ := by
  refine index_loop body (fun k x => x.val = s.val + ((List.range k).map g).sum) _ _ n s (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have := ((List.range_sublist.2 (show i.val + 1 ≤ n.val from hi)).map g).sum_le_sum fun _ _ => Nat.zero_le _
    rw [List.range_succ, List.map_append, List.sum_append] at this ⊢
    refine spec_mono (hs i it it' x hi e (by simp at this; omega)) ?_
    rintro _ ⟨x', rfl, e'⟩
    exact ⟨_, rfl, by simp; omega⟩
  · exact fun it it' x e h => spec_mono (hd it it' x e) fun r h' => ⟨x, h', h⟩
theorem range_get {α β : Type} [Inhabited α] (l : List α) (f : α → β) {k : ℕ} (h : k ≤ l.length) :
    (List.range k).map (fun i => f l[i]!) = (l.take k).map f :=
  List.ext_getElem (by simp [h]) fun i h1 _ => by
    have : i < l.length := by simp at h1; omega
    simp [this]
theorem get_eq {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
theorem get_mem {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := get_eq h ▸ List.getElem_mem h
theorem count_val : check.prove.COUNT.val = 6 := by unfold check.prove.COUNT; rfl

structure IsShape (v : firm.account.shape.Shape) (s : Shape) : Prop where
  inputs : nats v.inputs.val = s.inputs
  blocks : v.blocks.val.map (nats ·.val) = s.blocks
  levels : v.levels.val = s.levels
  rings : nats v.rings.val = s.rings
  small : s.inputs.sum < 2 ^ 30 ∧ (∀ b ∈ s.blocks, b.length ≤ 30 ∧ ∀ x ∈ b, 2 ≤ x ∧ x ≤ 8) ∧ ∃ p : ℕ → Bool, s.rings = (List.range 6).filter p
variable {v : firm.account.shape.Shape} {s : Shape}
namespace IsShape
variable (h : IsShape v s)
include h
theorem six : s.blocks.length = 6 := by simp [← h.blocks]
theorem seven : s.inputs.length = 7 := by simp [← h.inputs]
theorem block {i : ℕ} (hi : i < 6) : s.blocks[i]!.length ≤ 30 ∧ (∀ x ∈ s.blocks[i]!, 2 ≤ x ∧ x ≤ 8) ∧ s.blocks[i]!.length ≤ s.levels := by
  have m : s.blocks[i]! ∈ s.blocks := by rw [getElem!_pos _ i (h.six ▸ hi)]; exact List.getElem_mem _
  exact ⟨(h.small.2.1 _ m).1, (h.small.2.1 _ m).2, le_foldr_max (List.mem_map_of_mem m)⟩
theorem entry {i l : ℕ} (hi : i < 6) (hl : l < s.blocks[i]!.length) : 2 ≤ (s.blocks[i]!)[l]! ∧ (s.blocks[i]!)[l]! ≤ 8 :=
  (h.block hi).2.1 _ (by rw [getElem!_pos _ l hl]; exact List.getElem_mem _)
theorem deep : s.levels ≤ 30 := foldr_max_le fun _ hx => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact (h.small.2.1 b hb).1
theorem input (i : ℕ) : s.inputs[i]! < 2 ^ 30 := by
  by_cases c : i < s.inputs.length
  · rw [getElem!_pos _ i c]; exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getElem_mem c)).trans_lt h.small.1
  · rw [getElem!_neg _ i c]; decide
theorem ring_lt {i : ℕ} (hi : i ∈ s.rings) : i < 6 := by
  obtain ⟨p, e⟩ := h.small.2.2
  exact List.mem_range.1 (List.mem_of_mem_filter (e ▸ hi))
theorem nodup : s.rings.Nodup ∧ s.rings.length ≤ 6 ∧ (List.range 6).filter (· ∈ s.rings) = s.rings := by
  obtain ⟨p, e⟩ := h.small.2.2
  rw [e]
  exact ⟨List.nodup_range.filter _, (List.length_filter_le ..).trans (by simp), List.filter_congr fun x hx => by simp [List.mem_filter, hx]⟩
theorem at_le {i : ℕ} (hi : i < 6) (l : ℕ) : s.at' i l ≤ s.inputs[1 + i]! + 420 := by
  have := List.sum_le_card_nsmul ((s.blocks[i]!.take l).map (2 * · - 2)) 14 fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    have := (h.block hi).2.1 b (List.mem_of_mem_take hb); omega
  have := (h.block hi).1
  simp only [List.length_map, List.length_take, smul_eq_mul] at *
  unfold Shape.at'; omega
theorem block_at (i : Usize) (hi : i.val < 6) : Array.index_usize v.blocks i ⦃ b => nats b.val = s.blocks[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec _ i (by simpa using hi)) fun b e => by simp [e, ← h.blocks, hi]
theorem input_at (i : Usize) (hi : i.val < 7) : Array.index_usize v.inputs i ⦃ b => b.val = s.inputs[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec _ i (by simpa using hi)) fun b e => by simp [e, ← h.inputs, nats, hi]
theorem ring_at (k : Usize) (hk : k.val < s.rings.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v.rings k
    ⦃ i => i.val = s.rings[k.val] ∧ i.val < 6 ⦄ :=
  spec_mono (nats_at h.rings k hk) fun _ e => ⟨e, e ▸ h.ring_lt (List.getElem_mem hk)⟩
theorem has (i l : Usize) (hi : i.val < 6) : firm.account.shape.Shape.has v i l ⦃ b => (b = true ↔ l.val < s.blocks[i.val]!.length) ⦄ :=
  spec_bind (h.block_at i hi) fun b e => (spec_ok _).2 (by rw [← e]; simp [nums])
end IsShape
theorem at_succ (s : Shape) (i : ℕ) {l : ℕ} (hl : l < s.blocks[i]!.length) : s.at' i (l + 1) = s.at' i l + (2 * (s.blocks[i]!)[l]! - 2) := by
  rw [Shape.at', Shape.at', List.take_succ_eq_append_getElem hl, get_eq hl, List.map_append, List.sum_append]
  simp only [List.map_singleton, List.sum_singleton, Nat.add_assoc]
theorem at_mono (s : Shape) (i : ℕ) {l k : ℕ} (h : l ≤ k) : s.at' i l ≤ s.at' i k :=
  Nat.add_le_add_left (((List.take_sublist_take_left h).map _).sum_le_sum fun _ _ => Nat.zero_le _) _
theorem rings_at (i : Usize) (hi : i.val < 6) : Array.index_usize check.prove.RINGS i ⦃ r => r = accountRings[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec _ i (by simpa using hi)) fun r e => by
    rw [e, getElem!_pos accountRings _ (by simpa [accountRings] using hi)]; simp only [rings_val]; rfl
theorem inputs_at {β : Type} (i : Usize) (hi : i.val < 7) {f : Ring → Result β} {post} (hf : f inputRings[i.val]! ⦃ post ⦄) :
    (do let a ← firm.account.shape.INPUTS; let r ← Array.index_usize a i; f r) ⦃ post ⦄ := by
  refine spec_bind (Pₘ := fun a => a.val = inputRings) ?_ fun a ha => spec_bind (Array.index_usize_spec _ i (by simpa using hi)) fun r e => ?_
  · unfold firm.account.shape.INPUTS
    refine spec_bind (rings_at _ (by simp)) fun _ e0 => spec_bind (rings_at _ (by simp)) fun _ e1 => spec_bind (rings_at _ (by simp)) fun _ e2 =>
      spec_bind (rings_at _ (by simp)) fun _ e3 => spec_bind (rings_at _ (by simp)) fun _ e4 => spec_bind (rings_at _ (by simp)) fun _ e5 => ?_
    subst e0 e1 e2 e3 e4 e5
    exact (spec_ok _).2 rfl
  · rw [getElem!_pos inputRings _ (by simpa [inputRings, accountRings] using hi)] at hf
    simpa only [e, ha] using hf
theorem account_ok {i : ℕ} (hi : i < 6) : CheckRing accountRings[i]! ∧ Served accountRings[i]! ∧ ringBytes accountRings[i]! 0 = 0 := by
  interval_cases i <;> simp [accountRings, CheckRing, Served, ringBytes]
theorem input_ok {i : ℕ} (hi : i < 7) : RingOk inputRings[i]! := by
  rcases i with _ | i
  exacts [okS, (account_ok (i := i) (by omega)).1.ok]

variable (W : Words64) (h : IsShape v s)
include W h
theorem at_spec (i l : Usize) (hi : i.val < 6) (hl : l.val ≤ s.blocks[i.val]!.length) :
    firm.account.shape.Shape.at v i l ⦃ r => r.val = s.at' i.val l.val ⦄ := by
  have := umax W
  have a := h.at_le hi l.val
  have := h.input (1 + i.val)
  unfold firm.account.shape.Shape.at firm.account.shape.Shape.at_loop
  step as ⟨j, hj⟩
  refine spec_bind (h.input_at j (by omega)) fun x hx => ?_
  have e : x.val + ((List.range l.val).map fun k => 2 * (s.blocks[i.val]!)[k]! - 2).sum = s.at' i.val l.val := by
    rw [range_get _ (2 * · - 2) hl, hx, hj]; rfl
  refine spec_mono (sum_loop _ (fun k => 2 * (s.blocks[i.val]!)[k]! - 2) l x ?_ ?_) fun r hr => hr.trans e
  · intro k it it' y hk c le
    have b := h.entry hi (hk.trans_le hl)
    simp only [firm.account.shape.Shape.at_loop.body, c, bind_tc_ok]
    refine spec_bind (h.block_at i hi) fun u hu => spec_bind (nats_at hu k (hk.trans_le hl)) fun w hw => ?_
    rw [← get_eq] at hw
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' y c
    simp [firm.account.shape.Shape.at_loop.body, c]
theorem asks_spec : firm.account.shape.Shape.asks v ⦃ r => r.val.map (fun x => (x.1, x.2.val)) = s.asks ⦄ := by
  have := umax W
  unfold firm.account.shape.Shape.asks firm.account.shape.Shape.asks_loop
  refine spec_bind (h.input_at _ (by simp)) fun x hx => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (join_loop (fun o : alloc.vec.Vec (Ring × Usize) => o.val.map fun x => (x.1, x.2.val)) (List.range 6) (fun i =>
    [(accountRings[i]!, s.at' i s.blocks[i]!.length + if s.blocks[i]! = [] then 0 else 1)]) (fun _ => True) _ _ _ (by simp [count_val]) trivial ?_ ?_)
    fun r hr => ?_
  · intro i it it' o hi c _ hl
    have hi : i.val < 6 := by simpa using hi
    have := h.at_le hi s.blocks[i.val]!.length
    have := h.input (1 + i.val)
    simp only [firm.account.shape.Shape.asks_loop.body, c, bind_tc_ok, lift]
    refine spec_bind (h.block_at i hi) fun b hb => spec_bind (rings_at i hi) fun r hr => ?_
    have l : b.len.val = s.blocks[i.val]!.length := len_nats hb
    refine spec_bind (at_spec W h i _ hi l.le) fun a ha => ?_
    have e : (UScalar.cast_fromBool .Usize (decide (b.len > 0#usize))).val = if s.blocks[i.val]! = [] then 0 else 1 := by
      simp only [← List.length_eq_zero_iff, ← l]; split_ifs with c <;> simp [nums] at c ⊢ <;> simp [c, List.length_pos_iff.2]
    refine spec_bind (Usize.add_spec (by rw [e]; split_ifs <;> scalar_tac)) fun u hu => ?_
    refine spec_bind (alloc.vec.Vec.push_spec o _ (by simp [length_flatMap (n := 1), alloc.slice.Slice.into_vec, Array.make] at hl; omega)) fun o' ho => ?_
    exact (spec_ok _).2 ⟨o', rfl, by simp only [ho, List.map_append, List.map_singleton, List.getElem_range, hr, hu, ha, e, l], trivial⟩
  · intro it it' o c
    simp [firm.account.shape.Shape.asks_loop.body, c]
  · rw [hr.1, Shape.asks, ← List.map_eq_flatMap]; simp [alloc.slice.Slice.into_vec, Array.make, hx]
theorem part_spec (l : Usize) : firm.account.shape.Shape.part v l ⦃ r => nats r.val = 0 :: s.blocks.map fun b =>
    if l.val < b.length then 2 * b[l.val]! - 2 else if l.val = s.levels ∧ b ≠ [] then 1 else 0 ⦄ := by
  have := umax W
  unfold firm.account.shape.Shape.part firm.account.shape.Shape.part_loop
  refine index_loop _ (fun k (x : Array Usize 7#usize) => (nats x.val).take (1 + k) = 0 :: (s.blocks.take k).map fun b =>
    if l.val < b.length then 2 * b[l.val]! - 2 else if l.val = s.levels ∧ b ≠ [] then 1 else 0) _ _ _ _ (by simp) (by simp [nats, Array.repeat]) ?_ ?_
  · intro i it it' x hi c hx
    rw [count_val] at hi
    simp only [firm.account.shape.Shape.part_loop.body, c, bind_tc_ok]
    refine spec_bind (h.block_at i hi) fun b hb => spec_bind (Pₘ := fun n => n.val = if l.val < s.blocks[i.val]!.length then
      2 * (s.blocks[i.val]!)[l.val]! - 2 else if l.val = s.levels ∧ s.blocks[i.val]! ≠ [] then 1 else 0) ?_ fun n hn => ?_
    · have e : b.val.length = s.blocks[i.val]!.length := by simp [← hb]
      unfold firm.account.shape.count_in
      dsimp only
      split
      · have lt : l.val < s.blocks[i.val]!.length := by simp [nums] at *; omega
        have := h.entry hi lt
        step as ⟨a, ha⟩
        have : a.val = (s.blocks[i.val]!)[l.val]! := by rw [← hb, Residue.nats_get, ha, getElem!_pos _ _ (by omega)]; simp
        step as ⟨a', ha'⟩
        step as ⟨a'', ha''⟩
        rw [if_pos lt]; omega
      · rw [if_neg (show ¬ l.val < s.blocks[i.val]!.length by simp [nums] at *; omega), ← h.levels, ← hb]
        split
        · simp only [core.slice.Slice.is_empty, bind_tc_ok, spec_ok]
          by_cases z : b.val = [] <;> simp [z, nats, ‹l = v.levels›]
        · simp_all [nums]
    step as ⟨j, hj⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (h.six ▸ hi), List.map_append, ← List.cons_append, ← hx, ← getElem!_pos _ _ (h.six ▸ hi), List.map_singleton, ← hn,
      ← Nat.add_assoc, List.take_succ_eq_append_getElem (by simp; omega)]
    simp [ha, nats, hj, List.take_set_of_le]
  · intro it it' x c hx
    simp only [firm.account.shape.Shape.part_loop.body, c, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [count_val, List.take_of_length_le (by simp), List.take_of_length_le h.six.le] at hx
theorem parts_spec : firm.account.shape.Shape.parts v ⦃ r => r.val.map (nats ·.val) = s.parts ⦄ := by
  have := umax W
  have := h.deep
  have := h.levels
  unfold firm.account.shape.Shape.parts firm.account.shape.Shape.parts_loop
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  refine spec_mono (join_loop (fun o : alloc.vec.Vec (Array Usize 7#usize) => o.val.map (nats ·.val)) (List.range (s.levels + 1)) (fun l =>
    [0 :: s.blocks.map fun b => if l < b.length then 2 * b[l]! - 2 else if l = s.levels ∧ b ≠ [] then 1 else 0]) (fun _ => True) _ _ _ (by simp; omega)
    trivial ?_ ?_) fun r hr => ?_
  · intro i it it' o hi c _ hl
    simp only [firm.account.shape.Shape.parts_loop.body, c, bind_tc_ok]
    refine spec_bind (part_spec W h i) fun a ha => ?_
    refine spec_bind (alloc.vec.Vec.push_spec o _ (by simp [length_flatMap (n := 1), alloc.slice.Slice.into_vec, Array.make] at hl; omega)) fun o' ho => ?_
    exact (spec_ok _).2 ⟨o', rfl, by simp [ho, ha], trivial⟩
  · intro it it' o c
    simp [firm.account.shape.Shape.parts_loop.body, c]
  · rw [hr.1, Shape.parts, ← List.map_eq_flatMap]; simp [alloc.slice.Slice.into_vec, Array.make, h.inputs]
omit W in
theorem parts_small : s.parts.length = s.levels + 2 ∧ ∀ c ∈ s.parts, c.length = 7 ∧ ∀ x ∈ c, x < 2 ^ 30 := by
  refine ⟨by simp [Shape.parts], fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨h.seven, fun x hx => (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hx).trans_lt h.small.1⟩
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hc
  refine ⟨by simp [h.six], fun x hx => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · norm_num
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  split_ifs with c
  · have := (h.small.2.1 b hb).2 b[l]! (get_mem c); omega
  all_goals norm_num
theorem tail_spec : firm.account.shape.Shape.tail v ⦃ r => r.val = s.tail ∧ s.tail < 2 ^ 20 ⦄ := by
  have := umax W
  have := h.deep
  have := h.levels
  have hd : firm.account.shape.HEAD.val = 131 := by unfold firm.account.shape.HEAD; rfl
  have b := List.sum_le_card_nsmul (s.rings.map fun i => ringBytes accountRings[i]! 1 * if s.blocks[i]! = [] then 1 else 2) 2624 fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := ringBytes_le (account_ok (h.ring_lt hi)).1.ok 1
    split_ifs <;> omega
  have := h.nodup.2.1
  simp only [List.length_map, smul_eq_mul] at b
  unfold firm.account.shape.Shape.tail firm.account.shape.Shape.tail_loop
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  step as ⟨o, ho⟩
  have l := len_nats h.rings
  have e := range_get s.rings (fun i => ringBytes accountRings[i]! 1 * if s.blocks[i]! = [] then 1 else 2) le_rfl
  rw [List.take_length, ← l] at e
  refine spec_mono (sum_loop _ (fun k => ringBytes accountRings[s.rings[k]!]! 1 * if s.blocks[s.rings[k]!]! = [] then 1 else 2) _ o ?_ ?_)
    fun r hr => by rw [hr, e, Shape.tail]; omega
  · intro k it it' y hk c le
    have hk' : k.val < s.rings.length := l ▸ hk
    rw [e, get_eq hk'] at le
    simp only [firm.account.shape.Shape.tail_loop.body, c, bind_tc_ok, lift]
    refine spec_bind (h.ring_at k (l ▸ hk)) fun i ⟨e1, hi⟩ => spec_bind (rings_at i hi) fun r hr => ?_
    refine spec_bind (ringBytes_spec W r _ (hr ▸ (account_ok hi).1.ok) (by simp)) fun n hn => spec_bind (h.block_at i hi) fun b hb => ?_
    rw [← e1, ← hr, ← hb] at le
    rw [get_eq hk', ← e1, ← hr, ← hb]
    step as ⟨z, hz⟩
    have q : (UScalar.cast_fromBool .Usize (decide ¬ z = true)).val + 1 = if nats b.val = [] then 1 else 2 := by
      by_cases z : b.val = [] <;> simp [z, nats, *]
    refine spec_bind (Usize.add_spec (by split_ifs at q <;> scalar_tac)) fun u hu => ?_
    have q' : u.val = if nats b.val = [] then 1 else 2 := by rw [← q, hu]; simp [Nat.add_comm]
    rw [← q', show ringBytes r 1 = n.val from hn.symm] at le ⊢
    refine spec_bind (Usize.mul_spec (by scalar_tac)) fun w hw => spec_bind (Usize.add_spec (by scalar_tac)) fun t ht => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [ht, hw]⟩
  · intro it it' y c
    simp [firm.account.shape.Shape.tail_loop.body, c]
omit W in
theorem head_spec (j : Usize) : firm.account.shape.Shape.head v j ⦃ r => bytes r.val = s.head j.val ⦄ := by
  unfold firm.account.shape.Shape.head firm.account.shape.Shape.head_loop
  refine spec_bind (Batch.Proof.list_loop s.rings _ (fun l (x : U8) => x.val = l.foldl (fun a i => a ||| 2 ^ i) 0)
    (fun x => x.val = s.rings.foldl (fun a i => a ||| 2 ^ i) 0) _ _ (len_nats h.rings) rfl ?_ ?_) fun x hx => ?_
  · intro k it it' x hk c hx _
    simp only [firm.account.shape.Shape.head_loop.body, c, bind_tc_ok, lift]
    refine spec_bind (h.ring_at k hk) fun i ⟨e1, hi⟩ => ?_
    step as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    have : 2 ^ i.val < 256 := (Nat.pow_lt_pow_right (by norm_num) hi).trans (by norm_num)
    rw [List.foldl_concat, UScalar.val_or, hx, hb, ← e1, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simpa [U8.size, U8.numBits] using this)]
  · intro it it' x c hx
    simp only [firm.account.shape.Shape.head_loop.body, c, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
  · have e : x.val = (s.rings.map (2 ^ ·)).sum := by
      obtain ⟨p, e⟩ := h.small.2.2
      rw [hx, e, six_range]
      simp only [List.filter_cons, List.filter_nil]
      cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> cases p 4 <;> cases p 5 <;> decide
    simp only [lift, bind_tc_ok, spec_ok, Shape.head, ← e, ← h.levels, ← byte_cast, le_one]; rfl
theorem ringsOf_spec : firm.account.shape.Shape.impl.rings v ⦃ r => r.val = s.rings.map (accountRings[·]!) ⦄ := by
  have := umax W
  have := h.nodup.2.1
  unfold firm.account.shape.Shape.impl.rings firm.account.shape.Shape.impl.rings_loop
  refine spec_mono (join_loop (fun o : alloc.vec.Vec Ring => o.val) s.rings (fun i => [accountRings[i]!]) (fun _ => True) _ _ _ (len_nats h.rings)
    trivial ?_ ?_) fun r hr => by rw [hr.1, ← List.map_eq_flatMap]; rfl
  · intro k it it' o hk c _ hl
    simp only [firm.account.shape.Shape.impl.rings_loop.body, c, bind_tc_ok]
    refine spec_bind (h.ring_at k hk) fun i ⟨e1, hi⟩ => spec_bind (rings_at i hi) fun r hr => ?_
    refine spec_bind (alloc.vec.Vec.push_spec o _ (by simp [length_flatMap (n := 1)] at hl; omega)) fun o' ho => ?_
    exact (spec_ok _).2 ⟨o', rfl, by rw [ho, hr, e1], trivial⟩
  · intro it it' o c
    simp [firm.account.shape.Shape.impl.rings_loop.body, c]

end Refine.SeedEngineFirm.Proof.Account
