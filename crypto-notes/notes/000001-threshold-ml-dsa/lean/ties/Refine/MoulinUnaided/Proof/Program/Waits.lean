import Refine.MoulinUnaided.Proof.Program.Grow
import Refine.MoulinUnaided.Proof.Program.Maps
import Refine.MoulinUnaided.Proof.Loops
/-! # src/program.rs: shares, and wires that wait -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable [X : Ext] {R : Run} {p : program.Program} {ws : program.Wires} {n : ℕ} {x : ℕ → Fp} {A B : ℕ → Val}

theorem vec_at {α : Type} [Inhabited α] (v : alloc.vec.Vec α) {i : Usize} (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val]! := by
  obtain ⟨y, e1, e2⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e1, e2, getElem!_pos v.val _ h]
theorem vec_at' {α : Type} [Inhabited α] (v : alloc.vec.Vec α) {i : Usize} (h : i.val < v.val.length) :
    v.index_usize i = ok v.val[i.val]! := by rw [← vec_at v h, alloc.vec.Vec.index_slice_index]
theorem slice_at {α : Type} [Inhabited α] (v : Slice α) {i : Usize} (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨y, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  rw [e1, e2, getElem!_pos v.val _ h]

theorem share_spec (g : Good R p) {w : U32} {v} (h : Is R p w v) (r : Rdy p w.val) : p.share w ⦃ s => Word s (v R.σ) ⦄ := by
  have sh := g.shares
  unfold Shares at sh; unfold program.Program.share
  split
  · rename_i hs
    rw [if_pos hs] at sh
    simp only [secret_deref, Std.lift, bind_tc_ok]
    rw [vec_at _ (by rw [castSize, sh.1]; exact h.1), castSize, ← h.2]
    exact spec.ret ((sh.2 _ h.1).1 r)
  · rename_i hs
    rw [if_neg hs] at sh
    rw [sh, ← h.2, den_zero]; exact spec.ret fp_zero

theorem shares_of_spec (g : Good R p) (h : Has R p ws n A) (r : Rdys p ws) :
    p.shares_of ws ⦃ s => Fps s.val n fun i => A i R.σ ⦄ := by
  have b32 : n < 2 ^ 32 := h.len ▸ (by scalar_tac)
  unfold program.Program.shares_of
  refine spec_bind (len_spec ws) fun _ _ => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (len_spec ws) fun m hm => ?_
  unfold program.Program.shares_of_loop
  refine spec_mono (push_loop Word (fun v : alloc.vec.Vec U64 => v.val) (fun i : Fin n => A i R.σ) _ (hm.trans h.len) rfl
    (fun i it it' s lt e hs => ?_) fun it it' s e => ?_) fun v hv => ⟨hv.1, fun i hi => hv.2 ⟨i, hi⟩ hi⟩
  · simp only [program.Program.shares_of_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec g.toFormed h.valid (h.len ▸ lt)) fun w hw => ?_
    refine spec_bind (share_spec g ⟨hw.2, hw.1 ▸ h.den i lt⟩ (hw.1 ▸ r i (h.len ▸ lt))) fun f hf => ?_
    exact spec_bind (secret_push _ s f (by scalar_tac)) fun s' h' => spec.ret ⟨s', f, rfl, h', hf⟩
  · simp only [program.Program.shares_of_loop.body, e, bind_tc_ok]; rfl

/-- Waiting node number i. -/
def waiter (p : program.Program) (i : ℕ) : program.Node := p.nodes.val[p.waiting.val[i]!.val]!
theorem Formed.waiter_lt (g : Formed R p) {i} (hi : i < p.waiting.val.length) : p.waiting.val[i]!.val < p.nodes.val.length := by
  rw [getElem!_pos _ i hi]; exact (g.waiting.2 _ (List.getElem_mem hi)).1
theorem Formed.waiter_mono (g : Formed R p) {i j} (h : i < j) (hj : j < p.waiting.val.length) :
    (waiter p i).out.val + (waiter p i).len.val ≤ (waiter p j).out.val := by
  refine g.out_lt ?_ (g.waiter_lt hj)
  have := List.pairwise_iff_getElem.1 g.waiting.1 i j (by simp [nats]; omega) (by simpa [nats] using hj) h
  rw [getElem!_pos p.waiting.val i (h.trans hj), getElem!_pos p.waiting.val j hj]; simpa [nats] using this
theorem rdy_iff {w} : Rdy p w ↔ ∀ i < p.waiting.val.length,
    ¬ ((waiter p i).out.val ≤ w ∧ w < (waiter p i).out.val + (waiter p i).len.val) := by
  refine ⟨fun h i hi => ?_, fun h k hk => ?_⟩
  · unfold waiter; rw [getElem!_pos p.waiting.val i hi]; exact h _ (List.getElem_mem hi)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    have := h i hi; unfold waiter at this; rwa [getElem!_pos p.waiting.val i hi] at this
theorem Formed.floor_eq (g : Formed R p) (h : 0 < p.waiting.val.length) : p.floor.val = (waiter p 0).out.val := by
  rw [g.floor, waiter]
  cases hw : p.waiting.val with
  | nil => simp [hw] at h
  | cons k l => rfl
theorem Formed.rdy_low (g : Formed R p) {w} (h : w < p.floor.val) : Rdy p w := rdy_iff.2 fun i hi => by
  rw [g.floor_eq (by omega)] at h
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · omega
  · have := g.waiter_mono pos hi; omega

theorem Formed.waiting_le (g : Formed R p) : p.waiting.val.length ≤ p.nodes.val.length := by
  have nd := (g.waiting.1.imp ne_of_lt : (nats p.waiting.val).Nodup)
  have sub : nats p.waiting.val ⊆ List.range p.nodes.val.length := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha; exact List.mem_range.2 (g.waiting.2 k hk).1
  simpa [nats] using (List.subperm_of_subset nd sub).length_le

theorem wire_waits_spec (g : Formed R p) {w : Usize} (h : w.val < p.wires.val) :
    p.wire_waits w ⦃ b => b = false ↔ Rdy p w.val ⦄ := by
  have small := g.wires_lt
  unfold program.Program.wire_waits
  split
  · rename_i lt; exact spec.ret (iff_of_true rfl (g.rdy_low lt))
  rename_i ge
  have ge : p.floor.val ≤ w.val := not_lt.1 ge
  have pos : 0 < p.waiting.val.length := by
    refine Nat.pos_of_ne_zero fun z => ?_
    have := g.floor; rw [List.length_eq_zero_iff.1 z] at this; scalar_tac
  have few : p.waiting.val.length < 2 ^ 31 := by
    have := g.waiting_le; have := g.small.2.2; unfold size at this; omega
  have look {i : Usize} (hi : i.val < p.waiting.val.length) {β} (k : program.Node → Result β) :
      (do let i1 ← p.waiting.index_usize i
          let i2 ← Std.lift (UScalar.cast .Usize i1)
          let n ← p.nodes.index_usize i2
          k n) = k (waiter p i.val) := by
    simp only [vec_at' _ hi, Std.lift, bind_tc_ok]
    rw [vec_at' _ (by rw [castSize]; exact g.waiter_lt hi), castSize]; simp only [bind_tc_ok, waiter]
  have search : program.Program.wire_waits_loop p.nodes p.waiting w 0#usize p.waiting.len ⦃ low =>
      low.val ≤ p.waiting.val.length ∧ (∀ i < low.val, (waiter p i).out.val ≤ w.val) ∧
      ∀ i, low.val ≤ i → i < p.waiting.val.length → w.val < (waiter p i).out.val ⦄ := by
    unfold program.Program.wire_waits_loop
    refine loop.spec_decr_nat (fun x : Usize × Usize => x.2.val - x.1.val)
      (fun x => x.1.val ≤ x.2.val ∧ x.2.val ≤ p.waiting.val.length ∧ (∀ i < x.1.val, (waiter p i).out.val ≤ w.val) ∧
        ∀ i, x.2.val ≤ i → i < p.waiting.val.length → w.val < (waiter p i).out.val) _ _ _ ?_
      ⟨by simp, by simp, by simp, fun i h1 h2 => by simp at h1; omega⟩
    rintro ⟨low, high⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [Std.uncurry_apply_pair, program.Program.wire_waits_loop.body]
    split
    · rename_i lt
      have lt : low.val < high.val := lt
      step as ⟨s, hs⟩
      step as ⟨m, hm⟩
      have hm : m.val = (low.val + high.val) / 2 := by simpa [hs] using hm
      rw [look (i := m) (by omega)]
      simp only [Std.lift, bind_tc_ok]
      split
      · rename_i le
        have le : (waiter p m.val).out.val ≤ w.val := castSize _ ▸ le
        step as ⟨l1, hl⟩
        refine ⟨by omega, h2, fun i hi => ?_, h4, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < m.val + 1 by omega) with h | rfl
        · have := g.waiter_mono h (by omega); omega
        · exact le
      · rename_i le
        have le : ¬ (waiter p m.val).out.val ≤ w.val := fun h => le (show _ ≤ w.val from (castSize _).symm ▸ h)
        refine spec.ret ⟨by dsimp only; omega, by dsimp only; omega, h3, fun i h5 h6 => ?_, by dsimp only; omega⟩
        have h5 : m.val ≤ i := h5
        rcases Nat.lt_or_eq_of_le h5 with h | rfl
        · have := g.waiter_mono h h6; omega
        · omega
    · rename_i lt
      have lt : ¬ low.val < high.val := lt
      exact spec.ret ⟨by omega, h3, fun i h5 h6 => h4 i (by omega) h6⟩
  refine spec_bind search ?_
  rintro low ⟨h1, h2, h3⟩
  have one : 0 < low.val := Nat.pos_of_ne_zero fun z => by
    have := h3 0 (by omega) pos; rw [g.floor_eq pos] at ge; omega
  step as ⟨i, hi⟩
  rw [look (i := i) (by omega)]
  have top : (waiter p i.val).out.val + (waiter p i.val).len.val ≤ p.wires.val := g.out_le (g.waiter_lt (by omega))
  refine spec_bind (U32.add_spec ?_) fun e he => ?_
  · scalar_tac
  simp only [Std.lift, bind_tc_ok]
  refine spec.ret ?_
  have c : (w < UScalar.cast .Usize e) ↔ w.val < (waiter p i.val).out.val + (waiter p i.val).len.val := by
    show w.val < _ ↔ _; rw [castSize, he]
  rw [decide_eq_false_iff_not, c, rdy_iff]
  refine ⟨fun no j hj => ?_, fun r lt => r i (by omega) ⟨h2 i (by omega), lt⟩⟩
  rcases Nat.lt_trichotomy j i.val with h | rfl | h
  · have := g.waiter_mono h (by omega); have := h2 i (by omega); omega
  · omega
  · have := h3 j (by omega) hj; omega

theorem waits_spec (g : Formed R p) (h : Valid p ws) : p.waits ws ⦃ b => b = false ↔ Rdys p ws ⦄ := by
  unfold program.Program.waits program.Wires.is_empty
  simp only [bind_tc_ok]
  split
  · rename_i z
    have z : ws.len.val = 0 := by simpa using congrArg UScalar.val (of_decide_eq_true z)
    exact spec.ret (iff_of_true rfl fun i hi => by omega)
  rename_i z
  have pos : 0 < ws.len.val := Nat.pos_of_ne_zero fun e => z (decide_eq_true (UScalar.eq_of_val_eq e))
  step as ⟨b, hb⟩
  split
  · rename_i e
    exact spec.ret (iff_of_true rfl fun i _ => rdy_of_none (by simpa [hb] using e) _)
  refine spec_bind (Pₘ := fun t : Usize => ∀ i < ws.len.val, wireAt p ws i ≤ t.val) ?_ fun t ht => ?_
  · split
    · rename_i l
      have l : ws.listed.val = 0 := by simp [l]
      refine spec_bind (len_spec ws) fun m hm => ?_
      step as ⟨m1, h1⟩
      refine spec_mono (wire_spec g h le_rfl (by omega)) fun r hr i hi => ?_
      simp only [hr, wireAt, l, if_true]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    · rename_i l
      have l : ws.listed.val ≠ 0 := fun e => l (UScalar.eq_of_val_eq e)
      obtain ⟨r1, -, r3⟩ := h.listed l
      have c := castSize ws.listed
      simp only [Std.lift, bind_tc_ok]
      step as ⟨m1, h1⟩
      rw [vec_at' _ (by omega), bind_tc_ok]
      refine spec.ret fun i hi => ?_
      rw [castSize, h1, c]; exact r3 i hi
  split
  · rename_i lt
    exact spec.ret (iff_of_true rfl fun i hi => g.rdy_low ((ht i hi).trans_lt lt))
  refine spec_bind (len_spec ws) fun m hm => ?_
  unfold program.Program.waits_loop
  refine index_loop _ (fun k (b : Bool) => b = false ↔ ∀ i < k, Rdy p (wireAt p ws i)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    simp only [program.Program.waits_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i t
      exact spec.ret ⟨_, rfl, iff_of_false nofun fun r => by simp [hs.2 fun j hj => r j (by omega)] at t⟩
    · rename_i t
      refine spec_bind (wire_spec g h le_rfl (hm ▸ hi)) fun w hw => ?_
      refine spec_bind (wire_waits_spec g (hw ▸ h.below _ (hm ▸ hi))) fun b hb => spec.ret ⟨b, rfl, hb.trans ?_⟩
      rw [hw, Nat.forall_lt_succ_right]
      exact (and_iff_right (hs.1 (by simpa using t))).symm
  · intro it it' s e hs
    simp only [program.Program.waits_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨s, rfl, by rw [hm] at hs; exact hs⟩
end Refine.MoulinUnaided.Prog
