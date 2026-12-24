import Proof.X86.WideLanes
import Proof.X86.Routines.FrodoAesStart

/-!
# What the two routines `frodo_aes_*_wino` share

The runs of the lists that clear the sums and that store their negations, and the stores that keep
the copy of `s`.
-/

namespace FrodoAsm.X86

open Frodo

/-- Bytes inside a part of a region that stores are outside of. -/
theorem wino_read_kept {rs : List (BitVec 64 × Nat)} {m m' : Memory} (hm : agrees_outside rs m m')
    {b : BitVec 64} {off len : Nat}
    (hno : ∀ q ∈ rs, no_overlap (b + BitVec.ofNat 64 off, len) q) {i k : Nat} (hlo : off ≤ i)
    (hhi : i + k ≤ off + len) :
    load_nat (b + BitVec.ofNat 64 i) k m' = load_nat (b + BitVec.ofNat 64 i) k m := by
  have e := load_nat_of_agrees_outside_offset hm hno (i - off) k (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hlo] at e

/-- Stores outside a part of the scratch that has the copy keep the copy. -/
theorem wino_copied_kept {c : aes_call} (hc : c.ok) {rs : List (BitVec 64 × Nat)}
    {m0 m m' : Memory} (hm : agrees_outside rs m m') {off len : Nat}
    (hno : ∀ q ∈ rs, no_overlap (c.scratch + BitVec.ofNat 64 off, len) q)
    (hoff : off ≤ 6400 ∧ 27904 ≤ off + len) (h : c.copied m0 m) : c.copied m0 m' := by
  intro k j hk hj
  have := hc.size
  exact (congrArg (BitVec.ofNat 16) (wino_read_kept hm hno (by omega) (by omega))).trans
    (h k j hk hj)

/-- Stores to the regions of a variant keep the tables. -/
theorem wino_tables_kept {c : aes_call} (hc : c.ok) {m0 m m' : Memory} (h : c.tables m0 m)
    (hm : agrees_outside c.own m m') : c.tables m0 m' := by
  refine aes_tables_kept hc h (agrees_outside_within hm ?_)
  simp only [aes_call.own, List.forall_mem_cons]
  refine ⟨fun _ hb => ⟨_, .head _, hb⟩, fun _ ⟨i, hi, e⟩ =>
    ⟨_, .tail _ (.tail _ (.head _)), 5248 + i, by simp only at hi ⊢; omega, ?_⟩, nofun⟩
  rw [e, BitVec.ofNat_add, BitVec.add_assoc]

/-- The sums and the index are cleared. -/
theorem wino_start_run (s : site) (rr ws : List (BitVec 64 × Nat)) (v : wide_state) :
    reaches s rr ws (.run frodo_wino_start) v fun w =>
      (∀ k, k < 9 → w.zmm (BitVec.ofNat 5 k) = 0#512) ∧ w.regs = upd v.regs 7#4 0#64 ∧
        w.mem = v.mem := by
  refine reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ => ⟨?_, rfl, rfl⟩
  rw [frodo_state_eta v]
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and]
  wide_eval frodo_wino_start [and_self]

/-- The negations of the words of the sums go to the scratch, and nothing else is written. -/
theorem wino_negated_run {c : aes_call} (hc : c.ok) (v : wide_state)
    (h14 : v.regs 14#4 = c.scratch) (h8 : v.zmm 8#5 = 0#512) :
    reaches c.site c.rr c.own (.run frodo_wino_negated) v fun w =>
      (∀ k, k < 8 → ∀ l, l < 4 → ∀ e, e < 8 →
        field 16 (zlane (load512 (c.scratch + BitVec.ofNat 64 (5760 + 64 * k)) w.mem) l) e =
          -field 16 (zlane (v.zmm (BitVec.ofNat 5 k)) l) e) ∧
      agrees_outside [(c.scratch + 5760#64, 512)] v.mem w.mem := by
  have neg : ∀ (x : BitVec 512) l, l < 4 → ∀ e, e < 8 →
      field 16 (zlane (wmap2 V512 psubw 0#512 x) l) e = -field 16 (zlane x l) e := by
    intro x l hl e he
    rw [zlane_wmap2 (sz := V512) hl, field_psubw he, ← BitVec.zero_sub]
    simp [zlane, field, bits_at]
  refine reaches_within (fun evs h => Arm.trace_within_within h
    (Arm.regions_within_of_mem fun _ h => h) (Arm.regions_within_cons 512 (.tail _ (.head _))
      (by rw [BitVec.add_assoc]; rfl) (by decide) (Arm.regions_within_nil _)))
    (frodo_reaches (List.forall_mem_singleton.2 (aes_part_apart hc (by omega))) ?_)
  rw [frodo_state_eta v]
  simp only [Nat.forall_lt_succ_right (n := _) (p := fun k => ∀ l, l < 4 → _), Nat.not_lt_zero,
    false_imp_iff, implies_true, true_and, Nat.reduceMul, Nat.reduceAdd]
  wide_eval frodo_wino_negated [h14, h8, load_store]
  refine ⟨?_, ⟨⟨⟨⟨⟨⟨⟨neg _, neg _⟩, neg _⟩, neg _⟩, neg _⟩, neg _⟩, neg _⟩, neg _⟩⟩
  repeat refine frodo_added_store (frodo_inside_part (.head _) (by decide) (by decide)) ?_
  exact frodo_added_nil

end FrodoAsm.X86
