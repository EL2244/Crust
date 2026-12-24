import Refine.PingoHelped.Proof.Desk.BlocksCovers
/-! # The replies to Reveal -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session)
open List (range finRange ofFn)
namespace Bk
variable {Γ : Family} {K : Signer Γ} {co : Coordinator} {D : Desk}

theorem asked_at {s y} (hs : IsAsked K s y) (v : alloc.vec.Vec Sd) : IsAsked K { s with sds := v } (at' y v.val) :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, rfl, hs.2.2.2.2.2⟩
theorem flat_loop (v : alloc.vec.Vec Sd) (hv : v.val.length ≤ 17) (o : alloc.vec.Vec U8) (ho : o.val.length = 2) :
    Coordinator.revealed_loop ⟨0#usize, v.len⟩ v o ⦃ r => bytes r.val = bytes o.val ++ (v.val.map (bytes ·.val)).flatten ⦄ := by
  have big := @usize_big
  unfold Coordinator.revealed_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes o.val ++ ((v.val.take k).map (bytes ·.val)).flatten ∧
    r.val.length = 2 + 48 * k) _ _ _ _ (by simp) ⟨by simp, by simp [ho]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [Coordinator.revealed_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    have la : a.to_slice.val.length = 48 := by simp
    step as ⟨r1, hr⟩
    refine ⟨_, rfl, ?_, by rw [hr, List.length_append, h2, la]; omega⟩
    rw [hr, bytes_append, h1, List.take_succ_eq_append_getElem hi, ← ha]
    simp
  · rintro it it' r e ⟨h1, -⟩
    simp only [Coordinator.revealed_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h1⟩

theorem waits_iff (b V : ℕ) (i : Party Γ) : K.Waits b V i ↔ (V.testBit i.val ∨ i.val ∈ K.signers) ∧ i.val ∉ K.parties b := by
  rw [Signer.Waits, Signer.parties, List.mem_ofFn]
  exact and_congr_right fun _ => not_congr (exists_congr fun a => Fin.ext_iff)

theorem revealed_did (hw : Words64) (h : IsDesk co K D) {s y} (hs : IsAsked K s y) (x : Slice (alloc.vec.Vec U8)) :
    Coordinator.revealed co s x ⦃ Did Same (IsAsked K) (K.revealed (owned x.val) D) y ⦄ := by
  have f := h.group.1.facts
  have row := h.group.1.row.1.1
  have eb : s.block.b.val = y.block.b := hs.1.2.1
  show Coordinator.revealed co s x ⦃ r => Res Same r.1 (out (K.revealed (owned x.val) D) y).1 ∧ IsAsked K r.2 (out (K.revealed (owned x.val) D) y).2 ⦄
  rw [revealed_eq, out_bind, out_get]
  dsimp only
  unfold Coordinator.revealed
  step with owns_spec h hs.1 as ⟨r, hr⟩
  subst hr
  by_cases k : K.Owns D y.block
  swap
  · simp only [k, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    rw [must_neg not_false]; exact ⟨rfl, hs⟩
  rw [must_pos k]
  simp only [k, if_true, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  step with parties_spec h as ⟨p, hp⟩
  rw [eb] at hp
  have lp : p.val.length = Γ.row.active := by rw [← nats_length, hp, parties_length]
  have small : ∀ i ∈ p.val, i.val < Γ.row.N := fun i hi => by
    have : i.val ∈ K.parties y.block.b := hp ▸ List.mem_map_of_mem hi
    obtain ⟨a, e⟩ := List.mem_ofFn.1 this
    exact e ▸ (K.S _).2
  have n := row.N
  split
  · rename_i c
    rw [must_neg (by rw [owned_length]; scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, hs⟩
  have lx : x.val.length = Γ.row.N := by scalar_tac
  rw [must_pos (by rw [owned_length, lx]), out_bind, out_set]
  dsimp only
  rw [out_bind]
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  step with read_sds_spec y (alloc.vec.Vec.deref p) x (by rw [deref_val, lx]; exact small) (by rw [deref_val]; omega) as ⟨r1, v1, h0⟩
  obtain ⟨h1, h2, h3⟩ := h0
  rw [deref_val, hp] at h1 h2 h3
  rcases g : out (each (K.parties y.block.b) fun i => sdStep (owned x.val)[i]!) (at' y []) with ⟨a | a, t⟩ <;> rw [g] at h1 h2 h3 <;>
    rw [show out (each (K.parties y.block.b) fun i => sdStep (owned x.val)[i]!) { y with sds := [] } = _ from g] <;>
    rcases r1 with c | c <;> first | exact h1.elim | skip
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    obtain rfl : t = at' y v1.val := h2
    exact ⟨h1, asked_at hs v1⟩
  obtain rfl : t = at' y v1.val := h2
  have l1 : v1.val.length = Γ.row.active := lp ▸ h3 rfl
  simp only [branch_ok, bind_tc_ok, lift]
  step with signers_spec h as ⟨w1, hw1⟩
  step with all_spec (alloc.vec.Vec.deref p) (fun i hi => by have := small i (by simpa using hi); omega) as ⟨w2, hw2⟩
  rw [deref_val, hp] at hw2
  have ef := row.f
  step as ⟨i5, h5⟩
  have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Usize) p ⟨i5⟩ ⦃ u => u.val = p.val.take i5.val ⦄ := by
    simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    rw [if_pos (by show i5.val ≤ p.val.length; omega)]
    simp; rfl
  step with cut as ⟨kp, hkp⟩
  have hk : nats kp.val = (K.parties y.block.b).take (Γ.row.f + 1) := by rw [hkp, ← hp, h5, ef]; simp [nats, List.map_take]
  have hW : ∀ i : Party Γ, ((s.approvers ||| w1) &&& ~~~w2).val.testBit i.val ↔ K.Waits y.block.b y.V i := fun i => by
    have lt : i.val < 64 := by have := i.2; omega
    rw [waits_iff, ← hw1, ← hw2, ← hs.2.1, UScalar.val_and, UScalar.val_or, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true]
    refine and_congr_right fun _ => ?_
    show (~~~w2.bv).toNat.testBit i.val = true ↔ ¬ w2.bv.toNat.testBit i.val = true
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_not]
    simp [lt]
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with uncover_all_spec hw y s.ct hs.2.2.2.1 kp hk ⟨f.1, by omega⟩ _ _ hW x lx f.2.2.2.2 v1.slice l1 as ⟨r2, v2, h0⟩
  obtain ⟨g1, g2, g3⟩ := h0
  rw [out_bind]
  rcases g' : out (each (finRange _) fun i => if K.Waits y.block.b y.V i then coverStep K i.val (owned x.val)[i.val]! else pure ()) (at' y v1.val)
    with ⟨a | a, t⟩ <;> rw [show out _ (at' y v1.slice.val) = _ from g'] at g1 g2 g3 <;> rcases r2 with c | c <;> first | exact g1.elim | skip
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    obtain rfl : t = at' y v2.val := g2
    exact ⟨g1, asked_at hs ⟨v2⟩⟩
  obtain rfl : t = at' y v2.val := g2
  simp only [branch_ok, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨o, ho⟩
  step with flat_loop ⟨v2⟩ (by have := g3 rfl; show v2.val.length ≤ 17; omega) o (by simp [ho]) as ⟨o1, ho1⟩
  rw [out_bind, out_get]
  exact ⟨by show bytes o1.val = _; rw [ho1, ho, to_slice_val, ha, eb]; rfl, asked_at hs ⟨v2⟩⟩

end Bk

end Refine.PingoHelped
