import Rust.GlazeLastingPool.Funs
import Refine.GlazeJoined.Proof.Coord.Calls
/-! # The loops over replies -/
noncomputable section
namespace Refine.GlazeLasting.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec cshake fp text strs two)
open glaze_proof.field (Fp)
open GlazeJoined GlazeJoined.Coord

theorem link_val : glaze_joined.wire.LINK.val = 22 := by simp [glaze_joined.wire.LINK]
theorem owned_get (x : List (Vec U8)) {j : ℕ} (h : j < x.length) : (owned x)[j]! = text x[j] := Base.map_at _ _ _ h
theorem text_length (v : Vec U8) : (text v).length = v.val.length := bytes_length _
theorem sized_spec (x : Replies) (n : Usize) (e : Bool) :
    coordinator.sized x n e ⦃ b => b = true ↔ ∀ y ∈ owned x.val, n.val ≤ y.length ∧ (e → y.length = n.val) ⦄ := by
  unfold coordinator.sized coordinator.sized_loop
  refine spec_mono (all_loop _ (fun j => n.val ≤ x.val[j]!.val.length ∧ (e → x.val[j]!.val.length = n.val)) _ _ _ (by simp) ?_ ?_) fun b hb => by
    rw [hb, owned_all (p := fun m => n.val ≤ m ∧ (e → m = n.val))]; simp
  · intro i it it' o _ hi h
    simp only [coordinator.sized_loop.body, h, bind_tc_ok]
    step as ⟨v, hv⟩
    rw [getElem!_pos _ _ (by simpa using hi), ← hv]
    refine ⟨_, rfl, ?_⟩
    cases e <;> simp [UScalar.eq_equiv]
  · intro it it' o h; simp [coordinator.sized_loop.body, h]
theorem add_parts_spec (w64 : Words64) (out : Vec U8) (x : Replies) (a b : Usize) (hab : a.val ≤ b.val ∧ b.val ≤ 2 ^ 16)
    (hx : x.val.length ≤ 32 ∧ ∀ y ∈ owned x.val, b.val ≤ y.length) (ho : out.val.length ≤ 2 ^ 32) : coordinator.add_parts out x a b ⦃ r =>
      text r = text out ++ (owned x.val).flatMap (fun y => (y.drop a.val).take (b.val - a.val)) ∧ r.val.length ≤ out.val.length + 2 ^ 21 ⦄ := by
  have big := w64.max
  unfold coordinator.add_parts coordinator.add_parts_loop
  refine index_loop _ (fun j (v : Vec U8) => text v = text out ++ ((owned x.val).take j).flatMap (fun y => (y.drop a.val).take (b.val - a.val)) ∧
    v.val.length ≤ out.val.length + 2 ^ 16 * j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' v hj e ⟨k1, k2⟩
    have hj : j.val < x.val.length := by simpa using hj
    simp only [coordinator.add_parts_loop.body, e, bind_tc_ok]
    step as ⟨y, ey⟩
    have : b.val ≤ y.val.length := by simpa using hx.2 _ (List.mem_map_of_mem (ey ▸ List.getElem_mem hj))
    step as ⟨s, s1, s2⟩; step as ⟨w, ew⟩
    refine ⟨_, rfl, ?_, by rw [ew]; simp; scalar_tac⟩
    rw [text, ew, bytes_append, ← text, k1, owned_take _ hj, List.flatMap_append, ← ey, s1]; simp [List.slice, text, bytes_take, bytes_drop]
  · intro it it' v e ⟨k1, k2⟩
    simp only [coordinator.add_parts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [owned])] at k1, by scalar_tac⟩
theorem tails_spec (x : Replies) (a : Usize) (hx : ∀ y ∈ owned x.val, a.val ≤ y.length) :
    coordinator.tails x a ⦃ r => owned r.val = (owned x.val).map (·.drop a.val) ⦄ := by
  have := x.property
  unfold coordinator.tails coordinator.tails_loop
  refine index_loop _ (fun j (v : Vec (Vec U8)) => owned v.val = ((owned x.val).take j).map (·.drop a.val)) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · intro j it it' v hj e k1
    have hj : j.val < x.val.length := by simpa using hj
    have lv : v.val.length = j.val := by have := congrArg List.length k1; simp [owned] at this; omega
    simp only [coordinator.tails_loop.body, e, bind_tc_ok]
    step as ⟨y, ey⟩
    have : a.val ≤ y.val.length := by simpa using hx _ (List.mem_map_of_mem (ey ▸ List.getElem_mem hj))
    step as ⟨s, s1, s2⟩; step as ⟨u, eu⟩; step as ⟨w, ew⟩
    refine ⟨_, rfl, ?_⟩
    rw [owned_take _ hj, List.map_append, ← k1, ew, ← ey]; simp [owned, text, eu, s1, bytes_drop]
  · intro it it' v e k1
    simp only [coordinator.tails_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [owned])] at k1⟩
theorem replies_spec (w64 : Words64) (c : Slice U8) (x : Replies) (n : Usize) (hn : n.val ≤ x.val.length) (hc : c.val.length ≤ 2 ^ 60)
    (hx : ∀ y ∈ x.val, y.val.length ≤ 2 ^ 60) :
    coordinator.replies c x n ⦃ r => owned r.val = (List.range n.val).map fun j => bytes c.val ++ (owned x.val)[j]! ⦄ := by
  have big := w64.max; have := x.property
  unfold coordinator.replies coordinator.replies_loop
  refine index_loop _ (fun j (v : Vec (Vec U8)) => owned v.val = (List.range j).map fun j => bytes c.val ++ (owned x.val)[j]!) _ _ _ _ (by simp)
    (by simp [owned]) ?_ ?_
  · intro j it it' v hj e k1
    have hj : j.val < x.val.length := by omega
    have lv : v.val.length = j.val := by simpa [owned] using congrArg List.length k1
    simp only [coordinator.replies_loop.body, e, bind_tc_ok]
    step as ⟨u, eu⟩; step as ⟨y, ey⟩
    have := hx y (ey ▸ List.getElem_mem hj)
    have : u.val.length + y.deref.val.length ≤ Usize.max := by rw [eu, deref_val]; omega
    step as ⟨s, es⟩; step as ⟨w, ew⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← k1, ew, List.map_singleton, owned_get _ hj, ← ey]; simp [owned, text, es, eu, bytes_append]
  · intro it it' v e k1
    simp only [coordinator.replies_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k1⟩
theorem erase_succ (i j : ℕ) : (List.range (i + 1)).erase j = (List.range i).erase j ++ if i = j then [] else [i] := by
  rw [List.range_succ]
  by_cases h : j ∈ List.range i
  · rw [List.erase_append_left _ h, if_neg (by have := List.mem_range.1 h; omega)]
  · rw [List.erase_append_right _ h, List.erase_of_not_mem h]; split <;> simp_all
theorem add_checks_spec (w64 : Words64) (out : Vec U8) (x : Replies) (j w : Usize) (hj : j.val < x.val.length ∧ x.val.length ≤ 32) (hw : w.val ≤ 2 ^ 16)
    (hx : ∀ y ∈ owned x.val, (x.val.length - 1) * w.val ≤ y.length) (ho : out.val.length ≤ 2 ^ 32) : coordinator.add_checks out x j w ⦃ r =>
      text r = text out ++ ((List.range x.val.length).erase j.val).flatMap
        (fun l => ((owned x.val)[l]!.drop (w.val * if l < j.val then j.val - 1 else j.val)).take w.val) ∧ r.val.length ≤ out.val.length + 2 ^ 21 ⦄ := by
  have big := w64.max
  unfold coordinator.add_checks coordinator.add_checks_loop
  refine index_loop _ (fun i (v : Vec U8) => text v = text out ++ ((List.range i).erase j.val).flatMap
    (fun l => ((owned x.val)[l]!.drop (w.val * if l < j.val then j.val - 1 else j.val)).take w.val) ∧
    v.val.length ≤ out.val.length + 2 ^ 16 * i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' v hl e ⟨k1, k2⟩
    have hl : l.val < x.val.length := by simpa using hl
    simp only [coordinator.add_checks_loop.body, e, bind_tc_ok]
    rw [erase_succ]
    show WP.spec (if _ then _ else _) _
    by_cases ne : l.val = j.val
    · rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos ne, List.append_nil, k1], by omega⟩
    rw [if_pos (by scalar_tac)]
    refine spec_bind (Pₘ := fun i : Usize => i.val = if l.val < j.val then 1 else 0) ?_ fun i hi => ?_
    · step as ⟨i, hi⟩
      by_cases c : l.val < j.val <;> simp [hi, c, show l.val ≤ j.val ↔ l.val < j.val by omega]
    step as ⟨i1, e1⟩
    · split at hi <;> omega
    have e1' : i1.val = if l.val < j.val then j.val - 1 else j.val := by split at hi <;> rename_i c <;> simp [c] <;> omega
    have b1 : i1.val + 1 ≤ x.val.length - 1 := by split at e1' <;> omega
    have b2 : w.val * (i1.val + 1) ≤ (x.val.length - 1) * w.val := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ b1
    have b3 : (x.val.length - 1) * w.val ≤ 32 * 2 ^ 16 := Nat.mul_le_mul (by omega) hw
    rw [Nat.mul_succ] at b2
    step as ⟨a, ea⟩; step as ⟨y, ey⟩
    have : (x.val.length - 1) * w.val ≤ y.val.length := by simpa using hx _ (List.mem_map_of_mem (ey ▸ List.getElem_mem hl))
    step as ⟨i2, e2⟩; step as ⟨s, s1, s2⟩
    have ls : s.val.length = w.val := by rw [show s.val.length = _ from s2]; omega
    have : v.val.length + s.val.length ≤ Usize.max := by omega
    step as ⟨u, eu⟩
    refine ⟨_, rfl, ?_, by rw [eu, List.length_append]; omega⟩
    rw [text, eu, bytes_append, ← text, k1, if_neg ne, List.flatMap_append, List.flatMap_singleton, owned_get _ hl, ← ey, s1, ← e1', e2, ea]
    simp [List.slice, text, bytes_take, bytes_drop]
  · intro it it' v e ⟨k1, k2⟩
    simp only [coordinator.add_checks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using k1, by scalar_tac⟩
theorem add_proof_spec (w64 : Words64) (out : Vec U8) (s : Slice U8) (ho : out.val.length ≤ 2 ^ 40) : coordinator.add_proof out s ⦃ b r =>
    (b = true ↔ s.val.length < 2 ^ 16) ∧ (b = true → text r = text out ++ (two s.val.length ++ bytes s.val)) ∧ r.val.length ≤ out.val.length + 2 ^ 17 ⦄ := by
  have big := w64.max
  have : (UScalar.cast .Usize core.num.U16.MAX).val = 65535 := by simp [core.num.U16.MAX, U16.rMax]
  unfold coordinator.add_proof
  simp only [lift, bind_tc_ok]
  split
  · exact (spec_ok _).2 ⟨iff_of_false nofun (by scalar_tac), nofun, by simp⟩
  have ls : s.val.length < 2 ^ 16 := by scalar_tac
  step as ⟨w1, e1⟩
  have : w1.val.length + s.val.length ≤ Usize.max := by rw [e1]; simp; omega
  step as ⟨w2, e2⟩
  exact ⟨iff_of_true trivial ls, by rw [text, e2, e1, bytes_append, bytes_append, ← text, to_slice_val, Glaze.two_bytes]; simp, by rw [e2, e1]; simp; omega⟩
theorem add_proofs_spec (w64 : Words64) (out : Vec U8) (x : Replies) (a : Usize) (pl : Slice Usize) (hp : pl.val.length ≤ 32 ∧ ∀ l ∈ pl.val, l.val < x.val.length)
    (hx : ∀ y ∈ owned x.val, a.val ≤ y.length) (ho : out.val.length ≤ 2 ^ 32) :
    let P := (owned x.val).map (·.drop a.val)
    coordinator.add_proofs out x a pl ⦃ b r => (b = true ↔ ∀ l ∈ nats pl.val, P[l]!.length < 2 ^ 16) ∧
      (b = true → text r = text out ++ (nats pl.val).flatMap fun l => two P[l]!.length ++ P[l]!) ⦄ := by
  intro P
  unfold coordinator.add_proofs coordinator.add_proofs_loop
  refine index_loop _ (fun i (s : Vec U8 × Bool) => (s.2 = true ↔ ∀ l ∈ nats (pl.val.take i), P[l]!.length < 2 ^ 16) ∧
    (s.2 = true → text s.1 = text out ++ (nats (pl.val.take i)).flatMap fun l => two P[l]!.length ++ P[l]!) ∧
    s.1.val.length ≤ out.val.length + 2 ^ 17 * i) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨v, o⟩ hi e ⟨k0, k1, k2⟩
    have hi : i.val < pl.val.length := by simpa using hi
    dsimp only at k0 k1 k2
    simp only [coordinator.add_proofs_loop.body, e, bind_tc_ok]
    step as ⟨l, el⟩
    have hl := hp.2 l (el ▸ List.getElem_mem hi)
    step as ⟨y, ey⟩
    have : a.val ≤ y.val.length := by simpa using hx _ (List.mem_map_of_mem (ey ▸ List.getElem_mem hl))
    step as ⟨s, s1, s2⟩
    have ep : P[l.val]! = bytes s.val := by
      rw [show P[l.val]! = _ from Base.map_at _ _ _ (by simpa [owned] using hl), s1, bytes_drop, ey]; simp [owned]
    have lv : v.val.length ≤ 2 ^ 40 := k2.trans ((Nat.add_le_add ho (Nat.mul_le_mul_left _ (hi.le.trans hp.1))).trans (by norm_num))
    step with add_proof_spec w64 v s lv as ⟨b, w, g1, g2, g3⟩
    have nx : nats (pl.val.take (i.val + 1)) = nats (pl.val.take i.val) ++ [l.val] := by rw [List.take_succ_eq_append_getElem hi, nats_append, ← el]; rfl
    refine ⟨_, rfl, ?_, fun z => ?_, g3.trans (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_right k2 _)⟩
    · rw [nx, List.forall_mem_append, ← k0, List.forall_mem_singleton, ep, bytes_length, ← g1, Bool.and_eq_true]
    · obtain ⟨z1, z2⟩ := Bool.and_eq_true_iff.1 z
      rw [g2 z2, k1 z1, nx, List.flatMap_append, List.flatMap_singleton, ep, bytes_length, List.append_assoc]
  · rintro it it' ⟨v, o⟩ e ⟨k0, k1, _⟩
    simp only [coordinator.add_proofs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using k0, by simpa using k1⟩

end Refine.GlazeLasting.Desk
