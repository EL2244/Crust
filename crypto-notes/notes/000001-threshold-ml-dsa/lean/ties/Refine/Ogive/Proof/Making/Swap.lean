import Refine.Ogive.Proof.Making.Late
/-! # Swap -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
attribute [local irreducible] Row.program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {φ : Fns} {x : making.Making} {m : Making} {y : signer.Signer} {s : Signer} {u : making.Run} {r : Run}
variable (hX : Computes φ) (h : IsHead x m) (f : m.τ.form = .three) (hd : m.digests.length = 384)
include hX h f hd
theorem swap_spec (k : IsRun m.τ.row m.order.kits (m.τ.row.program.layers + 1) u r) (hr : m.round = m.τ.row.program.layers + 3)
    (b : Slice U8) (hE : let W := r.wires; let len := levelsTo W.shape.sum 5
      PointsEnd φ r.pid (m.party 1) (secondPair φ r.pid (m.party 1) W.shape r.links[1]! (W.factors 1 1) (W.rests 1) (W.sent 1)
        (r.hide φ 1 m.round (m.party 1) (((bytes b.val).take (len + 32)).take len))).1 5 ∧
      PointsEnd φ r.pid (m.party 0) (r.hide φ 0 m.round (m.party 0) (((bytes b.val).drop (len + 32)).take 384)) 5) :
    making.Making.swap x u b ⦃ v => Gave (IsMade IsMaking m.τ) v (m.swap φ r (bytes b.val)) ⦄ := by
  have := usize_big; have er := h.round.1; have e32 := mac_eq
  obtain ⟨l1, l2, l3⟩ := k.layers
  obtain ⟨c0, c1, -⟩ := k.wires.1.capped
  have cap := levelsTo_le c1 5
  have eK : (core.convert.num.FromUsizeU16.from x.order.kits).val = r.wires.J := by rw [k.wires.2, ← h.order.1.kits]; simp
  unfold making.Making.swap Making.swap
  simp only [lift, bind_tc_ok]
  refine spec_bind (levels_len_spec k.wires.1.program k.wires.1.sound _ (by have := k.wires.1.count; omega)) fun len el =>
    spec_bind chain_spec fun c ec => ?_
  rw [eK, ← c0] at el
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  dsimp only at hE
  rw [← el] at hE ⊢
  split
  · rw [need_neg (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  have l : b.length = len.val + 384 + 64 := by scalar_tac
  rw [need_pos (by rw [bytes_length]; exact l), step_ok]
  step as ⟨i6, e6⟩
  refine spec_bind (to_bytes b i6 (n := len.val + 32) (by omega) (by omega)) fun before eb => ?_
  step as ⟨i7, e7⟩
  refine spec_bind (from_bytes b i7 (n := len.val + 32) (by omega) (by omega)) fun next en => spec_bind (party_spec h _ (by decide)) fun p1 q1 =>
    spec_bind (holds_spec hX k _ _ p1 (by decide) (by omega) before _ (by omega)) fun b1 g1 => spec_bind (party_spec h _ (by decide)) fun p0 q0 =>
    spec_bind (holds_spec hX k _ _ p0 (by decide) (by omega) next _ (by omega)) fun b2 g2 => ?_
  rw [empty_bytes, er, q1, eb.1] at g1
  rw [empty_bytes, er, q0, en.1] at g2
  subst g1 g2
  split
  swap
  · rename_i c; rw [need_neg (by simpa using c)]; exact (spec_ok _).2 rfl
  rename_i c
  rw [need_pos (by simpa using c), step_ok, pure_eq, ← eb.1, ← en.1]
  rw [← eb.1, ← en.1] at hE
  refine spec_bind (party_spec h _ (by decide)) fun p1 q1 => spec_bind (to_bytes before len rfl (by omega)) fun s2 e2 =>
    spec_bind (padded_spec hX k _ _ p1 (by decide) (by omega) s2) fun lv elv => spec_bind (k.link _ (by decide)) fun g1 hg1 =>
    spec_bind (party_spec h _ (by decide)) fun p1' q1' => spec_bind (second_spec hX k.wires.1 (by omega) _ p1' hg1.1 _
      (by rw [Slice.length, deref_val, elv.2, e2.2, el]) (by rw [deref_val, elv.1, e2.1, er, q1, q1', k.pid]; exact hE.1)) ?_
  rintro _ ⟨ch, pr, rfl, e⟩
  rw [deref_val, elv.1, e2.1, er, q1, q1', k.pid] at e
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (party_spec h _ (by decide)) fun p0 q0 => spec_bind chain_spec fun c' ec' =>
    spec_bind (to_bytes next c' ec' (by omega)) fun s4 e4' => spec_bind (padded_spec hX k _ _ p0 (by decide) (by omega) s4) fun w ew =>
    spec_bind (k.link _ (by decide)) fun g0 hg0 => spec_bind (party_spec h _ (by decide)) fun p0' q0' =>
    spec_bind (array_at _ _ (by decide)) fun w1 ew1 => ?_
  obtain rfl : w1 = w := ew1
  refine spec_bind (first_spec hX k.wires.1 (by omega) _ p0' hg0.1 _ (by rw [Slice.length, deref_val, ew.2, e4'.2])
    (by rw [deref_val, ew.1, e4'.1, er, q0, q0', k.pid]; exact hE.2)) ?_
  rintro _ ⟨y1, rfl, ey⟩
  rw [e4'.1, er, q0] at ew
  rw [deref_val, ew.1, q0', k.pid] at ey
  simp only [branch_ok, bind_tc_ok]
  have lens := secondPair_lengths (φ := φ) r.pid (m.party 1) r.wires.shape r.links[1]! (r.wires.factors 1 1) (r.wires.rests 1) (r.wires.sent 1)
    (r.hide φ 1 m.round (m.party 1) ((bytes before.val).take len.val))
  have ly := firstPair_length (φ := φ) r.pid (m.party 0) r.wires.shape r.links[0]! (r.wires.factors 0 0) (r.wires.rests 0)
    (r.hide φ 0 m.round (m.party 0) ((bytes next.val).take 384))
  change (bytes ch.val, bytes pr.val) = secondPair φ r.pid (m.party 1) r.wires.shape r.links[1]! _ _ _ (r.hide φ 1 m.round (m.party 1) _) at e
  change bytes y1.val = firstPair φ r.pid (m.party 0) r.wires.shape r.links[0]! _ _ (r.hide φ 0 m.round (m.party 0) _) at ey
  have ew1 : bytes w1.val = r.hide φ 0 m.round (m.party 0) ((bytes next.val).take 384) := ew.1
  have lw : (bytes w1.val).length = 384 := by rw [bytes_length, ew.2, e4'.2]
  rw [← e] at lens ⊢
  rw [← ey] at ly ⊢
  rw [← ew1]
  dsimp only at lens ⊢
  have k1 : IsRun m.τ.row m.order.kits (m.τ.row.program.layers + 1)
      { u with chains := Array.make 2#usize [ch, w1], pairs := Array.make 2#usize [pr, y1] }
      { r with chains := [bytes ch.val, bytes w1.val], pairs := [bytes pr.val, bytes y1.val] } :=
    { k with chains := ⟨by simp [owned], by simp [lens.1, lw]⟩, pairs := ⟨by simp [owned], by simp [lens.2, ly]⟩ }
  refine spec_bind (making_fold_spec hX h k1 next before) fun u1 k2 => ?_
  generalize hr1 : m.fold φ _ _ _ = r1 at k2 ⊢
  have ec1 : r1.chains = [bytes ch.val, bytes w1.val] := hr1 ▸ rfl
  have ep1 : r1.pairs = [bytes pr.val, bytes y1.val] := hr1 ▸ rfl
  set o : ℕ → Bytes := fun side => r1.closed φ side (m.round + 1) m.i r1.pairs[side]! r1.chains[side]!
  refine spec_bind (Pₘ := fun z => IsRun m.τ.row m.order.kits (m.τ.row.program.layers + 1) z { r1 with last := [o 0, o 1] }) ?_ fun z k3 => ?_
  · unfold making.Making.swap_loop
    refine range_loop _ 2 (fun n z => IsRun m.τ.row m.order.kits (m.τ.row.program.layers + 1) z
      { r1 with last := (List.range n).foldl (fun l side => l.set side (o side)) r1.last }) _ _ _ rfl (by simp) k2 ?_ ?_
    · intro i it it' z hi e kz
      unfold making.Making.swap_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair, to_vec_eq, wiped_new, lift, alloc.vec.Vec.deref_mut, cheat_eq]
      refine spec_bind (array_at _ _ hi) fun v ev => ?_
      have ev : bytes v.val = r1.pairs[i.val]! := by rw [← show owned z.pairs.val = r1.pairs from kz.pairs.1, owned_at _ (by simpa using hi), ev]
      have lv : v.val.length ≤ 96 := by
        rw [← bytes_length, ev, ep1]; obtain g | g : i.val = 0 ∨ i.val = 1 := by omega
        all_goals simp [g, ← bytes_length, lens.2, ly]
      step as ⟨_, _⟩
      refine spec_bind (run_chain_spec kz i hi) fun cs ecs => ?_
      step as ⟨t, et⟩
      refine spec_bind (close_spec hX kz i t _ hi (by omega) _ _ (by simp only [Slice.length, deref_val, vec_mk_val]; omega)) fun z' kz' =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [deref_val, vec_mk_val, ev, ecs, h.i, show t.val = m.round + 1 by omega] at kz'
      rw [List.range_succ, List.foldl_append]; exact kz'
    · intro it z e kz
      unfold making.Making.swap_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [← set_both k2.two]; exact kz⟩
  have := sends_spec hX h f hd k3 (by simp [o, closed_length, ep1, ← bytes_length, lens.2, ly]) (by omega) fun _ => by simp [ep1, lens.2, ly]
  simpa only [o, ec1, ep1, List.getElem!_cons_zero, List.getElem!_cons_succ] using this
end Refine.Ogive.Pooling
