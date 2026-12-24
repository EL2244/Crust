import Refine.Yedoma.Proof.Layout.FollowSlots
import Refine.Yedoma.Proof.Layout.FollowSources
/-! # The code follows the steps over all slots -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Proof.Laying
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Public Place Picks Family Ring Tie)
open Builder (on Makes)
open Deal (IsDealing Dealing pairs)
open Refine.Yedoma.Pure
variable [X : Engine] {c : gates.Builder} {b : Builder} {p : profile.Profile} {o : items.Order} {d : deal.Dealing} {D : Dealing}

noncomputable def drawnOf (x : layout.Drawn) : Program.Drawn :=
  ⟨x.near.val.map (flagsOf ·.val), x.bits.val.map (columnsOf ·.val), x.nonces.val, x.digits.val, x.steady⟩
/-- A slot with its number, before and after step 3. -/
def Early (x : ℕ × Slot) : Prop := x.1 ≤ 32 ∧ SmallLots x.2.lots
def Later (x : ℕ × Slot) : Prop := Early x ∧ ∀ z ∈ x.2.lots, Dig z
noncomputable abbrev slotOf (x : Usize × layout.Slot) : ℕ × Slot := (x.1.val, .of x.2)
theorem share_le (P : Profile) (n s : ℕ) : (share P n s).2 ≤ n := by simp only [share]; omega

variable (H : Deps) (hd : IsDealing d D) (hp : (Profile.of p).Valid)
include H hd hp
omit hp in
theorem draw_f {code K} (hc : IsCode code K) (hk : K.Known) {l : layout.Slot} {x : layout.Drawn} {a}
    (run : Program.draw K D (.of l) (drawnOf x) (.of c) = some (a, b)) (hs : SmallLots (Slot.of l).lots)
    (h1 : x.near.val.length ≤ 11) (h2 : x.bits.val.length ≤ 11) (h3 : x.nonces.val < late) : layout.draw c d code l x ⦃ c' l' x' =>
      Builder.of c' = b ∧ Slot.of l' = a.1 ∧ drawnOf x' = a.2 ∧ SmallLots a.1.lots ∧ (∀ z ∈ a.1.lots, Dig z) ∧ a.2.digits < late ∧
        a.2.nonces < late ∧ ∃ f, f.length ≤ 3 ∧ a.2.near = (drawnOf x).near ++ [f] ∧ a.2.bits.length = x.bits.val.length + 1 ⦄ := by
  have := big
  have := late_le H.h64
  replace run := run_bind.1 (ite_bind run)
  obtain ⟨⟨l1, flags, first⟩, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨⟨l2, bits, ready⟩, u2, r2, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨last, u3, r3, run⟩ := run
  cases run
  unfold layout.draw
  have mid : (if l.nonces.groups > 0#usize then do
        let ((flags1, i1), c2, l2) ← layout.nonces c d code l
        ok (c2, l2, i1, flags1)
      else ok (c, l, x.nonces, alloc.vec.Vec.new _)) ⦃ c1 y i f =>
        Builder.of c1 = u1 ∧ Slot.of y = l1 ∧ i.val = first ∧ flagsOf f.val = flags ∧ SmallLots l1.lots ∧ flags.length ≤ 3 ∧ first < late ⦄ := by
    rw [run_ite] at r1
    split
    · next t =>
      rw [if_pos (show 0 < (Slot.of l).nonces.groups from (by scalar_tac : 0 < l.nonces.groups.val))] at r1
      step with nonces_f H hd hc hk r1 hs as ⟨f, c1, y, g1, g2, g3, g4, g5, g6, g7⟩
      obtain ⟨f, i⟩ := f
      exact spec_of_eq rfl ⟨g3, g4, g2, g1, g5, g6, g7⟩
    · next t =>
      rw [if_neg (show ¬ 0 < (Slot.of l).nonces.groups from (by scalar_tac : ¬ 0 < l.nonces.groups.val))] at r1
      cases r1
      exact spec_of_eq rfl ⟨rfl, rfl, rfl, rfl, hs, by simp, h3⟩
  step with mid as ⟨c1, y, i, f, g1, g2, g3, g4, g5, g6, g7⟩
  subst g1 g2
  step with all_digits_f H hd hc hk r2 g5 as ⟨v, c2, y2, k1, k2, k3, k4, k5, k6, k7⟩
  obtain ⟨v, r⟩ := v
  dsimp only at k1 k2 ⊢
  subst k4 k5
  have mid2 : (if x.nonces = 0#usize then do
        let b1 : Bool ← if x.digits = 0#usize then ok true else ok (decide (x.digits = r))
        ok (c2, y2, b1)
      else if x.nonces = i then do
        let b1 : Bool ← if x.digits = 0#usize then ok true else ok (decide (x.digits = r))
        ok (c2, y2, b1)
      else ok (c2, y2, false)) ⦃ c3 y3 k => c3 = c2 ∧ y3 = y2 ∧
        k = decide ((x.nonces.val = 0 ∨ x.nonces.val = first) ∧ (x.digits.val = 0 ∨ x.digits.val = ready)) ⦄ := by
    have e3 : x.nonces.val = first ↔ x.nonces = i := by scalar_tac
    have e4 : x.digits.val = ready ↔ x.digits = r := by scalar_tac
    have e1 : x.nonces.val = 0 ↔ x.nonces = 0#usize := by scalar_tac
    have e2 : x.digits.val = 0 ↔ x.digits = 0#usize := by scalar_tac
    simp only [e1, e2, e3, e4]
    clear e1 e2 e3 e4 g3 k2
    split_ifs <;> simp [*]
  step with mid2 as ⟨c3, y3, k, e1, e2, e3⟩
  subst e1 e2
  step with last_bits_f H r3 (l := y3.sorts.deref) (by rw [dv]; rfl) k6.1 k7 as ⟨j, hj, g8⟩
  step as ⟨j2, hj2⟩
  step as ⟨v1, hv1⟩
  step as ⟨v2, hv2⟩
  refine ⟨g8, ?_, k6, k7, k3, g7, flags, g6, rfl, by simp [drawnOf]⟩
  simp only [drawnOf, hv1, hv2, List.map_append, List.map_cons, List.map_nil, g4, k1, g3, k2, e3, Program.Drawn.mk.injEq, true_and]
  have : (j ≤ j2) ↔ last ≤ ready + 1 := by rw [← hj, ← k2, ← hj2]; rfl
  simp only [this, Bool.and_assoc, ← Bool.decide_and, and_assoc]
  congr

omit hp in
theorem all_drawn_f {code K} (hc : IsCode code K) (hk : K.Known) {all : Slice (Usize × layout.Slot)} {a}
    (run : Program.allDrawn K D (slotsOf all.val) (.of c) = some (a, b)) (hl : all.val.length ≤ 11) (hs : ∀ x ∈ slotsOf all.val, Early x) :
    layout.all_drawn c d code all ⦃ x c' all' => drawnOf x = a.2 ∧ Builder.of c' = b ∧ slotsOf all'.val = a.1 ∧ a.1.length ≤ 11 ∧
      (∀ x ∈ a.1, Later x) ∧ a.2.digits < late ∧ a.2.nonces < late ∧ ∀ f ∈ a.2.near, f.length ≤ 3 ⦄ := by
  unfold layout.all_drawn layout.all_drawn_loop
  refine list_follows _ _ _ (fun k x y u => drawnOf x.2.2 = y.2 ∧ Builder.of x.1 = u ∧ Upto slotOf all.val k x.2.1.val y.1 ∧
    (∀ x ∈ y.1, Later x) ∧ y.2.digits < late ∧ y.2.nonces < late ∧ (∀ f ∈ y.2.near, f.length ≤ 3) ∧ y.2.near.length = k ∧ y.2.bits.length = k)
    _ 0#usize _ _ (by simp [slotsOf]) run ⟨rfl, rfl, .start, by simp, by simp [late], by simp [late], by simp, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c1, s, x⟩ ⟨y1, y2⟩ u z u' - hi e ⟨rfl, rfl, h1, h2, h3, h4, h5, h6, h7⟩ h r
    simp only [layout.all_drawn_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    replace hi : i.val < all.val.length := by simpa using hi
    replace r : _ = some (z, u') := (show (slotsOf all.val)[i.val - (0#usize : Usize).val] = slotOf all.val[i.val] by simp [slotsOf]) ▸ r
    dsimp only at h1 h2 h3 h4 h5 h6 h7 r
    replace r := run_bind.1 r
    obtain ⟨_, u1, r1, r⟩ := r
    replace r := run_bind.1 r
    obtain ⟨⟨w1, w2⟩, u2, r2, r⟩ := r
    cases r
    have hlen := h1.length hi.le
    have early := hs _ (List.mem_map_of_mem (List.getElem_mem hi))
    step as ⟨j, l, hj⟩
    rw [h1.get hi] at hj
    step with turn_f H r1 (s := j) (by rw [← hj]) as ⟨c2, g1⟩
    subst g1
    step as ⟨j', l', back, hj', hb⟩
    rw [h1.get hi] at hj'
    rw [← hj'] at r2 early
    step with draw_f H hd hc hk r2 early.2 (by simp [drawnOf] at h6; omega) (by simp [drawnOf] at h7; omega) h4
      as ⟨c3, l3, x3, g2, g3, g4, g5, g6, g7, g8, f, g9, g10, g11⟩
    refine ⟨_, rfl, g4, g2, ?_, List.forall_mem_append.2 ⟨h2, List.forall_mem_singleton.2 ⟨⟨by rw [← hj']; exact early.1, g5⟩, g6⟩⟩, g7, g8,
      g10 ▸ List.forall_mem_append.2 ⟨h5, List.forall_mem_singleton.2 g9⟩, by simp [g10, h6], by simpa [g11, drawnOf] using h7⟩
    simpa [hb, ← hj', slotOf, g3] using h1.set hi (j', l3)
  · rintro it it' ⟨c1, s, x⟩ e ⟨h0, h1, h2, h3, h4, h5, h6, -⟩
    simp only [layout.all_drawn_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have := h2.done (by simp)
    exact spec_of_eq rfl ⟨_, rfl, h0, h1, this, by rw [← this, List.length_map, h2.length (by simp)]; exact hl, h3, h4, h5, h6⟩

omit hd in
theorem differences_f (ho : (Order.of o).Formed) {all : Slice (Usize × layout.Slot)} {R a}
    (run : Program.differences (.of p) (.of o) (slotsOf all.val) R (.of c) = some (a, b)) {r : Usize} (er : r.val = R)
    (hs : ∀ x ∈ slotsOf all.val, Later x) : layout.differences c p o all r ⦃ c' all' =>
      Builder.of c' = b ∧ slotsOf all'.val = a ∧ a.length = all.val.length ∧ ∀ x ∈ a, Later x ⦄ := by
  subst er
  have := big
  have len : a.length = all.val.length := by simpa [slotsOf] using mapM_length run
  have h64 : o.attempts.val.length ≤ 64 := by simpa [Order.of] using ho.counts.2.2.1
  unfold layout.differences
  step as ⟨k, hk⟩
  unfold layout.differences_loop
  refine map_follows _ _ _ (fun x y u => Builder.of x.1 = u ∧ Upto slotOf all.val y.length x.2.1.val y ∧ x.2.2 = decide (¬ k = true) ∧
    ∀ x ∈ y, Later x) _ _ _ (by simp [slotsOf]) run ⟨rfl, .start, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨c1, s, op⟩ y u z u' hi e hy ⟨rfl, h1, rfl, h2⟩ r
    simp only [layout.differences_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hi' : i.val < all.val.length := by simpa [slotsOf] using hi
    rw [show (slotsOf all.val)[i.val] = slotOf all.val[i.val] by simp [slotsOf]] at r
    replace hi := hi'
    dsimp only at h1 r
    rw [hy] at h1
    replace r := run_bind.1 r
    obtain ⟨_, u1, r1, r⟩ := r
    have hlen := h1.length hi.le
    have later := hs _ (List.mem_map_of_mem (List.getElem_mem hi))
    step as ⟨j, l, hj⟩
    rw [h1.get hi] at hj
    rw [← hj] at r1 r later
    step with share_spec hp (alloc.vec.Vec.len o.attempts) j (by simpa using h64) later.1.1 as ⟨n0, n, hn⟩
    step as ⟨j1, l1, hj1⟩
    rw [h1.get hi, ← hj] at hj1
    cases hj1
    step with turn_f H r1 (s := j) rfl as ⟨c2, g1⟩
    subst g1
    rw [run_ite] at r
    split
    · next t =>
      rw [if_neg (by simpa [hk] using t)] at r
      replace r := run_bind.1 r
      obtain ⟨w, u2, r2, r⟩ := r
      cases r
      step as ⟨j', l', back, hj', hb⟩
      rw [h1.get hi, ← hj] at hj'
      cases hj'
      have en : n.val = (share (.of p) (Order.of o).attempts.length j.val).2 := by simpa [Order.of] using congrArg Prod.snd hn
      have : layout.difference c2 p l n r ⦃ c' l' => Builder.of c' = u' ∧ Slot.of l' = { Slot.of l with rounding := w } ⦄ := by
        unfold layout.difference
        have parts : (if p.slots > 1#usize then ok 1#usize else ok p.m) ⦃ x =>
            x.val = if 1 < (Profile.of p).slots then 1 else (Profile.of p).m ⦄ := by
          have : p.slots > 1#usize ↔ 1 < (Profile.of p).slots := (by scalar_tac : p.slots > 1#usize ↔ 1 < p.slots.val)
          simp only [this]; split <;> simp [Profile.of]
        step with parts as ⟨x, hx⟩
        simp only [Slot.of] at r2 ⊢
        cases hr : l.rounding with
        | none => rw [hr] at r2; cases r2; simp [hr]
        | some ro =>
          rw [hr] at r2
          obtain ⟨w', _, r2, e⟩ := run_map.1 r2
          cases e
          obtain ⟨_, _, r3, r2⟩ := run_bind.1 r2
          cases run_get.1 r3
          obtain ⟨op, _, r4, r2⟩ := run_bind.1 r2
          cases r2
          have low : profile.LOW.val = 1536 := by simp [profile.LOW]
          have : n.val ≤ 64 := by rw [en]; exact (share_le ..).trans ho.counts.2.2.1
          have : n.val * profile.LOW.val ≤ Usize.max := by rw [low]; omega
          step as ⟨m, hm⟩
          step with (H.pieces H.h64).2.1 c2 x c2.narrow m r _ _ (by rw [hx, hm, low, en]; exact r4) as ⟨v, c3, g2, g3⟩
          exact ⟨g3, by simp [Rounding.of, show v.val = op from g2]⟩
      step with this as ⟨c3, l3, g2, g3⟩
      exact ⟨_, rfl, g2, by simpa [hb, hy, slotOf, g3] using h1.set hi (j, l3), t.symm,
        List.forall_mem_append.2 ⟨h2, List.forall_mem_singleton.2 later⟩⟩
    · next t =>
      rw [if_pos (hk.1 (by simpa using t))] at r
      cases r
      exact spec_of_eq rfl ⟨_, rfl, rfl, by simpa [hy, ← hj] using h1.keep hi, by simpa using t,
        List.forall_mem_append.2 ⟨h2, List.forall_mem_singleton.2 later⟩⟩
  · rintro it it' ⟨c1, s, x⟩ e ⟨h0, h1, -, h3⟩
    simp only [layout.differences_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact spec_of_eq rfl ⟨_, rfl, h0, h1.done len, len, h3⟩

theorem all_slots_f (ho : (Order.of o).Formed) {all : Slice (Usize × layout.Slot)} {x : layout.Drawn} {a}
    (run : Program.allSlots (.of p) (.of o) D (slotsOf all.val) (drawnOf x) (.of c) = some (a, b)) (hl : all.val.length ≤ 11)
    (hs : ∀ x ∈ slotsOf all.val, Later x) (hn : ∀ f ∈ (drawnOf x).near, f.length ≤ 3) : layout.all_slots c d (p, o) all x false ⦃ k c' all' =>
      countsOf k.val = a.2 ∧ Builder.of c' = b ∧ slotsOf all'.val = a.1 ⦄ := by
  have := big
  have h64 : o.attempts.val.length ≤ 64 := by simpa [Order.of] using ho.counts.2.2.1
  have small : (Order.of o).Small := by have := ho.counts; simp only [Order.Small, lanes]; omega
  unfold layout.all_slots
  dsimp only
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 3#usize core.clone.CloneUsize) (Array.repeat 3#usize 0#usize) p.slots (by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize (Array.repeat 3#usize 0#usize) fun _ _ => rfl)
    exact e) as ⟨z, hz, _⟩
  unfold layout.all_slots_loop
  refine list_follows _ _ _ (fun k y w u => Builder.of y.1 = u ∧ Upto slotOf all.val k y.2.1.val w.1 ∧ countsOf y.2.2.2.val = w.2 ∧
    Counted p.slots.val (k * (6 * (64 * 26))) y.2.2.2.val ∧ y.2.2.1.bits = x.bits ∧ y.2.2.1.near.val.length = x.near.val.length ∧
    y.2.2.1.near.val.drop k = x.near.val.drop k) _ 0#usize _ _ (by simp [slotsOf]) run
    ⟨rfl, .start, by simp [hz, nats, Profile.of], ⟨by simp [hz], by simp [hz]⟩, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c1, s, x1, cn⟩ ⟨y1, y2⟩ u w u' - hi e ⟨rfl, h1, h2, h3, h4, h5, h6⟩ h r
    simp only [layout.all_slots_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    replace hi : i.val < all.val.length := by simpa using hi
    replace r : _ = some (w, u') :=
      (show (slotsOf all.val).zipIdx[i.val - (0#usize : Usize).val] = (slotOf all.val[i.val], i.val) by simp [slotsOf]) ▸ r
    dsimp only at h1 h2 h3 h4 h5 h6 r
    replace r := run_bind.1 r
    obtain ⟨_, u1, r1, r⟩ := r
    replace r := run_bind.1 r
    obtain ⟨ro, u2, r2, r⟩ := r
    replace r := run_bind.1 r
    obtain ⟨_, _, r3, r⟩ := r
    obtain ⟨l1, e1⟩ := run_entry.1 r3
    cases e1
    replace r := run_bind.1 r
    obtain ⟨_, _, r4, r⟩ := r
    obtain ⟨l2, e2⟩ := run_entry.1 r4
    cases e2
    replace r := run_bind.1 r
    obtain ⟨l3, u3, r5, r⟩ := r
    cases r
    have hlen := h1.length hi.le
    have later := hs _ (List.mem_map_of_mem (List.getElem_mem hi))
    have n1 : i.val < x1.near.val.length := by simpa [drawnOf, h5] using l1
    have n2 : i.val < x1.bits.val.length := by simpa [drawnOf, h4] using l2
    step as ⟨j, l, hj⟩
    rw [h1.get hi] at hj
    step as ⟨j', l', back, hj', hb⟩
    rw [h1.get hi, ← hj] at hj'
    cases hj'
    rw [← hj] at r1 r2 r5 later ⊢
    step as ⟨v, back1, hv, hb1⟩
    step as ⟨v1, hv1⟩
    have ev : flagsOf v.val = (drawnOf x).near[i.val] := by
      have : x1.near.val[i.val] = x.near.val[i.val] := by
        have := congrArg (·[0]?) h6
        simpa [n1, show i.val < x.near.val.length by omega] using this
      simp [drawnOf, hv, this]
    have steps : layout.slot_steps c1 d (p, o) (j, l) (v, v1.deref) false ⦃ c' l' _ =>
        Builder.of c' = u' ∧ Slot.of l' = l3 ∧ SmallLots l3.lots ∧ ∀ z ∈ l3.lots, Dig z ⦄ := by
      unfold layout.slot_steps
      dsimp only
      step with turn_f H r1 (s := j) rfl as ⟨c2, g1⟩
      subst g1
      step with share_spec hp (alloc.vec.Vec.len o.attempts) j (by simpa using h64) later.1.1 as ⟨n0, n, hn'⟩
      have en : n.val = (share (.of p) (Order.of o).attempts.length j.val).2 := by simpa [Order.of] using congrArg Prod.snd hn'
      have : v.val.length ≤ 3 := by simpa [← ev] using hn _ (List.getElem_mem l1)
      have mid : layout.rounds_in c2 d p l n v ⦃ c' l' v' => Builder.of c' = u2 ∧
          Slot.of l' = { Slot.of l with rounding := ro.map (·.1) } ∧ flagsOf v'.val = flagsOf v.val ++ (ro.map (·.2)).toList ⦄ := by
        unfold layout.rounds_in
        simp only [Slot.of] at r2 ⊢
        cases hr : l.rounding with
        | none => rw [hr] at r2; cases r2; simp [hr]
        | some r0 =>
          rw [hr] at r2
          obtain ⟨w', _, r2, e⟩ := run_map.1 r2
          cases e
          step with round_f H hd hp r2 en ((share_le ..).trans ho.counts.2.2.1) as ⟨f, c3, r1, g2, g3, g4⟩
          step as ⟨v', hv'⟩
          simp [g3, g4, hv', ← g2]
      step with mid as ⟨c3, l4, v', g2, g3, g4⟩
      subst g2
      rw [← g3] at r5
      step with slots_f H hd hp r5 (near := v'.deref) (v := v1.deref) (by rw [dv, g4, ev]) (by simp [dv, hv1, drawnOf, h4])
        (by rw [g3]; exact later.1.2) (by rw [g3]; exact later.2) as ⟨c4, l5, g5, g6, g7, g8⟩
      exact ⟨g5, g6, g7, g8⟩
    step with steps as ⟨c2, l4, v2, g1, g2, g3, g4⟩
    subst g2
    have hs1 : (back (j, l4)).val = s.val.set i.val (j, l4) := by simp [hb]
    have : i.val < (back (j, l4)).val.length := by simp [hs1]; omega
    step as ⟨j2, l5, back2, hj2, hb2⟩
    have : (j2, l5) = (j, l4) := by simp [hj2, hs1]
    cases this
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step with number_all_spec (p := p) (o := o) H.h64 hp small _ _ (i.val * (6 * (64 * 26))) (by omega) g3 g4 h3 as ⟨s6, s7, g5, g6⟩
    replace g5 : _ = numberAll (.of p) (.of o) (Slot.of l4).lots y2 := h2 ▸ g5
    refine ⟨_, rfl, g1, ?_, congrArg Prod.snd g5, by rw [add_mul, one_mul]; exact g6, h4, by simp [hb1, h5], ?_⟩
    · have := h1.set hi (j, { l4 with sorts := ⟨s6⟩ })
      rw [← g5]
      simpa [hb2, hs1, slotOf, Slot.of] using this
    · have := congrArg (List.drop 1) h6
      simpa [hb1, List.drop_set, add_comm] using this
  · rintro it it' ⟨c1, s, x1, cn⟩ e ⟨h0, h1, h2, -⟩
    simp only [layout.all_slots_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact spec_of_eq rfl ⟨_, rfl, h2, h0, h1.done (by simp)⟩
end Refine.Yedoma.Proof.Laying
