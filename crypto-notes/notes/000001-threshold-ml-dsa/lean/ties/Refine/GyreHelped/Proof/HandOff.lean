import Refine.GyreHelped.Proof.HandAccept
/-! # The hand-off -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow Hand
variable [Wide]
omit [Wide] in
theorem new_other (p : key.Public) (k : key.HelperKey) (kid rid shape groups) (h : ¬ Pinned k.kid k.pin p) :
    hand_off.Sender.new p k kid rid shape groups ⦃ r => r = none ⦄ := by
  unfold hand_off.Sender.new
  simp only [array_eq, sizes_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun _ => True) (by split <;> simp) fun a _ => ?_
  rw [show (if a = true then k.serves p else ok false : Result _) = ok false by
    cases a <;> simp [helper_serves, h], bind_tc_ok]
  have one : hand_off.Sender.new_loop0 ⟨0#usize, groups.len⟩ p.kid groups false ⦃ b => b = false ⦄ := by
    unfold hand_off.Sender.new_loop0
    refine index_loop _ (fun _ b => b = false) _ _ _ _ (by simp) rfl ?_ ?_
    · rintro i it it' _ hi e rfl
      simp only [hand_off.Sender.new_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with vec_at groups i (by simpa using hi) as ⟨u, hu⟩
      simp [array_ne]
    · rintro it it' _ e rfl
      simp [hand_off.Sender.new_loop0.body, e]
  have two : hand_off.Sender.new_loop1 ⟨0#usize, groups.len⟩ p.lanes groups false ⦃ b => b = false ⦄ := by
    unfold hand_off.Sender.new_loop1
    refine index_loop _ (fun _ b => b = false) _ _ _ _ (by simp) rfl ?_ ?_
    · rintro i it it' _ hi e rfl
      simp only [hand_off.Sender.new_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with vec_at groups i (by simpa using hi) as ⟨u, hu⟩
      step with fits_spec u p.lanes as ⟨b, hb⟩
    · rintro it it' _ e rfl
      simp [hand_off.Sender.new_loop1.body, e]
  step with one as ⟨b, hb⟩
  subst hb
  step with two as ⟨b, hb⟩
  subst hb
  step as ⟨sp, _⟩
  simp
theorem requests : Requests :=
  ⟨fun _ _ hx h => encode_spec hx h, decode_spec, fun _ _ _ _ hp hx h => rules_spec hp hx h⟩
theorem sends : Sends := by
  intro X O P p hX hp
  have hk : p.lanes.val = P.k := hp.sizes.2.2.2.2.1
  refine ⟨fun key y kid rid shape groups hy => ?_, ⟨fun x g hx => shown_spec hx (by have := P.helpers; omega), shown_unfit⟩, fun x s hx =>
    ⟨fun i => ?_, fun b hb => hand_off_spec hX hp hx b hb⟩⟩
  · unfold hand_off.Sender.new
    have same : kid = p.kid ↔ bytes kid.val = P.kid := by
      rw [← hp.kid, bytes_inj]; exact ⟨congrArg _, Aeneas.Std.Array.ext _ _⟩
    simp only [array_eq, bind_tc_ok]
    refine spec_bind (Pₘ := fun b => b = true ↔ bytes kid.val = P.kid ∧ nats shape.val = [P.m, P.h, P.k]) ?_ fun ok1 hok1 => ?_
    · obtain ⟨-, -, z1, z2, z3, -⟩ := hp.sizes
      simp only [decide_eq_true_eq, same]
      split
      · rw [sizes_eq, spec_ok, decide_eq_true_eq, and_iff_right ‹_›, ← z1, ← z2, ← z3]; simp [nats, Array.make]
      · simp [*]
    rw [show (if ok1 = true then key.serves p else ok false : Result _) = ok ok1 by
      cases ok1 <;> simp [hy.serves hp], bind_tc_ok]
    have kids : hand_off.Sender.new_loop0 ⟨0#usize, groups.len⟩ p.kid groups ok1 ⦃ b =>
        b = true ↔ (bytes kid.val = P.kid ∧ nats shape.val = [P.m, P.h, P.k]) ∧ ∀ g ∈ groups.val, g.kid = kid ⦄ := by
      unfold hand_off.Sender.new_loop0
      refine spec_mono (all_loop _ (fun j => groups.val[j]!.kid = p.kid) _ _ _ (by simp) ?_ ?_) fun r h => ?_
      · intro i it it' x _ hi e
        simp only [hand_off.Sender.new_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
        step with vec_at groups i (by simpa using hi) as ⟨u, hu⟩
        rw [array_ne, bind_tc_ok, ← hu]
        split <;> exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
      · intro it it' x e
        simp [hand_off.Sender.new_loop0.body, e]
      · rw [h, hok1]
        refine and_congr_right fun ⟨t, _⟩ => ?_
        rw [← same] at t
        refine ⟨fun k g hg => ?_, fun k j _ hj => ?_⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
          rw [t, ← getElem!_pos groups.val j hj]; exact k j (by simp) (by simpa using hj)
        · have hj : j < groups.val.length := by simpa using hj
          rw [getElem!_pos groups.val j hj, ← t]; exact k _ (List.getElem_mem hj)
    step with kids as ⟨ok2, hok⟩
    have all : hand_off.Sender.new_loop1 ⟨0#usize, groups.len⟩ p.lanes groups ok2 ⦃ b => b = true ↔
        ((bytes kid.val = P.kid ∧ nats shape.val = [P.m, P.h, P.k]) ∧ ∀ g ∈ groups.val, g.kid = kid) ∧ ∃ G : List (Ready P.k), List.Forall₂ IsReady groups.val G ⦄ := by
      unfold hand_off.Sender.new_loop1
      refine spec_mono (all_loop _ (fun j => ∃ g : Ready P.k, IsReady groups.val[j]! g) _ _ _ (by simp) ?_ ?_) fun r h => ?_
      · intro i it it' x _ hi e
        simp only [hand_off.Sender.new_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
        step with vec_at groups i (by simpa using hi) as ⟨u, hu⟩
        step with fits_spec u p.lanes as ⟨b, hb⟩
        rw [hk] at hb
        rw [← hu, ← hb]
        split <;> exact ⟨_, rfl, by simp [*]⟩
      · intro it it' x e
        simp [hand_off.Sender.new_loop1.body, e]
      · rw [h, hok, and_assoc (a := bytes kid.val = P.kid) (b := nats shape.val = _)]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · intro k
          choose G hG using fun j : Fin groups.val.length => k j (by simp) (by simp)
          exact ⟨ofFn G, forall₂_of_at (by simp) fun i hi => by rw [List.getElem_ofFn]; exact hG ⟨i, by simpa using hi⟩⟩
        · intro ⟨G, hG⟩
          exact fun j _ hj => ⟨_, forall₂_at hG (by simpa [← hG.length_eq] using hj)⟩
    step with all as ⟨b, hb⟩
    step as ⟨sp, hsp, _⟩
    split
    · obtain ⟨hkid, hsh, hall, G, hG⟩ := hb.1 ‹_›
      rw [spec_ok]
      refine ⟨hkid, hsh, hall, G, hG, rfl, hy, rfl, by simpa [List.forall₂_map_right_iff] using hG, ?_, hkid⟩
      simp [hsp, hG.length_eq, Function.comp_def]
    · rw [spec_ok]; exact fun k => ‹¬ _› (hb.2 k)
  · unfold hand_off.Sender.is_spent
    have := (spent_len hx).2
    simp only [alloc.vec.Vec.index_slice_index]
    split
    · have hi : i.val < s.groups.length := by scalar_tac
      step as ⟨b, hb⟩
      simp [hb, hx.spent, hi]
    · have hi : s.groups.length ≤ i.val := by scalar_tac
      simp [hi]
theorem collects : Collects := fun _ _ _ rid shown b replies hX hp hs hb hr => collect_spec hX hp rid shown b replies hs hb hr
theorem accepts' : Accepts := fun _ _ _ _ _ nonces _ b hX hp hk hn hb => accept_spec hX hp hk nonces hn b hb
end Refine.GyreHelped
