import Refine.Frazil.Proof.Coordinator.Round
import Refine.Frazil.Proof.Coordinator.Verifies
/-! # The next Step, a pass, and the claims on lists -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
variable [X : Ext]

theorem pick_spec {aes} (hX : Real X aes) {c b} (h : At c b) (r : coordinator.Run) (f : Live) (μ : Digest) (i : Usize)
    (h1 : pairs r.positions.val = f.positions) (h2 : bytes r.shown.val = f.shown) (h3 : bytes r.first.val = f.first)
    (hi : i.val < f.positions.length) (o) (ho : b.pickAt c.group (bytes μ.val) f i.val = some o) :
    Coordinator.pick c r μ i ⦃ x => Option.Rel IsChosen x o ⦄ := by
  have lp : r.positions.val.length = f.positions.length := by rw [← h1]; simp [pairs]
  unfold Coordinator.pick
  unfold Board.pickAt at ho
  step as ⟨nm, kit, hn⟩
  have en : ident nm = f.positions[i.val]!.1 := by
    rw [← h1, getElem!_pos _ _ (by simp [pairs]; omega)]; simp only [pairs, List.getElem_map, ← hn]
  rw [← en] at ho
  step with held_at_spec h nm as ⟨k, hk⟩
  rcases e : b.kept (ident nm) with _ | y <;> rw [e] at hk ho <;> cases hk
  · obtain rfl := Option.some.inj ho
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  · rename_i k hk
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 ho
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    exact picked_spec hX c.group h.fixed.1 c.table μ r.first r.shown.deref i k.w.deref y.w z h.fixed.2.2.1 (by rw [deref_val]; exact hk.2.1)
      (by rw [deref_val, h2, h3]; exact hz)

omit X in
theorem reduce_length {α : Type} (l : List (Option α)) : l.reduceOption.length = l.length ↔ none ∉ l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := List.reduceOption_length_le l
    cases a <;> simp [← ih]; omega

theorem step_on {aes} (hX : Real X aes) {c b r f} (h : At c b) (hn : Room (2 ^ 33) b) (S : U32) (μ : Digest)
    (ht : b.task = some (S.val, bytes μ.val)) (hr : IsLive r f) (fm : Formed c.group.profile r) (hm : Mid c.group.profile f) (reply : alloc.vec.Vec U8) (y)
    (hy : IsRead c.group.profile (.Reply reply) (.inl y) f) (x) (hx : b.steps c.group S.val (bytes μ.val) f y = some x) :
    Coordinator.step c r S μ reply.deref ⦃ Gave next c x ⦄ := by
  have W := hX.words
  obtain ⟨rfl, ly, two, s64, hch⟩ := hy
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hr.fields
  have := hm.order; have hpk := hm.picks
  have lp : r.positions.val.length = f.positions.length := by rw [← f2]; simp [pairs]
  have lk := hr.1.length_eq
  unfold Board.steps at hx
  obtain ⟨found, hf, hx⟩ := Option.bind_eq_some_iff.1 hx
  unfold Coordinator.step
  step as ⟨i, hi⟩
  have ei : i.val = f.named + f.asked := by omega
  refine spec_bind (?_ : _ ⦃ (fun m : Usize => m.val = if f.opened < f.named + f.asked then b.schedule.ahead.val else b.schedule.width.val) ⦄) ?_
  · rw [h.plain.1]; split <;> rw [spec_ok]
    · rw [if_pos (by scalar_tac)]
    · rw [if_neg (by scalar_tac)]
  intro most hmost
  step as ⟨i2, hi2⟩
  step as ⟨a, ha⟩
  have ea : a.val = min most.val (f.positions.length - (f.named + f.asked)) := by scalar_tac
  rw [← hmost, ← ea, ← ei] at hf hx
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have ef := mapM_eq hf
  have lf : found.length = a.val := by simpa using (congrArg List.length ef).symm
  refine spec_bind (?_ : _ ⦃ (fun s : alloc.vec.Vec view.Picked × alloc.vec.Vec U8 =>
    List.Forall₂ IsChosen s.1.val (f.picks ++ found.reduceOption) ∧ bytes s.2.val = found.reduceOption.flatMap (challengeBytes ·.pick)) ⦄) ?_
  · unfold Coordinator.step_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec view.Picked × alloc.vec.Vec U8) => i.val ≤ k ∧
      List.Forall₂ IsChosen s.1.val (f.picks ++ (found.take (k - i.val)).reduceOption) ∧
      bytes s.2.val = (found.take (k - i.val)).reduceOption.flatMap (challengeBytes ·.pick) ∧ s.2.val.length ≤ 52 * (k - i.val))
      _ _ _ _ (by omega) ⟨le_rfl, by simpa using hr.1, by simp [alloc.vec.Vec.with_capacity, bytes], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
    · rintro k it it' ⟨v, w⟩ hk e ⟨h0, h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have lt : k.val - i.val < found.length := by omega
      have g : b.pickAt c.group (bytes μ.val) f k.val = some found[k.val - i.val] := by
        have := congrArg (·[k.val - i.val]?) ef
        simp only [List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem?_range' (lf ▸ lt), Option.map_some, Option.some.injEq] at this
        rw [← this]; congr 1; omega
      have lv : v.val.length ≤ 32 := by
        have := List.reduceOption_length_le (found.take (k.val - i.val))
        have := h1.length_eq
        simp only [List.length_append, List.length_take] at *; omega
      simp only [Coordinator.step_loop.body, e, bind_tc_ok]
      step with pick_spec hX h { r with picks := v, named := i, asked := a } f μ k f2 f5 f3 (by omega) _ g as ⟨o, ho⟩
      have tk : found.take (k.val + 1 - i.val) = found.take (k.val - i.val) ++ [found[k.val - i.val]] := by
        rw [show k.val + 1 - i.val = k.val - i.val + 1 by omega, List.take_succ_eq_append_getElem lt]
      generalize found[k.val - i.val] = z at ho tk
      cases ho
      · rename_i p z hp
        step with challenge_spec p.pick z w W hp.2 (by omega) as ⟨w', hw, lw⟩
        step as ⟨v', hv⟩
        refine ⟨_, rfl, by omega, ?_, ?_, by dsimp only; omega⟩ <;> dsimp only
        · rw [tk, List.reduceOption_append, ← List.append_assoc, hv]
          exact List.rel_append h1 (.cons hp .nil)
        · rw [tk, List.reduceOption_append, List.flatMap_append, hw, h2]; simp
      · refine (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_, by dsimp only; omega⟩ <;> rw [tk, List.reduceOption_append] <;> simpa
    · rintro it it' ⟨v, w⟩ e ⟨-, h1, h2, -⟩
      simp only [Coordinator.step_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by omega)] at h1 h2
      exact ⟨_, rfl, h1, h2⟩
  rintro ⟨v, w⟩ ⟨hv, hw⟩
  dsimp only at hv hw
  have lv := hv.length_eq
  rw [List.length_append] at lv
  have rl := reduce_length found
  have rl' := List.reduceOption_length_le found
  have closes : (do let s ← Coordinator.close c { r with picks := v, named := i, asked := a }; Coordinator.resume s) ⦃ Gave next c
      ((b.close c.group { f with named := i.val, asked := a.val, picks := f.picks ++ found.reduceOption }).resume c.group) ⦄ := by
    step with close_spec W (r := { r with picks := v, named := i, asked := a }) (f := { f with named := i.val, asked := a.val, picks := f.picks ++ found.reduceOption }) h hn (by norm_num)
      ⟨f1, f2, rfl, rfl, ⟨by dsimp only; omega, by dsimp only; omega⟩, hr.cut.2, fm⟩ (fun k => absurd hm.plain.1 k) as ⟨c1, m1⟩
    refine spec_mono (resume_spec W m1.1 (room_close c.group hn (by dsimp only; omega) (by simp [hm.plain.1])) (by norm_num)) fun _ k => Gave.after m1 ?_
    rwa [m1.2.1] at k
  show (if r.opened = r.positions.len then _ else _ : Result _) ⦃ _ ⦄
  dsimp only at hx
  split
  · rw [if_pos (.inl (by scalar_tac))] at hx
    obtain rfl := Option.some.inj hx
    exact closes
  have ne : f.opened ≠ f.positions.length := by scalar_tac
  step as ⟨i8, hi8⟩
  split
  · rw [if_pos (.inr (by_contra fun k => by have := rl.2 k; scalar_tac))] at hx
    obtain rfl := Option.some.inj hx
    exact closes
  have full : found.reduceOption.length = found.length := by have := (by scalar_tac : v.val.length = i8.val); omega
  rw [if_neg (not_or.2 ⟨ne, rl.1 full⟩)] at hx
  obtain rfl := Option.some.inj hx
  step as ⟨d, hd⟩
  step as ⟨u, hu⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have ej : joined s2 = le 1 a.val ++ sent reply := by
    have v1 : s1.val = [u] := by rw [hs1]; simp [Array.make]
    have v2 : s2.val = [s1, reply.deref] := by rw [hs2]; simp [Array.make]
    simp only [joined, v2, parts, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, deref_val, v1]
    rw [hu]; congr 1; exact cast8 a
  step with entry_spec W view.STEP r.coin s2 (by rw [ej]; simp [bytes]; omega) as ⟨en, hen⟩
  rw [ej, f1, show view.STEP.val = 1 by simp [view.STEP]] at hen
  have hS := h.fit.task _ ht
  step with send_spec W h hn (by norm_num) S hS.1 en.deref (by
    have := entry_length 1 f.coin (le 1 a.val ++ sent reply)
    rw [← hen] at this; rw [deref_val]; simp [bytes] at this; omega) as ⟨out, c1, ho, m1⟩
  rw [deref_val, show bytes en.val = _ from hen] at ho m1
  refine ⟨by simp only [Matches, next, ho], ⟨m1.1.fixed, m1.1.plain, ⟨m1.1.form.1, by rintro _ ⟨⟩; exact m1.2.1 ▸ fm⟩, m1.1.batches, .some ⟨hv, ?_⟩,
    { m1.1.fit with run := ?_, index := ⟨m1.1.fit.index.1, by rintro _ ⟨⟩; exact m1.2.1 ▸ hm.plain.2⟩ }⟩, m1.2⟩
  · simp only [deref_val] at hd
    simp only [f1, f2, f3, f5, f6, f9, hd, f4, hw, hr.cut.1, hr.cut.2]
  · rintro _ ⟨⟩
    rw [m1.2.1]
    refine ⟨by simp [Board.send, ht], ?_⟩
    rw [if_pos hm.plain.1]
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun k => by have := two k; dsimp only; omega⟩,
      by simp only [List.length_append]; omega, hch, .inr s64⟩

omit X in
theorem _root_.Refine.Frazil.Desk.At.done {c b} (h : At c b) (hb : b.run = none) : Moved c { c with task := none } { b with task := none } :=
  have ⟨p1, p2, p3, p4, p5, p6, _⟩ := h.plain
  ⟨⟨h.fixed, ⟨p1, p2, p3, p4, p5, p6, rfl⟩, h.form, h.batches, h.run, { h.fit with task := fun _ e => (by cases e), run := fun _ e => by simp [hb] at e }⟩,
    rfl, rfl, rfl, rfl, rfl⟩
theorem passed_spec (W : Words64) {c b r f} (h : At c b) (hn : Room (2 ^ 33) b) (hb : b.run = none) (hr : IsLive r f) (fm : Formed c.group.profile r) (hm : Mid c.group.profile f)
    (a : coordinator.Passed) (y : Pass) (hy : IsRead c.group.profile (.Passed a) (.inr y) f) :
    Coordinator.passed c r a ⦃ Gave next c (y.2.elim ((b.show c.group f y.1).resume c.group) fun sig =>
      (.ok (.signed sig), { b.show c.group f y.1 with task := none })) ⦄ := by
  obtain ⟨⟨k1, k2, k3, k4⟩, pos⟩ := hy
  have f9 := hr.fields.2.2.2.2.2.2.2.2
  have := hm.order
  unfold Coordinator.passed
  step with show_spec W h hn (by norm_num) (hr.ends ⟨by omega, by omega⟩ fm) f9 ⟨pos, by omega⟩ a.keys.deref (by rw [deref_val, k3])
    (by rw [deref_val]; exact k4) as ⟨c1, m1⟩
  rw [deref_val, k1] at m1
  rw [← k2]
  rcases a.signature with _ | sig
  · refine spec_mono (resume_spec W m1.1 (room_show c.group hn (by omega) fun k hk => ?_) (by norm_num)) fun _ k => Gave.after m1 ?_
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (k1 ▸ hk); simpa [bytes] using k4 v hv
    · rwa [m1.2.1] at k
  · exact (spec_ok _).2 ⟨rfl, m1.trans (m1.1.done ((ends_stays ..).2.trans hb))⟩

end Refine.Frazil.Desk.Proof
