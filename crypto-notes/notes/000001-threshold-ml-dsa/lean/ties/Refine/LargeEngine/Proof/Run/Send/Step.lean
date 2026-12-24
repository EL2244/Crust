import Refine.LargeEngine.Proof.Run.Send.Seated
/-! The message of one place. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof
namespace Sends
theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (a b : Option α) (f : α → Option β) :
    (if c then a.bind f else b.bind f) = (if c then a else b).bind f := by split <;> rfl
variable {r : run.Run} {s : Party}
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) (h : Seen r s) (st : Step) [HeldLaws H st.ring]
  (pads : Slice mldsa.keccak.Stream) (S : List Source) (hS : AreFrom pads.val S) (t : Text) (l : Bits) (ht : Wrote t l)
  (y : Party.Sending) (hy : s.place st S = some y)
include h hS ht hy
section
variable (hl : l.length < 2 ^ 60) (e : st.ring ≠ .Huge) (hc : st.count.val < 2 ^ 35) (a : To) (w : Words) (hk : st.kind = .Values a w)
  (hT : Takes a st.ring st.count.val) (hf : Feeds st.ring s.points st.form st.count.val) {n : ℕ} {σ : Shape}
  (hg : (gives a s.plan.terms.slots.val st.ring st.count.val).2 = n) (ho : Has s.plan st.out (heldIn a st.ring) n σ)
  (hw : Lies s.plan w (.Source (heldIn a st.ring) σ) n)
include hl e hc hk hT hf hg ho hw
theorem carried_spec (h1 : 1 ≤ st.count.val) (ha : ¬ (a = .Packed ∨ Widens a)) :
    run.Run.send_values H r st (a, w) pads t ⦃ pads' t' => Gave l (2 ^ 15 * st.count.val) y pads' t' ⦄ := by
  obtain ⟨p, c⟩ := form_shape st.ring s.points st.form st.count.val
  obtain ⟨b1, b2⟩ := sent_le hk h.valid
  have W := Laws.words64 H.BaseInst
  have v := values_le h.valid st.ring
  simp only [Party.place, hk, if_neg ha, ho.2.2.1] at hy
  rw [heldIn, if_neg fun c => ha (.inr c)] at ho hw
  have o1 : st.out.val < r.plan.nodes.val.length := h.plan ▸ ho.1
  have o2 : r.plan.nodes.val[st.out.val].count.val = n := by rw [← Build.nodeAt_lt o1, h.plan]; exact ho.2.2.1
  simp only [run.Run.send_values, Build.unc, Build.idx _ _ o1, bind_tc_ok]
  step with weights_spec H.BaseInst h e as ⟨u, hu⟩
  step with reader_spec H.BaseInst h e _ hu as ⟨m, hm⟩
  step with ((ordered_holds W r.plan (h.plan ▸ h.ready.plan.1)).2.2.1 st).1 as ⟨i, hi⟩
  rw [h.plan] at hi
  step with Calls.Matrix.keep_spec m _ hm i (hi ▸ b1) as ⟨m1, hm1, _⟩
  step with form_spec H h e _ _ hf as ⟨x, hx⟩
  step with Calls.Matrix.times_spec H.BaseInst m1 _ hm1 x _ hx (p.trans (terms_cols h _).symm) as ⟨x1, hx1⟩
  step with weights_spec H.BaseInst h e as ⟨u', hu'⟩
  step with reader_spec H.BaseInst h e _ hu' as ⟨m', hm'⟩
  step with ((ordered_holds W r.plan (h.plan ▸ h.ready.plan.1)).2.2.1 st).2 as ⟨j, hj⟩
  step with Calls.Matrix.keep_spec m' _ hm' j (hj ▸ b2) as ⟨m2, hm2, _⟩
  step with draft_of H h hw 0#usize _ rfl o2 as ⟨d, hd, pd⟩
  step with Calls.Matrix.times_spec H.BaseInst m2 _ hm2 d _ hd (pd.trans (terms_cols h _).symm) as ⟨d1, hd1⟩
  step with Calls.Base.minus_spec H.BaseInst as ⟨k, hk'⟩
  rw [hi] at hx1; rw [hj] at hd1
  step with (carried_holds.2 H.BaseInst st.ring e a).1 x1 d1 _ _ k _ false hx1 hd1 hk' (fun v hv i hi => by
    simp only [times_planes, times_count, keep_rows, c, wordsIn_count] at hv hi ⊢
    exact hg ▸ spot_lt hk hT hv hi ha) (h1.trans c.ge) as ⟨x2, d2, h2⟩
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Calls.Ring.bits_spec st.ring)
  simp only [Laws.ring (B := H.BaseInst), eb, bind_tc_ok]
  step with under_spec H.BaseInst h e x2 _ h2.2 b (hb ▸ Pairs.width_bits H.BaseInst) c hc pads S hS t l ht hl y (b1.trans v.2.2) (hb ▸ hy)
    as ⟨pads', x3, h3⟩
  step with h3 as ⟨t', k⟩
  exact k
theorem seated_spec (ha : a = .Packed ∨ Widens a) :
    run.Run.send_seated H r st (a, w) pads t ⦃ pads' t' => Gave l (2 ^ 15 * st.count.val) y pads' t' ⦄ := by
  obtain ⟨p, c⟩ := form_shape st.ring s.points st.form st.count.val
  obtain ⟨b1, -⟩ := sent_le hk h.valid
  have W := Laws.words64 H.BaseInst
  have v := values_le h.valid st.ring
  have := small (b1.trans v.2.2) hc
  have := Pairs.umax
  have wide : Widens a → (wider st.ring).isSome := by rintro (⟨p, rfl⟩ | rfl) <;> exact hT.1
  have hq : st.ring ≠ .Q := ha.elim (fun c => by subst c; exact hT) fun c q => by simpa [q, wider] using wide c
  have p8 : coords (heldIn a st.ring) = 8 := by unfold heldIn; split <;> cases k : st.ring <;> simp_all [coords, wider]
  simp only [Party.place, hk, if_pos ha, ho.2.2.1] at hy
  simp only [run.Run.send_seated, Build.unc]
  step with weights_spec H.BaseInst h e as ⟨u, hu⟩
  step with reader_spec H.BaseInst h e _ hu as ⟨m, hm⟩
  step with ((ordered_holds W r.plan (h.plan ▸ h.ready.plan.1)).2.2.1 st).1 as ⟨i, hi⟩
  rw [h.plan] at hi
  step with Calls.Matrix.keep_spec m _ hm i (hi ▸ b1) as ⟨m1, hm1, _⟩
  step with form_spec H h e _ _ hf as ⟨x, hx⟩
  step with Calls.Matrix.times_spec H.BaseInst m1 _ hm1 x _ hx (p.trans (terms_cols h _).symm) as ⟨x1, hx1⟩
  step with masks_spec h st a w ho hw wide as ⟨d, hd, pd⟩
  rw [h.plan]
  step with (carried_holds.2 H.BaseInst st.ring e a).2 hq _ _ _ 1 h.valid hu (weights_length ..) le_rfl (by omega) as ⟨m2, hm2, _⟩
  step with Calls.seen_spec H d _ hd as ⟨d1, hd1, _⟩
  step with Calls.Matrix.times_spec H.BaseInst m2 _ hm2 d1 _ hd1 (by rw [pd, p8, seats_cols h hq]) as ⟨d2, hd2⟩
  rw [hi] at hx1
  have p1 : x1.planes.val = sentPlanes s.plan st := hx1.planes
  have c1 : x1.count.val = st.count.val := hx1.count.trans c
  step with Usize.mul_spec (x := x1.planes) (y := x1.count) (by rw [p1, c1]; omega) as ⟨k, hk'⟩
  step with seated_loop H e hq a (by rintro p rfl; have := hT.2.1; omega) x1 d2 _ _ hx1 hd2 (fun v hv i hi => by
    simp only [times_planes, times_count, keep_rows, c, wordsIn_count] at hv hi ⊢
    exact hg ▸ seat_lt hk hT hv hi ha _) k (by rw [hk', hx1.planes, hx1.count]) as ⟨x2, h2⟩
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Calls.Ring.bits_spec st.ring)
  simp only [Laws.ring (B := H.BaseInst), eb, bind_tc_ok]
  step with under_spec H.BaseInst h e x2 _ h2 b (hb ▸ Pairs.width_bits H.BaseInst) c hc pads S hS t l ht hl y (b1.trans v.2.2)
    (by simpa only [hb, times_count, c] using hy) as ⟨pads', x3, h3⟩
  step with h3 as ⟨t', k⟩
  exact k
end

theorem step_spec {i : ℕ} (hi : i < s.plan.steps.val.length) (es : stepAt s.plan i = st) (hr : st.round.val = s.round) (hl : l.length < 2 ^ 59) :
    run.Run.send_step H r st pads t ⦃ pads' t' => Gave l (2 ^ 16 * st.count.val) y pads' t' ⦄ := by
  have P := h.ready.plan.1
  have hc : st.count.val < 2 ^ 35 := by
    have := steps_sum s.plan (l := [i]) (by simp) (by simpa using hi)
    have := P.mass
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, es] at *
    omega
  have ok := P.steps i hi
  simp only [StepOk, es, hr] at ok
  obtain ⟨r2, -, h1, e, ok⟩ := ok
  have more {pads t} (k : Gave l (2 ^ 15 * st.count.val) y pads t) : Gave l (2 ^ 16 * st.count.val) y pads t := ⟨k.1, k.2.1, by have := k.2.2; omega⟩
  unfold run.Run.send_step
  cases hk : st.kind with
  | Gate w =>
    simp only [hk, Party.place] at ok hy ⊢
    exact spec_mono (gate_spec H h e st hc pads S hS t l ht (by omega) y w (h.feeds r2 ok.1 hc) ok.2.2.2.2.1 hy) fun _ => more
  | Lift m rho formed w zero iota =>
    simp only [hk, Party.place, Option.bind_eq_bind, bind_ite, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok hy ⊢
    obtain ⟨ring, m1, m2, f, o, d, lw, z, lz, -⟩ := ok
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    have n := (P.nodes _ o.1).2.2.2
    simp only [d] at n
    obtain ⟨ex, p, c⟩ := Sized.grid (h.stands r2 o (by omega))
    have o1 : rho.val < r.points.val.length := by rw [h.points.length_eq, h.ready.points.1]; exact o.1
    have isd := forall₂_getD h.points o1 none
    rw [ex] at isd
    rw [Build.idx _ _ o1, bind_tc_ok]
    step with Calls.seen_spec H _ _ isd as ⟨x, hx, _⟩
    step with lift_form_spec H h e { st with kind := .Lift m rho formed w zero iota } hc pads S hS t l ht (by omega) a x _ hx p c formed w zero
      (by rintro q; simp [q] at ring) (fun u => h.feeds r2 (by simpa [u] using f : _ ∧ _).1 hc)
      (fun u v => by simpa [u, mt z.2 v] using lw) ha as ⟨pads1, t1, g⟩
    obtain ⟨g1, g2, g3⟩ := g
    refine spec_mono (square_spec H h e st hc pads1 _ g1 t1 _ g2 (by rw [List.length_append]; omega) b x _ hx p c m zero
      (by rcases ring with q | q <;> simp only [q, Width, bitsOf] at m2 ⊢ <;> omega) (fun u v => (lz u v).1) hb) ?_
    rintro ⟨pads2, t2⟩ ⟨k1, k2, k3⟩
    exact ⟨k1, List.append_assoc .. ▸ k2, by rw [List.length_append]; omega⟩
  | Values a w =>
    simp only [hk] at ok ⊢
    obtain ⟨hT, ho, -, hw, -, f⟩ := ok
    have hf : Feeds st.ring s.points st.form st.count.val := by
      split at f
      · obtain ⟨f1, f2, u, f3, f4, f5⟩ := f
        refine ⟨by omega, ?_⟩
        simpa [f1, f2, f3, formWires] using h.stands r2 f5 f4
      · exact h.feeds r2 f hc
    simp only [Build.toEq, wideEq, bind_tc_ok, decide_eq_true_eq]
    by_cases c : a = .Packed ∨ Widens a
    · have := seated_spec H h st pads S hS t l ht y hy (by omega) e hc a w hk hT hf rfl ho hw.1 c
      split_ifs <;> first | exact spec_mono this fun _ => more | tauto
    · have := carried_spec H h st pads S hS t l ht y hy (by omega) e hc a w hk hT hf rfl ho hw.1 h1 c
      split_ifs <;> first | exact spec_mono this fun _ => more | tauto

end Sends
end Refine.LargeEngine
