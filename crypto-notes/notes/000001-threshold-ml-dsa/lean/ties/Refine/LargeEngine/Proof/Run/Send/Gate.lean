import Refine.LargeEngine.Proof.Run.Send.Values
/-! The messages of gates and lifts. -/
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
variable {r : run.Run} {s : Party}

theorem Seen.feeds (h : Seen r s) (hr : 2 ≤ s.round) {f : program.Form} {ρ : Ring} {n : ℕ} {equal : Prop}
    (hf : FormOk s.plan f ρ n s.round equal) (hn : n < 2 ^ 35) : Feeds ρ s.points f n := by
  have st := fun w hw => (hf.wires w hw).2.elim fun σ k => h.stands hr k.2 (hf.wires w hw).1
  refine ⟨by omega, ?_⟩
  cases e : f.star with
  | none => exact fun w hw => hf.plain e w hw ▸ st w hw
  | some x =>
    obtain ⟨-, -, -, p, q, d, -, c⟩ := hf.star x e
    have ms : x.s ∈ formWires f := by simp [formWires, e]
    obtain ⟨σ, -, k⟩ := (hf.wires _ ms).2
    refine ⟨by omega, by omega, ?_, _, _, st x.x (by simp [formWires, e]), st x.s ms, c.le, (h.ready.plan.1.nodes _ k.1).1⟩
    exact Nat.dvd_of_mul_dvd_mul_right q (c ▸ d)

section
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ] (h : Seen r s)
include h
theorem draft_of {w : Words} {code : Code} {n : ℕ} (hl : Lies s.plan w code n) (part count : Usize)
    (e : ((partsOf code).map (·.1))[part.val]? = some ρ) (hc : count.val = n) :
    run.Run.draft H r w part count ⦃ x => Holds ρ x (wordsIn s.drafts w part.val n) ∧ (wordsIn s.drafts w part.val n).planes = coords ρ ⦄ := by
  have k := h.ready.part h.going hl e
  exact spec_mono (draft_spec H r _ w part count _ _ h.drafts k (hc ▸ hl.2.2)) fun _ a => ⟨hc ▸ a, k.wordsIn_planes _⟩
theorem form_spec (e : ρ ≠ .Huge) (f : program.Form) (n : Usize) (hf : Feeds ρ s.points f n.val) :
    places.form H r.points.deref f n ⦃ x => Holds ρ x (form ρ s.points f n.val) ⦄ :=
  computed_holds.1 H ρ e _ _ f n (by rw [deref_val]; exact h.points) hf
variable (e : ρ ≠ .Huge) (st : Step) (hc : st.count.val < 2 ^ 35)
  (pads : Slice mldsa.keccak.Stream) (S : List Source) (hS : AreFrom pads.val S) (t : Text) (l : Bits) (ht : Wrote t l) (hl : l.length < 2 ^ 60)
  (y : Party.Sending)
include e hc hS ht hl
theorem gate_spec (w : Words) (hf : Feeds ρ s.points st.form st.count.val)
    (hw : Lies s.plan w (if s.plan.values then .Source ρ .Lanes else .Gate ρ) st.count.val)
    (hy : s.either s.plan.values ρ (bitsOf ρ) ((form ρ s.points st.form st.count.val).addScaled
      (wordsIn s.drafts w (if s.plan.values then 0 else 1) st.count.val) (-1)) S = some y) :
    run.Run.send_gate H r st w pads t ⦃ pads' t' => Gave l (2 ^ 15 * st.count.val) y pads' t' ⦄ := by
  obtain ⟨p, c⟩ := form_shape ρ s.points st.form st.count.val
  unfold run.Run.send_gate
  step with form_spec H h e _ _ hf as ⟨x, hx⟩
  step as ⟨i, hi⟩
  have hi : i.val = if s.plan.values then 0 else 1 := by rw [hi, h.plan]; cases s.plan.values <;> simp
  step with draft_of H h hw i st.count (by rw [hi]; cases s.plan.values <;> simp [partsOf]) rfl as ⟨d, hd, pd⟩
  step with Calls.Base.minus_spec H.BaseInst as ⟨m, hm⟩
  step with Calls.Planes.add_scaled_spec H.BaseInst x _ hx d _ hd m _ hm c.symm (by rw [p, pd]) as ⟨x1, h1⟩
  rw [hi] at h1
  rw [h.plan, Party.either] at *
  split <;> rename_i v <;> simp only [v, if_true, Bool.false_eq_true, if_false, Option.some.injEq] at hy h1
  all_goals
    step as ⟨σ, hσ⟩
    step as ⟨b, hb⟩
    rw [hσ] at hb
    rw [← hb] at hy
  · exact values_spec H.BaseInst h e x1 _ h1 b (hb ▸ Pairs.width_bits H.BaseInst) c hc pads S hS t l ht hl y p hy
  · exact hy ▸ plain_spec H.BaseInst e x1 _ h1 b (hb ▸ Pairs.width_bits H.BaseInst) c hc pads S hS t l ht hl p
variable (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g) (p : g.planes = coords ρ) (c : g.count = st.count.val)
include hx p c
theorem lift_form_spec (formed : Bool) (w : Words) (zero : Option Words) (hq : ρ ≠ .Q) (hf : formed → Feeds .Bit s.points st.form st.count.val)
    (hw : formed → zero ≠ none → Lies s.plan w (.Lift ρ) st.count.val)
    (hy : (if formed then s.either (zero = none) .Bit 1 ((form .Bit s.points st.form st.count.val).addScaled
      (if zero = none then parity ρ g else wordsIn s.drafts w 1 st.count.val) 1) S else some ([], S)) = some y) :
    run.Run.send_form H r st x (formed, w, zero.isSome) pads t ⦃ pads' t' =>
      Gave l (2 ^ 15 * st.count.val) y pads' t' ⦄ := by
  obtain ⟨p', c'⟩ := form_shape .Bit s.points st.form st.count.val
  have p8 : g.planes = coords .Bit := by rw [p]; cases ρ <;> simp_all [coords]
  unfold run.Run.send_form
  cases formed
  · obtain rfl : ([], S) = y := by simpa using hy
    simpa [Gave] using ⟨hS, ht⟩
  simp only [if_true, Party.either, Build.unc] at hy ⊢
  step with form_spec (ρ := .Bit) onBit h nofun _ _ (hf rfl) as ⟨a, ha⟩
  cases zero with
  | none =>
    simp only [if_true, Option.isSome_none, Bool.false_eq_true, if_false] at hy ⊢
    step with gathered_holds.1 H.BaseInst ρ x g hx as ⟨d, hd⟩
    step with Calls.Planes.add_scaled_spec onBit.BaseInst a _ ha d _ hd _ _ (isScalar_one .Bit) (c.trans c'.symm) (p'.trans p8.symm).le as ⟨x1, h1⟩
    exact values_spec (ρ := .Bit) _ h nofun x1 _ h1 1#usize rfl c' hc pads S hS t l ht hl y p' hy
  | some z =>
    simp only [Option.isSome_some, if_true, reduceCtorEq, if_false, Option.some.injEq] at hy ⊢
    step with draft_of onBit h (hw rfl nofun) 1#usize st.count rfl rfl as ⟨d, hd, pd⟩
    step with Calls.Planes.add_scaled_spec onBit.BaseInst a _ ha d _ hd _ _ (isScalar_one .Bit) c'.symm (p'.trans pd.symm).le as ⟨x1, h1⟩
    exact hy ▸ plain_spec (ρ := .Bit) _ nofun x1 _ h1 1#usize rfl c' hc pads S hS t l ht hl p'
theorem square_spec (m : Usize) (zero : Option Words) (hm : Width ρ m.val) (hz : ∀ z ∈ zero, Lies s.plan z (.Zero ρ false) st.count.val)
    (hy : let square := g.addScaled (.ofPoints ρ g.count fun i => g.point ρ 0 i * g.point ρ 0 i) 1
      s.either (zero = none) ρ m.val ((zero.map fun z => square.addScaled (wordsIn s.drafts z 0 st.count.val) (-1)).getD square) S = some y) :
    run.Run.send_square H r x (m, st.count, zero) pads t ⦃ pads' t' => Gave l (2 ^ 15 * st.count.val) y pads' t' ⦄ := by
  unfold run.Run.send_square
  simp only [Calls.Planes.clone_eq _ _ _ (Laws.clone (B := H.BaseInst)), bind_tc_ok]
  step with Calls.points.add_product_spec H.BaseInst e x x x g g g hx hx hx p p p rfl rfl as ⟨x1, h1⟩
  cases zero with
  | none =>
    simp only [Party.either, if_true, Option.map_none, Option.getD_none] at hy
    exact values_spec H.BaseInst h e x1 _ h1 m hm c hc pads S hS t l ht hl y p hy
  | some z =>
    simp only [Party.either, reduceCtorEq, if_false, Option.some.injEq, Option.map_some, Option.getD_some] at hy
    step with draft_of H h (hz z rfl) 0#usize st.count rfl rfl as ⟨d, hd, pd⟩
    step with Calls.Base.minus_spec H.BaseInst as ⟨a, ha⟩
    step with Calls.Planes.add_scaled_spec H.BaseInst x1 _ h1 d _ hd _ _ ha c.symm (p.trans pd.symm).le as ⟨x2, h2⟩
    exact hy ▸ plain_spec H.BaseInst e x2 _ h2 m hm c hc pads S hS t l ht hl p
end

end Sends
end Refine.LargeEngine
