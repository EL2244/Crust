import Refine.GyreHelpedBatch.Proof.Circuit.Build
import Refine.GyreHelpedBatch.Proof.Circuit.Settle
import Refine.GyreHelpedBatch.Proof.Circuit.Ready
import Refine.GyreHelpedBatch.Proof.Circuit.Many
/-! # The program runs the circuit -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq}
abbrev I := circuit.Attempts.Insts.Gyre_helpedShowsProgram
abbrev askLoop := circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop

theorem loop_turn {σ β : Type} (body : σ → Result (ControlFlow σ β)) (s : σ) :
    loop body s = body s >>= fun r => match r with | .cont s' => loop body s' | .done y => ok y := by
  rw [loop]; rfl
theorem ask_eq (x f) : I.ask x f = askLoop x f (alloc.vec.Vec.new _) := rfl
theorem vec_nil {T : Type} {v : alloc.vec.Vec T} (h : v.val = []) : v = alloc.vec.Vec.new T := alloc.vec.Vec.ext _ _ h
theorem ask_done (x f) (v : alloc.vec.Vec shows.Show) (h : v.val ≠ [] ∨ x.round.val = 13) : askLoop x f v = ok (v, x, f) := by
  unfold askLoop circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop
  rw [loop_turn]
  simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop.body, alloc.vec.Vec.is_empty, bind_tc_ok]
  by_cases e : v.val = []
  · have h13 : ¬ x.round < circuit.DONE := by
      have := h.resolve_left (not_not.2 e); simp only [circuit.DONE]; scalar_tac
    simp [e, h13]
  · simp [e]
theorem ask_turn (x f) (hr : x.round.val < 13) (hl : 0 < x.lanes.val) {v x' f'}
    (hb : circuit.Attempts.build { x with dests := alloc.vec.Vec.new _ } f = ok (v, x', f')) :
    (v.val ≠ [] → I.ask x f = ok (v, x', f')) ∧ ∀ x'', v.val = [] → x'.settle = ok x'' → I.ask x f = I.ask x'' f' := by
  have h13 : x.round < circuit.DONE := by simp only [circuit.DONE]; scalar_tac
  have h0 : x.lanes > 0#usize := by scalar_tac
  have turn : I.ask x f = (if v.val.isEmpty then x'.settle >>= fun y => askLoop y f' v else askLoop x' f' v) := by
    rw [ask_eq]
    unfold askLoop circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop
    rw [loop_turn]
    simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop.body, alloc.vec.Vec.is_empty, bind_tc_ok, hb, h13, h0]
    by_cases e : v.val = []
    · simp [e, alloc.vec.Vec.new]
    · simp [e, alloc.vec.Vec.new]
  refine ⟨fun h => ?_, fun x'' h hs => ?_⟩
  · rw [turn, if_neg (by simpa using h), ask_done _ _ _ (.inl h)]
  · rw [turn, if_pos (by simpa using h), hs, bind_tc_ok, vec_nil h, ask_eq]

theorem spec_all {α ι : Type} {m : Result α} {P : ι → Prop} {Q : ι → α → Prop} {i₀ : ι} (h₀ : P i₀)
    (h : ∀ i, P i → m ⦃ Q i ⦄) : ∃ y, m = ok y ∧ ∀ i, P i → Q i y := by
  obtain ⟨y, e, -⟩ := spec_imp_exists (h i₀ h₀)
  exact ⟨y, e, fun i hi => by simpa [e] using h i hi⟩
theorem shown_zero : shown κ 0 ≠ [] := fun h => by
  have m := mem_names (.inr (.square (.m' 0)))
  have : (Sum.inr (.square (.m' 0)) : Nm) ∈ shown κ 0 := List.mem_filter.2 ⟨m, by simp [isSum]⟩
  simp [h] at this

theorem chain (hR : Roots) : ∀ (n r : ℕ) (an : Ans κ) (x : circuit.Attempts), n + r = 13 →
    (∀ an', Agree r an an' → Inv t A kid τ an' r 0 x) →
    Local (At κ t) I 98416 (GivesOut kid) τ (rest t A τ n r an) (sched κ n r) x (decide (r = 0)) (off κ r)
  | 0, r, an, x, hn, h => by
    obtain rfl : r = 13 := by omega
    have h0 := h an fun _ _ => rfl
    refine ⟨rfl, by simp, fun f => ?_⟩
    rw [ask_eq, ask_done _ _ _ (.inr h0.round)]
    exact (spec_ok _).2 ⟨rfl, rfl, ready_spec h0⟩
  | n + 1, r, an, x, hn, h => by
    have hr : r < 13 := by omega
    have me : Agree r an an := fun _ _ => rfl
    have h0 := h an me
    have hb (f) (hf : r = 0 → Feeds f τ 98416) := spec_all me fun an' (ha : Agree r an an') =>
      builds κ r hr t A kid τ an' { x with dests := alloc.vec.Vec.new _ } f ((h an' ha).reopen x.opened _) rfl hf
    have turn {f v x' f'} (e) := ask_turn x f (v := v) (x' := x') (f' := f') (by rw [h0.round]; exact hr)
      (by rw [h0.fix.lanes]; exact h0.fix.range.1) e
    have next : decide (r + 1 = 0) = false := by simp
    rw [rest, sched]
    by_cases he : shown κ r = []
    · have r0 : r ≠ 0 := fun e => shown_zero (κ := κ) (e ▸ he)
      have hk : off κ (r + 1) = off κ r := by simp [off, keptCount, he]
      rw [if_pos he, if_pos he, show decide (r = 0) = false by simpa using r0]
      -- The build reads no fresh value, so the state after it is the same for all.
      have step (f) : ∃ x'', I.ask x f = I.ask x'' f ∧ ∀ an', Agree r an an' → Inv t A kid τ an' (r + 1) 0 x'' := by
        obtain ⟨⟨v, x', f'⟩, e, hy⟩ := hb f (fun e => absurd e r0)
        obtain ⟨x'', es, hs⟩ := spec_all me fun an' (ha : Agree r an an') =>
          settles hR κ r hr t A kid τ an' x' ((hy an' ha).1.skip he)
        obtain ⟨-, b, e1, e2⟩ := hy an me
        have hv : v.val = [] := by have := b.shows.length_eq; rw [he] at this; exact List.length_eq_zero_iff.1 this
        have hf : f' = f := by
          cases f; cases f'; simp only [r0, if_false] at e1 e2 ⊢
          congr 1; exact UScalar.eq_of_val_eq (by simpa using e2)
        exact ⟨x'', hf ▸ (turn e).2 x'' hv es, hs⟩
      have ih (x'') (hs : ∀ an', Agree r an an' → Inv t A kid τ an' (r + 1) 0 x'') :=
        chain hR n (r + 1) (setA an r []) x'' (by omega) fun an' ha => hs an' ha.before
      rw [next, hk] at ih
      generalize rest t A τ n (r + 1) (setA an r []) = c at ih
      generalize sched κ n (r + 1) = l at ih
      obtain ⟨x₁, -, h₁⟩ := step ⟨alloc.vec.Vec.new _, 0#usize⟩
      cases c with
      | ret a =>
        refine ⟨(ih x₁ h₁).1, rfl, fun f => ?_⟩
        obtain ⟨y, e, hy⟩ := step f
        rw [e]; exact (ih y hy).2.2 f
      | ask w k => cases l with
        | nil => exact ih x₁ h₁
        | cons m l =>
          refine ⟨(ih x₁ h₁).1, (ih x₁ h₁).2.1, fun f hf => ?_⟩
          obtain ⟨y, e, hy⟩ := step f
          rw [e]; exact (ih y hy).2.2 f hf
    · rw [if_neg he, if_neg he]
      refine ⟨by simp, by simpa using he, fun f hf => ?_⟩
      obtain ⟨⟨v, x', f'⟩, e, hy⟩ := hb f (fun e => hf (by simpa using e))
      obtain ⟨-, b, e1, e2⟩ := hy an me
      have hv : v.val ≠ [] := fun hv => he (by have := b.shows.length_eq; rw [hv] at this; exact List.length_eq_zero_iff.1 this.symm)
      rw [(turn e).1 hv]
      refine (spec_ok _).2 ⟨e1, by simpa using e2, (asks_of_built hr b).1, (asks_of_built hr b).2, fun o outs ho ha => ?_⟩
      rw [List.length_map] at ho
      obtain ⟨x'', es, hs⟩ := spec_all (P := Agree (r + 1) (setA an r o)) (fun _ _ => rfl) fun an' hg =>
        take_spec (settles hR κ r hr) hr (hy an' hg.before).1 b.dests outs (back_of_answers b ha ho hr hg)
      have ih := chain hR n (r + 1) (setA an r o) x'' (by omega) hs
      rw [next] at ih
      show I.take x' outs ⦃ _ ⦄
      rw [show I.take x' outs = ok x'' from es]
      exact (spec_ok _).2 ih

omit [Wide] in
attribute [local irreducible] prepare sched rest in
theorem prepares_of (hR : Wide → Roots) : Prepares := by
  intro w P p hp κ t v h1 h2 hv
  refine spec_mono (for_key_spec hp h1 h2 hv) fun a ha => ?_
  have hl (τ) : Local (At κ t) I 98416 (GivesOut P.kid) τ (prepare (At κ t) P.a.2 τ) (sched κ 13 0) a true 98416 := by
    have c := chain (τ := τ) (hR w) 13 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ a rfl fun an' _ => ha τ an'
    rw [show decide (0 = 0) = true from rfl, show off κ 0 = 98416 from rfl, ← prepare_eq] at c
    exact c
  have hs := shows_spec (ha 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).fix.lanes
  have hK : ((sched κ 13 0).map (·.1)).sum = if κ = 1 then 20532 else 36456 := by rw [sched_eq]; split_ifs <;> rfl
  have hO : ((sched κ 13 0).map (·.2)).sum = (if κ = 1 then 20532 else 36456) + 99952 := by rw [sched_eq]; split_ifs <;> rfl
  have hb : 98416 + (if κ = 1 then 20532 else 36456) + (if κ = 1 then 20532 else 36456) + 99952 < 2 ^ 20 := by split_ifs <;> norm_num
  have hz (B) : sizes κ B = ⟨B * 98416, B * (if κ = 1 then 20532 else 36456), B * 99952⟩ := by
    rw [sizes, length_freshList, length_keptList, shows_eq]; split_ifs <;> rfl
  refine ⟨?_, fun B parts hB hp => ?_⟩
  · rw [hz]; simp only [Nat.one_mul]
    exact implements_one (c := prepare (At κ t) P.a.2) _ I _ fresh_spec hs hb hK hO hl
  · rw [hz]
    exact implements_many (c := prepare (At κ t) P.a.2) (π := place κ B) _ I _ fresh_spec hs hb hK hO hl hB (fun b hb => placed_sched κ B b hb) parts hp
end Refine.GyreHelpedBatch.Attempt
