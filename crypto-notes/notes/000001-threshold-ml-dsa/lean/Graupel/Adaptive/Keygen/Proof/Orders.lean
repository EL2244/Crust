import Graupel.Adaptive.Keygen.Proof.Step
import Graupel.Keygen.Whole.Proof.Orders
/-! # The game with one party: the order of a run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.One
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names View Reply Message Next)
open Graupel.Keygen.Whole.Order (Takes next_iff)
variable {T N : ℕ} {h : Party} {C : Finset Party} {s : Solo} {t t' : Answers} {ι : ℕ} {v : View} {x : Reply}

/-! ## Facts at one state -/
theorem orderly_mono (g : Grows t t') (o : Orderly T N h s t) : Orderly T N h s t' :=
  { o with next := fun ι v' l e => let ⟨v, e₁, e₂, e₃⟩ := o.next ι v' l e; ⟨v, e₁, next_mono g e₂, e₃⟩ }
theorem unsent (o : Orderly T N h s t) (h₀ : s.round ≠ 0) (l : s.round < ι) : s.sent ι = none := by
  rcases e : s.sent ι with _ | v
  · rfl
  · have := o.range ι v e; omega
theorem view_sent (o : Orderly T N h s t) (l : 23 ≤ s.round) : s.sent s.round = some s.view := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (o.now l).2
  rw [Solo.view, e]; rfl
theorem view_start (o : Orderly T N h s t) (e : s.round = 22) : s.view = .start := by
  rcases e' : s.sent s.round with _ | v
  · rw [Solo.view, e']; rfl
  · have := o.range _ v e'; omega
theorem passes_congr {s' : Solo} (e : s'.draw = s.draw) : s'.Passes T v ι ↔ s.Passes T v ι := by
  unfold Solo.Passes; rw [e]
theorem sent_below (o : Orderly T N h s t) {κ : ℕ} (a : 23 ≤ ι) (b : ι ≤ κ) (e : (s.sent κ).isSome) : (s.sent ι).isSome := by
  induction κ, b using Nat.le_induction with
  | base => exact e
  | succ κ b ih =>
    obtain ⟨v', hv⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨v, hv, -⟩ := o.next κ v' (a.trans b) hv
    exact ih (by rw [hv]; rfl)
theorem at_eq (e : s.sent ι = some v) : s.at ι = v := by rw [Solo.at, e]; rfl
theorem sent_at (e : (s.sent ι).isSome) : s.sent ι = some (s.at ι) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 e
  rw [at_eq hv, hv]

/-! ## The order holds at the start and after each answer -/
theorem orderly_blank (hs : ∀ ι, s.sent ι = none) (hr : s.round ≤ 22) (h₀ : s.changed = false) : Orderly T N h s t where
  range ι v e := by simp [hs] at e
  now l := by omega
  first v e := by simp [hs] at e
  next ι v' _ e := by simp [hs] at e
  changed e := by simp [h₀] at e
theorem Stepped.orderly {y : Option Message × Solo} (e : Stepped T N h C s x t y) (o : Orderly T N h s t) : Orderly T N h y.2 t := by
  cases e with
  | ignored => exact o
  | failed v e l hp =>
    exact ⟨fun ι v e => let a := o.range ι v e; ⟨a.1, a.2.1, .inl rfl⟩, fun a => absurd a (show ¬ 23 ≤ 0 by omega), o.first,
      o.next, fun a => absurd (o.changed a).1 l⟩
  | sent v e l hp =>
    have r := e.range
    have fresh : s.sent (s.round + 1) = none := unsent o (by omega) (by omega)
    refine ⟨fun κ u a => ?_, fun _ => ?_, fun u a => ?_, fun κ u b a => ?_, fun a => ?_⟩
    · simp only [send_sent, note_sent, send_round, update_apply] at a ⊢
      split_ifs at a with c
      · omega
      · have := o.range κ u a; omega
    · simp only [send_sent, send_round, update_self, Option.isSome_some, and_true]; omega
    · simp only [send_sent, note_sent, update_apply] at a
      split_ifs at a with c
      · have h22 : s.round = 22 := by omega
        rw [h22] at e; cases a; cases e; exact view_start o h22
      · exact o.first u a
    · simp only [send_sent, note_sent, update_apply, passes_congr (s := s) ((send_draw ..).trans (note_draw ..))] at a ⊢
      split_ifs at a with c
      · obtain rfl : κ = s.round := by omega
        cases a
        exact ⟨_, by rw [if_neg (by omega)]; exact view_sent o b, e.next, hp⟩
      · obtain ⟨u', e₁, e₂, e₃⟩ := o.next κ u b a
        refine ⟨u', ?_, e₂, e₃⟩
        rw [if_neg, e₁]
        rintro rfl
        rw [fresh] at e₁; cases e₁
    · simp only [send_changed, note_changed] at a
      exact absurd (o.changed a).1 l
theorem Stepped.early {y : Option Message × Solo} (e : Stepped T N h C s x t y) (l : s.round = 21) : y.2 = s := by
  cases e with
  | ignored => rfl
  | failed v e => have := e.range; omega
  | sent v e => have := e.range; omega
/-- A step keeps the views on which h has sent. -/
theorem Stepped.keeps {y : Option Message × Solo} (e : Stepped T N h C s x t' y) (o : Orderly T N h s t) (a : s.sent ι = some v) :
    y.2.sent ι = some v := by
  cases e with
  | ignored => exact a
  | failed => exact a
  | sent u e =>
    have r := e.range
    have := o.range ι v a
    rw [send_sent, note_sent, update_of_ne (by omega), a]
variable {E : Evaluator} {F : Primitives E} {w : Held} {K : Party × Party → Key}
theorem good_start (l : 1 ≤ T) (f x y) : Good T N h F w ((none, .start f x y, first T N F, []), t) :=
  ⟨orderly_blank (fun _ => rfl) (show 21 ≤ 22 by omega) rfl, fun _ => rfl, rfl, by rw [fallen_first]; exact ⟨notMem_empty _, l⟩⟩
theorem Later.refl (u : Stage T N F × Answers) : Later T N F u u := ⟨fun _ => id, fun _ _ => id, fun _ _ => id, id, subset_rfl, rfl, rfl⟩
theorem Later.trans {u u' u'' : Stage T N F × Answers} (a : Later T N F u u') (b : Later T N F u' u'') : Later T N F u u'' :=
  ⟨fun σ e => b.names σ (a.names σ e), fun ι v e => b.sent ι v (a.sent ι v e), fun z y e => b.table z y (a.table z y e),
    fun e => b.changed (a.changed e), a.fallen.trans b.fallen, b.draws.1.trans a.draws.1, b.draws.2.trans a.draws.2⟩
theorem good_step {x : Solo.Call T N F ⊕ Names} {u : Stage T N F × Answers} (o : Good T N h F w u) :
    ∀ r ∈ (served T N h F w K x u).support, Good T N h F w r.2 ∧ Later T N F u r.2 := by
  intro r hr
  obtain ⟨m, g⟩ := moved o.empty hr
  have order := orderly_mono g o.order
  obtain ⟨a, u', t'⟩ := r
  dsimp only at m g order ⊢
  cases m with
  | still => exact ⟨⟨order, o.waits, o.empty, o.few⟩, fun _ => id, fun _ _ => id, g, id, subset_rfl, rfl, rfl⟩
  | named σ e =>
    have round : u.1.2.1.round = 21 := o.waits e
    have none (ι) : u.1.2.1.sent ι = none := by
      rcases c : u.1.2.1.sent ι with _ | v
      · rfl
      · have := o.order.range ι v c; rw [holding_round] at this; omega
    have same : u.1.2.1.changed = false := by
      rcases c : u.1.2.1.changed
      · rfl
      · have := (o.order.changed c).1; rw [holding_round] at this; omega
    exact ⟨⟨orderly_blank none le_rfl same, nofun, o.empty, o.few⟩, fun _ c => by simp [e] at c, fun _ _ => id, g, id, subset_rfl, rfl, rfl⟩
  | step x y e =>
    refine ⟨⟨?_, fun c => ?_, rfl, o.few⟩, fun _ => id, fun ι v c => e.keeps o.order c, g, fun c => e.fixed.2.2.2.trans c, subset_rfl,
      e.fixed.1, e.fixed.2.1⟩
    · dsimp only
      rw [holding_emptied e.fixed.2.2.1]; exact e.orderly order
    · dsimp only
      rw [e.early (o.waits c)]; exact o.waits c
  | sign x u' op e =>
    refine ⟨⟨order, o.waits, o.empty, ?_⟩, fun _ => id, fun _ _ => id, g, id, ?_, rfl, rfl⟩ <;> dsimp only <;>
      rcases e with e | ⟨i, rfl, few, new, e⟩ <;> rw [e]
    · exact o.few
    · exact ⟨fun c => (mem_insert.1 c).elim (fun c => op c.symm) o.few.1, by rw [card_insert_of_notMem new]; exact few⟩
    · exact subset_insert ..
  | change d e =>
    exact ⟨⟨⟨order.range, order.now, order.first, order.next, fun _ => e.2⟩, o.waits, o.empty, o.few⟩, fun _ => id, fun _ _ => id, g,
      fun _ => rfl, subset_rfl, rfl, rfl⟩
/-- The order holds along each run. -/
theorem good_run {α : Type} (p : Solo.Caller T N F α) {u : Stage T N F × Answers} (o : Good T N h F w u) :
    ∀ r ∈ (lawWith (served T N h F w K) p u).support, Good T N h F w r.2 ∧ Later T N F u r.2 :=
  lawWith_inv (Inv := fun u' => Good T N h F w u' ∧ Later T N F u u')
    (fun _ _ a r hr => let b := good_step a.1 r hr; ⟨b.1, Later.trans a.2 b.2⟩) p ⟨o, Later.refl u⟩

/-! ## The state once h has sent in round 31 -/
theorem link (o : Orderly T N h s t) (l : 23 ≤ ι) (e : (s.sent (ι + 1)).isSome) :
    (∃ x, Takes (part t) (s.at ι) ι x (s.at (ι + 1))) ∧ s.Passes T (s.at (ι + 1)) ι := by
  obtain ⟨y, e₁, e₂, e₃⟩ := o.next ι _ l (sent_at e)
  rw [at_eq e₁]
  exact ⟨next_iff.1 e₂, e₃⟩
/-- Each view keeps what the earlier views have. -/
theorem kept_below (o : Orderly T N h s t) {κ : ℕ} (e : (s.sent κ).isSome) (a : 23 ≤ ι) (l : ι ≤ κ) : Keygen.Whole.Order.Kept ι (s.at ι) (s.at κ) := by
  induction l using Nat.decreasingInduction with
  | self => exact .refl
  | of_succ k l ih =>
    obtain ⟨⟨x, hx⟩, -⟩ := link o a (sent_below o (by omega) l e)
    exact hx.kept.trans (ih (by omega))
theorem settled (o : Orderly T N h s t) (e : s.round = 31) : Settled T s t s.view := by
  have last : (s.sent 31).isSome := e ▸ (o.now (by omega)).2
  have view : s.at 31 = s.view := by rw [Solo.view, e]; rfl
  have all : ∀ ι, 23 ≤ ι → ι ≤ 31 → (s.sent ι).isSome := fun ι a b => sent_below o a b last
  have kept : ∀ ι, 23 ≤ ι → ι ≤ 31 → Keygen.Whole.Order.Kept ι (s.at ι) s.view := fun ι a b => view ▸ kept_below o last a b
  have step := fun ι (a : 23 ≤ ι) (b : ι ≤ 30) => link o a (all _ (by omega) (by omega))
  have first : ∀ {u w x}, Takes (part t) u 23 x w → (w.table.ρ = (w.coin 0).bytes 10 ∧ w.table.seed = (w.coin 0).bytes 12) ∧
      (part t (.inl (.expandA w.table.ρ)) = some w.table.A ∧ part t (.inl (.halvesSk w.table.seed)) = some w.table.halvesSk ∧
        part t (.inl (.halvesOk w.table.seed)) = some w.table.halvesOk) ∧ ∀ b, w.forms (.bit b) = w.came (.bit b) := fun hx => by
    cases hx with | opened came ω y A a a' hA ha ha' => exact ⟨by simp, ⟨hA, ha, ha'⟩, fun _ => rfl⟩
  have bits : ∀ {u w x}, Takes (part t) u 25 x w → t (.inr (.projection (w.coin 1))) = some w.bits := fun hx => by
    cases hx with | projection ω b hb => dsimp only; rw [update_self]; exact hb
  have weights : ∀ {u w x}, Takes (part t) u 27 x w → t (.inr (.claims (w.coin 2))) = some w.weights := fun hx => by
    cases hx with | claims ω b hb => dsimp only; rw [update_self]; exact hb
  have factors : ∀ {u w x}, Takes (part t) u 29 x w → t (.inr (.forms (w.coin 3))) = some w.factors := fun hx => by
    cases hx with | lists ω y b hb => dsimp only; rw [update_self]; exact hb
  obtain ⟨⟨_, t23⟩, p23⟩ := step 23 (by omega) (by omega)
  obtain ⟨⟨_, t25⟩, -⟩ := step 25 (by omega) (by omega)
  obtain ⟨-, p26⟩ := step 26 (by omega) (by omega)
  obtain ⟨⟨_, t27⟩, -⟩ := step 27 (by omega) (by omega)
  obtain ⟨-, p28⟩ := step 28 (by omega) (by omega)
  obtain ⟨⟨_, t29⟩, -⟩ := step 29 (by omega) (by omega)
  have k24 := kept 24 (by omega) (by omega)
  have k26 := kept 26 (by omega) (by omega)
  have k27 := kept 27 (by omega) (by omega)
  have k28 := kept 28 (by omega) (by omega)
  have k29 := kept 29 (by omega) (by omega)
  have k30 := kept 30 (by omega) (by omega)
  obtain ⟨f₁, f₂, f₃⟩ := first t23
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := k24.seeds le_rfl
  generalize s.view = v at *
  refine ⟨all, fun ι l => ?_, ?_, ?_, fun b => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases c : 23 ≤ ι
    · have k := kept ι c l
      exact ⟨k.came, k.table, k.bits, k.shown, k.weights, k.forms, fun a => ⟨(k.lists a).1, (k.lists a).2.1⟩⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro <;> exfalso <;> omega
  · rw [← c₁, ← c₂, ← (k24.came le_rfl).2]; exact f₁
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← c₁, ← c₃]; exact f₂.1
    · rw [← c₂, ← c₄]; exact f₂.2.1
    · rw [← c₂, ← c₅]; exact f₂.2.2
    · rw [← (k26.bits le_rfl).1, ← (k26.bits le_rfl).2]; exact bits t25
    · rw [← (k28.weights le_rfl).1, ← (k28.weights le_rfl).2]; exact weights t27
    · rw [← (k30.lists le_rfl).1, ← (k30.lists le_rfl).2.1]; exact factors t29
  · rw [← c₆, f₃]; exact p23 b
  · unfold View.K1; rw [← k27.shown le_rfl]; exact p26.1
  · unfold View.K2; simp only [← (k27.lengths le_rfl).1]; exact p26.2.1
  · unfold View.K3; simp only [← (k27.lengths le_rfl).2]; exact p26.2.2
  · unfold View.K4 View.joinedAt
    rw [← k29.forms le_rfl, ← k29.table (by omega), ← (k29.bits (by omega)).2, ← (k29.weights (by omega)).2, ← k29.shown (by omega)]
    exact p28

/-- The order holds at the start and after each answer, and it gives the state after round 31. -/
theorem _root_.Graupel.Adaptive.Keygen.orders : Orders := fun _ _ _ _ _ fit =>
  ⟨fun _ f x y _ => good_start (one_le_two.trans fit.1) f x y, fun _ _ _ _ o => good_step o, fun _ _ => settled⟩
end Graupel.Adaptive.Keygen.One
