import Common.Hops.Proof.On
import Rime.Estimates.Proof.Box.End
import Rime.Estimates.Proof.Box.GuardRedraw
import Rime.Estimates.Proof.Box.Many
open Common.Hop Rime.Constants
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Rest.Core.Mix
open scoped ENNReal

theorem Many.guards : Many.Guards := fun ρ W C' φ _ _ B weak _ _ H => by
  beta_reduce
  rw [add_assoc]
  exact on_differ _ _ (fun k : Start => (k.rho, k.A)) _ _ _ _ B _ _ (fun k h => by simp only [h, decide_false, Bool.and_false])
    (rare_start _ H.common _) (add_nonneg H.common.signs.1 H.common.signs.2.1)

namespace Mix
attribute [local irreducible] Piece.hinted
variable (F : Frame) (φ : Figures)
def coins {κ : Type} (q : PMF κ) : PMF ((Key × Mat × Table) × κ) := (unif _).bind fun x => q.map (x, ·)
def opening (guard : Bool) (k : Key × Mat × Table) (t : Vec 6 Fq) : State :=
  ⟨k.1, k.2.1, some k.2.2, fun _ => t, none, guard && decide (¬ (φ.Good k.2.1 ∧ φ.Even k.2.2)), [], fun _ => none⟩
theorem box_eq {κ I : Type} (q : PMF κ) (f : (Key × Mat × Table) × κ → I × State) (m w)
    (B : I → Prog (Call F.t) Call.Reply (Bytes × Bytes)) : (Game.on (fun _ : Bytes => unif Out)
    (sample (unif (Key × Mat × Table)) >>= fun x => sample q >>= fun t => pure (f (x, t))) (answer F m) (ending w)).chance B =
    (Game.on (fun _ : Bytes => unif Out) (sample (coins q) >>= fun k => pure (f k)) (answer F m) (ending w)).chance B := by
  have e (g : Bytes → Out) : fixed g (sample (unif (Key × Mat × Table)) >>= fun x => sample q >>= fun t => pure (f (x, t))) =
      fixed g (sample (coins q) >>= fun k => (pure (f k) : P _)) := by
    simp only [fixed_draw, coins, PMF.bind_bind, PMF.bind_map]; rfl
  refine le_antisymm (on_le _ (fun _ s t => s = t) (fun g f f' h => ?_) ?_ ?_ B) (on_le _ (fun _ s t => s = t) (fun g f f' h => ?_) ?_ ?_ B)
  · rw [e]; exact avg_mono _ fun y => h _ _ _ rfl
  · rintro g x s _ f f' rfl h; exact avg_mono _ fun y => h _ _ _ rfl
  · rintro g a s _ rfl; exact le_rfl
  · rw [e]; exact avg_mono _ fun y => h _ _ _ rfl
  · rintro g x s _ f f' rfl h; exact avg_mono _ fun y => h _ _ _ rfl
  · rintro g a s _ rfl; exact le_rfl
theorem ideal_eq (guard m w) (B : Caller F.t) : (ideal F φ guard m w).chance B = (Game.on (fun _ : Bytes => unif Out)
    (sample (coins (unif (Vec 6 Fq))) >>= fun k => pure ((k.1.1, k.1.2.1), opening φ guard k.1 k.2)) (answer F m) (ending w)).chance B :=
  box_eq F _ (fun k => ((k.1.1, k.1.2.1), opening φ guard k.1 k.2)) m w B
theorem hinted_eq (guard m w) (B : Reader F.t) : (hinted F φ guard m w).chance B = (Game.on (fun _ : Bytes => unif Out)
    (sample (coins (Piece.hinted F.dist F.hints)) >>= fun k =>
      pure (((k.1.1, k.1.2.1), k.2.1), opening φ guard k.1 (image k.1.2.1 k.2.2))) (answer F m) (ending w)).chance B :=
  box_eq F (Piece.hinted F.dist F.hints) (fun k => (((k.1.1, k.1.2.1), k.2.1), opening φ guard k.1 (image k.1.2.1 k.2.2))) m w B
theorem leaves_fixed {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
theorem leaves_any {Z α β : Type} {V : Z → Type} {P : β → Prop} (p : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := leaves_bind (leaves_true p) fun a _ => h a
theorem lost_stays (m : Mode) (x : Call F.t) (s : State) (h : s.lost) : Leaves (fun r => r.2.lost = true) (answer F m x s) := by
  cases x with
  | f y => exact leaves_map _ fun _ => h
  | deal rest => simp only [answer]; split_ifs <;> exact h
  | draw a =>
    simp only [answer]; split
    · rw [if_neg fun c => c.1 h]; exact h
    · exact h
  | peek n i =>
    simp only [answer]; split
    · split_ifs <;> exact h
    · exact h
theorem lost_ends (g : Bytes → Out) (w : Win) (o : Bytes × Bytes) (s : State) (h : s.lost) : fixed g (ending w o s) true = 0 := by
  unfold ending
  cases s.dealt with
  | none => simp [fixed_pure]
  | some d => simp [fixed_map, h, PMF.map_apply]
def AtMu (mu : Dig) (k : Option Kept) : Prop := ∀ y ∈ k, ∀ p ∈ y.pick, p.point.take 64 = mu.bytes
theorem atMu {mu : Dig} {k : Kept} (h : ∀ p ∈ k.pick, p.point.take 64 = mu.bytes) : AtMu mu (some k) :=
  fun _ e => Option.some.inj e ▸ h
theorem leaves_if {Z α : Type} {V : Z → Type} {P : α → Prop} {c : Prop} {_ : Decidable c} {p p' : Prog Z V α} (h : Leaves P p)
    (h' : Leaves P p') : Leaves P (if c then p else p') := by split_ifs <;> assumption
theorem leaves_pure {Z α : Type} {V : Z → Type} {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Z V α) := h
theorem again_mu (A g star key) (a : Try F.t) (how n s) : Leaves (AtMu a.mu) (again F A g star key a how n s) := by
  induction n generalizing s with
  | zero => intro y hy; cases hy
  | succ n ih =>
    refine leaves_any _ fun J => leaves_any _ fun c => leaves_any _ fun Z => leaves_any _ fun v => leaves_any _ fun cs => ?_
    generalize Try.cells F A a _ = C
    generalize choose F.hidden key C cs = o
    refine leaves_if ?_ (ih _)
    refine leaves_pure ?_
    refine atMu fun p e => ?_
    obtain rfl := Option.some.inj e
    exact take_points ..
theorem attempt_mu (A g star key) (a : Try F.t) (m ok s) : Leaves (AtMu a.mu) (attempt F A g star key a m ok s) := by
  refine leaves_any _ fun w => leaves_any _ fun v => leaves_any _ fun cs => ?_
  have here (p : Pick) (h : p ∈ (choose F.hidden key (a.cells F A w) cs).map (pickAt a.mu (a.cells F A w) v.1 cs)) :
      p.point.take 64 = a.mu.bytes := by
    obtain ⟨j, -, rfl⟩ := Option.mem_map.1 h; exact take_points ..
  dsimp only
  generalize Option.map _ (choose F.hidden key _ cs) = p at here ⊢
  cases p <;> cases ok <;> cases m <;>
    first | exact leaves_pure (atMu here) | exact again_mu .. | exact leaves_map _ fun Z => atMu here
def Marked (s : State) : Prop := ∀ b ∈ s.atts, ∀ p ∈ b.pick, p.point.take 64 = b.mu.bytes
theorem marked_stays (m : Mode) (x : Call F.t) (s : State) (h : Marked s) : Leaves (fun r => Marked r.2) (answer F m x s) := by
  cases x with
  | f y => exact leaves_map _ fun _ => h
  | deal rest => simp only [answer]; split_ifs <;> exact h
  | draw a =>
    simp only [answer]; split
    · split_ifs
      · refine leaves_any _ fun c => leaves_bind (attempt_mu F _ _ _ _ a m _ _) fun k hk => ?_
        cases k with
        | none => exact h
        | some k =>
          intro b hb
          rcases List.mem_append.1 hb with hb | hb
          · exact h b hb
          · obtain rfl := List.mem_singleton.1 hb; exact hk k rfl
      · exact h
    · exact h
  | peek n i =>
    simp only [answer]; split
    next b e =>
      split_ifs
      all_goals first | exact h | skip
      all_goals
        intro b' hb
        rcases List.mem_or_eq_of_mem_set hb with hb | rfl
        · exact h b' hb
        · exact h b (List.mem_of_getElem? e)
    · exact h
end Mix
theorem unguard (F : Frame) (φ : Figures) (m w) (B : Reader F.t) : (hinted F φ true m w).chance B ≤ (hinted F φ false m w).chance B := by
  rw [hinted_eq, hinted_eq]
  refine on_lost _ _ _ _ _ _ _ B (·.lost) (fun k => ?_) (fun g x t h => leaves_fixed g (lost_stays F m x t h))
    fun g a t => lost_ends g w a t
  by_cases h : φ.Good k.1.2.1 ∧ φ.Even k.1.2.2 <;> simp [opening, h]
theorem guards : Guards := fun F φ B H m w => by
  refine ⟨?_, ?_, ?_⟩
  · rw [ideal_eq, ideal_eq]
    refine on_lost _ _ _ _ _ _ _ B (·.lost) (fun k => ?_) (fun g x t h => leaves_fixed g (lost_stays F m x t h))
      fun g a t => lost_ends g w a t
    by_cases h : φ.Good k.1.2.1 ∧ φ.Even k.1.2.2 <;> simp [opening, h]
  · rw [ideal_eq, ideal_eq, add_assoc]
    refine on_differ _ _ _ _ _ _ _ B (fun k => ¬ (φ.Good k.1.2.1 ∧ φ.Even k.1.2.2)) _ (fun k h => ?_)
      (rare H.1 _ _ fun x k hk e => ?_) (add_nonneg H.1.signs.1 H.1.signs.2.1)
    · simp only [opening, h, decide_false, Bool.and_false]
    · obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk; exact e
  · rw [ideal_eq, ideal_eq]
    refine on_le _ (fun _ s t => s = t ∧ Marked s) (fun g f f' h => ?_) ?_ ?_ B
    · simp only [fixed_draw, avg_bind', fixed_pure, avg_pure]
      exact avg_mono _ fun k => h _ _ _ ⟨rfl, fun b hb => nomatch hb⟩
    · rintro g x s _ f f' ⟨rfl, h⟩ e
      exact avg_le_avg fun r hr => e _ _ _ ⟨rfl, leaves_fixed g (marked_stays F m x s h) r hr⟩
    · rintro g a s _ ⟨rfl, h⟩
      unfold ending
      cases s.dealt with
      | none => exact le_rfl
      | some d =>
        simp only [Option.elim, fixed_map, map_true]
        refine avg_mono _ fun r => ?_
        by_cases c : ¬ s.lost ∧ ∃ x ∈ r, Wins (.claim true) s x
        · obtain ⟨l, x, hx, c⟩ := c
          have : ¬ s.lost ∧ ∃ x ∈ r, Wins .unset s x := ⟨l, x, hx, fun b hb _ p hp e => c b hb (e ▸ h b hb p hp)⟩
          rw [decide_eq_true this]; unfold indB; split_ifs <;> simp_all
        · rw [decide_eq_false c]; simp [indB]
end Rime.Estimates.Rest.Core
