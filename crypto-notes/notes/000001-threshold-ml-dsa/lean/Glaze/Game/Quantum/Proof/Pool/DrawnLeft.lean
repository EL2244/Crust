import Glaze.Game.Quantum.Proof.Pool.DrawnDesk
import Glaze.Game.Quantum.Proof.Pool.Measured
/-! # Seeds are drawn: level four is the box that keeps its values -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Redrawn
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot lift)
open Finset hiding image
open Hybrid (PadOp Rest Paid)
open Common.Hop (Redraw.Call Redraw.Call.Reply Redraw.write)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qr : ℕ} (ν : (z : Z) → PMF (V z))

theorem inBox_set (new) (p : PMF (List (Spot Γ) × B32)) (s : Held V Γ) : inBox ν new Qr (.inl (.set p)) s =
    if s.2.1.1 < 2 * Qr ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 256) then p.bind fun z => (Common.unif (Fin z.1.length → Dig)).map fun y =>
      (some z, s.1, (s.2.1.1 + 1, if new then Redraw.write s.2.1.2 z.1 y else s.2.1.2), s.2.2) else .pure (none, s) := by
  simp only [inBox, boxed, redrawing]
  split_ifs <;> simp only [lawWith, PMF.map_bind, PMF.pure_map] <;> rfl
theorem extract_route (t) : up (Γ := Γ) (route (Γ := Γ) (V := V)) (.extract t) = call (R := Call.Reply Dig (Boxed V)) (.extract t) := rfl
abbrev before (Qr : ℕ) : Hosts (Ground (Γ := Γ) V) (Boxed (Γ := Γ) V) := .plain (ro (laws ν)) (inBox ν false Qr)
/-- Equal bureaus, and a box with no written value. -/
def Kept (_ : ℝ≥0∞) (_ : ℕ) (w : Scene Γ) (a : Bureau Γ × Tab (Ground (Γ := Γ) V)) (a' : (Bureau Γ × Set (Spot Γ)) × Held V Γ) : Prop :=
  (a.1 = a'.1.1 ∧ Knows w a.1) ∧ a'.2.2.1.2 = (fun _ => none) ∧ Tabs a'.2 a.2
theorem call_kept (K : Prop) (x : Floor Γ Z) (e t s) (j : K ∧ s.2.1.2 = (fun _ => none) ∧ Tabs s t) :
    (before ν Qr).Sim (fun _ a b => a.1 = b.1 ∧ K ∧ b.2.2.1.2 = (fun _ => none) ∧ Tabs b.2 a.2) e (lift (call x) : On Γ _ _) t (lift (route x)) s := by
  obtain ⟨γ, μ, f, τ, a, b, c⟩ := law_route ν false Qr x j.2.2
  rw [j.2.1, patch_none] at b
  exact sim_lift b a fun y _ => ⟨rfl, j.1, (c y).1 ▸ j.2.1, (c y).2⟩
theorem hold_kept (k id S cms) (s : Bureau Γ × Set (Spot Γ)) (e t t') : (before ν Qr).Sim (fun _ r r' => ∃ f, Took s.1.made (entries k id S cms) s.1.found f ∧
    r = (took s.1 (entries k id S cms) f, t) ∧ r' = ((took s.1 (entries k id S cms) f, s.2), t')) e ((desk C 4).hold k id S cms s.1) t
      ((boxDesk C).hold k id S cms s) t' := by
  simp only [desk, boxDesk, hold_eq (show 3 ≤ 4 by omega), via_map, finds_via extract_route, Functor.map_map]
  exact .map ((sim_finds _ _ _ _ _ _).mono fun _ _ _ u => ⟨_, u.2.1, by rw [u.2.2.2.1], by rw [u.2.2.2.2, u.1]⟩)
theorem opening_kept {k id i p e n m w w' b t s t'} (o : w.Opens Qr w' k id i p) (j : Kept e n w (b, t) (s, t'))
    (held : ∀ k', ∀ l ∈ p.set, Seeds.Held b.toLists (kind k', id, l) (p.cms k' l)) :
    (before ν Qr).Sim (fun e r r' => r.1.1 = r'.1.1 ∧ Kept e m w' (r.1.2, r.2) (r'.1.2, r'.2)) e ((desk C 4).opening k w' id i b) t
      ((boxDesk C).opening k w' id i s) t' := by
  obtain ⟨⟨rfl, u⟩, j⟩ : (b = s.1 ∧ _) ∧ _ := j
  have low : (desk (V := V) C 4).opening k w' id i s.1 = .draw (Common.unif B32) fun r => pure (r, showing 4 s.1 (kind k, id, i) r) := by
    simp only [desk, show_eq (show 2 ≤ 4 by omega) (u.salts _ o.fresh), Measure.settle_low (show 4 < 5 by omega)]; rfl
  have e₀ := inBox_set (Qr := Qr) ν false ((Common.unif B32).map fun r => (listing k w' id i s r, r)) t'
  rw [low]
  simp only [Bool.false_eq_true, if_false] at e₀
  split_ifs at e₀ with c
  · refine .both (.draw _ _) (.call (μ := Common.unif B32) (r := fun r => some (listing k w' id i s r, r))
      (s := fun _ => (t'.1, (t'.2.1.1 + 1, t'.2.1.2), t'.2.2)) (e₀.trans ?_) _) fun r _ => .pure ⟨rfl, ⟨rfl, u.opening o held r⟩, j.1, ⟨j.2.1, j.2.2⟩⟩
    rw [PMF.bind_map]
    exact congrArg _ (funext fun r => PMF.map_const ..)
  · refine .sure_right e₀ ?_
    rw [show_eq (show 2 ≤ 4 by omega) (u.salts _ o.fresh)]
    exact .draw fun r _ => .pure ⟨rfl, ⟨rfl, u.opening o held r⟩, j⟩
theorem match_kept : Match Qr (before ν Qr) (desk C 4) (boxDesk C) Kept := by
  have twin {α : Type} {f : Work V Γ α} (u : Slot (fun _ => true) 1 f) (K : Prop) {e t s} (j : K ∧ s.2.1.2 = (fun _ => none) ∧ Tabs s t) :
      (before ν Qr).Twins (fun _ t s => K ∧ s.2.1.2 = (fun _ => none) ∧ Tabs s t) e f t (f.via (up route)) s := by
    have := twins_up (H := before ν Qr) (J := fun _ t s => K ∧ s.2.1.2 = (fun _ => none) ∧ Tabs s t) (call_kept ν K) u (e := e) j
    rwa [via_up_call] at this
  refine ⟨fun _ _ _ _ _ _ j _ => j, fun z e n w b t s t' j => ?_, fun _ _ _ _ _ _ _ _ j => twin (slot_ground _) _ j,
    fun _ _ _ _ _ _ _ _ j => twin (slot_session _) _ j, fun _ _ _ _ _ _ _ _ j => twin (slot_ground _) _ j, fun x e n w b t s t' a j => ?_,
    fun id i p e n w w' b t s t' o j => ?_, fun id i p e n w w' b t s t' o j => opening_kept ν o j (j.1.2.late o), fun id S cms e n w b t s t' j => ?_⟩
  · obtain rfl : b = s.1 := j.1.1
    exact twin (slot_read ..) _ j
  · obtain rfl : b = s.1 := j.1.1
    have := sim_up (H := before ν Qr) (J := fun _ t s => True ∧ s.2.1.2 = (fun _ => none) ∧ Tabs s t) (call_kept ν True)
      (ends_serve (V := V) (C := C) (show 2 ≤ 4 by omega) a j.1.2) (e := e) ⟨trivial, j.2⟩
    rw [via_up_call] at this
    exact .map_right (this.mono fun _ _ _ u => ⟨congrArg Prod.fst u.1, ⟨congrArg Prod.snd u.1, u.2.1.1⟩, u.2.2.2⟩)
  · obtain rfl : b = s.1 := j.1.1
    refine (hold_kept ν 0 id _ _ s e t t').bind ?_
    rintro e _ _ _ _ ⟨f, u, ⟨⟩, ⟨⟩⟩
    refine (hold_kept ν 1 id _ _ (_, s.2) e t t').bind ?_
    rintro e _ _ _ _ ⟨f', u', ⟨⟩, ⟨⟩⟩
    exact opening_kept (n := 0) ν o ⟨⟨rfl, (j.1.2.took u).took u'⟩, j.2⟩ (held_accept u u')
  · obtain rfl : b = s.1 := j.1.1
    refine (hold_kept ν 2 id S cms s e t t').mono ?_
    rintro e _ _ ⟨f, u, rfl, rfl⟩
    exact ⟨⟨rfl, j.1.2.took u⟩, j.2⟩

end Glaze.Game.Quantum.Pool.Seeds.Redrawn
