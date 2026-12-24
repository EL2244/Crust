import MoulinUnaided.Proof.Shared.LaxRedrawDefs
import MoulinUnaided.Proof.Shared.RedrawGate
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw.Lax
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {clean : U.σ → U.σ} {takes : Moulin.Engine.Task G → U.σ → Prop}
variable (C : Ctx ρ H U clean takes)
include C
section
variable (v : F.W) (p : Account G) (out : Option Results) (z : Secrets)
theorem enters_refused {y : U.σ} (h : ¬ Redraw.Passes takes p.t out y) :
    enters H U v (entry p out z) y = .pure (none, y) := by
  cases out with
  | none => rfl
  | some o => exact (C.law.fits v _ y).1 fun hf => h ⟨rfl, hf⟩
theorem enters_taken {y : U.σ} (h : Redraw.Passes takes p.t out y) :
    ∀ r ∈ (enters H U v (entry p out z) y).support, r.1.isSome := by
  obtain ⟨o, rfl⟩ := Option.isSome_iff_exists.1 h.1
  exact (C.law.fits v _ y).2 h.2
end
theorem same_passes {z z' : U.σ} (hz : Same clean z z') (t out) :
    Redraw.Passes takes t out z' ↔ Redraw.Passes takes t out z :=
  and_congr_right fun _ => by rw [← (C.law.same z').2, ← (C.law.same z).2, show clean z' = clean z from hz]
variable {w : World G} {c : ℕ} {a : Run G} (h : Reach ρ S (mode (F := F) ρ S π i u false) w)
include h
theorem real_law (ha : AtGate w c a) (v : F.W) (y : U.σ) : lawU H U ((real ρ).pass w c a v) y =
    enters H U v (entry (past ρ (S a.dg.1) w a) (a.kept.bind (·.out)) (hid ρ (S a.dg.1) i u c a)) y :=
  own_law C.law.honest h ha v y
theorem boxed_law {y : U.σ} (ha : AtGate w c a) (v : F.W) : (lawU H U (w.finalCall ρ (S a.dg.1) a v) y).map (wash clean) =
    (given prior ((past ρ (S a.dg.1) w a).Agrees (hid ρ (S a.dg.1) i u c a))).bind fun z =>
      (enters H U v (entry (past ρ (S a.dg.1) w a) (a.kept.bind (·.out)) z) y).map (wash clean) := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  have hz := keeps_self C.ok h ha
  have hh : (honest (past ρ (S a.dg.1) w a).t.old).head? = some (past ρ (S a.dg.1) w a).h := ha.2.1
  obtain ⟨e1, e2⟩ := boxed_eq h ha hk
  rw [hk, Option.bind_some]
  rcases hout : κ.out with _ | o <;> simp only [World.finalCall, hk, hout, lawU_inTop]
  · simp only [entry, enters, Option.map_none, Option.elim_none, PMF.bind_const]; rfl
  rw [e1, e2]
  exact C.law.gate v (past ρ (S a.dg.1) w a) _ o y rfl (past_ok C.ok h ha hk hout) hh rfl hz
theorem tame_boxed (ha : AtGate w c a) (v : F.W) : Tame H U clean (w.finalCall ρ (S a.dg.1) a v) := fun y => by
  simp only [boxed_law C h ha, ← enters_wash C]
theorem gate_law (b : Bool) (hg : AtGate w c a) (hc : c ≠ i) (v : F.W) (z : U.σ) :
    (lawU H U ((mode ρ S π i u b).pass w c a v) z).map (wash clean) =
      (if c < i then given prior ((past ρ (S a.dg.1) w a).Agrees (hid ρ (S a.dg.1) i u c a))
        else .pure (hid ρ (S a.dg.1) i u c a)).bind fun z' =>
        (enters H U v (entry (past ρ (S a.dg.1) w a) (a.kept.bind (·.out)) z') (clean z)).map (wash clean) := by
  show (lawU H U ((if c < i ∨ c = i ∧ b = true then w.finalCall ρ (S a.dg.1) a else (real ρ).pass w c a) v) z).map _ = _
  simp only [← enters_wash C]
  by_cases hl : c < i
  · rw [if_pos (.inl hl), if_pos hl, boxed_law C h hg]
  · rw [if_neg (by omega), if_neg hl, real_law C h hg, PMF.pure_bind]
theorem gate_refused (b : Bool) (hg : AtGate w i a) {z : U.σ}
    (hP : ¬ Redraw.Passes takes a.dg.1 (a.kept.bind (·.out)) z) (v : F.W) :
    (lawU H U ((mode ρ S π i u b).pass w i a v) z).map (wash clean) = .pure (none, clean z) := by
  show (lawU H U ((if i < i ∨ i = i ∧ b = true then w.finalCall ρ (S a.dg.1) a else (real ρ).pass w i a) v) z).map _ = _
  split_ifs
  · rw [boxed_law C h hg]
    simp only [enters_refused C v (past ρ (S a.dg.1) w a) _ _ hP, PMF.bind_const, PMF.pure_map, wash]
  · rw [real_law C h hg, enters_refused C v (past ρ (S a.dg.1) w a) _ _ hP, PMF.pure_map, wash]
end MoulinUnaided.Engine.Shared.Redraw.Lax
