import Moulin.Proof.Chain.OneKey
import MoulinMajority.Proof.AllKeys.EnterFix
import MoulinMajority.Proof.AllKeys.EnterKeep
open MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Good)
open Common (Game Layer Nothing)
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.OneKey (spot spotted Cells fixed_sample' avg_le_maps key_range)
open scoped ENNReal
variable (C : Caps)

def StepLe (g : (z : Ora ⊕ Bytes) → Cells z) (x : Call) (l : List KeyState) (t : (toKeys C).σ × Store) : Prop :=
  ∀ (F : x.Reply × List KeyState → ℝ≥0∞) (F' : x.Reply × (toKeys C).σ × Store → ℝ≥0∞), (∀ r, Lost r.2 → F r = 0) →
    (∀ r s t, Rel s t → F (r, s) ≤ F' (r, t)) → avg (fixed (seen g) (boxHost C x l)) F ≤ avg (fixed g (hostR C x t)) F'

theorem rel_form {l : List KeyState} {l' : List KeyState} {js : List ℕ} {bad : Bool} {ks : List Kept} {cov : Cover}
    (h : Rel l ((l', js, bad), ks, cov)) : l' = l.map untried ∧ bad = false ∧ cov = fun _ => none :=
  ⟨h.untried, h.ok, h.cover⟩

theorem step_ora (g : (z : Ora ⊕ Bytes) → Cells z) (z : Ora) (l : List KeyState) (t : (toKeys C).σ × Store) (h : Rel l t) :
    StepLe C g (.ora z) l t := by
  intro F F' _ hF
  obtain ⟨⟨l', js, bad⟩, ks, cov⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ := rel_form h
  have e1 : fixed (seen g) (boxHost C (.ora z) l) = PMF.pure (seen g z, l) := rfl
  have e2 : fixed g (hostR C (.ora z) ((l.map untried, js, false), ks, fun _ => none)) =
      (PMF.pure (seen g z, ((l.map untried, js, false), ks, fun _ => none)) :
        PMF ((Call.ora z).Reply × (toKeys C).σ × Store)) := by
    rcases z with y | rho | ⟨rid, ω⟩ <;> rfl
  rw [e1, e2, avg_pure, avg_pure]; exact hF _ _ _ h

theorem step_key (g : (z : Ora ⊕ Bytes) → Cells z) (cls : Moulin.Proof.Class) (l : List KeyState) (t : (toKeys C).σ × Store)
    (h : Rel l t) : StepLe C g (.key cls) l t := by
  intro F F' _ hF
  obtain ⟨⟨l', js, bad⟩, ks, cov⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ := rel_form h
  have hf : Fits l (l.map untried) js false ks fun _ => none := h
  rw [show boxHost C (.key cls) l = IdealSigner.answer C (step C) (.key cls) l from rfl,
    fixed_host_side C g (.key cls) nofun nofun nofun l js (ks, fun _ => none)]
  refine le_of_eq_of_le (congrArg (avg · F) (PMF.map_id _).symm) (avg_le_maps _ _ hF fun a ha => ⟨rfl, ?_⟩)
  simp only [IdealSigner.answer] at ha
  split_ifs at ha
  · rw [fixed_map, fixed_sample', PMF.mem_support_map_iff] at ha
    obtain ⟨s, hs, rfl⟩ := ha
    exact hf.add cls (key_range s hs)
  · rw [fixed_pure, PMF.mem_support_pure_iff] at ha
    subst ha; exact hf

theorem boxHost_move {κ : ℕ} {y : IdealSigner.Step} (hy : ∀ u, y ≠ .use u) (l : List KeyState) :
    boxHost C (.under κ y) l = IdealSigner.answer C (step C) (.under κ y) l := by
  cases y with
  | use u => exact (hy u rfl).elim
  | _ => rfl
theorem answer_move_mem (G : (z : Ora) → z.Ans) {κ : ℕ} {y : IdealSigner.Step} (hy : y ≠ .publish) (hy' : ∀ u, y ≠ .use u)
    (l : List KeyState) (a : (Call.under κ y).Reply × List KeyState)
    (ha : a ∈ (fixed G (IdealSigner.answer C (step C) (.under κ y) l)).support) :
    a.2 = l ∨ ∃ k runs, l[κ]? = some k ∧ a.2 = l.set κ { k with runs := runs } := by
  simp only [IdealSigner.answer] at ha
  rcases e : l[κ]? with _ | k
  · rw [e] at ha
    rw [fixed_pure, PMF.mem_support_pure_iff] at ha
    exact .inl (by rw [ha])
  · rw [e] at ha
    simp only at ha
    rw [step_runs C hy hy' k, fixed_map, fixed_map, PMF.map_comp, PMF.mem_support_map_iff] at ha
    obtain ⟨_ | r, -, rfl⟩ := ha
    · exact .inl rfl
    · exact .inr ⟨k, r.2.runs, rfl, rfl⟩

theorem step_move (g : (z : Ora ⊕ Bytes) → Cells z) (κ : ℕ) {y : IdealSigner.Step} (hy : y ≠ .publish)
    (hy' : ∀ u, y ≠ .use u) (l : List KeyState) (t : (toKeys C).σ × Store) (h : Rel l t) : StepLe C g (.under κ y) l t := by
  intro F F' _ hF
  obtain ⟨⟨l', js, bad⟩, ks, cov⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ := rel_form h
  have hf : Fits l (l.map untried) js false ks fun _ => none := h
  rw [boxHost_move C hy', fixed_host_side C g (.under κ y) nofun (fun _ _ e => hy' _ (IdealSigner.Call.under.inj e).2)
    (fun _ e => hy (IdealSigner.Call.under.inj e).2) l js (ks, fun _ => none)]
  refine le_of_eq_of_le (congrArg (avg · F) (PMF.map_id _).symm) (avg_le_maps _ _ hF fun a ha => ⟨rfl, ?_⟩)
  rcases answer_move_mem C _ hy hy' l a ha with e | ⟨k, runs, hk, e⟩
  · show Fits a.2 _ _ _ _ _
    rw [e]; exact hf
  · show Fits a.2 _ _ _ _ _
    rw [e]
    exact hf.set hk rfl rfl rfl (fun _ => rfl) (fun m => (hf.rest κ k hk m).1)
      (hf.shown k (List.mem_of_getElem? hk))
end MoulinMajority.AllKeys
