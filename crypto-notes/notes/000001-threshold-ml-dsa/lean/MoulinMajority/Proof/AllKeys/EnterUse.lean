import MoulinMajority.Proof.AllKeys.EnterStep
import MoulinMajority.Proof.Reduction.OneMid
open MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Good)
open Common (Game Layer Nothing)
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.OneKey (spot spotted Cells fixed_sample' avg_le_maps fixed_below_ask fixed_via')
open scoped ENNReal
variable (C : Caps)

section
variable {l : List KeyState} {js : List ℕ} {ks : List Kept} (h : Fits l (l.map untried) js false ks fun _ => none)
  {i : ℕ} {kk : Kept} (hkk : ks[i]? = some kk) {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out) (r : Row) (s : Pair)
  (pk : PK)
include h hkk
theorem use_pooled (u : IdealSigner.Use) (room : Room C (l.map KeyState.tries) u) :
    use (share C ks i) H r s pk u kk.tries = use C H r s pk u kk.tries := by
  have hb := h.sum_eq (fun t => t.blocks.length) rfl
  have ho := h.sum_eq (fun t => t.mus.length) rfl
  have eb := sum_erase' (fun k : Kept => k.tries.blocks.length) hkk
  have eo := sum_erase' (fun k : Kept => k.tries.mus.length) hkk
  cases u with
  | block no a =>
    have : ((l.map KeyState.tries).map (·.blocks.length)).sum < C.blocks := room
    rw [List.map_map] at this
    have c : kk.tries.blocks.length < (share C ks i).blocks ↔ kk.tries.blocks.length < C.blocks := by
      simp only [share]; constructor <;> intro <;> simp only [Function.comp_def] at this <;> omega
    simp only [use, c]
  | commit no j m W =>
    have : ((l.map KeyState.tries).map (·.mus.length)).sum < C.opens := room
    rw [List.map_map] at this
    have c : kk.tries.mus.length < (share C ks i).opens ↔ kk.tries.mus.length < C.opens := by
      simp only [share]; constructor <;> intro <;> simp only [Function.comp_def] at this <;> omega
    simp only [use, c]
  | test no j c => rfl
  | release no j => rfl
theorem use_pooled_shut (u : IdealSigner.Use) (room : ¬ Room C (l.map KeyState.tries) u) :
    use (share C ks i) H r s pk u kk.tries = pure none := by
  have hb := h.sum_eq (fun t => t.blocks.length) rfl
  have ho := h.sum_eq (fun t => t.mus.length) rfl
  have eb := sum_erase' (fun k : Kept => k.tries.blocks.length) hkk
  have eo := sum_erase' (fun k : Kept => k.tries.mus.length) hkk
  cases u with
  | block no a =>
    have : ¬ ((l.map KeyState.tries).map (·.blocks.length)).sum < C.blocks := room
    rw [List.map_map] at this
    refine use_shut_block _ H r s pk _ no a ?_
    simp only [share]; simp only [Function.comp_def] at this; omega
  | commit no j m W =>
    have : ¬ ((l.map KeyState.tries).map (·.mus.length)).sum < C.opens := room
    rw [List.map_map] at this
    refine use_shut_next1 _ H r s pk _ no j m W ?_
    simp only [share]; simp only [Function.comp_def] at this; omega
  | test no j c => exact (room trivial).elim
  | release no j => exact (room trivial).elim
end

theorem read_none : Chain.read (fun _ => none) = (call : Bytes → P Out) := rfl

theorem step_use (g : (z : Ora ⊕ Bytes) → Cells z) (κ : ℕ) (u : IdealSigner.Use) (l : List KeyState)
    (t : (toKeys C).σ × Store) (h : Rel l t) : StepLe C g (.under κ (.use u)) l t := by
  intro F F' _ hF
  obtain ⟨⟨l', js, bad⟩, ks, cov⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ := rel_form h
  have hf : Fits l (l.map untried) js false ks fun _ => none := h
  have box : boxHost C (.under κ (.use u)) l = if Room C (l.map KeyState.tries) u then
      IdealSigner.answer C (step C) (.under κ (.use u)) l else pure (none, l) := rfl
  have host : hostR C (.under κ (.use u)) ((l.map untried, js, false), ks, fun _ => none) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((if κ ∈ js then Prog.ask (.inl (Ask.use (js.idxOf κ) u))
        (fun v => Prog.ret (v, (l.map untried, js, false))) else pure (none, (l.map untried, js, false)) :
          Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) ((Call.under κ (.use u)).Reply × (toKeys C).σ))).serve
        (Hop.under Ora.Ans (reply C fun _ => .real)) (ks, fun _ => none) := rfl
  rw [box, host]
  by_cases m : κ ∈ js
  swap
  · have left : fixed (seen g) (if Room C (l.map KeyState.tries) u then
        IdealSigner.answer C (step C) (.under κ (.use u)) l else pure (none, l)) = PMF.pure (none, l) := by
      split_ifs
      · simp only [IdealSigner.answer]
        rcases e : l[κ]? with _ | k
        · rfl
        · have := (hf.rest κ k e m).1
          simp only [step, this]; rfl
      · rfl
    rw [left, if_neg m, avg_pure]
    exact le_of_le_of_eq (hF _ _ _ h) (avg_pure _ _).symm
  rw [if_pos m]
  obtain ⟨kk, k, hkk, hk, hm⟩ := hf.at_of_mem m
  rw [fixed_map, fixed_below_ask, PMF.map_comp]
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  obtain ⟨kcls, rho, A, s', ktries⟩ := kk
  obtain ⟨rfl, rfl, hl, rfl, good⟩ := hm
  dsimp only at hl
  subst hl
  simp only [reply, hkk, Reduction.code, read_none]
  by_cases room : Room C (l.map KeyState.tries) u
  · rw [if_pos room, use_pooled C hf hkk _ _ _ _ u room]
    simp only [IdealSigner.answer, hk, step]
    have eL : fixed (seen g) (use C (fun y => call (Ora.h y)) cls.row s (Kept.pk ⟨cls, rho, A, s, tries⟩) u tries) =
        fixed (fun y => g (.inr y)) (use C call cls.row s (Kept.pk ⟨cls, rho, A, s, tries⟩) u tries) := by
      rw [← OnBytes.use_via C OneKey.hashX]
      exact fixed_via' (seen g) (fun y => g (.inr y)) (fun _ => rfl) _
    simp only [fixed_map, eL, PMF.map_comp]
    refine avg_le_maps _ _ hF ?_
    rintro (_ | ⟨v, t'⟩) -
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, hf.tries m hk hkk ⟨rfl, rfl, rfl, rfl, good⟩ t'⟩
  · rw [if_neg room, use_pooled_shut C hf hkk _ _ _ _ u room]
    rw [fixed_pure, avg_pure]
    refine le_of_le_of_eq (hF _ _ _ h) ?_
    simp only [fixed_map, fixed_pure, PMF.pure_map, avg_pure]
    rfl
end MoulinMajority.AllKeys
