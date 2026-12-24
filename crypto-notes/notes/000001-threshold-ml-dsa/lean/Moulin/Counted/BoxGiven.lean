import Common.OracleGames.Proof.AlikeLaw
import Cost.Proof.JoinLaw
import Cost.Proof.Table
open Common
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Cost.Val Function
open Cost.Data (code)
open scoped ENNReal
variable {Q α β γ : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {r : Rep α} {c c' : Code} {n m b k K : ℕ}

abbrev Closed' := Prog Empty fun _ => Unit
def noCalls' : Port Empty fun _ => Unit := ⟨fun _ _ => False, fun _ _ _ => False, fun _ => 0⟩
abbrev lawOf' (p : Closed' α) : PMF α := fixed (fun _ => ()) p
theorem outer_le_one' (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]; exact ENNReal.tsum_le_tsum fun b => Set.indicator_le_self _ _ b
theorem Sim.couple' {P : α → γ → ℕ → Prop} {p : Closed' α} {m : Run γ} (h : Sim δ noCalls' P p m) : ∀ G : ℕ,
    (∀ a y g, P a y g → g ≤ G) → ∃ C : PMF (α × γ),
      (∀ s, (lawOf' p).toOuterMeasure s ≤ (C.map Prod.fst).toOuterMeasure s + δ * G) ∧ Alike m (.draw (C.map Prod.snd) .ret) ∧
      ∀ z ∈ C.support, ∃ g, P z.1 z.2 g := by
  induction h with
  | @ret P a y h =>
    refine fun G _ => ⟨.pure (a, y), fun s => by rw [PMF.pure_map]; exact le_self_add, ?_, fun z hz => ?_⟩
    · rw [PMF.pure_map]; exact (Alike.sure y _).symm
    · obtain rfl : z = (a, y) := by simpa using hz
      exact ⟨0, h⟩
  | ask hc => exact hc.elim
  | @draw P β₁ β₂ l k k' C b hC _ ih =>
    intro G hG
    obtain ⟨z₀, hz₀⟩ := C.support_nonempty
    have H := fun z hz => ih z hz (G - b) fun a y g u => Nat.le_sub_of_add_le (hG a y _ u)
    have hb : b ≤ G := by
      obtain ⟨D, -, -, h3⟩ := H z₀ hz₀; obtain ⟨w, hw⟩ := D.support_nonempty; obtain ⟨g, u⟩ := h3 w hw
      exact (Nat.le_add_left b g).trans (hG _ _ _ u)
    choose F hF using H
    let D := fun z => if h : z ∈ C.support then F z h else F z₀ hz₀
    have hD : ∀ z (h : z ∈ C.support), D z = F z h := fun z h => dif_pos h
    refine ⟨C.bind D, fun s => ?_, ?_, fun w hw => ?_⟩
    · rw [PMF.map_bind, PMF.toOuterMeasure_bind_apply]
      change (l.bind fun x => lawOf' (k x)).toOuterMeasure s ≤ avg C _ + _
      rw [PMF.toOuterMeasure_bind_apply]
      refine (avg_near hC fun x => outer_le_one' _ s).trans ?_
      rw [avg_map, ← Nat.sub_add_cancel hb, Nat.cast_add, mul_add, ← add_assoc]
      exact add_le_add_left ((avg_mono _ fun z hz => hD z hz ▸ (hF z hz).1 s).trans (avg_add _ _ _).le) _
    · rw [PMF.map_bind]
      exact ((Alike.map C Prod.snd fun z hz => (hD z hz ▸ (hF z hz).2.1 :).symm).symm).trans (Alike.split C _ .ret).symm
    · obtain ⟨z, hz, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
      obtain ⟨g, u⟩ := (hF z hz).2.2 w (hD z hz ▸ hw)
      exact ⟨_, u⟩
  | alike h h' _ ih =>
    intro G hG
    obtain ⟨C, h1, h2, h3⟩ := ih G hG
    exact ⟨C, fun s => by rw [lawOf', h.1.fixed_eq]; exact h1 s, h'.trans h2, h3⟩
theorem Ex.stand' {p : Closed' α} {l : PMF α} (h : Ex E δ noCalls' v p r c n)
    (near : ∀ s, l.toOuterMeasure s ≤ (lawOf' p).toOuterMeasure s + δ * K) : Ex E δ J v (Common.sample l) r c (2 * n + K) := by
  obtain ⟨C, h1, h2, h3⟩ := h.out.couple' n fun a y g u => (Nat.le_add_left _ _).trans u.2
  refine ⟨.alike (.refl _) h2 (.draw C (n + K) (fun s => (near s).trans ?_) fun z hz => ?_)⟩
  · rw [Nat.cast_add, mul_add, ← add_assoc]; exact add_le_add_left (h1 s) _
  · obtain ⟨g, u, u'⟩ := h3 z hz
    exact .ret ⟨u, by omega⟩

end Cost
