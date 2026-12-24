import Flurry.Proof.EndOpen
import Common.MLDSA
import Common.Basic
import Common.Prog
import Common.Dist
import Common.Tools.Mean
import Common.Oracle
/-! # The last step: a run keeps the invariant -/
noncomputable section
open Common
namespace Flurry.Ending
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {φ : Type} {g : Fn G} {rho : Rho} {A : Mat} {n₀ : ℕ} {t : Vec 6 Fq} {make : Maker} {I : Mem G → Prop}

/-- The maker aims the key with the number n₀ at t, if the limit on opened offers lets that number come. -/
def Aims (G : Setting) (n₀ : ℕ) (t : Vec 6 Fq) (make : Maker) : Prop :=
  n₀ < G.U → ∀ rest s, make n₀ rest s = pure (t - rest)
theorem aims_target : Aims G n₀ t (target A t n₀) := fun _ _ _ => by simp only [target, if_true]
theorem aims_none : Aims G G.U t make := fun h => absurd h (lt_irrefl _)
/-- The invariant of a run: the lasting property of the public state, and Held. -/
def Inv (g : Fn G) (rho : Rho) (A : Mat) (n₀ : ℕ) (t : Vec 6 Fq) (I : Mem G → Prop) (s : Mem G × Kept G) : Prop :=
  I s.1 ∧ Held g rho A n₀ t s.1 s.2
theorem inv_start (hI : Lasting I) : Inv g rho A n₀ t I (.empty, .empty) := by
  refine ⟨hI.start, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨fun _ => ⟨0, [], [], ∅, 0, 0⟩, ?_, fun _ h => (h rfl).elim⟩, ?_⟩ <;> simp [Mem.empty, Kept.empty]
theorem held_open (hm : Aims G n₀ t make) {m m' : Mem G} {K : Kept G} {k} (h : Held g rho A n₀ t m K) (o : Opens m m' k)
    (hU : m.opened.length < G.U) (n sp) : ∀ K' ∈ (openLaw g A make m n k K sp).support, Held g rho A n₀ t m' K' := by
  intro K' hK
  obtain ⟨s, -, hK⟩ := (PMF.mem_support_bind_iff _ _ _).1 hK
  split at hK
  · rename_i hF
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hK
    refine h.planted o hF n sp s fun c => ?_
    rw [c, hm (c ▸ h.count.trans_lt hU)] at hv
    exact of_pure hv
  · rename_i hF
    obtain rfl := of_pure hK
    exact h.shown o hF ..
theorem inv_step (hI : Lasting I) (hm : Aims G n₀ t make) (x : Call G) {s} (hs : Inv g rho A n₀ t I s) :
    ∀ r ∈ (atFixed g (code A make) rho A x s).support, Inv g rho A n₀ t I r.2 := by
  obtain ⟨m, K⟩ := s
  obtain ⟨i, h⟩ := hs
  refine fun r hr => ⟨fx_leaves g (hI.step _ _ _ (sim A (solo make)) rho A x (m, K) i) r hr, ?_⟩
  by_cases hx : hard x
  swap
  · have c := soft_step x hx (m, K) r hr
    exact h.soft c.1 c.2
  cases x with
  | finish κ sp sum => exact held_finish h (hI.inv m i) κ sp sum r hr
  | reveal κ τ salt S L sum msg => exact held_reveal h (hI.inv m i) κ τ salt S L sum msg r hr
  | «open» n e sum =>
    obtain ⟨K', c, law⟩ | ⟨k, m', K', o, c, hU, law⟩ := open_cases g rho A (hI.inv m i) K n e sum
    · rw [law make] at hr
      obtain rfl := of_pure hr
      exact h.mild c.mild
    · rw [law make] at hr
      obtain ⟨sp, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨K'', hK, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact held_open hm (h.mild c.mild) o hU n sp K'' hK
  | _ => simp [hard] at hx
/-- Two last values that the invariant orders give ordered runs. -/
theorem worth_kept (hI : Lasting I) (hm : Aims G n₀ t make) {fin fin' : φ → Mem G × Kept G → ℝ≥0∞}
    (last : ∀ f s, Inv g rho A n₀ t I s → fin f s ≤ fin' f s) (p : Prog (Call G) Call.Reply φ) :
    worth (atFixed g (code A make) rho A) fin p (.empty, .empty) ≤
      worth (atFixed g (code A make) rho A) fin' p (.empty, .empty) := by
  have : ∀ s, Inv g rho A n₀ t I s → worth (atFixed g (code A make) rho A) fin p s ≤
      worth (atFixed g (code A make) rho A) fin' p s := by
    induction p with
    | ret f => intro s hs; simpa using last f s hs
    | draw p k ih => intro s hs; rw [worth_draw, worth_draw]; exact mean_mono p fun b _ => ih b s hs
    | ask x k ih => intro s hs; rw [worth_ask, worth_ask]; exact mean_mono _ fun r hr => ih r.1 r.2 (inv_step hI hm x hs r hr)
  exact this _ (inv_start hI)
end Flurry.Ending
