import MoulinMajority.Proof.AllKeys.DitherFill
import MoulinMajority.Proof.Reduction.DitherStep
open MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.Dither
open Classical Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain.Dither (Kernel fillT fillL keys keys_fill length_keys)
open scoped ENNReal

variable (C : Caps) (m : Moulin.Proof.Class → Chain.Mode) (g : Bytes → Out)
def run (x : Ask) (σ : Store) : PMF (x.Reply × Store) := fixed g (reply C m x σ)
theorem run_f (y σ) : run C m g (.f y) σ = PMF.pure ((σ.2 y).getD (g y), σ) := by
  simp only [run, reply, Chain.read]
  cases σ.2 y <;> rfl
theorem run_none {σ : Store} {i : ℕ} (h : σ.1[i]? = none) (u) : run C m g (.use i u) σ = PMF.pure (none, σ) := by
  simp only [run, reply, h]; rfl
theorem run_use {σ : Store} {i : ℕ} {k : Kept} (h : σ.1[i]? = some k) (u) : run C m g (.use i u) σ =
    (Dither.ans (code (share C σ.1 i) (m k.cls) k.s k.cls.row k.pk k.T) g u (k.tries, σ.2)).map
      fun o => (o.1, σ.1.set i { k with tries := o.2.1 }, o.2.2) := by
  obtain ⟨l, set⟩ := σ
  have e : l.set i k = l := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact List.set_getElem_self hi
  simp only [run, reply, h, Dither.ans, Shared.Games.Lifted.fixed_map', PMF.map_comp]
  congr 1
  funext o; cases o <;> simp [e]

theorem ending_clear (o : Box.Output) (l : List Kept) (set : Chain.Cover) :
    ending o (l, set) = ending o (l.map clear, set) := by
  have mus : musOf ((l.map clear).map Kept.tries) = musOf (l.map Kept.tries) := by
    simp [musOf, clear, List.flatMap_map, comp_def]
  have gs : (∃ g ∈ o.guesses, ∃ k ∈ (l.map clear)[g.1]?, Finds k.A k.T g.2) ↔
      ∃ g ∈ o.guesses, ∃ k ∈ l[g.1]?, Finds k.A k.T g.2 := by
    constructor
    · rintro ⟨g, hg, k, hk, f⟩
      rw [List.getElem?_map] at hk
      obtain ⟨a, ha, rfl⟩ := Option.mem_map.1 hk
      exact ⟨g, hg, a, ha, f⟩
    · rintro ⟨g, hg, k, hk, f⟩
      exact ⟨g, hg, clear k, by rw [List.getElem?_map]; exact Option.mem_map_of_mem _ hk, f⟩
  unfold ending
  simp only [gs, mus]
  rcases o.forgery with _ | ⟨i, msg, sig⟩
  · rfl
  · simp only [List.getElem?_map]
    cases l[i]? <;> rfl
end MoulinMajority.AllKeys.Dither
