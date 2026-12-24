import TableFilling.Energy
import TableFilling.WideEnergy
/-! Fill and its games depend only on the accepted transcripts. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

variable {F : Fmt} {A : Type} [Fintype A] (u : Run F A) {V : Iop F} (out : A → F.Prf) (P : Par)
  {e : Fin F.r → ℝ} (hV : V.Hyp e)

/-- The supply of accepted transcripts, on the prover's own space. -/
def Run.narrow (j : ℕ) (s : F.St) : Supply (Sp F A) (Sp F A) F.Tr F.Pos F.Path where
  J := 1
  V τ := on out (· = τ)
  s := {τ | u.acc V τ ∧ view j (it τ) = s.2 ∧ ∀ i < j, ∀ p ∈ opens V i τ, s.1 i p ≠ none}
  pl := F.pl j
  opens := opens V j
  val τ := op τ j
  con _ := le_rfl
  orth := pj_orth fun _ _ _ x y => x.symm.trans y
  sub := (u.supply out hV j s).sub
def Run.fin0 (j : ℕ) (s : F.St) : FillIn (Sp F A) (Sp F A) F.Tr F.Pos F.Path F.Str F.Dg :=
  { S := u.narrow out hV j s, ch := chains j s.2.2.1, H := u.H V out P j, ν := P.ν F j, ζ := P.ζ j, N := #(F.pl j),
    N' := F.t j, J := P.J j, n := P.n j, C := P.C j }
theorem Run.flag_iso (V : Iop F) : (u.flag V out)† ∘ₗ u.flag V out = 1 := gram_eq Proj.one fun x => by
  rw [Run.flag, col_norm, Fintype.sum_bool, Module.End.one_apply, ← (pj_proj fun b => u.acc V (tr out b)).pyth x]
  congr 3
  · ext b; by_cases a : u.acc V (tr out b) <;> simp [on, pj_ap, a]
  · ext b; by_cases a : u.acc V (tr out b) <;> simp [on, pj_ap, a]
theorem Run.wide (j : ℕ) (s : F.St) : (u.narrow out hV j s).Wide (u.supply out hV j s) (u.flag V out) where
  iso := u.flag_iso out V
  J := rfl
  pl := rfl
  opens := rfl
  val := rfl
  sub ω m := mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2.2⟩
  V ω m y := by
    have k : ω ∈ (u.narrow out hV j s).s ↔ u.acc V ω := ⟨fun a => (mem_filter.1 a).2.1, fun a =>
      mem_filter.2 ⟨mem_univ _, a, (mem_filter.1 m).2⟩⟩
    simp only [k]
    ext c b
    by_cases a : u.acc V ω <;> by_cases e : tr out b = ω <;> cases c <;>
      simp [Run.supply, Run.narrow, Run.flag, on, pj_ap, a, e]
theorem Run.gfill_eq (j : ℕ) (s : F.St) : (u.fin out P hV j s).gfill = (u.fin0 out P hV j s).gfill :=
  (u.wide out hV j s).gfillX _ _ _ _
theorem Run.ggame_eq {j : ℕ} {s : F.St} (o : (u.fin0 out P hV j s).GOk (fun _ => u.h) F.k) (i l : ℕ) :
    Game.Valid u.h ((u.fin out P hV j s).ggame i l) ∧
      ∀ x, Game.diff ((u.fin out P hV j s).ggame i l) x = Game.diff ((u.fin0 out P hV j s).ggame i l) x :=
  (u.wide out hV j s).ggameX o.pos o.par.ν0 o.le o.chains o.par.small.1 (dp := dpStd (P.n j) (P.C j))
    (fun μ tb y hμ => ((u.narrow out hV j s).gdeph o.pos o.par.ν0 o.le (dpStd_ok o.par.two _)
      (by positivity) o.par.res hμ tb).wt_le y) l i _ (fun _ => none) o.par.small.2

end TableFilling
