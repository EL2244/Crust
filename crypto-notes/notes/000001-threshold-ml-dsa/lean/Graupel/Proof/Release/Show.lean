import Graupel.Proof.Release.Plan
import Graupel.Proof.OneMore.EndSplit
import Graupel.Proof.UpTool
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel: layers that show a part of their state, at fixed tables -/
noncomputable section
namespace Graupel.Release
open Classical Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_map)
open scoped ENNReal
variable {I Q α I' Q' α' K Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem showing_on (ν) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (p : σ → K) :
    showing (Game.on ν f h l) p = Game.on ν ((fun y => ((p y.2, y.1), y.2)) <$> f) h l := by
  simp only [showing, Game.on, lower, Hop.via_map]; rfl
/-- The game M at fixed tables, which shows a part of its first state. -/
def shown (M : Up.Fix I R α) (p : M.σ → K) : Up.Fix (K × I) R α := ⟨M.σ, M.first.map fun y => ((p y.2, y.1), y.2), M.host, M.fin⟩
theorem fix_showing (Γ : Game I R α) (p : Γ.σ → K) (g) : Game.fix (showing Γ p) g = shown (Γ.fix g) p :=
  congrArg (Up.Fix.mk _ · _ _) ((congrArg (fixed g) (raise_map ..)).trans (fixed_map ..))
theorem under_showing (M : Up.Fix I' R' α') (L : Layer I R α I' R' α') (p : L.σ → K) (g) :
    M.under (showing L p) g = shown (M.under L g) fun s => p s.1 :=
  congrArg (Up.Fix.mk _ · _ _) (Sign.Once.pmf_ext fun F => (first_under M (showing L p) g F).trans ((congrArg _ (funext fun _ =>
    val_map ..)).trans ((first_under M L g fun y => F ((p y.2.1, y.1), y.2)).symm.trans (Hyb.avg_map ..).symm)))
theorem first_shown (M : Up.Fix I R α) (p : M.σ → K) (F) : avg (shown M p).first F = avg M.first fun y => F ((p y.2, y.1), y.2) :=
  Hyb.avg_map ..
theorem worth_shown (M : Up.Fix I R α) (p : M.σ → K) (A) :
    (shown M p).worth A = avg M.first fun y => val M.host M.fin (A (p y.2, y.1)) y.2 := Hyb.avg_map ..
theorem first_passing (M : Up.Fix I' R' α') (p : M.σ → K) (L : Layer I R α I' R' α') (g) (F) :
    avg ((shown M p).under (passing L K) g).first F = avg M.first fun y =>
      val (Up.beside g M.host) (fun r t => F ((p y.2, r.1), r.2, t)) (L.first y.1) y.2 :=
  (first_under ..).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun _ => val_map ..)))
theorem worth_passing (M : Up.Fix I' R' α') (p : M.σ → K) (L : Layer I R α I' R' α') (g) (A) :
    ((shown M p).under (passing L K) g).worth A = avg M.first fun y => val (Up.beside g M.host)
      (fun r t => val (M.under L g).host (M.under L g).fin (A (p y.2, r.1)) (r.2, t)) (L.first y.1) y.2 := first_passing ..
/-- The oracles of a layer beside those of a game. -/
def sidePart {Γ : Game I' R' α'} {ν : (z : Z) → PMF (V z)} (P : Part Γ ν) (L : Layer I R α I' R' α') :
    Part (L.comp Γ) (laws ν L.ν) :=
  ⟨Sum.elim Sum.inr (Sum.inl ∘ P.e), fun | .inl _ => id | .inr z => P.m z,
    by rintro (a | a) (b | b) h; exacts [congrArg _ (Sum.inr.inj h), (nomatch h), (nomatch h), congrArg _ (P.inj (Sum.inl.inj h))],
    fun | .inl _ => PMF.map_id _ | .inr z => P.law z⟩
theorem side_eq {Γ : Game I' R' α'} {ν : (z : Z) → PMF (V z)} (P : Part Γ ν) (L : Layer I R α I' R' α') (g) :
    Game.fix _ ((sidePart P L).pull g) = (Γ.fix (P.pull fun z => g (.inl z))).under L fun z => g (.inr z) := fix_comp ..
end Graupel.Release
