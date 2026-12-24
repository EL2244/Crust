import Common.Hops.Proof.Eval
import Common.Hops.Proof.On
import Graupel.Proof.Oracle.Lifted.PadGamePFix
import Graupel.Proof.UpPadSpec
import Graupel.Proof.UpTool
open Common.Hop Common.PadGame
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Common
open Common.Hop (val)
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Engine Top Caps)
open scoped ENNReal
variable {I I' Q Q' Z Z' α α' Y : Type} {V : Q → Type} {V' : Q' → Type} {W : Z → Type} {W' : Z' → Type}

def Part.flat {Γ : Game I V α} {ν : (z : Z) → PMF (W z)} (P : Part Γ ν) (A : I → Prog Q V α) : Prog Z W Bool :=
  (Γ.play A).via fun z => P.m z <$> call (P.e z)
theorem Part.lazy_flat {Γ : Game I V α} {ν : (z : Z) → PMF (W z)} (P : Part Γ ν) (A) :
    lazy ν (P.flat A) (fun _ => none) true = .ofReal (Γ.chance A) := by
  rw [ofReal_chance, flat, Moment.tables.1 _ _ _ _ _ _ _ P.e P.m _ P.inj P.law]
theorem Part.fixed_flat {Γ : Game I V α} {ν : (z : Z) → PMF (W z)} (P : Part Γ ν) (A g) :
    fixed g (P.flat A) true = (Γ.fix (P.pull g)).worth A := (congrArg (· true) (fixed_via ..)).trans (worth_on ..).symm
theorem compare_two [∀ z, Countable (W z)] [∀ z, Countable (W' z)] {ν : (z : Z) → PMF (W z)} {ν' : (z : Z') → PMF (W' z)}
    {Γ : Game I V α} {Γ' : Game I' V' α'} (P : Part Γ (laws ν ν')) (P' : Part Γ' (laws ν ν')) (A A')
    (m m' : ((z : Z) → W z) → Prog Z' W' Bool) (h₁ : ∀ g g', (Γ.fix (P.pull (both' g g'))).worth A ≤ fixed g' (m g) true)
    (h₂ : ∀ g, lazy ν' (m g) (fun _ => none) true ≤ lazy ν' (m' g) (fun _ => none) true)
    (h₃ : ∀ g g', fixed g' (m' g) true ≤ (Γ'.fix (P'.pull (both' g g'))).worth A') : Γ.chance A ≤ Γ'.chance A' := by
  have le {Z : Type} {W : Z → Type} [∀ z, Countable (W z)] (ν : (z : Z) → PMF (W z)) {p p' : Prog Z W Bool}
      (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by simpa using (h g).trans le_self_add
  have e (p : Prog (Z ⊕ Z') (Two W W') Bool) : lazy (laws ν ν') p (fun _ => none) = _ :=
    (congrArg (lazy · p _) (funext fun c => by cases c <;> rfl)).trans (lazy_two' ν ν' p)
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..), ← P.lazy_flat, ← P'.lazy_flat, e, e]
  refine le ν fun g => ?_
  rw [fixed_keeps', fixed_keeps']
  exact (le ν' fun g' => by rw [fixed_plug', P.fixed_flat]; exact h₁ g g').trans ((h₂ g).trans
    (le ν' fun g' => by rw [fixed_plug', P'.fixed_flat]; exact h₃ g g'))

namespace Held
variable {E : Engine} {S : Setup E}
theorem total_congr {draw : (c : Draws) → Prog Q V c.Ans} {x : Moment} {k n} {v v' : Party → Fin n → ZQ}
    (h : ∀ j ∈ x.set \ S.bad, v j = v' j) : total S draw x k v = total S draw x k v' := by
  unfold total; simp only [fun a => h (S.hon x.set a) (orderEmbOfFin_mem ..)]
end Held
end Graupel.Proof.Up
