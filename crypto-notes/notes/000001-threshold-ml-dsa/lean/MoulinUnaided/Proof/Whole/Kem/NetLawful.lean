import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Whole.Channels.VaultLazyBase
import MoulinUnaided.Proof.Whole.Kem.NetBase
import MoulinUnaided.Whole.Pairwise.Kem
open Common.ExpandA Common.Hop Moulin.Proof.Box MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Called.Net
open Classical Function Shared.Games Common Shared.Gauss.Tool
open Moulin.Engine
open _root_.Common (Game)
section
variable {Z' β I Q σ α : Type} {R : Q → Type} {G : Setup}
theorem via_each {Q' : Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) {n : ℕ} (p : Fin n → Prog Q R β) :
    (each n p).via h = each n fun i => (p i).via h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, Hop.via_pure, ih]
theorem each_pure {n : ℕ} (a : Fin n → β) : (each n fun i => pure (a i) : Prog Q R _) = pure a := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim ..)
  | succ n ih => simp only [each, ih]; exact congrArg Prog.ret (Fin.cons_self_tail a)
theorem lawful_idle {T : Kinds} {B : Net G T I R} {S : Sight B σ} {Γ Γ' : Below I σ R} {g : Ghost S}
    (h : Lawful Γ 0 g) (init : Γ'.init = Γ.init)
    (each : ∀ x, Γ'.answer x = Γ.answer x ∨ ∀ z, ∀ r ∈ (distM 0 (Γ'.answer x z)).support, r.2 = z)
    (aim : ∀ x u z, (B.aim x u).serve Γ'.answer z = (B.aim x u).serve Γ.answer z)
    (go : ∀ x v u z, (B.go x v u).serve Γ'.answer z = (B.go x v u).serve Γ.answer z) : Lawful Γ' 0 g := by
  have goes : B.goes Γ' 0 = B.goes Γ 0 := by funext x v z; simp only [Net.goes, go]
  refine ⟨init ▸ h.init, fun x z hz r hr => ?_, h.stays', fun x z hz r hr => h.aim x z hz r (aim .. ▸ hr), goes ▸ h.go,
    fun x z hz hx r hr => ?_, goes ▸ h.fresh, h.reads, h.fits, goes ▸ h.stores⟩
  · obtain e | e := each x
    exacts [h.stays x z hz r (e ▸ hr), e z r hr ▸ hz]
  · obtain e | e := each x
    · exact h.ora x z hz hx r (e ▸ hr)
    · rw [e _ r hr]
      exact .inr ⟨⟨hz, fun _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ => rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
end

open MoulinUnaided.Whole.Pairwise.KemCode (Hash Ans law)
section
variable {Z P I Q α : Type} {V : Z → Type} {W : P → Type} (τ : Tab Ans)
def fix : (z : Hash ⊕ Z) → Prog _ (Two Ans V) (Two Ans V z)
  | .inl z => (τ z).elim (call (Sum.inl z)) pure | .inr z => call (Sum.inr z)
abbrev Cells (W : P → Type) := Two Ans (Two Ora.Ans W)
def typing : (z : Box.Ora ⊕ P) → Prog _ (Cells W) (Two Ora.Ans W z)
  | .inl (.h y) => call (Sum.inl (Sum.inl y)) | .inl (.a rho) => expandA (fun p => .ask (.inl (.inr p)) .ret) rho
  | z => call (Sum.inr z)
def through (z : Box.Ora ⊕ P) : Prog _ (Cells W) (Two Ora.Ans W z) := (typing z).via (fix τ)
def matrix (rho : Shared.Gauss.Key) : Mat := fun r s => ExpandA.intt (rej ((τ (.inr (rho, r, s))).getD 0))
def there (F : Tab (Cells W)) : Tab (Two Ora.Ans W)
  | .inl (.h y) => (τ (.inl y)).elim (F (.inl (.inl y))) some | .inl (.a rho) => some (matrix τ rho) | z => F (.inr z)
def back (F : Tab (Cells W)) (T : Tab (Two Ora.Ans W)) : Tab (Cells W)
  | .inl (.inl y) => (τ (.inl y)).elim (T (.inl (.h y))) fun _ => F (.inl (.inl y))
  | .inr (.inl (.tie a b)) => T (.inl (.tie a b)) | .inr (.inr p) => T (.inr p) | z => F z
attribute [local irreducible] ExpandA.intt rej in
theorem exact {τ} (hτ : ∀ p, (τ (.inr p)).isSome) (μ : (p : P) → PMF (W p)) :
    Exact (laws Ora.law μ) (laws KemCode.law (laws Ora.law μ)) (through τ) (there τ) (back τ) := by
  refine ⟨fun F => funext fun z => ?_, fun z F => ?_⟩
  · rcases z with (y | _) | (_ | _ | _) | _ <;> try rfl
    simp only [back, there]; cases τ (.inl y) <;> rfl
  rcases z with (y | rho | ⟨a, b⟩) | p
  · cases e : τ (.inl y) with
    | some v => exact .inl ⟨v, by simp only [through, typing, call, Prog.via, fix, e]; rfl, by simp only [there, e]; rfl⟩
    | none =>
      refine .inr ⟨.inl (.inl y), id, by simp only [through, typing, call, Prog.via, fix, e]; rfl,
        by simp only [there, e]; exact Option.map_id_apply.symm, PMF.map_id _,
        fun F' v h u => ⟨by simp only [there, e]; exact h, fun z c => ?_, funext₂ fun T z => ?_⟩⟩
      · rcases z with (y' | _ | _) | _
        · simp only [there]; rw [u _ fun h => c (by cases h; rfl)]
        · rfl
        all_goals exact u _ nofun
      · rcases z with (y' | _) | (_ | _ | _) | _ <;> try first | rfl | exact u _ nofun
        simp only [back]
        by_cases c : y' = y
        · subst c; rw [e]; rfl
        · rw [u _ fun h => c (by cases h; rfl)]
  · refine .inl ⟨matrix τ rho, ?_, rfl⟩
    have e (p) : fix (V := Two Ora.Ans W) τ (.inl (.inr p)) = pure ((τ (.inr p)).getD 0) := by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hτ p)
      simp only [fix, hv]; rfl
    refine (via_each ..).trans (Eq.trans (congrArg _ (funext fun r => (via_each ..).trans
      (Eq.trans (congrArg _ (funext fun s => ?_)) (each_pure _)))) (each_pure _))
    exact congrArg (Prog.bind · _) (e _)
  · refine .inr ⟨.inr (.inl (.tie a b)), id, rfl, Option.map_id_apply.symm, PMF.map_id _,
      fun F' v h u => ⟨h, fun z c => ?_, funext₂ fun T z => ?_⟩⟩
    · rcases z with (y' | _ | _) | _
      · simp only [there]; rw [u (.inl (.inl y')) nofun]
      · rfl
      all_goals exact u _ fun h => c (by cases h <;> rfl)
    · rcases z with (y' | _) | (_ | _ | _) | _ <;> try first | rfl | exact u _ nofun
      simp only [back]; rw [u (.inl (.inl y')) nofun]
  · refine .inr ⟨.inr (.inr p), id, rfl, Option.map_id_apply.symm, PMF.map_id _,
      fun F' v h u => ⟨h, fun z c => ?_, funext₂ fun T z => ?_⟩⟩
    · rcases z with (y' | _ | _) | _
      · simp only [there]; rw [u (.inl (.inl y')) nofun]
      · rfl
      all_goals exact u _ fun h => c (by cases h <;> rfl)
    · rcases z with (y' | _) | (_ | _ | _) | _ <;> try first | rfl | exact u _ nofun
      simp only [back]; rw [u (.inl (.inl y')) nofun]
end
end Moulin.Proof.Called.Net
