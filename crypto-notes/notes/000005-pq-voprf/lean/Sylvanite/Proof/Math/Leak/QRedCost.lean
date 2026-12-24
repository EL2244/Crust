import Sylvanite.Proof.Math.Leak.QRedBase
import Sylvanite.Proof.Math.Quantum.SeekCostInst
/-! The strings that the slim adversary with leakage asks for. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Seeding Leak Setting
open Quantum hiding hon
open Sylvanite.Comp hiding pure

theorem Owns.tell {Q Leak Leak' α : Type} {R : Q → Type} {M : Model Q R} {p₀ : M.E → ℕ} {v : Q → ℕ} {n}
    (ρ : Retell Q R Leak Leak') (hρ : ∀ r t n, (ρ.look r t n).Cost v 0)
    {A : M.Adv Srv (Srv.Ans Leak') α} (h : Owns p₀ v A n) (s) : Owns p₀ v (ρ.tell s A) n := by
  refine (h.wrap (fun q s => ?_) _).map _
  have p := fun q => Owns.call (p₀ := p₀) (v := v) (M := M) (RG := Srv.Ans Leak) q
  cases q
  case value => exact (Owns.hon (ρ.cost_looked hρ ..)).bind (m := 0) fun _ => (p _).map _
  case check => exact (Owns.hon (ρ.cost_looked hρ ..)).bind (m := 0) fun _ => (p _).map _
  all_goals exact (p _).map _

namespace QPrfL
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {M : Reg Bytes} {α : Type} {p₀ : Op (RB Bytes Block) M → ℕ} {v : Bytes → ℕ} {n : ℕ}

theorem owns_restSL {D : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (h : Owns p₀ (onStr v) D n) (l) :
    Cost (fun | .inl (.inl o) => p₀ o | .inl (.inr (.inl b)) => v b | _ => 0) (restSL L T D l) n :=
  have f := freePublicL L T
  Cost.mono_weight (by rintro ((_ | _ | _) | _) <;> exact le_rfl) (Owns.tell (retell T.W)
    (fun _ _ _ => free_onStr (free_afterTag T ..)) (h.slimRest
    ⟨fun _ _ => free_onStr (f.validate ..), fun _ _ _ => free_onStr (f.start ..),
      fun _ _ => free_onStr (f.finish ..), fun _ => free_onStr (f.reply ..),
      fun _ _ _ _ => free_onStr (f.again ..), fun _ _ _ _ _ => free_onStr (f.verdict ..)⟩ _) l)

theorem free_muteL : (T.XL L).mute.Free (onStr v) :=
  have f := free_typed T.W T.Good (Leak.parties L T.W)
  ⟨fun _ _ => free_onStr (f.validate ..), fun _ _ => free_onStr (f.stored ..),
    fun _ _ _ => free_onStr ((freePublicL L T).start ..),
    fun _ _ => (free_onStr ((freePublicL L T).finish ..)).map _⟩

theorem owns_pwPlainL {A : (T.qmodel M).Adv Pw (Pw.Ans Shown) Bytes} (h : Owns p₀ (onStr v) A n) (g) :
    Owns p₀ (onStr v) (pwPlain (T.XL L) g A) n := (h.blank free_muteL _).map _

end QPrfL
end Sylvanite.Final
