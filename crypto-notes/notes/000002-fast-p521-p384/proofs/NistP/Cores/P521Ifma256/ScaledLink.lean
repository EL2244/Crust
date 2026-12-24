import NistP.Cores.P521Ifma256.MulLink
import NistP.Cores.Common.Scaled
import NistP.Models.P521Ifma256.Scaled
/-! # From the sequence of steps to [k]P, for P in Jacobian coordinates -/
namespace NistP.Cores.P521Ifma256
open Isa NistP.Arith NistP.Arith.Glue NistP.Models.P521Ifma256

theorem scaledIn_scalar {x : List W} (h : (scaledIn params521.p params521.n fmt521).InRange x) :
    0 < (((scaledIn params521.p params521.n fmt521).res params521.p x).getD 0 0).val ∧
      (((scaledIn params521.p params521.n fmt521).res params521.p x).getD 0 0).val < params521.n := by
  have e : (limbs 64 0 9).val (scaledIn params521.p params521.n fmt521).words x = (limbs 64 0 9).val [] x := rfl
  have b : (baseIn params521.n fmt521).InRange x :=
    ⟨fun _ h => (nomatch h), fun s hs => by
      obtain rfl := List.mem_singleton.1 hs
      exact e ▸ h.2.1 _ (List.mem_cons_self ..), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  obtain ⟨v, lo, hi⟩ := baseIn_val b
  have : ((scaledIn params521.p params521.n fmt521).res params521.p x).getD 0 0 =
      ((baseIn params521.n fmt521).res params521.p x).getD 0 0 := congrArg Int.cast e
  rw [this, v]
  exact ⟨lo, hi⟩

theorem coreScaled_of {specs progs steps res} {g : List W → List W}
    (hm : Meets params521.p (scaledIn params521.p params521.n fmt521) (looseOut 3 fmt521) g (Net.Rel (withPick (stageRel
      (fun a b => b = specs.map fun l => (bitsNum (shortNum (a.getD 0 0).val) l : ZMod params521.p)) progs)) steps res))
    (hl : progs.length < 2 ^ 20) (hc : scaledCheck (stagesOf (pickId 0 64) specs progs) steps res = true) :
    CoreScaled P521 fmt521 g := fun x hx =>
  ⟨(hm x hx).1, fun _ hP => scaled_sound hc (shortNum_eq ▸ meet_stages hl) rfl (hm x hx).2
    (scaledIn_scalar hx).1 (scaledIn_scalar hx).2 hP⟩

end NistP.Cores.P521Ifma256
