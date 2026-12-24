import NistP.Cores.P521Ifma256.Scalar
import NistP.Cores.P521Ifma256.Join
import NistP.Models.P521Ifma256.Mul
/-! # From the sequence of steps to [k]P -/
namespace NistP.Cores.P521Ifma256
open Isa NistP.Arith NistP.Arith.Glue NistP.Models.P521Ifma256

theorem meet_stages {specs : List (List Sched.Sel)} {progs : List Slp} {X : Nat → Nat} (hl : progs.length < 2 ^ 20) :
    (stagesOf (pickId 0 64) specs progs).Meet X (withPick (stageRel
      (fun a b => b = specs.map fun l => (bitsNum (X (a.getD 0 0).val) l : ZMod params521.p)) progs)) :=
  meet_of bitsNum (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ h => h)
    (fun _ _ h => by rwa [withPick_pick (by decide)] at h)
    (fun i hi _ _ h => by rwa [withPick, ite_eq_left (by omega)] at h)

theorem shortNum_eq : shortNum = mulX := by
  funext k
  simp only [shortNum, mulX, makeShort]
  split <;> rfl

theorem mulIn_scalar {x : List W} (h : (mulIn params521.p params521.n fmt521).InRange x) :
    0 < (((mulIn params521.p params521.n fmt521).res params521.p x).getD 0 0).val ∧
      (((mulIn params521.p params521.n fmt521).res params521.p x).getD 0 0).val < params521.n := by
  have e : (limbs 64 0 9).val (mulIn params521.p params521.n fmt521).words x = (limbs 64 0 9).val [] x := rfl
  have b : (baseIn params521.n fmt521).InRange x :=
    ⟨fun _ h => (nomatch h), fun s hs => by
      obtain rfl := List.mem_singleton.1 hs
      exact e ▸ h.2.1 _ (List.mem_cons_self ..), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  obtain ⟨v, lo, hi⟩ := baseIn_val b
  have : ((mulIn params521.p params521.n fmt521).res params521.p x).getD 0 0 =
      ((baseIn params521.n fmt521).res params521.p x).getD 0 0 := congrArg Int.cast e
  rw [this, v]
  exact ⟨lo, hi⟩

theorem coreMul_of {specs progs steps res} {g : List W → List W}
    (hm : Meets params521.p (mulIn params521.p params521.n fmt521) (looseOut 3 fmt521) g (Net.Rel (withPick (stageRel
      (fun a b => b = specs.map fun l => (bitsNum (shortNum (a.getD 0 0).val) l : ZMod params521.p)) progs)) steps res))
    (hl : progs.length < 2 ^ 20) (hc : mulCheck (stagesOf (pickId 0 64) specs progs) steps res = true) :
    CoreMul P521 fmt521 g := fun x hx =>
  ⟨(hm x hx).1, fun _ hP => mul_sound hc (shortNum_eq ▸ meet_stages hl) rfl (hm x hx).2
    (mulIn_scalar hx).1 (mulIn_scalar hx).2 hP⟩

end NistP.Cores.P521Ifma256
