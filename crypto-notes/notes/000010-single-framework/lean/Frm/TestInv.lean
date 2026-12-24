import Frm.TestStd
import Frm.InvPin
import Frm.InvPre
/-! Tests of the game, signers and verifiers of the inversion class. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Inv

/-- The key is 5, a slot has the public part 6 and the value 15, and two values open. -/
def cls : Cls Nat Nat Nat Nat Nat Nat Nat Nat where
  gen := .pure 5
  pk := (· + 100)
  kval := (· * 2)
  slot k := .pure (k + 1, k + 10)
  s0 := 0
  x0 := 0
  o0 := 0
  pt := (· + 1)
  nx y s m h vs := match vs with | [] => some fun k x => k + x + y | [a] => some fun _ x => a + x + s + m + h | _ => none
  d := 2
  stop _ _ _ _ vs h := by match vs, h with | _ :: _ :: _, _ => rfl

/-- Each of the n slots runs once, on an input that all honest members approved. -/
theorem cls_single : Says (cls.single pol 2 [7])
    [hon (.key 3) (.key none), adv .pub (.pk 105), adv (.give 3) .unit, adv (.give 4) .unit, hon (.key 3) (.key (some (.key 105))),
     hon (.key 5) (.key none), adv (.presign 1) (.sp 6), adv (.presign 2) (.sp 0), stops (.run 1 8), hon (.approve (3, 8, none)) .unit,
     stops (.run 1 8), hon (.approve (4, 8, none)) .unit, adv .appr (.appr [(4, 8, none), (3, 8, none)]), stops (.run 1 6), stops (.run 2 8),
     adv (.run 1 8) (.vals [130, 166]), stops (.run 1 8), adv (.run 0 8) (.vals [130, 166]), stops (.run 1 8), adv (.presign 1) (.sp 6),
     hon (.hash 1) (.y 7), adv (.hash 1) (.y 7)] := by
  steps [Cls.single, Cls.slots, Cls.go, cls, prodF, List.range, List.range.loop, setAt, pol, lazy, look, E_one, Pol.Signed, Pol.Gate, Approved]

/-- Slots are drawn independently, a run reads its own slot, and all callers share H. -/
theorem cls_hash (G) : ((script [.inl (.approve (3, 8, none)), .inl (.approve (4, 8, none)), .inr (.presign 0), .inr (.presign 1), .inl (.hash 2),
      .inr (.run 1 8), .inr (.hash 9), .inr (.hash 2), .inr (.hash 5), .inl (.hash 5)]).out
      (({ cls with slot := fun _ => (unif [1, 2]).map fun s => (s, 10 * s) }).single pol 2 [3, 4]).sys).E G =
    (unif [1, 2]).E fun s => (unif [1, 2]).E fun t => (unif [3, 4]).E fun a => (unif [3, 4]).E fun b => (unif [3, 4]).E fun c =>
      G [.inl .unit, .inl .unit, .inr (.sp s), .inr (.sp t), .inl (.y a), .inr (.vals [10 + 10 * t + 105, 10 + 10 * t + 105 + 10 * t + t + 8 + b]),
        .inr (.y b), .inr (.y a), .inr (.y c), .inl (.y c)] := by
  unfolds [Cls.single, Cls.slots, Cls.go, cls, prodF, List.range, List.range.loop, setAt, pol, lazy, look, Pol.Signed, Pol.Gate, Approved]

/-- Signers over Z/7 with the generator 1, and the verifier on data that are not a key. -/
theorem inv_signers :
    let u : List (Zp 7) := [0, 1, 2, 3]
    ((bbStar (HX := Unit) (HY := Zp 7) u (1 : Zp 7) (fun _ : Zp 7 => ()) (1 : Zp 7) (· + ·)).ev (2, 3) 1 1).atoms = [((5, 2), 1 / 2), ((6, 3), 1 / 2)] ∧
    ((bbFull (HX := Unit) (HY := Zp 7) [2, 3] (1 : Zp 7) (fun _ : Zp 7 => ()) (1 : Zp 7) (· + ·)).ev (1, 2) 1 1).atoms = [((0, 2), 1 / 2), ((4, 3), 1 / 2)] ∧
    (let F := ecdsaTwo (Pt := Unit) (HX := Unit) (HY := Zp 7) [0, 3] (2 : Zp 7) (· + 1) (fun _ : Unit => ()) id;
      F.gen.atoms = [((3, 0), 1)] ∧ (F.pre (4, 0)).atoms = [((6, 5, 6), 1)]) ∧
    eqVf (Pt := Unit) (Pk := Unit) (HY := Unit) (fun _ : Unit => ()) (fun _ _ _ (_ : Unit) => True) (.slot [] ()) () () = .ret false := by
  refine ⟨?_, by decide +kernel, ?_, rfl⟩
  · simp +decide only [bbStar, having, nz, List.filter, dec_true, dec_false]; decide +kernel
  · simp +decide only [ecdsaTwo, nz, List.filter, dec_true, dec_false]; decide +kernel

end Frm.Test
