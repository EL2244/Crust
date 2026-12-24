import Frm.TestProg
import Frm.DlVs
/-! A test of two-round Schnorr under the ordinary dealer, for two parties over seven elements and any lists to draw from.
Such lists exist by `Dl.lists_exist`. -/
namespace Frm.Test.LayTwo
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Mac.Vs Frm.Dl

abbrev F := ZP 7
def sigma : Sig.Sigma F F F Unit Unit Unit := ⟨id, fun _ _ _ => rfl, .pure 5, [4], fun _ _ _ => (), fun _ => 1⟩
/-- The first request on the second slot, which is record 2. -/
def first : Req (Fin 2) (Lab Nat Unit) F (F × F) := ⟨(1, (), 1), [0, 1], [0, 2], fun v => (v 2, 0)⟩
private theorem asked : (first.W = [0, 1] ∧ first.G = [0, 2] ∧ Lin F [0, 2] first.fn) ∧ Lin F [0, 2] (low 2 first).r.fn ∧ (∀ c a x, lowQ ⟨c, fun _ => True, a, x⟩ (low 2 first)) ∧
    (low 2 first).r.W = [0, 1] ∧ (low 2 first).r.G = [0, 2] ∧ (low 2 first).chk = [] := by
  have z (r : F) : 0 = 0 + r * 0 := by grind
  exact ⟨⟨rfl, rfl, fun _ _ r => Prod.ext rfl (z r), fun _ _ h => by simp only [first, h 2 (by simp)]⟩,
    ⟨fun _ _ r => Prod.ext (Prod.ext rfl (z r)) (funext fun _ => funext fun _ => Prod.ext rfl (z r)), fun _ _ h => by simp only [low, first, h 2 (by simp)]; rfl⟩,
    fun _ _ _ => ⟨_, rfl, trivial⟩, rfl, rfl, rfl⟩
/-- The number of tagged requests. -/
def tagged {α β γ δ ε : Type} : α ⊕ β ⊕ (γ ⊕ δ ⊕ List (Fin 2 × Req (Fin 2) (Lab Nat Unit) F (F × F))) ⊕ ε → Nat
  | .inr (.inr (.inl (.inr (.inr l)))) => l.length
  | _ => 0

/-- With two nonces, degree 1 and no deliveries, a party that holds the key and the last nonce asks for the first sum. -/
theorem last_nonce (U : Lists (Fin 2) F F (F × F) 2 3) (G : Nat → Rat) :
    let src (a : Std.SA (Fin 2)) := Sum.inr (.inr (.inl (.inr (.inl (.inr (.inl (.inl (.inr a))))))))
    ((script [src (.give 0), src (.new 1 [0, 1]), src (.hand 1 0), .inl (.approve (0, (), none)), .inr (.inl (0, .begin 1 ())), .inr (.inr (.inl (.inr (.inr ()))))]).out
      (twoOrdinary sigma ⟨(· == 1), fun _ => True⟩ 2 0 [()] 1 (fun _ => 1) (fun _ => 1) (fun _ => True) U).sys).E (fun l => G (l.map tagged).sum) =
    (alLaw U.pts U.fld 2).E fun _ => (beLaw (K := F) U.bet).E fun _ => (unif U.aux).E fun _ => (unif U.aux).E fun _ => G 1 := by
  unfolds [tagged, twoOrdinary, Ad.W.scheme, Ad.W.run, Ad.W.party, Ad.W.pstep, Frm.run, Run.nmOf, Prg.name, infos, advance, opn, HP.prog, Approved, Sig.late, Sig.mkSlot,
    Sig.Sigma.alg, sigma, oracle, capBox, ordinaryVs, engineB, belowO, mix, parties, Sum.padEngineAll, Sum.summers, Sum.sumH, Sum.GReq.Ok, Lss.paH, Lss.onCall, Lss.who,
    lowB, ordinary, dealerG, dealerAt, gA, Dl.gH, ensure, macBorn, macSrc, stdBorn, Std.stdSrc, Lss.tags, Sum.padsAll, Lss.coins, readAll, read1, Cache.keep, E_one,
    asked, show (⟨(1, (), 1), [0, 1], [0, 2], fun v => (v 2, 0)⟩ : Req (Fin 2) (Lab Nat Unit) F (F × F)) = first from rfl]

end Frm.Test.LayTwo
