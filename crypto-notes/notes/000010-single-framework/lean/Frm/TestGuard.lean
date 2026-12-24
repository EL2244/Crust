import Frm.TestStd
import Frm.StdGuardPreTop
import Frm.StdCut
import Frm.RunLiveLower
import Frm.GameSec
/-! Tests of guards, of premises that algorithms and games do not stop, and of the order of deliveries. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Std

/-- A guard stops program and algorithm on inputs that fail it, and a cut program stops at the depth. -/
theorem guards :
    let t (p m : Nat) : HP Nat Nat Bool := .ret (p < m)
    ((guardPrg t (prg true)).next 1 [7] 8 [] = (prg true).next 1 [7] 8 [] ∧ (guardPrg t (prg true)).next 1 [9] 8 [] = .ret none ∧
      (guardPrg t (prg true)).next 1 [9] 8 [0] = (prg true).next 1 [9] 8 [0]) ∧
    ((guardAlg t alg).eval 5 8 = (alg.eval 5 8).map some ∧ (guardAlg t alg).eval 5 3 = .ret none) ∧
    ((Pre.guardTwo t two').fin 5 1 2 8 = (two'.fin 5 1 2 8).map some ∧ (Pre.guardTwo t two').fin 5 1 2 3 = .ret none) ∧
    (((prg true).cut 1).next 1 [] 8 [] = (prg true).next 1 [] 8 [] ∧ ((prg true).cut 1).next 1 [] 8 [0] = .ret none ∧
      ((prg true).cut 1).next 1 [] 8 [0, 0] = .ret none) ∧ (prg true).Stops 3 ∧ ¬ (prg true).Stops 2 :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ _ vs h => match vs, h with | _ :: _ :: _ :: _, _ => rfl,
    fun h => nomatch h 0 [] 0 [0, 0] (by decide)⟩

theorem totals :
    let f (k m : Nat) : Prog Nat Nat Nat := if k = m then Prog.fail else .ret 0
    (Total { bit 0 with eval := fun k (_ : Nat) => f k 6 } [7] ∧ ¬ Total { bit 0 with eval := f } [7]) ∧
    (Pre.Total { bit' [] with fin := fun k p x (_ : Nat) => f (k + p + x) 0 } [7] ∧ ¬ Pre.Total { bit' [] with fin := fun _ _ => f } [7]) ∧
    let R (k : Nat) := (alg.at k).res pol true [7]
    Sec.Runs sec pol true alg.gen R (.ask (.inr (.inl (.chal 1))) fun _ => .ret true) true ∧
      ¬ Sec.Runs sec pol true alg.gen R (.ask (.inr (.inr (.eval 1))) fun _ => .ret true) true := by
  have s : ∀ {α : Type} (x : α), (Dist.pure x).Supp x := fun x => ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
  have s' : ∀ {α : Type} {x y : α}, (Dist.pure x).Supp y → y = x := fun ⟨_, m, _⟩ => (Prod.mk.inj (List.mem_singleton.1 m)).1
  refine ⟨⟨fun k h m τ => ?_, fun h => ?_⟩, ⟨fun k g z h _ m τ => ?_, fun h => ?_⟩, fun k _ => ?_, fun h => ?_⟩
  · cases s' h; unfolds [mass]
  · have := h 5 (s _) 5 []; revert this; unfolds [mass]
  · cases s' h; unfolds [mass]
  · have := h 5 0 _ (s _) (s _) 6 []; revert this; unfolds [mass, bit']
  · unfolds [mass, Sec.challenger, Sec.once, hashH, sec, Alg.res, Alg.at, alg, lazy, look, E_one]
  · have := h 5 (s _); revert this; unfolds [mass, Sec.challenger, Alg.res, Alg.at, alg, pol, Pol.Signed, Pol.Gate, Approved]

/-- Before the third step a party has had the first two values, and on a one-time slot the echo. -/
theorem earlier :
    let b (l : List Rq) : BSt Nat Nat (Lab Nat Nat) Nat Nat := ⟨fun _ => none, [], l.map (3, ·)⟩
    Live.Earlier true (b [r0 8, r1 8, r2 8]) 3 r3 ∧ Live.Earlier false (b [r1 8, r2 8]) 3 r3 ∧ ¬ Live.Earlier true (b [r1 8, r2 8]) 3 r3 ∧
      ¬ Live.Earlier false (b [r2 8]) 3 r3 ∧ ¬ Live.Earlier false (b [r1 8]) 3 r3 ∧ ¬ Live.Earlier false (b [r1 6, r2 6]) 3 r3 ∧
      ¬ Live.Earlier false (b [r1 8, r2 8]) 4 r3 := by
  simp [Live.Earlier, r0, r1, r2, r3, Nat.forall_lt_succ_right]

end Frm.Test
