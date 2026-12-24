import Frm.TestStd
import Frm.SigKo
/-! Tests of the key-only forger for signatures with a seed: it answers as the ideal execution does, without the key. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Sig

/-- φ doubles, the key is 5, every drawn value is 3, and the challenge is the answer of H. -/
def seededZ : Sigma Int Int Int Int (List Int) Int :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [3], fun y r m => [y, r, m], id⟩
/-- The forger with the public key 10, beside an oracle that answers 9, as a resource. -/
noncomputable def forger (n : Nat) : Step (Sig.BSt Nat Int Int Int (List Int) Int × Unit) (Qy Nat Int (List Int)) (An Nat Int Int Int Int) :=
  wrap (implB seededZ pol [7] n 10) fun _ _ => .pure (9, ())
local macro "forges" : tactic => `(tactic| repeat first
  | exact True.intro
  | refine ⟨_, fun G => by unfolds [forger, implB, hashB, Sig.BSt.has, Sig.BSt.pub, Sig.BSt.Ready, com, even, seededZ, Mod.smul, look, E_one, pol, Pol.Signed,
      Pol.Gate, Approved, and_or_left, or_and_right, exists_or]; rfl, ?_⟩
  | refine And.intro (fun G => by unfolds [forger, implB, com, seededZ, Mod.smul, look, E_one]) ?_)

/-- The source: records go to members of the named set, and the commitment of an even value is φ z − c y for a drawn c and z. -/
theorem forger_source : Gives (forger 3) ({}, ())
    [(.inr (.inr (.inl .pub)), some (.inr (.inr (.inl (some 10))))), (.inl (.key 3), some (.inl (.key none))),
     (.inr (.inl (.hold 3 0)), some (.inr (.inl (.pub none)))), (.inr (.inr (.inl (.give 3))), some (.inr (.inr (.inl none)))),
     (.inl (.key 3), some (.inl (.key (some (.key 10))))), (.inr (.inl (.hold 3 0)), some (.inr (.inl (.pub (some (.key 10)))))),
     (.inr (.inr (.inl (.hand 0 3))), some (.inr (.inr (.inl none)))), (.inr (.inl (.hold 3 1)), some (.inr (.inl (.pub none)))),
     (.inr (.inr (.inl (.new 4 [3]))), some (.inr (.inr (.inl none)))), (.inr (.inr (.inl (.new 0 [3]))), some (.inr (.inr (.inl (some (-64)))))),
     (.inr (.inr (.inl (.new 0 [4]))), some (.inr (.inr (.inl none)))), (.inr (.inr (.inl (.new 1 [3, 4]))), some (.inr (.inr (.inl none)))),
     (.inr (.inr (.inl (.hand 0 4))), some (.inr (.inr (.inl none)))), (.inr (.inr (.inl (.hand 0 3))), some (.inr (.inr (.inl none)))),
     (.inr (.inr (.inl (.hand 1 4))), some (.inr (.inr (.inl none)))), (.inr (.inr (.inl (.new 3 [3]))), some (.inr (.inr (.inl none)))),
     (.inr (.inr (.inl (.hand 3 3))), some (.inr (.inr (.inl none)))), (.inr (.inl (.hold 3 4)), some (.inr (.inl (.pub none)))),
     (.inr (.inr (.inl (.new 2 [3]))), some (.inr (.inr (.inl (some (-64)))))), (.inr (.inr (.inl (.hand 2 3))), some (.inr (.inr (.inl none)))),
     (.inr (.inl (.hold 4 1)), some (.inr (.inl (.pub none)))), (.inr (.inl (.hold 3 3)), some (.inr (.inl (.pub (some (.slot [3] (some (-64)))))))),
     (.inr (.inl (.hold 3 1)), some (.inr (.inl (.pub (some (.slot [3] (some (-64)))))))),
     (.inr (.inl (.hold 4 2)), some (.inr (.inl (.pub (some (.slot [3, 4] none)))))),
     (.inl (.approve (3, 8, none)), some (.inl .unit)), (.inr (.inl .appr), some (.inr (.inl (.appr [(3, 8, none)])))),
     (.inl (.hash [1]), some (.inl (.y 9))), (.inr (.inr (.inr [2])), some (.inr (.inr (.inr 9))))] := by
  forges

/-- Slot 1 binds if its nonce and seed have one set, all honest members approved, and an honest party holds the records 0, 3 and 4. -/
theorem forger_ready :
    let s (W W' : List Nat) (held : List (Nat × Nat)) : Sig.BSt Nat Int Int Int (List Int) Int :=
      { appr := [(3, 8, none), (4, 8, none), (3, 6, none)], held := held, sets := fun g => if g = 2 then some W else if g = 3 then some W' else none }
    (s [3] [3] [(3, 0), (3, 3), (3, 4)]).Ready pol 1 8 ∧ ¬ (s [3] [4] [(3, 0), (3, 3), (3, 4)]).Ready pol 1 8 ∧
      ¬ (s [3] [3] [(3, 0), (3, 3), (3, 4)]).Ready pol 1 6 ∧ ¬ (s [3] [3] [(9, 0), (9, 3), (9, 4)]).Ready pol 1 8 ∧
      ¬ (s [3] [3] [(4, 0), (3, 3), (3, 4)]).Ready pol 1 8 ∧ ¬ (s [3] [3] [(3, 0), (4, 3), (3, 4)]).Ready pol 1 8 ∧
      ¬ (s [3] [3] [(3, 0), (3, 3), (4, 4)]).Ready pol 1 8 := by
  simp +decide [Sig.BSt.Ready, pol, Pol.Signed, Pol.Gate, Approved]; omega

/-- A bound slot opens the seed, sets H at (y, R + φ γ, m) to the drawn challenge, and opens the response. It gives up if H has a value there. -/
theorem forger_session :
    let s (τ : Table (List Int) Int) : Sig.BSt Nat Int Int Int (List Int) Int :=
      { τ := τ, appr := [(3, 8, none), (4, 8, none)], held := [(3, 0), (3, 3), (3, 4)], sets := fun _ => some [3],
        k := fun a => if a = 1 then some (7, 40) else none }
    Gives (forger 4) (s [], ())
      [(.inr (.inl (.opn 1 8)), some (.inr (.inl (.val none)))), (.inr (.inl (.bind 1 6)), some (.inr (.inl (.bit false)))),
       (.inr (.inl (.bind 1 8)), some (.inr (.inl (.bit true)))), (.inr (.inl (.bind 1 8)), some (.inr (.inl (.bit false)))),
       (.inr (.inl (.hold 3 3)), some (.inr (.inl (.pub none)))), (.inr (.inl (.opn 1 6)), some (.inr (.inl (.val (some (0, 3)))))),
       (.inl (.hash [10, 16, 8]), some (.inl (.y 7))), (.inr (.inr (.inr [10, 16, 8])), some (.inr (.inr (.inr 7)))),
       (.inr (.inl (.opn 1 6)), some (.inr (.inl (.val (some (0, 43)))))), (.inr (.inl (.opn 1 8)), some (.inr (.inl (.val none))))] ∧
    Gives (forger 4) (s [([10, 16, 8], 1)], ()) [(.inr (.inl (.bind 1 8)), some (.inr (.inl (.bit true)))), (.inr (.inl (.opn 1 8)), none)] ∧
    (s []).pub seededZ 10 3 = .slot [3] (some 10) ∧
    ∀ G, ((toKo seededZ pol [7] 0 (.ret (3, 8, 1, 2)) 10).run (fun (_ : Unit) _ => .pure (9, ())) ()).E G = G ((8, 1, 2), ()) := by
  refine ⟨?_, ?_, rfl, fun G => by unfolds [toKo]⟩ <;> forges

end Frm.Test
