import Frm.TestProg
import Frm.SumSeed
/-! Tests of the layer for signatures with a seed, using Shamir shares of degree 1 modulo 7. -/
namespace Frm.Test.SumSeedLayer
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Sum Frm.Lss

abbrev F := Zp 7
/-- The key is 5. -/
def S : Sig.Sigma F F F Nat Nat Nat := ⟨id, fun _ _ _ => rfl, .pure 5, [], fun _ _ _ => 0, fun _ => 0⟩
/-- Parties 2 and 3 are corrupt. Party i has the point i. -/
def P : Pol Nat := ⟨(2 ≤ ·), fun _ => True⟩
def pt (i : Nat) : F := if i = 1 then 1 else if i = 2 then 2 else 3
def inv (i : Nat) : F := if i = 1 then 1 else if i = 2 then 4 else 5
def x (W : List Nat) : GReq Nat (Lab Nat Nat) F F := ⟨⟨(0, 0, 1), W, [0], (· 0)⟩, [], false⟩
variable {D : Dist (Covers F (0 + 1) 1)} (hD : Flat F D)
abbrev Ans := BB (Sig.Pub Nat F) F ⊕ Empty ⊕ Option F ⊕ (Option (Nat → F × (Fin 1 → F)) ⊕ Option F) ⊕ Unit
/-- Bits as 0 and 1, messages, and the shares of values of party 2. -/
def seen : Ans → Option F
  | .inl (.bit b) => some (if b then 1 else 0)
  | .inr (.inr (.inl o)) => o
  | .inr (.inr (.inr (.inl (.inl o)))) => o.map fun y => (y 2).1
  | _ => none
/-- Create the key, read the share of party 2, ask for the key among too few and among three parties, and activate party 1. -/
noncomputable def calls : Prog (GH Nat (Lab Nat Nat) F F ⊕ Empty ⊕ (Nat × LReq Nat (Lab Nat Nat) F (Fin 1 → F) F) ⊕ ((Nat × Nat) ⊕ Sig.SA Nat) ⊕
    Naming Nat (GReq Nat (Lab Nat Nat) F F × Bool) (F × (Fin 1 → F)) F) Ans (List (Option F)) :=
  (script [.inr (.inr (.inr (.inl (.inr (.give 1))))), .inr (.inr (.inr (.inl (.inl (0, 2))))), .inl (.inr (1, x [1])), .inl (.inr (1, x [1, 2, 3])),
    .inr (.inr (.inl (1, tr (finCover hD .zero) seedRec (x [1, 2, 3]) true)))]).map (·.map seen)

private theorem weights : let a := coM (seedSh 1 pt inv []) [1, 2, 3]; a (1, 1) = 3 ∧ a (2, 2) = 4 ∧ a (3, 3) = 1 := by
  have h : ∃ a c, (∀ j ∈ [1, 2, 3], (seedSh 1 pt inv []).com j = c) ∧ Mult (seedSh 1 pt inv []) c (allRows (seedSh 1 pt inv []) [1, 2, 3]) a :=
    ⟨fun p => if p.1 = 1 then 3 else if p.1 = 2 then 4 else 1, 0, fun _ _ => rfl, by simp +decide [Mult, Par.Recovers, shamir]⟩
  have ⟨_, _, ⟨a, b⟩, _, e⟩ := Classical.choose_spec h
  simp only [coM, dif_pos h]
  exact (by decide +kernel : ∀ u v w : Fin 7, u * 1 + (v * 1 + (w * 1 + 0)) = 1 → u * 1 + (v * 2 + (w * 3 + 0)) = 0 →
    u * 1 * 1 + (v * 2 * 2 + (w * 3 * 3 + 0)) = 0 → u = 3 ∧ v = 4 ∧ w = 1) _ _ _ a (b 0 Nat.one_pos) (e 0 0 Nat.one_pos Nat.one_pos)
private theorem ok (W) : (x W).Ok (seedBox P) := ⟨⟨fun _ _ _ => rfl, fun _ _ h => h 0 (by simp [x])⟩, nofun⟩

private theorem sets (W) : seedSets 0 1 (fun _ => []) hD .zero (x W) ↔ W.Nodup ∧ 3 ≤ W.length :=
  ⟨fun ⟨n, ⟨_, _, l⟩, _⟩ => ⟨n, l⟩, fun ⟨n, l⟩ => ⟨n, ⟨0, fun _ _ => rfl, l⟩, nofun⟩⟩
private theorem parts : (∀ W, (x W).r.W = W ∧ (x W).gate = false ∧ (x W).r.G = [0] ∧ ∀ v, (x W).r.fn v = v 0) ∧
    ((seedBox (K := F) P).cor = (2 ≤ ·) ∧ P.cor = (2 ≤ ·)) ∧
    let y := (tr (finCover hD .zero) seedRec (x [1, 2, 3]) true).r
    y.lab = (x [1, 2, 3], true) ∧ y.W = [1, 2, 3] ∧ y.G = [0] ∧ ∀ v, y.fn v = (v 0).1 :=
  ⟨fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩
local macro "runs" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  have w := weights
  simp only [seedSh, shamir] at w
  unfolds [calls, seen, Res.sys, Proto.on, Simu.on, Res.par, Dl.sigBorn, Sig.src, coins, E_one, iid, S, Sum.Live, ok, sets, w, readAll, read1,
    Cache.keep, Cache.val, Last, keys, locP, piece, shamir, msum, corSum, Par.row, List.range_succ, List.filter, $ds,*]))

/-- With the coin 3 party i holds 5 + 3 i. A set needs three members, and the only honest member sends 3 times its share. -/
theorem layer_run (G) : ((calls hD).out (seedLayer S P 0 1 pt inv [] (fun _ => []) hD .zero [(3, fun _ => 0)]).sys).E G =
    D.E fun _ => G [none, some 4, some 0, some 1, some 3] := by
  have b : Below (finCover hD .zero) seedRec (seedBox P) (seedSets 0 1 (fun _ => []) hD .zero) (tr (finCover hD .zero) seedRec (x [1, 2, 3]) true) :=
    ⟨_, _, rfl, (sets hD _).2 (by decide), ok _⟩
  runs [seedLayer, gateEngineAll, gater, quadEngineAll, quads, quadH, quadN, padsAll, Dl.dealerG, Dl.dealerAt, Dl.gA, Dl.gH, Dl.ensure, Dl.plain, seedBorn,
    Dl.maskBorn, withMask, lookup, b, parts hD]
  rfl

/-- The simulator shows the shares 3 i of a sharing of 0, and sends the key minus the weighted shares 4 · 6 + 1 · 9 of the corrupt members. -/
theorem sim_run (G) : ((calls hD).out ((seedSim S P 0 1 pt inv [] hD .zero [(3, fun _ => 0)]).on
      ((gbox (seedBox P) (seedSets 0 1 (fun _ => []) hD .zero)).on (Sig.src S Sig.even 0))).sys).E G = G [none, some 6, some 0, some 1, some 0] := by
  runs [seedSim, Simu.comp, Simu.left, Simu.right, quadShift, quadShiftStep, shift, Dl.simG, Dl.simAt, Dl.gS, quadSim, quadStep, knownQ, covSim, gLog, trLog,
    firstUse, gbox, AllAsked, Par.share, Vis.at, Vis.fix, parts hD]
  rfl

end Frm.Test.SumSeedLayer
