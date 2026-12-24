import Honest.Stmt
/-! The chances of the rare events, for uniform streams, blocks and answers of H. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical Skel
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

/-- Wraps, on the blocks b of all parties and the weights V. -/
def WrapsOn (G : List Place) (x : Nat → Int) (V : List (List Int)) (b : Bx → Fin (2 ^ 128)) : Prop :=
  let w := fun n => (G.map fun i => Par.wide (vw (zeroOm.1, zeroOm.2.1, b) i) n).sum
  (∃ n, n < 2816 ∧ 8145765324 < (x n - w n).natAbs) ∨ ∃ l, l < 49 ∧
    8145765324 < (Sig.sumTo 2816 (fun n => (V.getD l []).getD n 0 * x n) + w (2816 + l)).natAbs
def wrapBound (N : Nat) : Rat := if N ≤ 25 then 1 / 2 ^ 80 else if N ≤ 64 then 1 / 2 ^ 25 else 1 / 2 ^ 6

structure Chances : Prop where
  fewK : ∀ R, AllHonest R → R.kind = .keygen → (unifT (Ix → FP)).Pr (fun w => decide (FewK R w)) ≤ 1 / 2 ^ 19
  fewP : ∀ R, AllHonest R → R.kind = .batch → (unifT (Ix → FP)).Pr (fun w => decide (FewP R w)) ≤ 1 / 2 ^ 13
  /-- outside FewK and before the key test, the law of the key lies below that of FIPS 204 -/
  key : ∀ R, AllHonest R → R.kind = .keygen → ∀ g : (Nat → Int) → Rat, (∀ x, 0 ≤ g x) →
    (unifT (Ix → FP)).E (fun w => if FewK R w then 0 else g fun n => if n < 2816 then keyK R w n else 0) ≤ keyLaw.E g
  wraps_on : ∀ (o : Ops) G x P P', Wraps o G x P P' ↔ WrapsOn G x (tieOf (((P' (G.headD 0)).cs.getD []).getD 23 .nil).word)
    fun y => (omOf [o.ro (.key (derive o (P y.1).sv (.seed (P y.1).th y.1 0)) .wide)]).2.2 y
  wraps : ∀ (G : List Place) x (V : List (List Int)), G.Nodup → G.length ≤ 128 → Short x → (∀ r ∈ V, ∀ v ∈ r, -8 ≤ v ∧ v ≤ 7) →
    (unifT (Bx → Fin (2 ^ 128))).Pr (fun b => decide (WrapsOn G x V b)) ≤ wrapBound G.length
  masks : ∀ f n, n + 10 ≤ 262144 → (batchDraw f 32).Pr (fun d => decide (∀ e, e < 10 → (d.ex (n + e) : FP) = 0)) ≤ 1 / 2 ^ 339
  meet : (unifT Y).E (fun y => (unifT Y).Pr fun y' => decide ((bytesOf y).take 32 = (bytesOf y').take 32)) ≤ 1 / 2 ^ 256
end
end Threshold.Moulin.Hon
