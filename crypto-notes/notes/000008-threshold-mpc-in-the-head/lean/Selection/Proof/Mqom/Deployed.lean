import Selection.Proof.Compose.Budgets
import Selection.Proof.Compose.Main
import Selection.Proof.Threshold.Checks
import Selection.Proof.Mqom.Whole
import Selection.Spec.Mqom.Deployed
/-! The bound for the threshold protocol, with the bound on the error of the simulator put in. -/
namespace Selection.Mqom
open Faest Scheme
open Faest.Prog hiding pure bind
variable {P : Params}

theorem calls_gen : Calls (gen (P := P)) (genCalls P) :=
  (calls_vec calls_block _).skip fun _ => Calls.skip (atMost_bits _ _) fun _ => Calls.last (calls_equations _).last

theorem calls_preFrom (pk w salt roots) : Calls (preFrom (P := P) pk w salt roots) (P.tau * (2 ^ P.ell * 7) + genCalls P) := by
  have h (key d δ ρ) : Calls (correlated (P := P) key d δ ρ) (2 ^ d * 2) := by
    cases d
    · trivial
    · exact ((calls_expand ..).seq fun _ => (calls_expand ..).last).mono (by omega)
  exact Calls.seq (calls_tabulate fun _ => ((h ..).seq (calls_mapM (calls_leaf _ _))).mono (by omega)) fun _ =>
    (calls_equations _).seq (m := 0) fun _ => Calls.last (calls_tabulate (m := 0) fun _ =>
      (calls_hash _ _).skip fun _ => Calls.last (calls_hash _ _).last)

theorem calls_preOf (s pk w) : Calls (preOf (P := P) s pk w) (P.tau * 1 + (P.tau * (2 ^ P.ell * 7) + genCalls P)) := by
  cases s
  · exact calls_block.skip fun _ => (calls_vec calls_block _).skip fun _ => (calls_preFrom ..).mono (by omega)
  · exact calls_block.skip fun _ => calls_block.skip fun _ => (calls_tabulate fun _ => calls_dm ..).seq fun _ => calls_preFrom ..

theorem calls_encode (pub a id y) : Calls (encode (P := P) pub a id y) (P.tau * 2 ^ P.ell) := by
  refine (calls_search _ _).skip fun r => ?_
  match r with
  | none => trivial
  | some (_, _) => exact (calls_openedNodes ..).last

theorem calls_challenge {s} (pub a μ) : ((withOwner P s).challenge pub a μ).AtMost (Query.otherIn Call.counts) 0 :=
  fun _ _ _ => AtMost.map (Single.atMost_others (S := withOwner P s) (calls_search _ _)) _

end Selection.Mqom

namespace Selection.Protocol
open Faest Mqom
open Faest.Prog hiding pure bind

theorem icm_sum {x a b d e e' : Cipher 128 128 → Rat} {c u v : Rat}
    (h : ∀ E, x E ≤ a E + b E + c + d E + (e E - e' E) + u + v) :
    icm x ≤ icm a + icm b + c + icm d + (icm e - icm e') + u + v := by
  have := expect_mono (idealCipher 128 128) (f := x) (g := fun E => a E + b E + c + d E + (e E + -1 * e' E) + u + v) fun E => by
    have := h E; grind
  simp only [expect_add, expect_mul_left, expect_const] at this
  simp only [icm]; grind

theorem regroup {x a b c d e u v w p r s N : Rat} (h : x ≤ a + b + c + d + e + v / N + u / N) (h1 : b ≤ p + r + s)
    (h2 : c ≤ w) : x ≤ a + p + d + e + r + s + w + (u + v) / N := by grind

theorem budget_deployed (P : Mqom.Params) (s) [DecidableEq (Mqom.PK P)] (n t point corrupt mu digest) :
    let G : Protocol := ⟨withOwner P s, n, t, point, corrupt, 256, mu, digest⟩
    (∀ msg, (mu msg).AtMost Mqom.Call.counts 0) → (∀ pk msg, (digest pk msg).AtMost Mqom.Call.counts 0) →
    ∀ rule (A : G.BoxForger ⟨5, 128⟩) (checks qc : Nat) q, BoxBounded A checks q →
    (∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo (Call.isFn (Scheme.Query.otherIn Mqom.Call.counts))) qc) →
    (∀ pk, (G.reduction (G.behind rule (G.ofBox _ A)) pk).AtMost Scheme.PreQ.isPre (q.presign + q.sign)) ∧
    Mqom.Budget (G.S.distinguisher sim (G.reduction (G.behind rule (G.ofBox _ A)))) (q.presign + q.sign)
      (qc + P.tau * 2 ^ P.ell * q.sign + (genCalls P + nodeCalls P)) := by
  intro G hmu hdg rule A checks qc q hA hq
  let p : G.S.Query → Bool := Scheme.Query.otherIn Mqom.Call.counts
  have costs : Costs.Hold ⟨genCalls P, _, 0, 0, 0, P.tau * 2 ^ P.ell, genCalls P + nodeCalls P⟩ G p :=
    ⟨Single.atMost_others calls_gen, fun o _ _ => Single.atMost_others (by cases o; exact calls_preOf false _ _; exact calls_preOf s _ _),
      fun _ => Single.atMost_others (hmu _), fun _ _ => Single.atMost_others (hdg _ _), calls_challenge,
      fun _ _ _ _ _ => Single.atMost_others (calls_encode _ _ _ _), calls_check⟩
  have keep (r k) (h : ∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo r) k) := (wrapperCalls G).1 _ A r k h
  have bounded := (wrapperCalls G).2 rule p _ { q with fn := qc } _ (fun pk => ⟨keep _ _ hq pk,
    keep _ _ (fun pk sh => (hA pk sh).2.2.1) pk, keep _ _ (fun pk sh => (hA pk sh).2.2.2.1) pk,
    keep _ _ (fun pk sh => (hA pk sh).2.2.2.2.1) pk, keep _ _ (fun pk sh => (hA pk sh).2.2.2.2.2) pk⟩) costs
  have calls := (reductionCalls G p _ _ _ bounded costs).1
  exact ⟨fun pk => (calls pk).1, budget_distinguisher (fun pk => (calls pk).1) fun pk =>
    cast (congrArg (AtMost · _ _) (funext fun x => by cases x <;> rfl)) ((calls pk).2.mono (by simp only; omega))⟩

attribute [local irreducible] Scheme.distinguisher Scheme.asker Mqom.reduction advPgow Mqom.Budget BoxBounded in
theorem _root_.Selection.Mqom.deployedIdeal : DeployedIdeal := by
  intro s _ n t point corrupt mu digest G hG hc hmu hdg rule H f A checks qc q hA hq qp q' A' B pr hqp
  have ⟨pre, budget⟩ := budget_deployed .fast s n t point corrupt mu digest hmu hdg rule A checks qc q hA hq
  have e : qc + Params.fast.tau * 2 ^ Params.fast.ell * q.sign + (genCalls .fast + nodeCalls .fast) + 4288 = q' := by
    have h1 : nodeCalls .fast = 26078 := by decide
    have h2 : genCalls .fast = 4288 := rfl
    have h3 : Params.fast.tau * 2 ^ Params.fast.ell = 4352 := by decide
    rw [h3]; omega
  have h1 := ask_fast s H pre budget hqp
  have h2 := (idealBoundFast H qp _ _ budget hqp).2
  rw [e] at h1 h2
  have b := Single.guessTermLevel G.S (q.fn + (G.S.d + G.S.c) * qp) qp _ (Nat.le_refl 2) (Nat.le_refl 256) Rat.le_refl hqp
  rw [← Rat.natCast_add, show q.fn + (G.S.d + G.S.c) * qp + qp = q.fn + 4 * qp from by show _ + 3 * _ + _ = _; omega] at b
  rw [Rat.natCast_add (5 * checks)]
  exact ⟨regroup (icm_sum fun E =>
    deployedROM G hG hc ⟨5, 128⟩ ⟨rfl, Nat.le_succ 4⟩ rule _ f sim _ (minEntropy _ _) A checks q hA) h1 b, h2⟩

theorem _root_.Selection.Mqom.coordinatorMeets : CoordinatorMeets := by
  intro s _ msg first mu digest G given known p A
  have hm (m) : (mu m).AtMost Mqom.Call.counts 0 := (calls_hash _ _).last
  have hd (pk m) : (digest pk m).AtMost Mqom.Call.counts 0 := (calls_hash _ _).last
  have hi := Sanity.instanceHolds (withOwner .fast s) mu digest 256 rfl
    (fun _ => det_bind (det_hash _ _) fun _ => trivial) fun _ _ => det_bind (det_hash _ _) fun _ => trivial
  exact ⟨(hi.1 3 2 [2] (by decide) rfl).1, hi.2 .., hm, hd, (honestBudgets G p msg none _ first []).2.1,
    fun pk sh => onBox_count (AtMost.map (coordinator_calls (G := G) (c := 0) (e := 4352)
      (fun _ => Single.atMost_others (hm _)) (fun _ _ => Single.atMost_others (hd _ _)) calls_challenge
      (fun _ _ _ _ _ => Single.atMost_others (calls_encode _ _ _ _)) p msg none pk) _)⟩

end Selection.Protocol
