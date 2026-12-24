import Selection.Proof.Mqom.Deployed
import Selection.Proof.MqomOne.CompactScheme
import Selection.Spec.MqomOne.Deployed
/-! The bound for the threshold protocol, for one tree. -/
namespace Selection.MqomOne
open Faest Scheme Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Mqom.Params}

theorem calls_pre (pk w) : Calls (compactPre (P := P) pk w) ((shape P).size - 1 + (P.tau * (2 ^ P.ell * 5) + genCalls P)) :=
  calls_block.skip fun _ => calls_block.skip fun _ => (calls_expand ..).seq fun _ => (calls_leavesWith ..).seq fun _ =>
    Calls.last ((calls_equations _).seq (m := 0) fun _ => Calls.last (calls_tabulate (m := 0) fun _ =>
      (calls_hash _ _).skip fun _ => Calls.last (calls_hash _ _).last))

/-- At most `n` calls, and each call uses up one unit of the second output. -/
def Spends {α : Type} (p : Prog (O P) (α × Nat)) (n : Nat) : Prop :=
  ∀ {β : Type} (k : α × Nat → Prog (O P) β) (m : Nat), (∀ a s, Calls (k (a, s)) (s + m)) → Calls (p >>= k) (n + m)

theorem spends_spread (salt s u n) : Spends (spread (P := P) salt s u n) n := by
  induction s generalizing u n with
  | leaf => exact fun k m h => h _ _
  | node id l r il ir =>
    cases n with
    | zero => exact fun k m h => h _ _
    | succ n =>
      intro β k m h
      simp only [spread, bind_eq, bind_assoc', pure_eq, pure_bind']
      refine AtMost.mono (n := 1 + (n + m)) ((calls_dm _ _).seq fun _ => il _ _ _ m fun a s => ?_) (by omega)
      exact ir _ s (fun b => k (a ++ b.1, b.2)) m fun _ _ => h _ _

theorem spends_path (salt) {s} (m : Heap Bool s) (z n) : Spends (path (P := P) salt m z n) n := by
  induction m generalizing z n with
  | leaf => exact fun k m h => h _ _
  | node ml mr il ir =>
    rw [path]; split
    · intro β k m h
      simp only [bind_eq, bind_assoc', pure_eq, pure_bind']
      exact il _ _ _ m fun a s => ir _ s (fun b => k (a ++ b.1, b.2)) m fun _ _ => h _ _
    · exact spends_spread _ _ _ _

theorem calls_encode (pub a id z) : Calls (encode (P := P) pub a id z) (tOpen P) := by
  refine (calls_search _ _).skip fun r => ?_
  match r with
  | none => trivial
  | some (_, _) => exact AtMost.mono (n := tOpen P - _ + 0) (spends_path _ _ _ _ _ 0 fun _ _ => by trivial) (by omega)

theorem calls_settle (salt) (i : Indices P) (y n) : Calls (settle salt i y n) (n * (leafCount P - 1)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have h (z) : Calls (released salt i z) (leafCount P - 1) := size_shape (P := P) ▸ (calls_expandOpen ..).last
    exact Nat.succ_mul n _ ▸ ih.seq fun _ => (h _).last

theorem calls_compactEncode (pub a id y) :
    Calls (compactEncode (P := P) pub a id y) ((depth P + 1) * (leafCount P - 1) + tOpen P) := by
  refine (calls_search _ _).skip fun r => ?_
  match r with
  | none => trivial
  | some (_, _) => exact (calls_settle _ _ _ _).seq fun _ => calls_encode _ _ _ _

theorem calls_challenge (pub a μ) : ((compact P).challenge pub a μ).AtMost (Query.otherIn Call.counts) 0 :=
  fun _ _ _ => AtMost.map (Single.atMost_others (S := compact P) (calls_search _ _)) _

attribute [local irreducible] Scheme.distinguisher in
theorem budget_distinguisher {A : (compact P).PreForger} {qc qp} (hA : ∀ pk, (A pk).AtMost PreQ.isPre qp)
    (hc : ∀ pk, (A pk).AtMost (PreQ.calls (Query.otherIn Call.counts)) qc) :
    Budget ((compact P).distinguisher compactSim A) qp (qc + (genCalls P + nodeCalls P)) := fun pk l hl =>
  (Single.otherCalls _ compactSim A pk Call.counts qc qp (hc pk) (hA pk)).2 _ (calls_compactCheck pk) l hl

end Selection.MqomOne

namespace Selection.Protocol
open Faest MqomOne
open Faest.Prog hiding pure bind

theorem budget_deployed_one (P : Mqom.Params) [DecidableEq (Mqom.PK P)] (n t point corrupt mu digest) :
    let G : Protocol := ⟨compact P, n, t, point, corrupt, 256, mu, digest⟩
    (∀ msg, (mu msg).AtMost Mqom.Call.counts 0) → (∀ pk msg, (digest pk msg).AtMost Mqom.Call.counts 0) →
    ∀ rule (A : G.BoxForger ⟨5, 128⟩) (checks qc : Nat) q, BoxBounded A checks q →
    (∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo (Call.isFn (Scheme.Query.otherIn Mqom.Call.counts))) qc) →
    MqomOne.Budget (G.S.distinguisher compactSim (G.reduction (G.behind rule (G.ofBox _ A)))) (q.presign + q.sign)
      (qc + ((depth P + 1) * (leafCount P - 1) + tOpen P) * q.sign + (Mqom.genCalls P + nodeCalls P)) := by
  intro G hmu hdg rule A checks qc q hA hq
  let p : G.S.Query → Bool := Scheme.Query.otherIn Mqom.Call.counts
  have costs : Costs.Hold ⟨Mqom.genCalls P, _, 0, 0, 0, _, Mqom.genCalls P + nodeCalls P⟩ G p :=
    ⟨Single.atMost_others Mqom.calls_gen, fun o _ _ => Single.atMost_others (by cases o <;> exact calls_pre _ _),
      fun _ => Single.atMost_others (hmu _), fun _ _ => Single.atMost_others (hdg _ _), calls_challenge,
      fun _ _ _ _ _ => Single.atMost_others (calls_compactEncode _ _ _ _), calls_compactCheck⟩
  have keep (r k) (h : ∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo r) k) := (wrapperCalls G).1 _ A r k h
  have bounded := (wrapperCalls G).2 rule p _ { q with fn := qc } _ (fun pk => ⟨keep _ _ hq pk,
    keep _ _ (fun pk sh => (hA pk sh).2.2.1) pk, keep _ _ (fun pk sh => (hA pk sh).2.2.2.1) pk,
    keep _ _ (fun pk sh => (hA pk sh).2.2.2.2.1) pk, keep _ _ (fun pk sh => (hA pk sh).2.2.2.2.2) pk⟩) costs
  have calls := (reductionCalls G p _ _ _ bounded costs).1
  exact budget_distinguisher (fun pk => (calls pk).1) fun pk =>
    cast (congrArg (AtMost · _ _) (funext fun x => by cases x <;> rfl)) ((calls pk).2.mono (by simp only; omega))

theorem regroup_one {x a b c d e u v w r s N : Rat} (h : x ≤ a + b + c + d + e + v / N + u / N) (h1 : b ≤ r + s)
    (h2 : c ≤ w) : x ≤ a + d + e + r + s + w + (u + v) / N := by grind

attribute [local irreducible] Scheme.distinguisher MqomOne.Budget BoxBounded in
theorem _root_.Selection.MqomOne.deployedIdeal : MqomOne.DeployedIdeal := by
  intro _ n t point corrupt mu digest G hG hc hmu hdg rule H f A checks qc q hA hq qp q' A' pr hqp
  have budget := budget_deployed_one .fast n t point corrupt mu digest hmu hdg rule A checks qc q hA hq
  have e0 : qc + ((depth .fast + 1) * (leafCount .fast - 1) + tOpen .fast) * q.sign + (Mqom.genCalls .fast + nodeCalls .fast) + 4288 = q' := by
    have h1 : nodeCalls .fast = 26111 := by decide
    have h2 : Mqom.genCalls .fast = 4288 := rfl
    have h3 : (depth .fast + 1) * (leafCount .fast - 1) + tOpen .fast = 61033 := rfl
    rw [h3]; omega
  have h1 := (compactIdealBoundFast H qp _ _ budget hqp).1
  rw [show (4288 : Rat) = ((4288 : Nat) : Rat) from rfl, ← Rat.natCast_add, e0] at h1
  have b := Single.guessTermLevel G.S (q.fn + (G.S.d + G.S.c) * qp) qp _ (Nat.le_refl 2) (Nat.le_refl 256) Rat.le_refl hqp
  rw [← Rat.natCast_add, show q.fn + (G.S.d + G.S.c) * qp + qp = q.fn + 4 * qp from by show _ + 3 * _ + _ = _; omega] at b
  rw [Rat.natCast_add (5 * checks)]
  exact regroup_one (icm_sum fun E =>
    deployedROM_list G rfl hG hc ⟨5, 128⟩ ⟨rfl, Nat.le_succ 4⟩ rule _ f compactSim _ (compactMinEntropy _ _) A checks q hA) h1 b

end Selection.Protocol
