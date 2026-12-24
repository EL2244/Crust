import Freshet.Dealing.Statement.Keys
import Freshet.Dealing.Witness.FalseRows
import Common.Tools.Calls
/-! # Control: two honest parties with different keys

`KeysAgree` bounds the chance that two honest parties hold different vectors for one key. This control shows that the
event can happen, so the term for a collision cannot be dropped. In the setting `tiny`, let the commitment oracle give one digest on all
openings, with a pad that depends on the opening. Then two honest parties take different openings for the key's lots, both
pass the test of digests, and they form different keys. -/
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function

/-- The commitment oracle gives the digest 0 on each opening, and a pad whose first part repeats the opening's first value. -/
def OneDigest (g : Oracles tiny) : Prop := ∀ e op, g (.commit e op) = (0, (fun _ => op 0, 0))
/-- **A split key occurs.** The setting `tiny` is valid. Under any values of the oracles with one digest for all openings,
answered moves lead from the empty state to two honest parties with different keys (`Ending.SplitKey`). And in the game
itself, an adversary with no call and 24 other moves reaches this event with positive chance, by guessing the oracles'
values. So `KeysAgree` bounds an event that can happen. -/
def SplitKeyOccurs : Prop := tiny.Valid ∧
  (∀ (g : Oracles tiny) (a : Rho × Mat), OneDigest g → ∃ (moves : List (Move tiny)) (s : State tiny),
    Runs g a moves .empty s ∧ ∀ pub F ok, Ending.SplitKey ⟨a, pub, F, ok, s⟩) ∧
  ∃ 𝒜 : Adversary tiny, (∀ i, (𝒜 i).Calls Move.isHash 0) ∧ (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) 24) ∧
    0 < chance 𝒜 Ending.SplitKey

/-! ## Proofs -/
section
variable (g : Oracles tiny) (a : Rho × Mat)
/-- A holder of the plan forms a key from any openings, when all openings give the digest 0. -/
theorem keyAny_step (hg : OneDigest g) {s : State tiny} {l : Party tiny} (hp : (s.proc 0 l).plan = some (planOf g a))
    (hq : s.HoldsPlan 0 l (planOf g a)) (hk : (s.proc 0 l).keys 0 = none) (ops : Fin tiny.D → Op) :
    fixed g (act s 0 l a (.key 0 ops)) = .pure (some (), s.put 0 l { s.proc 0 l with
      keys := update (s.proc 0 l).keys 0 (some ((planOf g a).sum 0 - ∑ i, fun _ => ops i 0)) }) := by
  simp only [act, hp]; rw [if_pos ⟨hq, hk⟩]
  rw [fixed_then (fixed_each (v := fun i => ((0 : Dig), ((fun _ => ops i 0 : Vec 6 Fq), (0 : Pad tiny.b)))) fun i =>
    show fixed g (read (.commit (0, (planOf g a).place (.inl 0) i) (ops i))) = _ from congrArg PMF.pure (hg _ _))]
  rw [if_pos fun i => by
    show (0 : Dig) = (if keyDealers i ∈ tiny.C then (sub0 g).cm else fun b => (sealedOf g a (keyDealers i) b).1) 0
    rw [if_neg (keyDealers_honest i)]
    exact (congrArg Prod.fst (hg _ _)).symm]
  rfl
/-- The moves: deals, the corrupt submission, takes, both echoes, and two requests for the key with different openings. -/
def movesS : List (Move tiny) :=
  honest.map (fun l => .ask 0 l .deal) ++ ([.submit 0 0 (sub0 g)] ++ (pairs.map gotMove ++
    (honest.map (fun l => .ask 0 l (.echoDeal (dealOf g a))) ++ (honest.map (fun l => .ask 0 l (.echoPlan (planOf g a))) ++
      [.ask 0 1 (.key 0 fun _ _ => 0), .ask 0 2 (.key 0 fun _ _ => 1)]))))
theorem split_reached (hg : OneDigest g) :
    ∃ s, Runs g a (movesS g a) .empty s ∧ ∀ pub F ok, Ending.SplitKey ⟨a, pub, F, ok, s⟩ := by
  have n1 : (1 : Party tiny) ∉ tiny.C := by decide
  have n2 : (2 : Party tiny) ∉ tiny.C := by decide
  obtain ⟨s1, r1, h1⟩ := deal_phase g a
  obtain ⟨s2, r2, h2⟩ := submit_phase g a h1
  obtain ⟨s3, r3, h3⟩ := got_phase g a h2
  obtain ⟨s4, r4, h4⟩ := echoDeal_phase g a h3
  obtain ⟨s5, r5, h5⟩ := echoPlan_phase g a h4
  have e1 : s5.proc 0 1 = P3 g a 1 := proc_at h5 n1
  obtain ⟨x1, f1, a1⟩ := one_ask' g a n1 ⟨_, keyAny_step g a hg (s := s5) (by rw [e1]; rfl)
    (plan_at g a h5 (fun _ _ => rfl) n1) (by rw [e1]; rfl) fun _ _ => 0⟩
  have h6 := h5.put 1 { s5.proc 0 1 with
    keys := update (s5.proc 0 1).keys 0 (some ((planOf g a).sum 0 - ∑ _i : Fin tiny.D, fun _ => (0 : Fq))) }
  have e2 := (proc_at h6 n2).trans (update_of_ne (by decide) _ _)
  obtain ⟨x2, f2, a2⟩ := one_ask' g a n2 ⟨_, keyAny_step g a hg (by rw [e2]; rfl)
    (plan_at g a h6 (fun j _ => by
      by_cases e : j = 1
      · subst e; rw [update_self, e1]; rfl
      · rw [update_of_ne e]; rfl) n2) (by rw [e2]; rfl) fun _ _ => 1⟩
  refine ⟨_, r1.append (r2.append (r3.append (r4.append (r5.append (.cons x1 f1 a1 (.cons x2 f2 a2 (.nil _))))))),
    fun _ _ _ => ⟨0, 0, 1, 2, (planOf g a).sum 0 - ∑ _i : Fin tiny.D, fun _ => (0 : Fq),
      (planOf g a).sum 0 - ∑ _i : Fin tiny.D, fun _ => (1 : Fq), n1, n2, ?_, ?_, fun e => ?_⟩⟩
  · simp [State.put, update_of_ne (show (1 : Party tiny) ≠ 2 by decide)]
  · simp [State.put]
  · have e' := congrFun (sub_right_injective e) 0
    simp only [Finset.sum_apply, sum_const, card_univ, Fintype.card_fin, tiny_D, smul_zero] at e'
    revert e'
    decide
end

/-- Values of the oracles with one digest for all openings. -/
def oneDigest : Oracles tiny
  | .commit _ op => (0, (fun _ => op 0, 0))
  | z => z.law.support_nonempty.some
theorem oneDigest_mem (z : Point tiny) : oneDigest z ∈ z.law.support := by
  cases z with
  | commit e op => exact PMF.mem_support_uniformOfFintype _
  | _ => exact Set.Nonempty.some_mem _
theorem movesS_unsigned (g : Oracles tiny) (a : Rho × Mat) : ∀ x ∈ movesS g a, Unsigned x := by
  intro x hx
  simp only [movesS, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨l, -, rfl⟩ | rfl | ⟨y, -, rfl⟩ | ⟨l, -, rfl⟩ | ⟨l, -, rfl⟩ | rfl | rfl
  case inr.inr.inl => unfold gotMove; split <;> trivial
  all_goals trivial
theorem unsigned_not_hash {x : Move tiny} (h : Unsigned x) : x.isHash = false := by
  cases x with
  | call z => exact h.elim
  | _ => rfl

/-- **Control: a split key occurs.** -/
theorem split_key_occurs : SplitKeyOccurs := by
  refine ⟨tiny_valid, fun g a hg => ⟨_, split_reached g a hg⟩, ?_⟩
  let a : Rho × Mat := Classical.arbitrary _
  let F : Forgery tiny := ⟨⟨0, 0, 0⟩, [], keyDealers, fun _ => (⟨[], 0, fun _ => false⟩ : Sig), [], 0, ⟨[], 0, fun _ => false⟩⟩
  obtain ⟨s, r, h⟩ := split_reached oneDigest a fun _ _ => rfl
  refine ⟨fun _ => script F (movesS oneDigest a), fun _ => (script_calls _ F _).mono ?_, fun _ => (script_calls _ F _).mono ?_,
    chance_pos oneDigest_mem F r (movesS_unsigned _ _) fun pub ok => h pub F ok⟩
  · exact (List.countP_eq_zero.2 fun x hx => by simp [unsigned_not_hash (movesS_unsigned _ _ x hx)]).le
  · exact List.countP_le_length.trans (le_of_eq rfl)

end Freshet.Dealing.Witness
