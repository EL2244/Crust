import MoulinHelped.Adaptive.Static.Proof.Redraw.Shape
/-! # The form of the messages of a plain run -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

/-- Message number n of party i, on what it holds. -/
def Scene.says (X : Scene G) (i : Party G) (n : ℕ) (o : PartyState G) : Message G :=
  ((X.P.party X.d.task i).sent X.d.gots)[n - 1]?.elim {} (·.body o)
/-- Message number n is a padded sum of quadratic terms in the points, lists entries that read the points alone, and carries the deals, the
rounding or the audit. -/
def Scene.Form (X : Scene G) (n : ℕ) : Prop := ∃ (len m : ℕ) (y : Course) (ψ : Party G → (Bool → Vals) → Party G → Vals) (A : Prop),
  len ≤ 2 ^ 21 ∧ (32 ≤ n → len = 0) ∧ (A → n = 4) ∧ ∀ i o, X.says i n o =
    { sum := o.padded X.d.task i n len (y.term X.P m (X.P.vals X.d.task i o))
      toCoordinator := if n = 3 then X.P.roundingMessage X.d.task i o else if A then (X.P.audit X.d.task i o (X.d.reply 3)).toCoordinator else 0
      entry := ψ i (X.P.points X.d.task i o)
      deal := if n = 2 then fun b => X.P.entry X.d.task i o b else 0
      seeds := if A then (X.P.audit X.d.task i o (X.d.reply 3)).seeds else fun _ => none }
namespace Shape
theorem padded_zero (t : Task G) (i : Party G) (o : PartyState G) (n : ℕ) (x : ℕ → Moulin.Fp) : o.padded t i n 0 x = 0 := by
  funext k; simp [PartyState.padded, cut]
theorem padded_congr (t : Task G) (i : Party G) (o : PartyState G) (n len : ℕ) {x x' : ℕ → Moulin.Fp} (h : ∀ k < len, x k = x' k) :
    o.padded t i n len x = o.padded t i n len x' := by
  funext k
  by_cases hk : k < len <;> simp [PartyState.padded, cut, ofP, hk, h]
def flight (l : List (List (Affine × Affine) × Affine)) : Course := ⟨⟨fun _ => none, 0⟩, [], [l], 0, 0, 0, 0, 0⟩
theorem flight_term (P : Plan) (l) (v : Dealt) (k : ℕ) : (flight l).term P 3 v k = l[k]?.elim 0 (onPoints (read v)) := by
  simp [Course.term, flight]
variable {X : Scene G} {n : ℕ}
theorem form_list (h2 : n ≠ 2) (h3 : n ≠ 3) (ψ : Party G → (Bool → Vals) → Party G → Vals)
    (h : ∀ i o, X.says i n o = { entry := ψ i (X.P.points X.d.task i o) }) : X.Form n :=
  ⟨0, 0, flight [], ψ, False, by omega, fun _ => rfl, False.elim, fun i o => by simp [h, h2, h3, padded_zero]⟩
theorem says_of (hk : X.d.task.slots = 0) {σ : Stage G} (hn : n ≤ X.d.gots.length) (h : X.P.stage X.d.task (X.d.gots.take n) = some (.inl σ))
    (i : Party G) (o : PartyState G) : X.says i (n + 1) o = (X.P.sentAt X.d.task i (n + 1) σ).body o := by
  have := (member_fly (i := i) hk).2 ⟨σ, h, rfl⟩
  rw [List.length_take, min_eq_left hn] at this
  rw [Scene.says, Nat.add_sub_cancel, PartySteps.sent_get.2 ⟨hn, this⟩]; rfl
theorem says_none (hk : X.d.task.slots = 0) (h : ¬ (n ≤ X.d.gots.length ∧ ∃ σ, X.P.stage X.d.task (X.d.gots.take n) = some (.inl σ)))
    (i : Party G) (o : PartyState G) : X.says i (n + 1) o = {} := by
  rcases e : ((X.P.party X.d.task i).sent X.d.gots)[n]? with _ | s
  · rw [Scene.says, Nat.add_sub_cancel, e]; rfl
  · obtain ⟨hn, hs⟩ := PartySteps.sent_get.1 e
    obtain ⟨σ, hσ, -⟩ := (member_fly hk).1 hs
    exact absurd ⟨hn, σ, hσ⟩ h
end Shape
open MoulinHelped.Adaptive.Shape

theorem Scene.forms {X : Scene G} (hG : G.Ok) (hE : X.Ended) (hnew : X.d.task.receivers = ∅) (n : ℕ) : X.Form n := by
  have F := hE.fits
  have done := (member_done F.plain).1 (hE.ends _ (lead_honest hG hE)).1
  have hp := past_gots X.d
  have one (i o) : X.says i 1 o = {} := says_of (n := 0) (σ := .first) F.plain (by omega) rfl i o
  rcases n with _ | n
  · exact form_list (by omega) (by omega) 0 one
  by_cases hσ : n ≤ X.d.gots.length ∧ ∃ σ, X.P.stage X.d.task (X.d.gots.take n) = some (.inl σ)
  all_goals
    have say := fun σ => says_of (X := X) (n := n) (σ := σ) F.plain
    have quiet := says_none (X := X) (n := n) F.plain
    generalize hγ : X.d.gots = γ at done hp hσ say quiet
    rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g, γ⟩⟩⟩
    · simp [Plan.stage] at done
    · simp [Plan.stage] at done
    · simp [Plan.stage, hnew, Plan.engineStage] at done
  swap
  · refine form_list ?_ ?_ 0 (quiet hσ) <;> intro e <;> refine hσ ?_
    · obtain rfl : n = 1 := by omega
      exact ⟨by simp, _, rfl⟩
    · obtain rfl : n = 2 := by omega
      exact ⟨by simp, .squares, by simp [Plan.stage, hnew, Plan.engineStage]⟩
  obtain ⟨hn', σ, hσ⟩ := hσ
  replace say := say σ hn' hσ
  have r3 : X.d.reply 3 = g.1 := by simp [Transcript.reply, hp]
  simp only [Plan.stage, if_pos hnew, Plan.engineStage] at done
  by_cases sq : X.P.Squared X.d.task g.1
  swap
  · simp [sq] at done
  rw [if_pos sq] at done
  rcases hr : reach (X.P.program (signsOf g.1.sum) (candidateOf X.d.task g.1)) X.P.start (squares X.P g.1) γ with _ | ⟨out, seen, γ'⟩ | ⟨c, cur, s⟩
  · simp [hr] at done
  swap
  · simp [hr] at done
  simp only [hr] at done
  obtain ⟨r₀, τ₂, r₁, τ₄, r₂, far, hκ, stages⟩ := check_done done
  obtain ⟨-, w2, w3, -⟩ := reach_within (F.within g.1.sum g.1) hr
  have tk := reach_take hr
  generalize flightsOf (X.P.program (signsOf g.1.sum) (candidateOf X.d.task g.1)) X.P.start γ = fl at w2 w3 tk
  rcases n with _ | _ | _ | m
  · exact form_list (by omega) (by omega) 0 one
  · cases hσ
    exact ⟨0, 0, flight [], 0, False, by omega, fun _ => rfl, False.elim, fun i o => by simp [say, Plan.sentAt, padded_zero]⟩
  · simp only [List.take_succ_cons, List.take_zero, Plan.stage, if_pos hnew, Plan.engineStage] at hσ
    cases hσ
    refine ⟨X.P.signs, 3, flight (firsts X.P), 0, False, F.counts.1, by omega, False.elim, fun i o => ?_⟩
    rw [say, padded_congr (x' := fun n => X.P.eval X.d.task i o (cell false n) ^ 2)]
    · simp [Plan.sentAt]
    · intro k hk
      rw [flight_term]
      simp [firsts, hk, onPoints, read, Plan.eval, _root_.sq]
      rfl
  simp only [List.take_succ_cons, Plan.stage, if_pos hnew, Plan.engineStage, if_pos sq] at hσ
  obtain ⟨t1, t2⟩ := tk m
  by_cases hm : m < fl.length
  · obtain ⟨c, cur, s', e, e'⟩ := t1 hm
    simp only [e] at hσ
    cases hσ
    refine ⟨(bare c cur).length, 3, flight (bare c cur), 0, γ.take m = [] ∧ X.d.task.attempts ≠ 0, (w3 _ (List.mem_of_getElem? e')).1,
      by omega, fun a => ?_, fun i o => ?_⟩
    · have := congrArg List.length a.1
      simp only [List.length_take, List.length_cons, List.length_nil] at this hn'
      omega
    · rw [say, padded_congr (x := (flight (bare c cur)).term X.P 3 (X.P.vals X.d.task i o))
        (x' := fun j => (bare c cur)[j]?.elim 0 (onPoints (X.P.eval X.d.task i o))) _ _ _ _ _ fun k _ => flight_term _ _ _ _, r3]
      simp only [Plan.sentAt, decide_eq_true_eq]
      split_ifs <;> first | rfl | omega
  · simp only [t2 (not_lt.1 hm)] at hσ
    have S := F.sized.2.2.2
    rcases stages _ σ hσ with rfl | ⟨e, rfl⟩ | rfl | ⟨e, rfl⟩ | rfl | rfl | ⟨e, κ', rfl⟩
    · exact form_list (by omega) (by omega) (fun i p _ => if i ∈ X.d.task.dealers.toFinset then
        narrow (X.P.coin (fun b n => (p b n).1) 0, (wide (p false)).2) else 0) say
    · refine ⟨16 * X.P.second.len - 16, 4, ⟨out, seen, [], r₀, τ₂, r₁, τ₄, r₂⟩, 0, False, by simp only [Plan.second]; omega, by omega,
        False.elim, fun i o => ?_⟩
      rw [say, padded_congr (x' := flatten (X.P.field2 (X.P.dealt X.d.task i o) seen r₀.1)) _ _ _ _ _ fun k hk => by
        rw [Course.term, if_pos (by simp), if_pos (show k < 16 * X.P.k1 - 16 from hk)]; rfl]
      simp [Plan.sentAt]
    · exact form_list (by omega) (by omega) (fun i p _ => if i ∈ X.d.task.dealers.toFinset then
        narrow (X.P.coin (fun b n => (p b n).1) 1, 0) else 0) say
    · refine ⟨16 * X.P.fourth.len - 16, 6, ⟨out, seen, [], r₀, τ₂, r₁, τ₄, r₂⟩, 0, False, by simp only [Plan.fourth]; omega, by omega,
        False.elim, fun i o => ?_⟩
      rw [say, padded_congr (x' := flatten (X.P.field4 (X.P.dealt X.d.task i o) seen r₀.1 τ₂ r₁)) _ _ _ _ _ fun k hk => by
        rw [Course.term, if_neg (by simp), if_pos (by simp), if_pos (by simp only [Plan.fourth] at hk; omega)]; rfl]
      simp [Plan.sentAt]
    · exact form_list (by omega) (by omega) (fun i p _ => if i ∈ X.d.task.dealers.toFinset then
        narrow (X.P.coin (fun b n => (p b n).1) 2, 0) else 0) say
    · exact form_list (by omega) (by omega) (fun i p _ => if i ∈ X.d.task.parties then
        let e := X.P.ends (fun b n => (p b n).1) seen r₀.1 τ₂ r₁ τ₄ r₂
        cat (8, 16) (fitSum (X.P.kept, X.P.keptModQ) r₀ (p true)) (if i ∈ X.d.task.dealers.toFinset then cut (32, 0) (ofP (flatten
          (Moulin.Engine.nth ![e 0, e 1, e 2, (wide (fitSum ((X.P.count X.d.task false).1 - 8, 0) r₀ (p false))).1]))) else 0) else 0) say
    · exact form_list (by omega) (by omega) 0 say
end MoulinHelped.Adaptive
