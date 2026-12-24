import QuorumLock.Proof.Hiding.Programs
/-! # The guarded game -/
open Finset
open scoped BigOperators ENNReal Classical
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params} (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload)

noncomputable def guardTree (b : Bool) : Alg (Query P) (Answer P) Bool → Payloads P → Alg (Query P) (Answer P) Bool
  | .ret x, _ => .ret x
  | .ask (.lock s i g p) k, log =>
    if Full (Function.update (log s) i (some (g, p))) g ∧
        ∃ j p', Function.update (log s) i (some (g, p)) j = some (g, p') ∧ π s j g p' ≠ p' then guardTree b (k {}) log
    else .ask (.lock s i g (if b then π s i g p else p)) fun a => guardTree b (k a)
      (if a.vote.isSome then Function.update log s (Function.update (log s) i (some (g, p))) else log)
  | .ask x k, log => .ask x fun a => guardTree b (k a) log

theorem runWith_guard (b : Bool) (w : World P) : ∀ (B : Alg (Query P) (Answer P) Bool) (log : Payloads P) (st : State P),
    runWith (guardedStep π b w) B (log, st) = runWith w.step (guardTree π b B log) st
  | .ret _, _, _ => rfl
  | .ask q k, log, st => by
    cases q with
    | lock s i g p =>
      simp only [runWith, guardedStep, guardTree]
      by_cases h : Full (Function.update (log s) i (some (g, p))) g ∧
          ∃ j p', Function.update (log s) i (some (g, p)) j = some (g, p') ∧ π s j g p' ≠ p'
      · simp only [if_pos h]; exact runWith_guard b w (k _) _ _
      · simp only [if_neg h]; exact runWith_guard b w (k _) _ _
    | _ => exact runWith_guard b w (k _) _ _

theorem guardTree_bound (b : Bool) (c : Query P → Prop) (hc : ∀ s i g p p', c (.lock s i g p) ↔ c (.lock s i g p')) :
    ∀ (B : Alg (Query P) (Answer P) Bool) (log : Payloads P) (Q : ℕ), B.Bound c Q → (guardTree π b B log).Bound c Q
  | .ret _, _, _, _ => Alg.bound_ret _ _ _
  | .ask q k, log, Q, hb => by
    rw [Alg.bound_ask] at hb
    cases q with
    | lock s i g p =>
      rw [guardTree]
      split
      · by_cases e : c (.lock s i g p)
        · obtain ⟨m, rfl, hk⟩ := hb.1 e
          exact (guardTree_bound b c hc _ _ _ (hk _)).mono (Nat.le_succ _)
        · exact guardTree_bound b c hc _ _ _ (hb.2 e _)
      · exact Alg.bound_ask.2 ⟨fun h => (hb.1 ((hc ..).1 h)).imp fun m h' => ⟨h'.1, fun a => guardTree_bound b c hc _ _ _ (h'.2 a)⟩,
          fun h a => guardTree_bound b c hc _ _ _ (hb.2 (fun h' => h ((hc ..).1 h')) a)⟩
    | _ =>
      exact Alg.bound_ask.2 ⟨fun h => (hb.1 h).imp fun m h' => ⟨h'.1, fun a => guardTree_bound b c hc _ _ _ (h'.2 a)⟩,
        fun h a => guardTree_bound b c hc _ _ _ (hb.2 h a)⟩

theorem vote_isSome (c : Coins P) (σ : SimState P) (s : P.Slot) (i : P.Honest) (g : P.Msg)
    (lk : P.Honest → Option P.Payload) (h : σ.Accepts s i) : (c.step σ (.lock s i g lk)).1.vote.isSome = true := by
  obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.1 h.1
  simp only [Coins.step, hψ, h.2, Option.isSome_some]

theorem guard_ideal (c : Coins P) : ∀ (B : Alg (Query P) (Answer P) Bool) (log log' : Payloads P) (σ : SimState P),
    (∀ s j, log' s j = (log s j).map fun x => (x.1, π s j x.1 x.2)) →
    runWith (idealStep c) (guardTree π true B log) (log', σ) = runWith (idealStep c) (guardTree π false B log) (log, σ)
  | .ret _, _, _, _, _ => rfl
  | .ask q k, log, log', σ, h => by
    cases q with
    | lock s i g p =>
      rw [guardTree, guardTree]
      split
      · exact guard_ideal c _ _ _ _ h
      rename_i hn
      simp only [runWith, idealStep, if_true, Bool.false_eq_true, if_false]
      by_cases ha : σ.Accepts s i
      · have k1 : ∀ s' j, Function.update log' s (Function.update (log' s) i (some (g, π s i g p))) s' j =
            (Function.update log s (Function.update (log s) i (some (g, p))) s' j).map fun x => (x.1, π s' j x.1 x.2) := by
          intro s' j
          by_cases e : s' = s
          · subst e
            by_cases e' : j = i
            · subst e'; simp
            · simp [e', h]
          · simp [e, h]
        have k2 := k1 s
        simp only [Function.update_self] at k2
        have hl : leakOf (Function.update (log s) i (some (g, p))) g =
            leakOf (Function.update (log' s) i (some (g, π s i g p))) g := by
          refine leak_eq _ _ g (fun j => by rw [k2 j, Option.map_map]; rfl) ?_
          by_cases hf : Full (Function.update (log s) i (some (g, p))) g
          · refine .inl fun j x x' a b => ?_
            rw [k2 j, a] at b
            obtain rfl : π s j g x = x' := by simpa using b
            by_contra e
            exact hn ⟨hf, j, x, a, Ne.symm e⟩
          · exact .inr (not_le.1 hf)
        simp only [if_pos ha, ← hl, vote_isSome c σ s i g _ ha, if_true]
        exact guard_ideal c _ _ _ _ k1
      · simp only [if_neg ha, Option.isSome_none, Bool.false_eq_true, if_false]
        exact guard_ideal c _ _ _ _ h
    | _ => exact guard_ideal c (k _) _ _ _ h

theorem law_guarded (b : Bool) (A : Alg (Query P) (Answer P) Prop) :
    (guarded P π b).law A.toProg True = treeReal (guardTree π b A.decided fun _ _ => none) := by
  rw [guarded, law_drawThen, Ex_world]; simp only [runWith_guard]; rfl

theorem payloads_guarded_core : PayloadsHidden := fun P A π Qh Qm hP h1 h2 =>
  abs_Pr_sub_le _ _ A _ (mul_nonneg zero_le_two (loss_nonneg ..)) fun B hB => by
    have x := fun b => tree_loss hP (guardTree π b B.decided fun _ _ => none)
      (guardTree_bound π b _ (fun _ _ _ _ _ => Iff.rfl) _ _ _ (bound_decided (bound_of_calls _ A _ h1 B hB)))
      (guardTree_bound π b _ (fun _ _ _ _ _ => Iff.rfl) _ _ _ (bound_decided (bound_of_calls _ A _ h2 B hB)))
    have e : treeIdeal (guardTree π true B.decided fun _ _ => none) =
        treeIdeal (guardTree π false B.decided fun _ _ => none) := by
      unfold treeIdeal
      refine Ex_congr _ fun φ => Ex_congr _ fun H => Ex_congr _ fun T => Ex_congr _ fun e => ?_
      rw [guard_ideal π _ B.decided (fun _ _ => none) (fun _ _ => none) _ fun _ _ => rfl]
    have y := x true
    rw [e] at y
    rw [law_guarded, law_guarded, two_mul, ENNReal.ofReal_add (loss_nonneg ..) (loss_nonneg ..), ← add_assoc, ← add_assoc]
    exact ⟨(x false).1.trans (add_le_add y.2 le_rfl), y.1.trans (add_le_add (x false).2 le_rfl)⟩

end QuorumLock
