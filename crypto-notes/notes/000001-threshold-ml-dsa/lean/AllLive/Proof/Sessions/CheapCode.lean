import AllLive.Proof.Sessions.Relay
/-! # The calls of the protocol's code, and of the reduction to IND-CPA -/
noncomputable section
namespace AllLive.Proof.Rel
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (Key)
variable {G : Setting} {r : Row} {κ : Kem} {c : Ora r κ → Bool}

theorem calls_H (x : Point r κ) : Law.Calls c (H x) 1 := calls_one _
theorem calls_firstPiece {D : (u : Use r) → Code r κ u.Ans} (hD : ∀ u, Law.Calls c (D u) 1) (i) (l : List (Fin 32)) :
    Law.Calls c (firstPiece D i l) (l.length * 2) := by
  induction l with
  | nil => exact calls_pure _
  | cons n l ih =>
    refine calls_le (n := 2) (m := l.length * 2) ?_ (fun _ => calls_ite (calls_pure _) ih) (by simp; omega)
    unfold drawPiece; split
    · exact calls_map _ (Law.calls_mono (hD _) (by omega))
    · exact calls_add (hD _) fun _ => calls_map _ (calls_H _)
theorem calls_wrap (head i s y) : Law.Calls c (wrap (r := r) (κ := κ) head i s y) (1 + (1 + 0)) :=
  calls_add (calls_H _) fun _ => calls_add (calls_H _) fun _ => calls_pure _
theorem calls_dealCode {D : (u : Use r) → Code r κ u.Ans} (hD : ∀ u, Law.Calls c (D u) 1) {caps} (hc : ∀ i, Law.Calls c (caps i) 1) (ek) :
    Law.Calls c (deal D caps ek) (effort r) := by
  unfold deal; split_ifs
  · refine Law.calls_mono (n := 1 + (r.N * 64 + (r.N * (r.N * 1) + (1 + (r.N * (1 + (1 + (1 + 0))) + (r.N * 1 + 0)))))) ?_
      (by unfold effort; nlinarith)
    refine calls_add (hD _) fun _ => calls_add (calls_each fun i => calls_firstPiece hD i _) fun _ => calls_ite ?_ (calls_pure _)
    refine calls_add (calls_each fun _ => calls_each fun _ => ?_) fun _ => calls_add (calls_H _) fun _ =>
      calls_add (calls_each fun i => calls_add (hc i) fun _ => calls_wrap ..) fun _ => calls_add (calls_each fun _ => ?_) fun _ => calls_pure _
    · exact hD _
    · exact calls_H _
  · exact calls_pure _
theorem calls_groupOf (rec : Record r) : Law.Calls c (groupOf (κ := κ) rec) (1 + (1 + 0)) :=
  calls_add (calls_H _) fun _ => calls_add (calls_H _) fun _ => calls_pure _
variable (s : Signer r)
theorem calls_commit (fresh) : Law.Calls c (commit (κ := κ) s fresh) (1 + (1 + (1 + (r.K * 1 + (r.K * 1 + 0))))) := by
  refine calls_add (calls_H _) fun _ => calls_add (calls_H _) fun _ => calls_add (calls_H _) fun _ =>
    calls_add (calls_each fun _ => calls_map _ ?_) fun _ => calls_add (calls_each fun _ => ?_) fun _ => calls_pure _
  all_goals exact calls_H _
theorem calls_reveal (a ctx msg cms sum) : Law.Calls c (reveal (κ := κ) s a ctx msg cms sum) (2 + (1 + 0)) :=
  calls_ite (calls_add (calls_digest (fun _ => calls_one _) ..) fun _ => calls_add (calls_H _) fun _ => calls_pure _) (calls_pure _)
theorem calls_flag (a e sds) :
    Law.Calls c (flag (κ := κ) s a e sds) (r.N * 1 + (r.N * (r.K * 1) + (r.K * 16 + (1 + (r.padDraws * 1 + (1 + 0)))))) := by
  refine calls_add (calls_each fun _ => ?_) fun _ => calls_ite (calls_add (calls_each fun _ => calls_each fun _ => ?_) fun _ =>
    calls_add (calls_each fun _ => calls_steer (fun _ => calls_one _) ..) fun _ => calls_add (calls_H _) fun _ =>
    calls_add (calls_each fun _ => calls_map _ ?_) fun _ => calls_add (calls_H _) fun _ => calls_pure _) (calls_pure _)
  all_goals exact calls_H _
theorem calls_respond (f want) : Law.Calls c (respond (κ := κ) s f want) (2 * r.N) := by
  unfold respond; split_ifs with w
  · refine calls_map _ (Law.calls_mono (calls_each_sum (w := fun k => if k ∈ want then r.N else 0) fun k => ?_) (sum_wanted w.2.1 _))
    split
    · split_ifs
      · exact calls_map _ (calls_le (n := r.N * 1) (m := 0) (calls_each fun _ => calls_ite (calls_pure _) (calls_map _ (calls_H _)))
          (fun _ => calls_pure _) (by omega))
      · exact calls_pure _
    · exact calls_pure _
  · exact calls_pure _
theorem calls_request {c : Ora G.r G.κ → Bool} {ek dealer loader} (hd : ∀ e, Law.Calls c (dealer e) (effort G.r))
    (hl : ∀ d i p, Law.Calls c (loader d i p) (effort G.r)) (x : Req G) (s) : Law.Calls c (answer ek dealer loader x s) (effort G.r) := by
  have pd : G.r.padDraws ≤ G.r.K + 1 := by unfold Row.padDraws; omega
  cases x with
  | deal ek => rw [answer]; exact calls_ite (calls_pure _) (calls_map _ (hd _))
  | load i p =>
    rw [answer]; split
    · exact calls_ite (calls_map _ (hl ..)) (calls_pure _)
    · exact calls_pure _
  | commit i =>
    rw [answer]; split
    · exact calls_ite (calls_le (n := 0) (calls_sample _) (fun _ => calls_add (m := 0) (calls_commit _ _) fun _ => calls_pure _)
        (by unfold effort; omega)) (calls_pure _)
    · exact calls_pure _
  | reveal n ctx msg cms sum =>
    rw [answer]; split
    · exact calls_ite (calls_map _ (Law.calls_mono (calls_reveal ..) (by unfold effort; omega))) (calls_pure _)
    · exact calls_pure _
  | flag n sds =>
    rw [answer]; split
    · exact calls_map _ (Law.calls_mono (calls_flag ..) (by unfold effort; nlinarith))
    · exact calls_pure _
  | respond n want =>
    rw [answer]; split
    · exact calls_map _ (Law.calls_mono (calls_respond ..) (by unfold effort; omega))
    · exact calls_pure _
theorem calls_verdict {c : Ora G.r G.κ → Bool} (o) (s : State G) : Law.Calls c (verdict o s) (effort G.r) := by
  unfold verdict; split
  · exact calls_le (calls_H _) (fun _ => calls_add (m := 0) (calls_accepts (fun _ => calls_one _) ..) fun _ => calls_pure _)
      (by unfold effort; omega)
  · exact calls_pure _

theorem calls_apart {α : Type} {p : G.Code α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (c) :
    Law.Calls c (lower (p.via apart)) n := by
  refine Law.calls_mono (calls_via (k := 1) (c := fun _ => true) (Law.calls_mono (calls_via (k := 1) h fun z => ?_) (one_mul n).le)
    fun z => calls_one (R := Two Nothing (Apart G)) (Sum.inr z)) (one_mul n).le
  unfold apart; split <;> exact calls_one _
theorem cpa_profile (j : G.Party) : (toCpa j).Profile isOra (fun _ => false) fun _ => 1 := fun x s o => by
  rcases x with z | x
  · exact ⟨_, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · cases o
theorem cpa_steps (j : G.Party) (c) : (toCpa j).Steps isOra c (fun _ => True) (effort G.r) where
  first _ := Law.calls_iff.1 (calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_pure _) (by omega))
  host x s o _ := by
    rcases x with z | x
    · exact absurd rfl o
    · refine Law.calls_iff.1 (calls_map _ (calls_apart (calls_request (fun e => calls_dealCode (fun _ => calls_H _) (fun i => ?_) e)
        (fun d i p => calls_ite (calls_map _ (Law.calls_mono (calls_groupOf _) (by unfold effort; omega))) (calls_pure _)) x _) c))
      exact calls_ite (calls_pure _) (calls_add (m := 0) (calls_map _ (calls_H _)) fun _ =>
        calls_ite (calls_map _ (calls_sample _)) (calls_pure _))
  last o s _ := calls_apart (calls_verdict o _) c
end AllLive.Proof.Rel
