import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CorePhaseB
import MoulinMajority.Adaptive.Static.Proof.Packed.UpAfter
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {o : Oracles} {t : Task G} {i : Party G} {a : Phase G} {ts : List ℕ} {msg : Bytes} {X : List (Party G → Vals)}

theorem signing_pool (t : Task G) (p : ReadyBatch) {spent : ℕ → Prop} (h : ∀ n ∈ ts, ¬ spent n) :
    signing t i { p with image := fun n => if spent n then none else p.image n } ts msg = signing t i p ts msg := by
  have h' (n : ℕ) : (if n ∈ ts then (if spent n then none else p.image n).getD 0 else 0) = if n ∈ ts then (p.image n).getD 0 else 0 := by
    split_ifs with u v
    exacts [(h n u v).elim, rfl, rfl]
  unfold signing
  refine congrArg (PartySteps.bind _) (funext fun mu => ?_)
  extract_lets im im'
  rw [show im = im' from funext h']
/-- The step of a process that opens a phase, and of one that takes a reply in it, give the true states. The pool may have lost other attempts. -/
theorem sign_true {κ τ ok l c k} {m : Memory G} {spent} {r : Request (types G V)} (ld : Loaded t i a) (bt : ∀ b ∈ m.batch, b.transcript.task = t) (some' : m.batch.isSome)
    (e : m.phases 0 = some (spend spent a)) (aux : r.aux = .attempts ts) :
    let y := Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c m (k + 1) (.inl (.sign r)))
    (y.1.1 = .quiet ∧ y.2 = m) ∨ y.1.1 = .sent {} ∧ y.1.2 = (fun j => τ j 0) ∧ m.phases (k + 1) = none ∧
      y.2 = { m with phases := update (update m.phases 0 (some (spend (fun n => spent n ∨ n ∈ ts) a))) (k + 1) (some (phaseAt D o t a ts r.msg []).2) } ∧
      (∀ S key k, t.afterCommit = .batch S key k → r = ⟨holding G V D.level (l.map (·.2.1)) key, S, r.msg, .attempts ts⟩) ∧
      ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ (∀ n ∈ ts, ¬ spent n) ∧ ∀ pool ∈ a.result.join, ∀ n ∈ ts, pool.image n ≠ none := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 some'
  obtain ⟨s, k', f, -, -, -, z⟩ := phase_zero (D := D) (o := o) (ts := ts) (msg := r.msg) ld
  obtain ⟨rfl, task, -, ⟨S₀, key, K₀, ht⟩, hi, pool, res⟩ := ld
  obtain ⟨K', at', -⟩ := Task.after_batch ht
  obtain ⟨sh, S, ms, ax⟩ := r
  cases aux
  have e₁ : (spend spent a).transcript.task = .batch t.signers key K' := task.trans at'
  have e₂ : (spend spent a).result = some (some { pool with image := fun n => if spent n then none else pool.image n }) := by simp [spend, res]
  simp only [Sessions.step, hb, e, Option.elim_some, Sessions.sign, e₁, e₂, bt b hb]
  split_ifs with c
  swap; · exact .inl ⟨rfl, rfl⟩
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := c
  have fr (n : ℕ) (u : n ∈ ts) : ¬ spent n ∧ pool.image n ≠ none := by
    have := c₇ n u; split_ifs at this with v
    exacts [(this rfl).elim, ⟨v, this⟩]
  rw [phaseAt, eval_goOn, res, task, at'] at z
  simp only [Option.join_some, Option.elim_some] at z
  rw [eval_bind, eval_goOn, signing_pool _ _ fun n u => (fr n u).1]
  refine .inr ⟨congrArg (·.1.1) z, ?_, c₁, ?_, fun S' key' k e => ?_, c₄, c₅, c₆, fun n u => (fr n u).1, fun p m n u => ?_⟩
  · have := congrArg (·.2) z
    have q := congrArg (·.1.1) z
    generalize Hop.eval o (Sessions.asked _) = y at this q ⊢
    cases y with
    | send s' k'' =>
      have e₃ : s'.body a.own = {} := Response.sent.inj q
      obtain rfl : s' = s := congrArg Prod.fst (List.cons.inj (congrArg (·.log) this)).1
      show (if a.party ∈ s'.echo then fun j => τ j ((s'.body a.own).entry j) else 0) = _
      rw [if_pos (by rw [f.1.2.1]; exact hi), e₃]; rfl
    | _ => cases q
  · rw [phaseAt, eval_goOn, res, task, at']
    refine congrArg (fun x => Memory.mk (some b) (update (update m.phases 0 (some x)) (k + 1) _)) ?_ |>.trans (by rw [← hb]; rfl)
    simp only [spend, res, Option.map_some]
    congr 4; funext n; by_cases u : n ∈ ts <;> simp [u]
  · cases at'.symm.trans e; cases c₂; cases c₃; rfl
  · rw [res] at m; cases m; exact (fr n u).2
theorem online_true {κ l c k e} {m : Memory G} (bt : ∀ b ∈ m.batch, b.transcript.task = t) (some' : m.batch.isSome)
    (at' : m.phases (k + 1) = some (phaseAt D o t a ts msg X).2) {s} (hd : (phaseAt D o t a ts msg X).2.log.head? = some s) :
    let y := Hop.eval (answers o κ (fun _ _ => 0) fun _ _ _ => true)
      (Sessions.step (V := V) D.level i l c m (k + 1) (.inr (.reply (shape D (phaseAt D o t a ts msg X).2 s.1 e).1 (shape D (phaseAt D o t a ts msg X).2 s.1 e).2 0)))
    y.1.1 = (phaseAt D o t a ts msg (e :: X)).1.1 ∧ y.2 = { m with phases := update m.phases (k + 1) (some (phaseAt D o t a ts msg (e :: X)).2) } := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 some'
  have q : (shape D (phaseAt D o t a ts msg X).2 s.1 e).1.request.1 = [] := by unfold shape; split_ifs <;> rfl
  simp only [Sessions.step, hb, q, ne_eq, not_true, if_false, at', bt b hb]
  rw [phaseAt]; simp only [hd, Option.elim_some, eval_late]
  rcases Sessions.took _ _ _ _ with _ | y | p
  · exact ⟨rfl, by rw [← hb]; dsimp only [Option.elim_none, Option.getD_some]; rw [← at', update_eq_self]⟩
  · exact ⟨rfl, by simp [hb]⟩
  · simp [eval_goOn, hb]
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
