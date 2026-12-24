import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CorePhaseA
import MoulinMajority.Adaptive.Static.Proof.Findings.Deal
import MoulinMajority.Adaptive.Static.Proof.Simulation.TruthAlg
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

theorem commons_length : (commons D o t a ts msg X).length = X.length := by
  induction X with
  | nil => rfl
  | cons e X ih => exact congrArg (· + 1) ih
theorem took_all {b : Phase G} {k s y} (w : b.wait = some k) (hd : b.log.head? = some (s, y)) (r h) : Sessions.took b r h (fun _ _ => true) =
    some (if s.lists ∧ (if s.spread then h false else r.list) b.party ≠ y.entry b.party then .inl .quiet else .inr (k r (if s.spread then h false else r.list))) := by
  simp only [Sessions.took, w, hd, Bool.true_eq_false, filter_false, min_empty]; rfl
theorem phase_idle {e} (w : (phaseAt D o t a ts msg X).2.wait = none) : phaseAt D o t a ts msg (e :: X) = ((.quiet, 0), (phaseAt D o t a ts msg X).2) := by
  simp only [phaseAt, eval_late, Sessions.took, w]; rfl
/-- The entries that the party reads in the reply formed from e. -/
def readIn (D : Form G V) (b : Phase G) (s : Outgoing G OutputShares) (e : Party G → Vals) : Party G → Vals := if s.spread then (shape D b s e).2 false else (shape D b s e).1.list
theorem phase_cons {e k s y} (w : (phaseAt D o t a ts msg X).2.wait = some k) (hd : (phaseAt D o t a ts msg X).2.log.head? = some (s, y)) :
    let b := (phaseAt D o t a ts msg X).2; let b' : Phase G := { b with transcript := ⟨b.transcript.task, (shape D (phaseAt D o t a ts msg X).2 s e).1 :: b.transcript.past⟩, wait := none }
    let q := Hop.eval o (Sessions.asked (k (shape D (phaseAt D o t a ts msg X).2 s e).1 (readIn D (phaseAt D o t a ts msg X).2 s e)))
    phaseAt D o t a ts msg (e :: X) = if s.lists ∧ readIn D (phaseAt D o t a ts msg X).2 s e b.party ≠ y.entry b.party then ((.quiet, 0), b') else
      ((word b.own q, tagsFor (fun _ _ => 0) b' q), Sessions.next b' b.own q) := by
  intro b b' q
  rw [phaseAt]; simp only [eval_late, hd, Option.elim_some, took_all w hd]
  show _ = if s.lists ∧ (if s.spread then (shape D (phaseAt D o t a ts msg X).2 s e).2 false else (shape D (phaseAt D o t a ts msg X).2 s e).1.list) b.party ≠ y.entry b.party then _ else _
  split_ifs
  all_goals first | rfl | (simp only [Sum.elim_inr, eval_goOn, update_self, Option.getD_some]; simp only [q, readIn, *]; rfl)
variable (ld : Loaded t i a)
include ld
theorem phase_zero : ∃ s k, Fitting t.signers t.f (fun _ => False) 0 (.send s k) ∧ s.body a.own = {} ∧ s.lists = false ∧
    (∀ r l r' l', k r l = k r' l') ∧ phaseAt D o t a ts msg [] = ((.sent {}, 0),
      ⟨i, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [(s, {})], some k, none⟩) := by
  obtain ⟨rfl, task, -, -, hi, pool, e⟩ := ld
  have f := (fitting_signing (ts := ts) (msg := msg) a.transcript.task (i := a.party) (by rw [task, Task.after_old]; exact hi) pool).asked (o := o)
  rw [show a.transcript.task.parties = t.signers by rw [task, Task.after_old], show a.transcript.task.f = t.f by rw [task, Task.after_f]] at f
  have q : ∃ s k, Hop.eval o (Sessions.asked ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg : PostCommit G (Option ReadyBatch))) = .send s k ∧
      (∀ w, s.body w = {}) ∧ s.lists = false ∧ ∀ r l r' l', k r l = k r' l' := ⟨_, _, eval_asked .., fun _ => rfl, rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨s, k, q, h₁, h₂, h₃⟩ := q
  refine ⟨s, k, q ▸ f.1, h₁ _, h₂, h₃, ?_⟩
  rw [phaseAt, eval_goOn, e]
  simp only [Option.join_some, Option.elim_some, q, word, Sessions.next, tagsFor, h₁, ite_self]
  split_ifs <;> rfl
theorem phase_form (X) : let y := phaseAt D o t a ts msg X
    y.2.party = i ∧ y.2.own = a.own ∧ y.2.result = none ∧ y.2.transcript.task = a.transcript.task ∧ (y.1.1 = .quiet ∧ y.2.wait = none ∨
      ∃ s k, y.2.wait = some k ∧ y.2.log.head? = some (s, s.body a.own) ∧ y.1.1 = .sent (s.body a.own) ∧ Fitting t.signers t.f (fun _ => False) X.length (.send s k) ∧
        y.2.transcript.past = commons D o t a ts msg X ++ { request := (ts, msg) } :: a.transcript.past) := by
  induction X with
  | nil =>
    obtain ⟨s, k, f, e₁, -, -, e⟩ := phase_zero (D := D) (o := o) (ts := ts) (msg := msg) ld
    rw [e]; exact ⟨rfl, rfl, rfl, rfl, .inr ⟨s, k, rfl, by rw [e₁]; rfl, by rw [e₁], f, rfl⟩⟩
  | cons e X ih =>
    obtain ⟨h₁, h₂, h₃, h₄, ⟨-, w⟩ | ⟨s, k, w, hd, -, f, past⟩⟩ := ih
    · rw [phase_idle w]; exact ⟨h₁, h₂, h₃, h₄, .inl ⟨rfl, w⟩⟩
    have c : commons D o t a ts msg (e :: X) = (shape D (phaseAt D o t a ts msg X).2 s e).1 :: commons D o t a ts msg X := by rw [commons, hd]; rfl
    rw [phase_cons w hd]
    split_ifs
    · exact ⟨h₁, h₂, h₃, h₄, .inl ⟨rfl, rfl⟩⟩
    have g := (f.2 (shape D (phaseAt D o t a ts msg X).2 s e).1 (readIn D (phaseAt D o t a ts msg X).2 s e)).2.asked (o := o)
    generalize Hop.eval o (Sessions.asked _) = q at g
    cases q with
    | send s' k' => exact ⟨h₁, h₂, h₃, h₄, .inr ⟨s', k', rfl, by rw [← h₂]; rfl, by rw [← h₂]; rfl, g.1, by rw [c, List.cons_append, ← past]; rfl⟩⟩
    | done => exact g.1.elim
    | fail => exact ⟨h₁, h₂, h₃, h₄, .inl ⟨rfl, rfl⟩⟩
    | ask x k => exact (g.2 x k rfl).elim
theorem Said.form (h : Said (phaseAt D o t a ts msg X)) : let y := phaseAt D o t a ts msg X
    ∃ s k, y.2.wait = some k ∧ y.2.log.head? = some (s, s.body a.own) ∧ y.1.1 = .sent (s.body a.own) ∧ Fitting t.signers t.f (fun _ => False) X.length (.send s k) ∧
      y.2.transcript.past = commons D o t a ts msg X ++ { request := (ts, msg) } :: a.transcript.past :=
  (phase_form ld X).2.2.2.2.resolve_left fun u => by obtain ⟨b, e⟩ := h; cases u.1.symm.trans e
theorem phase_nil : (phaseAt D o t a ts msg []).1.1 = .sent {} ∧ ∃ s ∈ (phaseAt D o t a ts msg []).2.log.head?, s.1.echo = t.signers ∧ s.1.lists = false ∧
    s.1.spread = false ∧ s.2 = {} := by
  obtain ⟨s, k, f, -, e₂, -, e⟩ := phase_zero (D := D) (o := o) (ts := ts) (msg := msg) ld
  rw [e]; exact ⟨rfl, _, rfl, f.1.2.1, e₂, by simpa using f.1.2.2.1, rfl⟩
theorem Said.tail {e} (h : Said (phaseAt D o t a ts msg (e :: X))) : Said (phaseAt D o t a ts msg X) := by
  obtain ⟨-, w⟩ | ⟨s, k, -, -, u, -⟩ := (phase_form (D := D) (o := o) (ts := ts) (msg := msg) ld X).2.2.2.2
  · rw [phase_idle w] at h; obtain ⟨b, e⟩ := h; cases e
  · exact ⟨_, u⟩
/-- A reply that leads to a message fits. -/
theorem Said.fits {e} (h : Said (phaseAt D o t a ts msg (e :: X))) (ne : X ≠ []) : X.length ≠ 5 ∧ (fit G.point t.signers t.f e).isSome := by
  obtain ⟨s, k, w, hd, -, f, -⟩ := (h.tail ld).form ld
  have n0 : X.length ≠ 0 := by simpa using ne
  have key (u : X.length = 5 ∨ fit G.point t.signers t.f (readIn D (phaseAt D o t a ts msg X).2 s e) = none) : False := by
    rw [phase_cons w hd, (f.2 _ _).1 n0 u] at h
    obtain ⟨b, h⟩ := h
    split_ifs at h <;> cases h
  have n5 : X.length ≠ 5 := fun u => key (.inl u)
  have : readIn D (phaseAt D o t a ts msg X).2 s e = e := by
    have := f.1.2.2.2 n0 n5
    unfold readIn shape; split_ifs <;> rfl
  exact ⟨n5, Option.isSome_iff_ne_none.2 fun u => key (.inr (by rw [this]; exact u))⟩
theorem phase_echo (h : Said (phaseAt D o t a ts msg X)) : ∀ s ∈ (phaseAt D o t a ts msg X).2.log.head?, s.1.echo = if X.length = 5 then ∅ else t.signers := by
  obtain ⟨s, k, -, hd, -, f, -⟩ := h.form ld
  intro s' e; cases hd.symm.trans e; exact f.1.2.1
theorem phase_end {e} (_ : Said (phaseAt D o t a ts msg X)) (n : ¬ Said (phaseAt D o t a ts msg (e :: X))) :
    (phaseAt D o t a ts msg (e :: X)).1.1 = .quiet ∧ (phaseAt D o t a ts msg (e :: X)).2.wait = none :=
  (phase_form ld (e :: X)).2.2.2.2.resolve_right fun ⟨_, _, _, _, u, _⟩ => n ⟨_, u⟩
theorem phase_stage (h : Said (phaseAt D o t a ts msg X)) : let b := (phaseAt D o t a ts msg X).2
    b.wait.isSome ∧ b.party = i ∧ b.result = none ∧ b.transcript = ⟨a.transcript.task, commons D o t a ts msg X ++ { request := (ts, msg) } :: a.transcript.past⟩ ∧
    ∃ s ∈ b.log.head?, (phaseAt D o t a ts msg X).1.1 = .sent s.2 ∧ (s.1.echo = t.signers ∨ s.1.echo = ∅) ∧ (s.1.spread ↔ X.length = 1) ∧
      (X ≠ [] → s.1.echo = t.signers → s.1.lists) ∧ (s.1.echo = ∅ → ∀ e, ¬ Said (phaseAt D o t a ts msg (e :: X))) := by
  obtain ⟨s, k, w, hd, u, f, past⟩ := h.form ld
  obtain ⟨h₁, -, h₃, h₄, -⟩ := phase_form (D := D) (o := o) (ts := ts) (msg := msg) ld X
  have ne : t.signers ≠ ∅ := ne_empty_of_mem ld.2.2.2.2.1
  refine ⟨by rw [w]; rfl, h₁, h₃, by rw [← h₄, ← past], _, hd, u, ?_, f.1.2.2.1, fun n e => f.1.2.2.2 (by simpa using n) fun c => ?_, fun e x v => ?_⟩
  · rw [f.1.2.1]; split_ifs
    exacts [.inr rfl, .inl rfl]
  · rw [f.1.2.1, if_pos c] at e; exact ne e.symm
  · rw [f.1.2.1] at e
    split_ifs at e with c
    exacts [(v.fits ld (by rintro rfl; cases c)).1 c, ne e]
/-- Lemma 3: two replies that lead to a message and agree on the honest signers agree on all signers. -/
theorem phase_fixed (hG : G.Ok) {e e'} (ne : X ≠ []) (h : Said (phaseAt D o t a ts msg (e :: X))) (h' : Said (phaseAt D o t a ts msg (e' :: X)))
    (u : ∀ k ∈ t.signers \ G.corrupt, e k = e' k) : only t.signers e = only t.signers e' := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h.fits ld ne).2
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (h'.fits ld ne).2
  have ok := ld.2.2.1.after hG
  have many := honest_more hG ok
  have inj := old_injOn hG ok
  rw [Task.after_old] at many inj; rw [Task.after_f] at many
  have nodes : Find.Nodes (t.signers \ G.corrupt) := ⟨inj.mono (by exact_mod_cast sdiff_subset), fun j _ => hG.1 j⟩
  have same (n) : curve t.f c n = curve t.f c' n := by
    rw [← Find.through_curve nodes many c, ← Find.through_curve nodes many c']
    exact sum_congr rfl fun j m => by
      beta_reduce; rw [← fit_spec hc j (mem_sdiff.1 m).1, ← fit_spec hc' j (mem_sdiff.1 m).1, u j m]
  funext j; unfold only; split_ifs with m
  · rw [fit_spec hc j m, fit_spec hc' j m, same]
  · rfl
/-- The first reply of a phase holds no entries. -/
theorem phase_first (e) : phaseAt D o t a ts msg [e] = phaseAt D o t a ts msg [0] := by
  obtain ⟨-, s, hd, -, l, sp, -⟩ := phase_nil (D := D) (o := o) (ts := ts) (msg := msg) ld
  have : ∀ x, shape D (phaseAt D o t a ts msg []).2 s.1 x = ({}, 0) := fun _ => by simp [shape, l, sp]
  simp only [phaseAt.eq_2, Option.mem_def.1 hd, Option.elim_some, this]
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
