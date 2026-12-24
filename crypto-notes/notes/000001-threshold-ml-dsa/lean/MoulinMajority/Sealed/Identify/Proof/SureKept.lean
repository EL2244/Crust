import MoulinMajority.Sessions.Proof.Base
import MoulinMajority.Sessions.Statement
import MoulinMajority.Proof.Blame.GlobOnce
/-! # A reported key has a committee with members -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Approvals.Core MoulinMajority.Linking.Mch
open MoulinMajority.Approvals (Does)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {o : Oracles} {α β : Type}

def Told : PostCommit G β → Prop
  | .send _ k => ∀ r l, Told (k r l)
  | .ask x k => (∀ key, x = .report key → (G.members key.committee).Nonempty) ∧ ∀ y, Told (k y)
  | _ => True
theorem told_of {no b} {p : PostCommit G β} (h : Owes no p b) : Told p := by
  induction p generalizing b with
  | send s k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨fun key e => by subst e; exact h.1, fun y => ih y (h.2 y)⟩
  | done | fail => trivial
def Tells (s : State G) : Prop := (∀ a ∈ s.runs, ∀ k ∈ a.wait, ∀ r l, Told (k r l)) ∧ ∀ x ∈ s.reports, (G.members x.2.committee).Nonempty
theorem Tells.set {s s' : State G} (h : Tells s) {c a} (e : s'.runs = s.runs.set c a) (e' : s'.reports = s.reports) (u : ∀ k ∈ a.wait, ∀ r l, Told (k r l)) : Tells s' :=
  ⟨fun b m => (List.mem_or_eq_of_mem_set (e ▸ m)).elim (h.1 b) fun q => q ▸ u, e' ▸ h.2⟩
theorem Tells.add {s s' : State G} (h : Tells s) {a} (e : s'.runs = s.runs ++ [a]) (e' : s'.reports = s.reports) (u : a.wait = none) : Tells s' :=
  ⟨fun b m => (List.mem_append.1 (e ▸ m)).elim (h.1 b) fun q => by rw [List.mem_singleton.1 q, u]; exact nofun, e' ▸ h.2⟩
theorem settle_tells (c : ℕ) {p : PostCommit G (Option ReadyBatch)} (hp : Told p) {s : State G} (h : Tells s) : At o (Tells ·.2) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    rw [State.settle]; cases s.runs[c]?
    · exact at_pure h
    refine at_bind (P := (Tells ·.2)) ?_ fun r u => ih r.1 (hp.2 _) u
    cases x with
    | report key => exact at_pure ⟨h.1, fun y m => (List.mem_cons.1 m).elim (fun e => e ▸ hp.1 key rfl) (h.2 y)⟩
    | store => exact at_pure h
    | _ => exact at_map (at_any fun _ => h)
  | send f k =>
    rw [State.settle]; cases s.runs[c]?
    exacts [at_pure h, at_pure (h.set rfl rfl fun k' e => by cases e; exact hp)]
  | done b =>
    refine at_pure ⟨fun a m => ?_, h.2⟩
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 m
    rw [List.getElem?_modify] at hn
    obtain ⟨a', q, rfl⟩ := Option.map_eq_some_iff.1 hn
    split_ifs <;> exact h.1 a' (List.mem_of_getElem? q)
  | fail => exact at_pure h
def KeptTold (y : World G × State G) : Prop := (∀ a ∈ y.1.runs, a.transcript.task.Ok) ∧ Tells y.2
theorem oks_set {l : List (PrepRun G)} (h : ∀ a ∈ l, a.transcript.task.Ok) (c) {a : PrepRun G} (u : a.transcript.task.Ok) : ∀ b ∈ l.set c a, b.transcript.task.Ok :=
  fun b m => (List.mem_or_eq_of_mem_set m).elim (h b) fun q => q ▸ u
theorem settle_kept (hG : G.Ok) {w : World G} {s : State G} (h : KeptTold (w, s)) (c : ℕ) {a : PrepRun G} (u : a.transcript.task.Ok) (q) :
    At o (fun y => KeptTold (y.1.2, y.2)) (w.settle μ₀ c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ⟨oks_set h.1 c u, h.2⟩
  | send m k => exact at_pure ⟨oks_set h.1 c (by exact u), h.2⟩
  | done κ =>
    rw [settle_done]
    have b := oks_set h.1 c (a := { a with result := some κ }) u
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure ⟨b, h.2⟩
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => (∀ a ∈ y.1.runs, a.transcript.task.Ok) ∧ y.2 = s) ?_ fun w' s' v => ?_
    · unfold World.firstAt; split_ifs
      exacts [at_pure ⟨b, rfl⟩, at_map (at_map (at_pure ⟨b, rfl⟩))]
    · obtain ⟨e, rfl⟩ := v
      refine at_map (At.mono (P := (Tells ·.2)) ?_ fun y v => ⟨e, v⟩)
      show At o _ (State.enter realHooks _ s')
      rw [enter_eq]
      refine at_bind (at_true _) fun _ _ => settle_tells _ (told_of (owes_entry _ ?_)) (h.2.add rfl rfl rfl)
      show a.transcript.afterCommit.task.Ok
      rw [Transcript.after_t]; exact u.after hG
theorem kept_step (hG : G.Ok) (x : Move G) {z z' : GameState G} {y} (h : KeptTold z) (d : Does o x z y z') : KeptTold z' := by
  obtain ⟨w, s⟩ := z
  cases x with
  | look => exact does_at (U := fun r => KeptTold (r.1.2, r.2)) d (at_pure h)
  | abort e =>
    refine does_at (U := fun r => KeptTold (r.1.2, r.2)) d ?_
    rw [answer_stop]
    rcases ha : w.runs[e]? with _ | a
    exacts [at_pure h, at_pure ⟨oks_set h.1 e (by exact h.1 a (List.mem_of_getElem? ha)), h.2⟩]
  | start j t =>
    refine does_at (U := fun r => KeptTold (r.1.2, r.2)) d ?_
    rw [answer_start]
    refine at_then o (at_pure (P := (·.2 = s)) rfl) fun b s' u => ?_
    cases u
    split_ifs with c
    exacts [at_pure ⟨fun a m => (List.mem_append.1 m).elim (h.1 a) fun m => by rw [List.mem_singleton.1 m]; exact c.1, h.2⟩, at_pure h]
  | reply e r p =>
    refine does_at (U := fun r => KeptTold (r.1.2, r.2)) d ?_
    rcases hh : w.hears e r p with _ | y
    · rw [answer_reply_none _ _ _ hh]; exact at_pure h
    rcases ha : w.runs[e]? with _ | a
    · simp [World.hears, ha] at hh
    have m := h.1 a (List.mem_of_getElem? ha)
    rcases y with x | k
    · rw [answer_reply_word _ _ _ ha hh]; exact at_pure ⟨oks_set h.1 e (by exact m), h.2⟩
    rw [answer_reply _ _ _ ha hh]
    refine at_then o (P := fun y => y.1.runs = w.runs ∧ y.2 = s) ?_ fun w₁ s₁ u => ?_
    · unfold World.drawn
      rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact at_pure ⟨rfl, rfl⟩
      · dsimp only; split_ifs
        exacts [at_pure ⟨rfl, rfl⟩, at_map (at_map (at_any fun _ => ⟨rfl, rfl⟩))]
    obtain ⟨e₁, rfl⟩ := u
    refine at_then o (P := fun y => y.2 = s₁) ?_ fun dv s₂ u => ?_
    · split_ifs
      exacts [at_map (at_any fun _ => rfl), at_pure rfl]
    obtain rfl : s₂ = s₁ := u
    exact settle_kept hG (w := w₁) (s := s₂) ⟨fun a m => h.1 a (e₁ ▸ m), h.2⟩ e (a := heard a r p dv) m k
  | online x =>
    have (u : At o (Tells ·.2) (State.answer realHooks x s)) : KeptTold z' := let q := does_after (U := (Tells ·.2)) d u; ⟨q.1 ▸ h.1, q.2⟩
    refine this ?_
    cases x with
    | ora => exact at_map (at_any fun _ => h.2)
    | look => exact at_pure h.2
    | next c r p =>
      rw [answer_next]; split
      · exact at_pure h.2
      rename_i a ha
      have put : Tells (s.put c (a.took r)) := h.2.set rfl rfl nofun
      split
      exacts [at_pure h.2, at_pure put, by
        rename_i P hP
        obtain ⟨k, f, b, hk, -, -, rfl⟩ := take_inr.1 hP
        exact settle_tells _ (h.2.1 a (List.mem_of_getElem? ha) k hk _ _) put]
    | sign c ts msg =>
      rw [answer_wave]; split
      · exact at_pure h.2
      rename_i a ha
      split
      · split_ifs
        · rename_i pool _ _
          have put : Tells (s.put c (a.left pool ts)) := h.2.set rfl rfl (h.2.1 a (List.mem_of_getElem? ha))
          exact settle_tells _ (told_of (no := 0) (b := false) ((owes_signing _ _ _ _ _).map _)) (put.add rfl rfl rfl)
        · exact at_pure h.2
      · exact at_pure h.2
theorem reports_members (hG : G.Ok) (o : Oracles) (p : Prog (Move G) Move.Reply α) :
    ∀ y ∈ (fixed o (p.serve Sessions.core GameState.init)).support, ∀ x ∈ y.2.2.reports, (G.members x.2.committee).Nonempty := by
  have walk (z : GameState G) (h : KeptTold z) : At o (KeptTold ·.2) (p.serve Sessions.core z) := by
    induction p generalizing z with
    | ret a => exact at_pure h
    | draw q k ih => exact fun y m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b z h y m
    | ask x k ih => exact at_bind (at_self _) fun r m => ih r.1 r.2 (kept_step hG x h m)
  exact fun y m => (walk _ ⟨fun _ m => (List.not_mem_nil m).elim, fun _ m => (List.not_mem_nil m).elim, fun _ m => (List.not_mem_nil m).elim⟩ y m).2.2
end MoulinMajority.Sealed.Identify.Sure
