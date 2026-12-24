import MoulinMajority.Proof.FlowMove
import MoulinMajority.Proof.LinkCoreAll
import MoulinMajority.WithoutKeyFile.Proof.Approvals.CoreLate
open MoulinMajority.Linking.Mch
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Core
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Linking (passAt Follows Shaped)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (o : Oracles) {β γ : Type}

def Timed (t : Task G) (i : Party G) : PreCommit G (PrepResult G) → List (Broadcast G) → Prop
  | .done _, past => past.length = passAt t ∧ ¬ Linking.Helper t i
  | .send m k, past => past.length < passAt t ∧ (past.length + 1 = passAt t → ¬ Linking.Helper t i → m.echo = t.parties ∪ t.receivers) ∧
      ∀ r l, Timed t i (k r l) (r :: past)
  | _, _ => True
theorem timed_of {t : Task G} {i ok call ans fin} (u : ∀ past n m, ok past n m → past.length < passAt t ∧
    (past.length + 1 = passAt t → ¬ Linking.Helper t i → m.echo = t.parties ∪ t.receivers))
    (u' : ∀ past κ, fin past κ → past.length = passAt t ∧ ¬ Linking.Helper t i)
    {p : PreCommit G (PrepResult G)} {past n} (h : Follows ok call ans fin p past n) : Timed t i p past := by
  induction p generalizing past n with
  | done κ => exact u' _ _ h
  | fail => trivial
  | send m k ih => exact ⟨(u _ _ _ h.1).1, (u _ _ _ h.1).2, fun r l => ih r l (h.2 r l)⟩
  | ask x _ => trivial
theorem timed_member (hG : G.Ok) {t : Task G} {i} (ok : t.Ok) (m : i ∈ t.parties ∪ t.receivers) : Timed t i (t.plan.party t i) [] := by
  refine timed_of (fun past _ m h => ⟨h.1, fun e nh => ?_⟩) (fun _ _ h => ⟨h.1, h.2.2⟩) (Linking.shapes G t i hG ok m).1
  have s := h.2.1
  cases t with
  | keygen ρ =>
    obtain e : past.length = 22 := by simp only [passAt] at e; omega
    rw [e] at s; exact (s.1.trans (Linking.echoOf_plain rfl i _)).trans ((Linking.Core.olds_set _).symm.trans (union_empty _).symm)
  | batch S key K =>
    obtain ⟨K, k, w⟩ := K
    cases k with
    | zero =>
      obtain e : past.length = 16 := by simp [passAt] at e; omega
      rw [e] at s; exact (s.1.trans (Linking.echoOf_plain rfl i _)).trans ((Linking.Core.olds_set _).symm.trans (union_empty _).symm)
    | succ k =>
      obtain e : past.length = 17 := by simp [passAt] at e; omega
      rw [e] at s; exact (s.1.trans (if_neg nh)).trans ((Linking.Core.olds_set _).symm.trans (union_empty _).symm)
  | reshare S key ρ =>
    obtain e : past.length = 2 := by simp only [passAt] at e; omega
    rw [e] at s; exact (s.1.trans (Linking.echoOf_plain rfl i _)).trans (Linking.Core.all_set _).symm
theorem after_pass {d : Transcript G} (h : d.past.length = passAt d.task) : d.afterCommit.past.length = passAt d.afterCommit.task := by
  by_cases k : d.task.slots = 0
  · rwa [Transcript.after_plain k]
  obtain ⟨t, past⟩ := d
  obtain ⟨S, key, K, k', w, rfl⟩ := Task.packed k
  rw [Linking.passAt_packed k] at h
  simp [Transcript.afterCommit, Task.afterCommit, passAt, h]
def EarlyOk (a : PrepRun G) : Prop := ∀ k ∈ a.wait, ∃ m b, a.log.head? = some (m, b) ∧ Timed a.transcript.task a.party (.send m k) a.transcript.past
def seen (w : World G) : List (Party G × Transcript G) := w.runs.map fun a => (a.party, a.transcript)
abbrev μ₀ : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
theorem at_then {p : StateT (State G) X β} {f : β → StateT (State G) X γ} {s} {P : β × State G → Prop} {U : γ × State G → Prop}
    (h : At o P (p s)) (h' : ∀ a s', P (a, s') → At o U (f a s')) : At o U ((p >>= f) s) := at_bind h fun r u => h' r.1 r.2 u
theorem seen_set {w : World G} {c : ℕ} {a a' : PrepRun G} (h : w.runs[c]? = some a) (e : (a'.party, a'.transcript) = (a.party, a.transcript)) :
    (w.runs.set c a').map (fun a => (a.party, a.transcript)) = seen w := by
  rw [List.map_set, e]
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have := List.set_getElem_self (as := w.runs.map fun a => (a.party, a.transcript)) (i := c) (by simpa using l)
  simpa [seen] using this
theorem ok_set {w : World G} {c : ℕ} {a : PrepRun G} (ok : ∀ a ∈ w.runs, EarlyOk a) (h : EarlyOk a) : ∀ b ∈ w.runs.set c a, EarlyOk b :=
  fun b m => (List.mem_or_eq_of_mem_set m).elim (ok b) fun e => e ▸ h
theorem at_settleE {w : World G} {s : State G} {c} {a : PrepRun G} {q} (ok : ∀ a ∈ w.runs, EarlyOk a) (ok' : ∀ a ∈ s.runs, RunOk a)
    (wt : a.wait = none) (g : Timed a.transcript.task a.party q a.transcript.past) :
    At o (fun y => seen y.1.2 = (seen w).set c (a.party, a.transcript) ∧ (∀ a ∈ y.1.2.runs, EarlyOk a) ∧
      (∀ τ ∈ y.1.2.tags, τ ∈ w.tags ∨ (τ.1, τ.2.1) = (a.party, a.transcript)) ∧ (y.2 = s ∧ (Flew y.1.1 → a.transcript.past.length < passAt a.transcript.task) ∨
        a.transcript.past.length = passAt a.transcript.task ∧ ¬ Linking.Helper a.transcript.task a.party ∧ Entered s (a.party, a.transcript.afterCommit) y.2 ∧ y.2.sessions = s.sessions))
      (w.settle μ₀ c a q s) := by
  have no (κ) : EarlyOk { a with result := κ } := fun k u => by rw [show a.wait = some k from u] at wt; cases wt
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ⟨List.map_set, ok_set ok (no a.result), fun _ m => .inl m, .inl ⟨rfl, fun u => (not_flew_quiet u).elim⟩⟩
  | send m k =>
    refine at_pure ⟨List.map_set, ok_set ok fun k' u => (by cases u; exact ⟨m, _, rfl, g⟩), fun τ u => ?_, .inl ⟨rfl, fun _ => g.1⟩⟩
    simp only [Run.send] at u; split_ifs at u
    · rcases List.mem_cons.1 u with rfl | u
      exacts [.inr rfl, .inl u]
    · exact .inl u
  | done κ =>
    rw [settle_done]
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]
      exact at_pure ⟨List.map_set, ok_set ok (no _), fun _ m => .inl m, .inl ⟨rfl, fun u => (not_flew_quiet u).elim⟩⟩
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => y.1.runs = w.runs.set c { a with result := some κ } ∧ y.1.tags = w.tags ∧ y.2 = s) ?_ fun w' s' u => ?_
    · unfold World.firstAt; split_ifs
      exacts [at_pure ⟨rfl, rfl, rfl⟩, at_map (at_map (at_pure ⟨rfl, rfl, rfl⟩))]
    · obtain ⟨e₁, e₂, rfl⟩ := u
      refine at_map ((at_enter o (w'.entryAt I { a with result := some κ } κ) ok' (after_pass g.1)).mono fun y u => ?_)
      exact ⟨(congrArg (List.map _) e₁).trans List.map_set, e₁ ▸ ok_set ok (no _), fun _ m => .inl (e₂ ▸ m), .inr ⟨g.1, g.2, u⟩⟩
theorem hears_some {w : World G} {c r p y} (h : w.hears c r p = some y) : ∃ a, w.runs[c]? = some a ∧ ((∃ x, y = .inl x ∧ ¬ Flew x) ∨
    ∃ k m b l, a.wait = some k ∧ a.log.head? = some (m, b) ∧ y = .inr (k r l) ∧
      ∀ j ∈ m.echo.erase a.party, j ∉ G.corrupt → ∃ τ ∈ w.tags, τ.1 = j ∧ τ.2.1 = a.transcript) := by
  rcases ha : w.runs[c]? with _ | a
  · simp [World.hears, ha] at h
  rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y'
  · simp [World.hears, ha, hy] at h
  simp only [World.hears, ha, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  subst h
  refine ⟨a, rfl, ?_⟩
  split_ifs
  · exact .inl ⟨_, rfl, not_flew_quiet⟩
  obtain ⟨k, m, b, hk, hm, u⟩ := take_some hy
  exact u.imp_right fun u => ⟨k, m, b, _, hk, hm, u⟩
theorem at_reply {w : World G} {s : State G} (ok : ∀ a ∈ w.runs, EarlyOk a) (ok' : ∀ a ∈ s.runs, RunOk a) (e r p) :
    At o (fun y => (∀ a ∈ y.1.2.runs, EarlyOk a) ∧ (¬ Flew y.1.1 ∧ seen y.1.2 = seen w ∧ y.2 = s ∧ y.1.2.tags = w.tags ∨
      ∃ j d, let a := (j, (⟨d.task, r :: d.past⟩ : Transcript G))
        (seen w)[e]? = some (j, d) ∧ seen y.1.2 = (seen w).set e a ∧ (∀ τ ∈ y.1.2.tags, τ ∈ w.tags ∨ (τ.1, τ.2.1) = a) ∧
        (y.2 = s ∧ (Flew y.1.1 → d.past.length + 1 < passAt d.task) ∨ d.past.length + 1 = passAt d.task ∧ ¬ Linking.Helper d.task j ∧
          Entered s (j, a.2.afterCommit) y.2 ∧ y.2.sessions = s.sessions ∧ ∀ j' ∈ honest d.task, j' = j ∨ ∃ τ ∈ w.tags, τ.1 = j' ∧ τ.2.1 = d)))
      (MoulinMajority.answer Task.plan μ₀ (.reply e r p) w s) := by
  rcases hh : w.hears e r p with _ | y
  · rw [answer_reply_none _ _ _ hh]; exact at_pure ⟨ok, .inl ⟨not_flew_quiet, rfl, rfl, rfl⟩⟩
  obtain ⟨a, ha, ⟨x, rfl, n⟩ | ⟨k, m, b, l, hk, hm, rfl, t4⟩⟩ := hears_some hh
  · rw [answer_reply_word _ _ _ ha hh]
    exact at_pure ⟨ok_set ok nofun, .inl ⟨n, seen_set ha rfl, rfl, rfl⟩⟩
  rw [answer_reply _ _ _ ha hh]
  obtain ⟨m', b', hm', g⟩ := ok a (List.mem_of_getElem? ha) k hk
  rw [hm] at hm'; cases hm'
  refine at_then o (P := fun y => y.1.runs = w.runs ∧ y.1.tags = w.tags ∧ y.2 = s) ?_ fun w₁ s₁ u => ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure ⟨rfl, rfl, rfl⟩
    · dsimp only; split_ifs
      exacts [at_pure ⟨rfl, rfl, rfl⟩, at_map (at_map (at_any fun _ => ⟨rfl, rfl, rfl⟩))]
  obtain ⟨e₁, e₂, rfl⟩ := u
  refine at_then o (P := fun y => y.2 = s₁) ?_ fun v s₂ u => ?_
  · split_ifs
    exacts [at_map (at_any fun _ => rfl), at_pure rfl]
  obtain rfl : s₂ = s₁ := u
  refine (at_settleE o (a := heard a r p v) (e₁ ▸ ok) ok' rfl (g.2.2 r l)).mono fun y ⟨u₁, u₂, u₃, u₄⟩ => ?_
  refine ⟨u₂, .inr ⟨a.party, a.transcript, by simp [seen, ha], u₁.trans (by rw [seen, e₁]; rfl), e₂ ▸ u₃, u₄.imp_right fun u => ?_⟩⟩
  refine ⟨u.1, u.2.1, u.2.2.1, u.2.2.2, fun j' u' => ?_⟩
  by_cases c : j' = a.party
  · exact .inl c
  · exact .inr (t4 j' (mem_erase.2 ⟨c, g.2.1 u.1 u.2.1 ▸ (mem_sdiff.1 u').1⟩) (mem_sdiff.1 u').2)
theorem at_start (hG : G.Ok) {w : World G} {s : State G} (ok : ∀ a ∈ w.runs, EarlyOk a) (j t) :
    At o (fun y => (∀ a ∈ y.1.2.runs, EarlyOk a) ∧ y.2 = s ∧ y.1.2.tags = w.tags ∧ (¬ Flew y.1.1 ∧ seen y.1.2 = seen w ∨
      Flew y.1.1 ∧ seen y.1.2 = seen w ++ [(j, ⟨t, []⟩)] ∧ t.Ok ∧ j ∈ honest t ∧ (s.share t j).isSome))
      (MoulinMajority.answer Task.plan μ₀ (.start j t) w s) := by
  rw [answer_start]
  refine at_then o (at_pure (P := (· = ((s.share t j).isSome, s))) rfl) fun b s' u => ?_
  cases u
  split_ifs with c
  swap; · exact at_pure ⟨ok, rfl, rfl, .inl ⟨not_flew_quiet, rfl⟩⟩
  refine at_pure ⟨fun a m => ?_, rfl, rfl, .inr ⟨⟨_, rfl⟩, by simp [seen, World.begun], c.1, c.2.1, c.2.2.2.1⟩⟩
  rcases List.mem_append.1 m with m | m
  · exact ok a m
  · rw [List.mem_singleton.1 m]
    intro k u; cases u
    exact ⟨{}, {}, rfl, timed_member hG c.1 (mem_sdiff.1 c.2.1).1⟩
theorem at_stop {w : World G} {s : State G} (ok : ∀ a ∈ w.runs, EarlyOk a) (e) :
    At o (fun y => (∀ a ∈ y.1.2.runs, EarlyOk a) ∧ y.2 = s ∧ y.1.2.tags = w.tags ∧ seen y.1.2 = seen w)
      (MoulinMajority.answer Task.plan μ₀ (.abort e) w s) := by
  rw [answer_stop]
  rcases ha : w.runs[e]? with _ | a
  exacts [at_pure ⟨ok, rfl, rfl, rfl⟩, at_pure ⟨ok_set ok nofun, rfl, rfl, seen_set ha rfl⟩]
end MoulinMajority.WithoutKeyFile.Approvals.Core
