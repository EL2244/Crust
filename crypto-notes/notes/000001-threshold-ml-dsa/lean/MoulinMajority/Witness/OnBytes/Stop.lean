import MoulinMajority.Witness.OnBytes.Hide
import MoulinMajority.Witness.OnBytes.Low
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
variable {G : Setup}

def stopped (z : GameState G) (e : ℕ) (a : PrepRun G) : World G := { z.1 with runs := z.1.runs.set e { a with wait := none } }

section
variable (z : GameState G) (e : ℕ) (a : PrepRun G) (ha : z.1.runs[e]? = some a)
  (hq : ¬ (a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit))
include ha hq

theorem core_stop : (answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.abort e) z.1).run z.2 =
    pure ((.quiet, stopped z e a), z.2) := by
  simp only [answer, ha]
  split
  · exact absurd ‹_› hq
  · rfl

theorem bare_stop : StepCall.answer (.move (.abort e)) z = .ret (.quiet, stopped z e a, z.2) := by
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.abort e) z.1).run z.2 = _
  rw [core_stop z e a ha hq]
  rfl

theorem mid_stop (l : Link G) (he : l.runBelow = .inl e) :
    (Mid G).host (.abort l) ((), z) = .ret (none, (), stopped z e a, z.2) := by
  obtain ⟨seat, t, parts, at', first, keys, nonce, rid, dg, nu, seeds, sent, runs, apart, n, start, tries, live, taken, last,
    audited, open'⟩ := l
  dsimp only at he
  subst he
  show (fun r : (Option Bytes × Unit) × GameState G => (r.1.1, r.1.2, r.2)) <$>
    Prog.bind (right ((StepCall.answer (.move (.abort e)) z).via fun y => .ask (.inr y) .ret)) _ = _
  rw [bare_stop z e a ha hq]
  rfl

theorem handler_stop (k : Kit G) (lo : (Lows k).σ) (l : Link G) (he : l.runBelow = .inl e) :
    handler k (.abort l) (((), z), lo) = .ret (none, ((), stopped z e a, z.2), lo) := by
  show (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((Lows k).inner (Two Nothing (Mid G).V))
    (right ((Mid G).host (.abort l) ((), z))) lo = _
  rw [mid_stop z e a ha hq l he]
  rfl
end

theorem handler_stop' (m : (Mid G).σ) (e : ℕ) (a : PrepRun G) (ha : m.2.1.runs[e]? = some a)
    (hq : ¬ (a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit))
    (k : Kit G) (lo : (Lows k).σ) (l : Link G) (he : l.runBelow = .inl e) :
    handler k (.abort l) (m, lo) = .ret (none, ((), stopped m.2 e a, m.2.2), lo) := by
  obtain ⟨⟨⟩, z⟩ := m
  exact handler_stop z e a ha hq k lo l he

theorem serve_ask_ret {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (q : Q)
    (f : R q → α) (m : σ) : Prog.serve h (Prog.ask q fun y => Prog.ret (f y)) m = h q m >>= fun r => Prog.ret (f r.1, r.2) := rfl

theorem hides : Hides := by
  intro G k g s c l e a hl he ha hlock r s' hs
  unfold Answers at hs
  cases ho : l.isOpen
  · rw [host_stop_shut k s c l hl ho] at hs
    exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 hs)
  · have hq : ¬ (a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) := by
      rintro ⟨h1, -, -, h4⟩
      rcases hlock with ⟨y, hy, hl'⟩ | h
      · exact h4 y hy hl'
      · simp [h] at h1
    rw [host_serve, show Wires.answer k (.abort c) s.1.1 = act k (.abort c) s.1.1 from rfl, act_stop_open k s.1.1 c l hl ho] at hs
    rw [serve_ask_ret, handler_stop' s.1.2 e a ha hq k s.2 l he] at hs
    exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 hs)
theorem handler_stop_past (k : Kit G) (m : (Mid G).σ) (lo : (Lows k).σ) (l : Link G) (e : ℕ) (he : l.runBelow = .inr e) :
    handler k (.abort l) (m, lo) = .ret (none, m, lo) := by
  obtain ⟨seat, t, parts, at', first, keys, nonce, rid, dg, nu, seeds, sent, runs, apart, n, start, tries, live, taken, last,
    audited, open'⟩ := l
  dsimp only at he
  subst he
  rfl

theorem hides_past : HidesPast := by
  intro G k g s c l e hl he r s' hs
  unfold Answers at hs
  cases ho : l.isOpen
  · rw [host_stop_shut k s c l hl ho] at hs
    exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 hs)
  · rw [host_serve, show Wires.answer k (.abort c) s.1.1 = act k (.abort c) s.1.1 from rfl, act_stop_open k s.1.1 c l hl ho] at hs
    rw [serve_ask_ret, handler_stop_past k s.1.2 s.2 l e he] at hs
    exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 hs)
end MoulinMajority.ByteMove.Wit
