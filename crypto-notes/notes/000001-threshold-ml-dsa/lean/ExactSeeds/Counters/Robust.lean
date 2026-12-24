import ExactSeeds.Robust.Proof.ProgressCourseSteps
import ExactSeeds.Robust.Statement.Completes
import ExactSeeds.Robust.Statement.Progress
/-! # The counts of rounds in the honest coordinators of the robust form

Over the ideal engine the coordinator allows `9 k + 6` rounds for `k` attempts. On shares it allows `levels + 18` rounds for a run on one
attempt and `levels + 4` for its audit. Each larger count gives the same program, as the schedule ends sooner on all answers. -/
noncomputable section
namespace ExactSeeds.Robust.Counters
open Classical Finset Function Common
open ExactSeeds.Robust.Proof (Blocks Late pre step_at' step_early)
open ExactSeeds.Robust.Proof.Progress.Steps (length_le levels_five shift_length)
variable {Γ : Profile}

/-! ## Over the ideal engine -/

theorem blocks_le {r : Request Γ} {w1 E as free bs k rest} (h : Blocks r w1 E as free bs k rest) : bs.length ≤ 7 * k := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons _ _ _ _ blk _ _ _ _ b _ ih =>
    have : blk.length ≤ 7 := by cases b <;> cases r.short <;> simp [pre]
    rw [List.length_append]; omega
theorem view_le {r : Request Γ} {E v s} (e : r.step E v = s) (a : s ≠ .stop) (b : ∀ a, s ≠ .release a) : v.length ≤ 9 * r.attempts.length + 4 := by
  by_cases l : Late s
  · obtain ⟨base, hd, w1, a, g, rfl, ⟨x, φ, x', φ', bs, k, rest, rfl, hb, hk, -⟩, K⟩ := step_at' e l
    have := blocks_le hb
    have := (List.getElem?_eq_some_iff.1 hk).1
    have : (r.unmarked [φ, φ']).length ≤ r.attempts.length := (List.length_filter_le _ _).trans (by simp)
    have : hd.length ≤ 8 := by generalize r.short = c at K; cases K <;> cases c <;> simp_all [pre]
    simp; omega
  · obtain e | ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ := step_early e l
    · exact (a e).elim
    all_goals simp
theorem ideal_reach (H : Bytes → Out) (ρ : Rule) (C : Finset (Fin Γ.N)) (pk : Online.Key) (r : Request Γ) (k : ℕ) :
    ∀ n n' v last, v.length ≤ 9 * r.attempts.length + 5 → 9 * r.attempts.length + 6 ≤ v.length + n → 9 * r.attempts.length + 6 ≤ v.length + n' →
      Completes.rounds H Γ ρ C pk r k n v last = Completes.rounds H Γ ρ C pk r k n' v last := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; omega
  | succ n ih =>
    intro n' v last a b c
    obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
    simp only [Completes.rounds]
    refine congrArg _ (funext fun ch => ?_)
    generalize e : r.step _ v = s
    have key (g : s ≠ .stop ∧ ∀ a, s ≠ .release a) (x : Reply) (y) := ih n' (v ++ [x]) y (by have := view_le e g.1 g.2; simp; omega)
      (by simp; omega) (by simp; omega)
    clear e
    split <;> first | rfl | simp only [key ⟨nofun, nofun⟩]
/-- **Runs over the ideal engine.** Each count of rounds from the allowed one on gives the same program. -/
theorem ideal_same (H : Bytes → Out) (ρ : Rule) (C : Finset (Fin Γ.N)) (pk : Online.Key) (r : Request Γ) (k n : ℕ)
    (l : 9 * r.attempts.length + 6 ≤ n) :
    Completes.rounds H Γ ρ C pk r k (9 * r.attempts.length + 6) [] .done = Completes.rounds H Γ ρ C pk r k n [] .done :=
  ideal_reach H ρ C pk r k _ _ _ _ (Nat.zero_le _) (by simp) (by simpa using l)

/-! ## On shares -/

open Engine
variable {G : Engine Γ} {t : Vec 6 Fq} {u : G.Sight} {e : G.Msg} {ch : ℕ → Bytes × Chal} {y : G.Dg × G.Coins}
/-- The rounds that the coordinator allows. -/
def allowed (u : G.Sight) : ℕ := match u.task with | .run .. => u.levels + 18 | .audit _ => u.levels + 4
/-- What each view of a run on one attempt or of an audit keeps, whatever the replies. -/
def Kept (u : G.Sight) : Prop := let n := u.view.length
  match u.task with
  | .run r _ => r.attempts.length = 1 ∧ (n = 1 ∨ n = 3 → u.sub ≤ 1) ∧ (n = 5 → u.sub ≤ u.levels) ∧
      (n = 0 → u.round = 0) ∧ (n = 1 → u.round ≤ 1 + u.sub) ∧ (n = 2 → u.round ≤ 3) ∧ (n = 3 → u.round ≤ 4 + u.sub) ∧ (n = 4 → u.round ≤ 6) ∧
      (n = 5 → u.round ≤ 7 + u.sub) ∧ (5 < n → u.round ≤ n + 2 + u.levels)
  | .audit _ => (n = 0 → u.sub ≤ u.levels ∧ u.round ≤ u.sub) ∧ (0 < n → u.round ≤ n + u.levels)
theorem audit_levels {l a g} (q : u.task = .audit l) (s : u.step t = .levels a g) : u.view.length = 0 := by
  unfold Sight.step at s; rw [q] at s
  rcases v : u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [v] at s <;> first | rfl | cases s
theorem run_step {r l} (q : u.task = .run r l) : u.step t = r.step (u.hints t) u.view := by unfold Sight.step; rw [q]
theorem Kept.lt (h : Kept u) (g : u.step t ≠ .stop) : u.round < allowed u := by
  unfold Kept at h; unfold allowed
  rcases q : u.task with ⟨r, l⟩ | l <;> rw [q] at h <;> dsimp only at h ⊢
  · have := length_le h.1 (run_step q ▸ g)
    omega
  · have : u.view.length ≤ 2 := by
      unfold Sight.step at g; rw [q] at g
      rcases v : u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [v] at g <;> first | (simp; done) | exact (g rfl).elim
    omega
theorem Kept.next (h : Kept u) : Kept (u.next t e ch y) := by
  have sub : (u.next t e ch y).sub = if u.Ends t then 0 else u.sub + 1 := rfl
  have rd : (u.next t e ch y).round = u.round + 1 := rfl
  have lv : (u.next t e ch y).levels = u.levels := rfl
  have tk : (u.next t e ch y).task = u.task := rfl
  obtain ⟨w, vw, wt, wv⟩ : ∃ w : G.Sight, u.next t e ch y = w.arm t y ∧ w.task = u.task ∧
      w.view = if u.Ends t then u.view ++ [u.said t e] else u.view := ⟨_, rfl, rfl, rfl⟩
  have vw : (u.next t e ch y).view = w.view ++ w.skips t := by rw [vw]; rfl
  have sk : (u.next t e ch y).view.length = w.view.length ∨
      ((u.next t e ch y).view.length = w.view.length + 1 ∧ ∃ a g, w.step t = .levels a g) := by
    rw [vw, Sight.skips]; split
    · exact .inr ⟨by simp, (‹_ ∧ _›).1⟩
    · exact .inl (by simp)
  have wl : w.view.length = if u.Ends t then u.view.length + 1 else u.view.length := by rw [wv]; split <;> simp
  have en : ¬ u.Ends t → ((∃ side, u.step t = .shift side) ∧ u.sub ≠ 1) ∨ ((∃ a g, u.step t = .levels a g) ∧ u.sub ≠ u.levels) := by
    unfold Sight.Ends; generalize u.step t = s; cases s <;> simp
  unfold Kept at h ⊢
  rw [tk, sub, rd, lv]
  generalize (u.next t e ch y).view.length = n at sk
  rcases q : u.task with ⟨r, l⟩ | l <;> rw [q] at h wt <;> dsimp only at h ⊢
  · obtain ⟨one, h⟩ := h
    have sk : n = w.view.length ∨ (n = 6 ∧ w.view.length = 5) := sk.imp id fun ⟨k, _, _, s⟩ => by
      have := levels_five one (run_step wt ▸ s); omega
    refine ⟨one, ?_⟩
    by_cases E : u.Ends t
    · simp only [if_pos E] at wl ⊢
      omega
    · simp only [if_neg E] at wl ⊢
      have : ((u.view.length = 1 ∨ u.view.length = 3) ∧ u.sub ≠ 1) ∨ (u.view.length = 5 ∧ u.sub ≠ u.levels) :=
        (en E).imp (fun ⟨⟨_, s⟩, k⟩ => ⟨shift_length (run_step q ▸ s), k⟩) fun ⟨⟨_, _, s⟩, k⟩ => ⟨levels_five one (run_step q ▸ s), k⟩
      omega
  · have sk := sk.imp id And.left
    by_cases E : u.Ends t
    · simp only [if_pos E] at wl ⊢
      omega
    · simp only [if_neg E] at wl ⊢
      have : u.view.length = 0 ∧ u.sub ≠ u.levels := by
        rcases en E with ⟨⟨_, s⟩, -⟩ | ⟨⟨_, _, s⟩, k⟩
        · unfold Sight.step at s; rw [q] at s
          rcases v : u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [v] at s <;> cases s
        · exact ⟨audit_levels q s, k⟩
      omega

variable {ρ : Rule} (H : Bytes → Out) (E : Rho → Mat) (pk : Online.Key) (panel : Finset G.H) (msg : Bytes)
theorem rounds_reach : ∀ n n' (m : G.Mem ρ) (u : G.Sight) o h, Kept u → u.step pk.2 ≠ .stop → allowed u ≤ u.round + n → allowed u ≤ u.round + n' →
    rounds H E pk panel msg n m u o h = rounds H E pk panel msg n' m u o h := by
  intro n
  induction n with
  | zero => intro _ _ u _ _ k g a; have := k.lt g; omega
  | succ n ih =>
    intro n' m u o h k g a b
    have := k.lt g
    obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
    have key (m e ch y o h) (g : ¬ (u.next pk.2 e ch y).step pk.2 = .stop) := ih n' m (u.next pk.2 e ch y) o h k.next g
      (by change allowed u ≤ u.round + 1 + n; omega) (by change allowed u ≤ u.round + 1 + n'; omega)
    have both (m : G.Mem ρ) (e ch y o h) : let v := u.next pk.2 e ch y
        (if v.step pk.2 = .stop then pure (none, m, v) else rounds H E pk panel msg n m v o h) =
          if v.step pk.2 = .stop then pure (none, m, v) else rounds H E pk panel msg n' m v o h :=
      ite_congr rfl (fun _ => rfl) (key m e ch y o h)
    simp only [rounds, both]
/-- **Runs on one attempt and audits.** From the first view of a run on one attempt or of an audit, each count of rounds from the allowed
one on gives the same program. -/
theorem rounds_same (m : G.Mem ρ) (o h) (n : ℕ) :
    (∀ (m' : G.Mem ρ) (r : Request Γ) l g, r.attempts.length = 1 → G.levels #r.O .one + 18 ≤ n →
      rounds H E pk panel msg (G.levels #r.O .one + 18) m (m'.first r l g) o h = rounds H E pk panel msg n m (m'.first r l g) o h) ∧
    ∀ z zs g, G.levels #z.1.req.O .audit + 4 ≤ n →
      rounds H E pk panel msg (G.levels #z.1.req.O .audit + 4) m (auditing pk.2 z zs g) o h = rounds H E pk panel msg n m (auditing pk.2 z zs g) o h := by
  refine ⟨fun m' r l g one a => ?_, fun z zs g a => ?_⟩
  · have : allowed (m'.first r l g) = G.levels #r.O .one + 18 := by simp [allowed, Mem.first, Sight.levels, Sight.mode, Sight.O, one]
    exact rounds_reach H E pk panel msg _ _ _ _ _ _ ⟨one, by simp [Mem.first]⟩ nofun (by omega) (by omega)
  · have : allowed (auditing pk.2 z zs g) = G.levels #z.1.req.O .audit + 4 := rfl
    refine rounds_reach H E pk panel msg _ _ _ _ _ _ ⟨fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ => Nat.zero_le _⟩ ?_ (by omega) (by omega)
    have : (auditing pk.2 z zs g).view = [] ∨ (auditing pk.2 z zs g).view = [.tick] := by
      simp only [auditing, Sight.arm, Sight.skips]; split <;> simp
    have q : (auditing pk.2 z zs g).task = .audit ((z :: zs).map (·.1)) := rfl
    unfold Sight.step; rw [q]
    rcases this with v | v <;> rw [v] <;> nofun
/-- `serve` with `n` rounds for the run and `n'` for the audit. -/
def serveWith (n n' : ℕ) (m : G.Mem ρ) (x : G.Job ρ) : G.Chair ρ H E (G.Report × G.Mem ρ) := do
  let O := x.O
  let b := m.reqs.length
  let panel := (O.toList.take (Γ.f + 1)).toFinset
  let opened (au : Bool) (m : G.Mem ρ) := O.toList.foldl (fun m j => m.add au j) m
  let _ ← toAll H E O fun j => .plain (.approve j x.msg)
  let m ← batch H E m x ⟨O, none, 1, 1, 0, [((b, 0), (b, 0))]⟩ x.z 0
  let m ← batch H E m x ⟨O, none, 0, 0, 1, []⟩ x.z' x.named
  let r : Request Γ := ⟨x.msg, O, [(b, 0)], [(b + 1, 0)], fun _ => x.slot, fun _ => x.slot⟩
  let o ← toAll H E O (.start · r [x.lay])
  let (y, m, v) ← rounds H E pk panel x.msg n (opened false m)
    (m.first r [x.lay] (← hashes H E (.name (m.naming r [x.lay])))) o (none, fun _ => none)
  let _ ← toAll H E O fun j => .plain (.closeRun j ((m.tasks false j).length - 1))
  match y with
  | some y => pure (⟨r, y.1, y.2⟩, m)
  | none => do
    let o ← toAll H E O (.audit · [(b, 0)])
    let g : G.Dg × G.Coins ← hashes H E (.audit [((v.seen 0).tag, v.g)])
    let (y, m, _) ← rounds H E pk panel x.msg n' (opened true m) (auditing pk.2 (⟨r, v.view, 0⟩, v.g, v.seen 0) [] g) o
      (none, fun _ => none)
    pure (y.elim ⟨r, .refused, ⟨∅, ∅⟩⟩ fun y => ⟨r, y.1, y.2⟩, m)
/-- **One attempt.** Larger counts of rounds for the run and for the audit give the same program. -/
theorem serve_same (m : G.Mem ρ) (x : G.Job ρ) (n n' : ℕ) (l : G.levels #x.O .one + 18 ≤ n) (l' : G.levels #x.O .audit + 4 ≤ n') :
    serve H E pk m x = serveWith H E pk n n' m x := by
  have run (panel m o h m' l₀ g b b' s s') := (rounds_same (ρ := ρ) H E pk panel x.msg m o h n).1 m' ⟨x.msg, x.O, [b], b', s, s'⟩ l₀ g rfl l
  have audit (panel m o h g b b' s s' v a d c) :=
    (rounds_same (ρ := ρ) H E pk panel x.msg m o h n').2 (⟨⟨x.msg, x.O, b, b', s, s'⟩, v, a⟩, d, c) [] g l'
  dsimp only at run audit
  simp only [serve, serveWith, run, audit]
  rfl
end ExactSeeds.Robust.Counters
