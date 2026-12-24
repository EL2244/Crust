import ExactSeeds.Robust.Proof.InvDefs
import ExactSeeds.Robust.Proof.RulesRefuse
/-! What a view reads from its task: the request or list, the tests, the step at any replies, and the clock of the levels. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply} {r : Request X.Γ} {l : List (Refusal X.Γ)} {s : Step}

/-! ## Tasks -/

theorem key_inl : u.key = .inl r ↔ ∃ l, u.task = .run r l := by rcases u with ⟨_ | _⟩ <;> simp [Sight.key]
theorem key_inr : u.key = .inr l ↔ u.task = .audit l := by rcases u with ⟨_ | _⟩ <;> simp [Sight.key]
theorem au_iff : u.au = true ↔ ∃ l, u.key = .inr l := by
  rcases u with ⟨_ | _⟩ <;> simp [Sight.key, Sight.au, Sight.mode]
  split <;> simp
theorem au_false : u.au = false ↔ ∃ r, u.key = .inl r := by
  rw [← Bool.not_eq_true, au_iff]
  cases u.key <;> simp
theorem run_au (q : u.key = .inl r) : u.au = false := au_false.2 ⟨r, q⟩
theorem audit_au (q : u.key = .inr l) : u.au = true := au_iff.2 ⟨l, q⟩
theorem run_O (q : u.key = .inl r) : u.O = r.O := by
  obtain ⟨l, q⟩ := key_inl.1 q
  simp only [Sight.O, q]
theorem run_full (q : u.key = .inl r) : u.full = r.full := by simp only [Sight.full, Request.full, run_O q]
theorem run_one (q : u.key = .inl r) : u.mode = .one ↔ r.attempts.length = 1 := by
  obtain ⟨l, q⟩ := key_inl.1 q
  simp only [Sight.mode, q]
  split <;> simp [*]
theorem audit_mode (q : u.key = .inr l) : u.mode = .audit := by simp only [Sight.mode, key_inr.1 q]
theorem run_short (q : u.key = .inl r) : r.short = true ↔ u.full = true ∧ u.mode = .one := by
  simp [Request.short, run_full q, run_one q]
theorem run_count (q : u.key = .inl r) : u.count = r.attempts.length := by simp [Sight.count, q]
theorem audit_count (q : u.key = .inr l) : u.count = l.length := by simp [Sight.count, q]
theorem active_iff (q : u.key = .inl r) : u.Active a ↔ a < r.attempts.length ∧ ∀ φ, u.view[2]? = some (.marks φ) → φ a = 0 := by
  obtain ⟨l, q⟩ := key_inl.1 q
  simp [Sight.Active, q]
theorem active_run (h : u.Active a) : ∃ r, u.key = .inl r := let ⟨r, l, q, _⟩ := h; ⟨r, key_inl.2 ⟨l, q⟩⟩
theorem task_eq (h : v.task = u.task) :
    v.key = u.key ∧ v.O = u.O ∧ v.full = u.full ∧ v.mode = u.mode ∧ v.au = u.au ∧ v.count = u.count ∧ v.levels = u.levels := by
  rcases u with ⟨_⟩
  rcases v with ⟨_⟩
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Tests -/

/-- The rows that a check of the task covers. -/
def cov (u : X.G.Sight) (k : Check) : Fin 5 → (c : Rg) → Place X.Γ.σ c → Prop :=
  match u.task with
  | .run r _ => fun i c x => i = 0 ∧ Covers r.short k c x
  | .audit l => fun i c x => ∃ y ∈ l[i.val]?, y.Left c x
/-- The block counts of the levels of the task. -/
def blocks (u : X.G.Sight) (c : Rg) : List ℕ := X.G.blocks #u.O u.mode c
/-- Check 1 or the audit folds in the ring. -/
def Fold (u : X.G.Sight) (c : Rg) : Prop := u.full = false ∧ c ≠ .long ∧ ∃ i x, cov u .first i c x
theorem test_covers : (u.test k a).covers = cov u k := by rcases u with ⟨_ | _⟩ <;> rfl
theorem test_blocks : (u.test k a).blocks c = blocks u c := by rcases u with ⟨_ | _⟩ <;> rfl
theorem cov_run (q : u.key = .inl r) {i x} : cov u k i c x ↔ i = 0 ∧ Covers r.short k c x := by
  obtain ⟨l, q⟩ := key_inl.1 q
  simp only [cov, q]
theorem cov_audit (q : u.key = .inr l) {i x} : cov u k i c x ↔ ∃ y ∈ l[i.val]?, y.Left c x := by simp only [cov, key_inr.1 q]
theorem seen_run (q : u.key = .inl r) (i) : (u.test k a).seen i = u.seen a := by
  obtain ⟨l, q⟩ := key_inl.1 q
  simp only [Sight.test, q]
theorem seen_audit (q : u.key = .inr l) (i) : (u.test k a).seen i = u.seen i := by simp only [Sight.test, key_inr.1 q]
theorem use_run (q : u.key = .inl r) : (u.test k a).use = position k := by
  obtain ⟨l, q⟩ := key_inl.1 q
  simp only [Sight.test, q]
theorem use_audit (q : u.key = .inr l) : (u.test k a).use = 3 := by simp only [Sight.test, key_inr.1 q]
theorem test_audit (q : u.key = .inr l) : u.test k a = u.test k' a' := by simp only [Sight.test, key_inr.1 q]
theorem folds_iff : (u.test .first a).Folds c ↔ Fold u c := by
  rcases u with ⟨_ | _⟩ <;> simp [Test.Folds, Test.Uses, Sight.test, Fold, cov]
theorem folds_first (q : u.key = .inl r) (f : (u.test k a).Folds c) : k = .first := by
  obtain ⟨l, q⟩ := key_inl.1 q
  simp only [Test.Folds, Sight.test, q] at f
  exact f.1.2
theorem cov_eq (h : v.task = u.task) : cov v = cov u := by funext k; simp only [cov, h]
theorem blocks_eq (h : v.task = u.task) : blocks v = blocks u := by funext c; simp only [blocks, (task_eq h).2.1, (task_eq h).2.2.2.1]
theorem fold_eq (h : v.task = u.task) : Fold v = Fold u := by funext c; simp only [Fold, cov_eq h, (task_eq h).2.2.1]
theorem busy_eq (h : v.task = u.task) (q : ∀ b, (v.seen b).lay = (u.seen b).lay) {t} : (v.test k a).Busy c t ↔ (u.test k a).Busy c t := by
  have h1 : (v.test k a).covers = (u.test k a).covers := by rw [test_covers, test_covers, cov_eq h]
  have h2 (i) : ((v.test k a).seen i).lay = ((u.test k a).seen i).lay := by
    rcases n : u.key with r | l
    · rw [seen_run n, seen_run ((task_eq h).1.trans n), q]
    · rw [seen_audit n, seen_audit ((task_eq h).1.trans n), q]
  refine exists_congr fun i => exists_congr fun p => ?_
  unfold Test.Has
  split <;> simp only [h1, h2]

/-! ## Steps -/

/-- The steps of an audit. -/
def auditStep : List Reply → Step
  | [] => .levels 0 0
  | [_] => .commit .first 0 0
  | [_, _] => .reveal .first 0 0
  | _ => .stop
/-- The step at the replies `w`, under the task and the challenges of the view `v`. -/
def stepOn (v : X.G.Sight) (w : List Reply) : Step := ({ v with view := w } : X.G.Sight).step X.t
/-- The steps that no audit takes. -/
def Own : Step → Prop
  | .levels .. | .commit .first .. | .reveal .first .. | .stop => False
  | _ => True
theorem stepOn_self : stepOn u u.view = u.step X.t := rfl
theorem on_run (q : v.key = .inl r) : stepOn v w = r.step (v.hints X.t) w := by
  rcases v with ⟨_ | _⟩ <;> cases q
  rfl
theorem on_audit (q : v.key = .inr l) : stepOn v w = auditStep w := by
  rcases v with ⟨_ | _⟩ <;> cases q
  rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
theorem audit_levels : auditStep w = .levels a g ↔ w = [] ∧ a = 0 ∧ g = 0 := by
  rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [auditStep, @eq_comm _ 0]
theorem audit_commit : auditStep w = .commit k a g ↔ w.length = 1 ∧ k = .first ∧ a = 0 ∧ g = 0 := by
  rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [auditStep, eq_comm]
theorem audit_reveal : auditStep w = .reveal k a g ↔ w.length = 2 ∧ k = .first ∧ a = 0 ∧ g = 0 := by
  rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [auditStep, eq_comm]
/-- A step that no audit takes is a step of a run. -/
theorem own_run (h : stepOn v w = s) (n : Own s) : ∃ r, v.key = .inl r ∧ r.step (v.hints X.t) w = s := by
  rcases q : v.key with r | l
  · exact ⟨r, rfl, (on_run q).symm.trans h⟩
  · rw [on_audit q] at h
    subst h
    rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> exact n.elim
theorem step_run (q : u.key = .inl r) : u.step X.t = r.step (u.hints X.t) u.view := on_run q
theorem step_audit (q : u.key = .inr l) : u.step X.t = auditStep u.view := on_audit q
theorem step_own (h : u.step X.t = s) (n : Own s) : ∃ r, u.key = .inl r ∧ r.step (u.hints X.t) u.view = s := own_run h n

/-! ## The clock -/

theorem clock_iff {n : ℕ} : u.clock X.t = some (a, n) ↔
    (u.step X.t = .mark true ∧ u.mode = .one ∧ a = 0 ∧ n = 0) ∨ ∃ g, u.step X.t = .levels a g ∧ n = u.sub + 1 := by
  unfold Sight.clock
  generalize u.step X.t = s
  rcases s with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp
  · exact fun _ => ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  · exact fun _ => eq_comm
theorem clock_folding {n : ℕ} (q : u.clock X.t = some (a, n)) : u.folding X.t = u.test .first a := by simp [Sight.folding, q]
theorem folding_folds : (u.folding X.t).Folds c ↔ Fold u c := folds_iff
theorem folding_blocks : (u.folding X.t).blocks c = blocks u c := test_blocks
theorem level_iff {n : ℕ} : u.level X.t c = some (a, n) ↔ Fold u c ∧ ∃ i, u.clock X.t = some (a, i) ∧
    i ≤ u.levels ∧ n + (u.levels + 1) = i + (blocks u c).length := by
  unfold Sight.level
  simp only [folding_folds, folding_blocks]
  rcases u.clock X.t with _ | ⟨a', i⟩
  · simp
  · simp only [Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h, h', h''⟩, rfl, rfl⟩; exact ⟨h, i, ⟨rfl, rfl⟩, h'', by omega⟩
    · rintro ⟨h, _, ⟨rfl, rfl⟩, h', h''⟩; exact ⟨⟨h, by omega, h'⟩, rfl, by omega⟩
theorem holds_level {au n m} : u.Holds X.t a (.level au c n m) ↔
    au = u.au ∧ u.level X.t c = some (a, n.val) ∧ m.val + 2 < 2 * (blocks u c).getD n 0 := by rw [← folding_blocks]; rfl
theorem holds_opened {au t} : u.Holds X.t a (.opened au c t) ↔
    au = u.au ∧ u.clock X.t = some (a, u.levels + 1) ∧ Fold u c ∧ (u.test .first a).Busy c t :=
  and_congr_right fun _ => and_congr_right fun q => by rw [clock_folding q, folds_iff]
/-- A place of a level or of Open stands in a round with a clock, in a ring that folds. -/
theorem holds_clock (p : u.Holds X.t a z) (n : ∀ c x, z ≠ .plain c x) : (∃ i, u.clock X.t = some (a, i)) ∧ ∃ c, Fold u c := by
  rcases z with ⟨c, x⟩ | ⟨au, c, _⟩ | ⟨au, c, _⟩
  · exact (n c x rfl).elim
  · obtain ⟨f, i, q, -⟩ := level_iff.1 p.2.1; exact ⟨⟨i, q⟩, c, f⟩
  · exact ⟨⟨_, p.2.1⟩, c, (holds_opened.1 p).2.2.1⟩
theorem folding_eq (p : u.Holds X.t a z) (n : ∀ c x, z ≠ .plain c x) : u.folding X.t = u.test .first a :=
  let ⟨_, q⟩ := (holds_clock p n).1; clock_folding q
theorem check_iff {x} : u.check X.t = some x ↔ (∃ k a g, u.step X.t = .commit k a g ∧ x = u.test k a) ∨
    (u.step X.t = .mark true ∧ u.full = true ∧ u.mode = .one ∧ x = u.test .early 0) := by
  unfold Sight.check
  generalize u.step X.t = s
  rcases s with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [and_assoc]
  · exact fun _ _ => eq_comm
  · exact eq_comm
/-- What a round holds reads the task, the replies, the step, the round inside it and the layouts. -/
theorem holds_congr (h : u.task = u'.task) (q : u.view = u'.view) (j : u.sub = u'.sub) (t : u.step X.t = u'.step X.t)
    (n : ∀ b, (u.seen b).lay = (u'.seen b).lay) : u.Holds X.t a z ↔ u'.Holds X.t a z := by
  obtain ⟨-, -, f, o, m, -, d⟩ := task_eq h
  have k : u.clock X.t = u'.clock X.t := by simp only [Sight.clock, t, o, j]
  have b : u.Active a = u'.Active a := by simp only [Sight.Active, h, q]
  rcases z with ⟨c, x⟩ | _ | _
  · cases c <;> cases x <;> simp only [Sight.Holds, t, j, b, f]
  · simp only [holds_level, level_iff, m, k, d, fold_eq h, blocks_eq h]
  · simp only [holds_opened, m, k, d, fold_eq h, busy_eq h n]
end ExactSeeds.Robust.Proof.Sched
