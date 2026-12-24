import MoulinHelped.Adaptive.Proof.SaneKept
import MoulinHelped.Adaptive.Static.Proof.Packed.ShapeCoins
/-! # A key generation or batch passes its commit point at reply 17 or later -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} {n m : ℕ} {p : Program Affine α} {q : Program Affine β}

/-- Each path to a result has at least n rounds. -/
def Program.Deep : Program Affine β → ℕ → Prop
  | .done _, n => n = 0
  | .fail, _ => True
  | .step c k, n => ∀ r, r.length = c.length → (k r).Deep (n - 1)
namespace Program
theorem Deep.mono (h : p.Deep n) (e : m ≤ n) : p.Deep m := by
  induction p generalizing n m with
  | done => exact Nat.le_zero.1 (e.trans_eq h)
  | fail => trivial
  | step c k ih => exact fun r hr => ih r (h r hr) (by omega)
theorem Deep.zero : p.Deep 0 := by
  induction p with
  | step c k ih => exact fun r _ => ih r
  | _ => trivial
theorem Prof.deep {last F} (h : p.Prof last n F) : p.Deep n := by
  induction p generalizing n F with
  | done => cases n; exacts [rfl, h.elim]
  | fail => trivial
  | step c k ih => cases n; exacts [h.elim, fun r hr => ih r (h.2.2 r hr)]
theorem Deep.bind {f : α → Program Affine β} (h : p.Deep n) (h' : ∀ a, (f a).Deep m) : (p.bind f).Deep (n + m) := by
  induction p generalizing n with
  | done a => cases h; exact (h' a).mono (by omega)
  | fail => trivial
  | step c k ih => exact fun r hr => (ih r (h r hr)).mono (by omega)
theorem Deep.left {f : α → Program Affine β} (h : p.Deep n) : (p.bind f).Deep n := h.bind (m := 0) fun _ => .zero
theorem Deep.par (h : p.Deep n) (h' : q.Deep m) : (p.par q).Deep (max n m) := by
  induction p generalizing q n m with
  | done a => cases h; exact h'.left.mono (by omega)
  | fail => cases q <;> trivial
  | step c k ih =>
    cases q with
    | done b => cases h'; exact h.left.mono (by omega)
    | fail => trivial
    | step c' k' =>
      intro r hr
      rw [List.length_append] at hr
      exact (ih _ (h _ (by simp; omega)) (h' _ (by simp; omega))).mono (by omega)
end Program
variable [Bad] {P : Plan} {t : Task G} {κ : PrepResult G}
theorem reach_deep {cur seen γ y} (d : p.Deep n) (h : reach (G := G) p cur seen γ = some (.inl y)) : y.2.2.length + n ≤ γ.length := by
  induction γ generalizing p n cur seen with
  | nil => cases p <;> cases h; cases d; rfl
  | cons g γ ih =>
    cases p with
    | done => cases h; cases d; rfl
    | fail => cases h
    | step c k => have := ih (d _ (by simp [results, st_assign_length])) h; rw [List.length_cons]; omega
attribute [local irreducible] Program.Deep in
/-- The programs of a key generation and of a batch have at least seven rounds. -/
theorem plan_deep (ok : t.Ok) (e live) : (t.plan.program e live).Deep 7 := by
  have key (r) : (keygenProgram r (cell true) e).Deep 7 :=
    (Program.Deep.zero.par (Program.Deep.par (n := 7) (m := 0) (prof_paired.deep.bind fun _ =>
      (prof_less _ _ (by exact (by decide : ∀ j < 5, 2 ≤ lenAfter j 22))).deep.bind fun _ => prof_good.deep.left) .zero).left.left).left
  cases t <;> dsimp only [Task.plan]
  exacts [key _, (Program.Deep.zero.par (Packed.coins_prof _ (by have := ok.2.2.2.1; omega) _).deep).left, key _]
omit [Bad] in
theorem check_long {out r l} {γ : List (Got G)} (h : P.checkStage t out r l γ = some (.inr κ)) : 7 ≤ γ.length := by
  rcases γ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩
  all_goals first | (simp only [List.length_cons]; omega) | (simp only [Plan.checkStage, Option.elim] at h; grind)
theorem stage_long (ok : t.Ok) (old : t.receivers = ∅) : ∀ {γ : List (Got G)}, t.plan.stage t γ = some (.inr κ) → 17 ≤ γ.length
  | [], h | [_], h => nomatch h
  | [_, _], h => by simp [Plan.stage, Plan.engineStage, old] at h
  | _ :: _ :: g :: γ, h => by
    simp only [Plan.stage, if_pos old, Plan.engineStage] at h
    split_ifs at h
    split at h
    · cases h
    · cases h
    · next e => have := reach_deep (plan_deep ok _ _) e; have := check_long h; simp only [List.length_cons] at *; omega
/-- Once a party has passed, each party that stands has a run with 16 replies in the session. -/
theorem World.TidyF.long {w : World G} {a : PrepRun G} (hG : G.Ok) (hw : w.TidyF Task.plan) (ha : a ∈ w.runs) (kept : a.result = some κ)
    (old : a.transcript.task.receivers = ∅) : #(a.transcript.task.parties \ G.corrupt) ≤
      w.runs.countP fun b => 16 ≤ b.transcript.past.length ∧ b.transcript.sid = a.transcript.sid := by
  obtain ⟨c, -, f⟩ := Fallen.fine_of_mem hw ha
  have long : 17 ≤ a.transcript.past.length := by
    by_cases hk : a.transcript.task.slots = 0
    · exact Later.gots_length a.transcript ▸ stage_long f.task.1 old ((member_done hk).1 ((f.kept κ).1 kept))
    · exact Nat.le_of_succ_le ((Fallen.kept_long hG f kept).2.2 hk)
  rw [List.countP_eq_length_filter, ← List.length_map (·.party)]
  refine le_trans (card_le_card fun j hj => ?_) (List.toFinset_card_le _)
  obtain ⟨b, m⟩ := hw.locked hG ha kept (Later.honest_old hj)
  obtain ⟨mem, seat, -, sid⟩ := mate_spec m.mate
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨b, List.mem_filter.2 ⟨mem, decide_eq_true ⟨by have := m.past; omega, sid⟩⟩, seat⟩)
end MoulinHelped.Adaptive
