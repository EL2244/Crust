import Graupel.Proof.Delivery.TiePlan
import Graupel.Proof.Delivery.TieRunBase
import Graupel.Proof.Top.LiveStep
open Graupel.Control Graupel.Proof.Hops
/-! # Graupel: step B1 of the honest coordinator under fixed primitives, with the strings drawn -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Common (avg)
open Common.Hop (avg_le_avg fixed_bind fixed_map avg_map)
open scoped ENNReal
variable {E : Evaluator} {F F' : Primitives E} {T N : ℕ} {g : (z : Oracle) → z.Ans} {t : Task}

section
variable {Z α β : Type} {V : Z → Type} {g' : (z : Z) → V z}
theorem fixed_of_sure {p : Prog Z V α} {v : α} (h : Sure g' p (· = v)) : fixed g' p = PMF.pure v := by
  induction p with
  | ret a => exact congrArg PMF.pure h
  | draw q k ih =>
    show q.bind (fun b => fixed g' (k b)) = _
    rw [← PMF.bind_const q (PMF.pure v)]
    ext x
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun b => ?_
    by_cases m : b ∈ q.support
    · rw [ih b (h b m)]
    · rw [(PMF.apply_eq_zero_iff q b).2 m, zero_mul, zero_mul]
  | ask z k ih => exact ih _ h
end

/-- What step B1 gives for the secrets p and the string s: the name of the task, the opener and the commitment. -/
def startOf (F' : Primitives E) (g : (z : Oracle) → z.Ans) (p : Secrets) (t : Task) (s : _root_.Common.Seed) : Digest × Opener × Digest :=
  let tid := F'.hash (.task p.handle t); let o := coin F' p s .coinOpener ⟨tid, 0, 0⟩
  (tid, o, (g (.coinCommit tid p.id o)).1)
theorem step_start_law {w : Conf F T N} {j : Party} (ok : Out.Allowed F T N w j 0 (.inl (.other (.inl t))))
    (idle : (w.state j).run 0 = .idle)
    (okp : (w.state j).secrets.id ∈ t.signers ∧ (w.state j).secrets.T ≤ #t.signers ∧ ∀ i ∈ t.signers, i.val < (w.state j).secrets.N) :
    fixed g (hostOf F F' T N (.step j 0 (.inl (.other (.inl t)))) (w, ())) = (unif _root_.Common.Seed).map fun s =>
      let v := startOf F' g (w.state j).secrets t s
      (some (.coinCommitment v.2.2, []), Out.after F T N w j 0 (.inl (.other (.inl t)))
        (.coinCommitment v.2.2, (w.state j).put 0 (.coinCommitted t s v.1 v.2.1 v.2.2)), ()) := by
  dsimp only [hostOf]
  rw [show hosting F T N call (Out.direct F') (.step j 0 (.inl (.other (.inl t)))) (w, ()) = _ from
    Out.hosting_step F T N call (Out.direct F') j 0 _ w ()]
  split_ifs with hA
  swap; exact (hA ok).elim
  refine (fixed_map g _ _).trans ?_
  have moved : Out.moved (w.state j) 0 (.inl (.other (.inl t))) = step (w.state j) 0 (.start t) := rfl
  have law : fixed g ((step (w.state j) 0 (.start t)).serve (Out.direct F' (w.state j).secrets) ()) =
      (unif _root_.Common.Seed).map fun s => let v := startOf F' g (w.state j).secrets t s
        ((.coinCommitment v.2.2, (w.state j).put 0 (.coinCommitted t s v.1 v.2.1 v.2.2)), ()) := by
    unfold step; simp only [idle]; rw [if_pos okp]
    show (unif _root_.Common.Seed).bind (fun s => fixed g _) = _
    rw [← PMF.bind_pure_comp]
    congr 1
  refine (congrArg (PMF.map _) law).trans ?_
  exact (PMF.map_comp _ _ _).trans rfl

variable (F' g T N) in
/-- Step B1 for the signers of l, from the state w₀: each has sent the commitment for its string in u. -/
structure Began1 (t : Task) (l : List Party) (u : Party → _root_.Common.Seed) (w₀ : Conf F T N) (r : ByParty Output) (w : Conf F T N) : Prop where
  yes : ∀ j ∈ l, let v := startOf F' g (w₀.state j).secrets t (u j)
    r j = some (.coinCommitment v.2.2) ∧ w.state j = (w₀.state j).put 0 (.coinCommitted t (u j) v.1 v.2.1 v.2.2)
  no : ∀ j ∉ l, r j = none ∧ w.state j = w₀.state j
  len : w.log.events.length = w₀.log.events.length + l.length
  corrupt : ∀ i, w.log.Corrupt i ↔ w₀.log.Corrupt i
  started : ∀ i run c, w.log.Started i run c → w₀.log.Started i run c ∨ i ∈ l ∧ run = 0 ∧ c = .other (.inl t)
  pub : w.log.pub = w₀.log.pub

theorem round1_avg (l : List Party) (nd : l.Nodup) {w : Conf F T N} (clean : ∀ j ∈ l, ¬ w.log.Corrupt j)
    (fresh : ∀ j ∈ l, ∀ c, ¬ w.log.Started j 0 c) (small : w.log.events.length + l.length ≤ 2 ^ 40)
    (idle : ∀ j ∈ l, (w.state j).run 0 = .idle)
    (okp : ∀ j ∈ l, (w.state j).secrets.id = j ∧ j ∈ t.signers ∧ (w.state j).secrets.T ≤ #t.signers ∧
      ∀ i ∈ t.signers, i.val < (w.state j).secrets.N)
    (φ : (Party → _root_.Common.Seed) → ℝ≥0∞) (G : ByParty Output × Conf F T N → ℝ≥0∞)
    (hφ : ∀ u r w', Began1 F' T N g t l u w r w' → φ u ≤ G (r, w')) :
    avg (strings l) φ ≤ avg (fixed g ((Control.round F T N 0 (.inl (.other (.inl t))) l).serve (hostOf F F' T N) (w, ())))
      fun y => G (y.1, y.2.1) := by
  induction l generalizing w φ G with
  | nil =>
    show avg (PMF.pure 0) φ ≤ avg (PMF.pure _) _
    rw [avg_pure, avg_pure]
    exact hφ 0 _ _ ⟨nofun, fun _ _ => ⟨rfl, rfl⟩, by simp, fun _ => .rfl, fun _ _ _ s => .inl s, rfl⟩
  | cons j l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have other {i} (m : i ∈ l) : i ≠ j := fun e => out (e ▸ m)
    obtain ⟨ij, mj, okj⟩ := okp j (.head _)
    have ok : Out.Allowed F T N w j 0 (.inl (.other (.inl t))) :=
      ⟨clean j (.head _), allows_short (by simp at small; omega) .., fun _ c => fresh j (.head _) c⟩
    show avg ((unif _root_.Common.Seed).bind fun s => (strings l).map (update · j s)) φ ≤
      avg (fixed g (hostOf F F' T N (.step j 0 (.inl (.other (.inl t)))) (w, ()) >>= fun y =>
        (Control.round F T N 0 (.inl (.other (.inl t))) l >>= fun r => pure (update r j (y.1.map (·.1)))).serve (hostOf F F' T N) y.2)) _
    have sb {α β : Type} (p : Player F T N α) (f : α → Player F T N β) (s) : (p >>= f).serve (hostOf F F' T N) s =
        p.serve (hostOf F F' T N) s >>= fun r => (f r.1).serve (hostOf F F' T N) r.2 := Law.serve_bind ..
    rw [fixed_bind, step_start_law ok (idle j (.head _)) (by rw [ij]; exact ⟨mj, okj⟩), PMF.bind_map, Tool.Hyb.avg_bind',
      Tool.Hyb.avg_bind']
    refine avg_le_avg fun s _ => ?_
    dsimp only [Function.comp_def]
    rw [avg_map, sb, fixed_bind, Tool.Hyb.avg_bind']
    simp only [Function.comp_def]
    generalize ev : startOf F' g (w.state j).secrets t s = v
    obtain ⟨w₁, hw₁⟩ : ∃ w₁ : Conf F T N, w₁ = Out.after F T N w j 0 (.inl (.other (.inl t)))
      (.coinCommitment v.2.2, (w.state j).put 0 (.coinCommitted t s v.1 v.2.1 v.2.2)) := ⟨_, rfl⟩
    have st i (ne : i ≠ j) : w₁.state i = w.state i := by rw [hw₁]; exact update_of_ne ne ..
    have sj : w₁.state j = (w.state j).put 0 (.coinCommitted t s v.1 v.2.1 v.2.2) := by rw [hw₁]; exact update_self ..
    have lg : w₁.log = w.log.add (.step j 0 (.inl (.other (.inl t))) (.coinCommitment v.2.2) []) := by rw [hw₁]; rfl
    have fp {α : Type} (x : α) (s') : fixed g ((pure x : Player F T N α).serve (hostOf F F' T N) s') = PMF.pure (x, s') := rfl
    rw [← hw₁]
    refine (ih nd (w := w₁) (fun i m => lg ▸ corrupt_add.not.2 (clean i (.tail _ m)))
      (fun i m c s => (started_add (lg ▸ s)).elim (fresh i (.tail _ m) c) fun e => other m e.1)
      (by rw [lg]; simp [Log.add] at small ⊢; omega) (fun i m => (st i (other m)).symm ▸ idle i (.tail _ m))
      (fun i m => (st i (other m)).symm ▸ okp i (.tail _ m)) (fun u => φ (update u j s))
      (fun y => G (update y.1 j (some (.coinCommitment v.2.2)), y.2)) fun u r w' h => hφ _ _ _ ?_).trans (le_of_eq ?_)
    · refine ⟨fun i m => ?_, fun i m => ?_, by rw [h.len, lg]; simp [Log.add]; omega, fun i => (h.corrupt i).trans (lg ▸ corrupt_add),
        fun i run c s => ?_, by rw [h.pub, lg]; rfl⟩
      · rcases List.mem_cons.1 m with rfl | m
        · have nj := h.no i out
          refine ⟨by erw [update_self, update_self, ev], ?_⟩
          rw [nj.2, sj]
          erw [update_self, ev]
        · have y := h.yes i m
          rw [st i (other m)] at y
          rw [update_of_ne (other m), update_of_ne (other m)]
          exact y
      · have nj := h.no i fun u => m (.tail _ u)
        have ne : i ≠ j := fun e => m (e ▸ .head _)
        exact ⟨(update_of_ne ne ..).trans nj.1, nj.2.trans (st i ne)⟩
      · rcases h.started i run c s with s | ⟨m, rfl, rfl⟩
        · rcases started_add (lg ▸ s) with s | ⟨rfl, rfl, e⟩
          · exact .inl s
          · exact .inr ⟨.head _, rfl, (Sum.inl.inj e).symm⟩
        · exact .inr ⟨.tail _ m, rfl, rfl⟩
    · exact congrArg _ (funext fun b => by rw [fp, avg_pure]; rfl)
end Graupel.Luck.Tie
