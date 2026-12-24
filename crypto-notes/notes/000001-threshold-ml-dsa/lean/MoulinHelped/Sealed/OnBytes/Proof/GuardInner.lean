import MoulinHelped.Sealed.OnBytes.Proof.NodesStill
import Common.Hops.Proof.Logged
/-! # What an inner step does to the memory, whatever the answers -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β O Q : Type} {R : Q → Type}

/-- A run that waits has sent, and phases come after the batch. -/
structure Sane (m : Memory G) : Prop where
  (batch : ∀ a ∈ m.batch, a.wait.isSome → a.log ≠ []) (phase : ∀ k, ∀ a ∈ m.phases k, a.wait.isSome → a.log ≠ [])
  (after : ∀ k, (m.phases k).isSome → m.batch.isSome) (task : ∀ a ∈ m.batch, ∃ S key K, a.transcript.task = .batch S key K)
def waiting (m : Memory G) : Bool := match m.phases 0, m.batch with
  | some b, _ => b.wait.isSome | none, some b => b.wait.isSome | none, none => false
theorem waits_eq (a : Proc G) : a.waits = waiting a.memory := rfl
theorem Sane.waits {m : Memory G} (h : Sane m) (w : waiting m) : m.batch.isSome := by
  unfold waiting at w
  split at w
  · rename_i e; exact h.after 0 (by rw [e]; rfl)
  · rename_i e; rw [e]; rfl
  · cases w
theorem sane_fresh : Sane ({} : Memory G) := ⟨nofun, nofun, nofun, nofun⟩
def isSent (y : Out G) : Bool := y.1 matches .sent _
theorem leaves_send (t late) (a : Run G O O Q R β) (w : a.wait = none) (p) :
    Leaves (fun y => (y.2.wait.isSome → y.2.log ≠ []) ∧ (y.2.wait.isSome → isSent y.1) ∧ y.2.transcript = a.transcript) (send t late a p) := by
  cases p with
  | send s k =>
    unfold send; dsimp only; split_ifs
    · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ⟨fun _ => nofun, fun _ => rfl, rfl⟩
    · exact ⟨fun _ => nofun, fun _ => rfl, rfl⟩
  | _ => exact ⟨fun e => by simp [w] at e, fun e => by simp [w] at e, rfl⟩
theorem leaves_proceed (t) (a : Phase G) (w : a.wait = none) (p) :
    Leaves (fun y => (y.2.wait.isSome → y.2.log ≠ []) ∧ (y.2.wait.isSome → isSent y.1)) (proceed t a p) :=
  Rule.leaves_bind (Rule.leaves_true _) fun _ _ => leaves_imp (leaves_send _ _ _ w _) fun _ u => ⟨u.1, u.2.1⟩
theorem leaves_hear (t late) (a : Run G O O Q R β) (r handed tags) :
    Leaves (fun y => a.wait.isSome → a.log ≠ [] → y.isSome) (hear t late a r handed tags) := by
  unfold hear; split
  · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ _ _ => rfl
  · rename_i n
    intro w l
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 w
    obtain ⟨x, l', e'⟩ := List.exists_cons_of_ne_nil l
    exact (n k x.1 x.2 e (by rw [e']; rfl)).elim
variable {m : Memory G}
theorem Sane.setBatch (h : Sane m) {a : Batch G} (u : a.wait.isSome → a.log ≠ []) (v : ∃ S key K, a.transcript.task = .batch S key K) :
    Sane { m with batch := some a } := ⟨fun _ e => by cases e; exact u, h.phase, fun _ _ => rfl, fun _ e => by cases e; exact v⟩
theorem Sane.setPhase (h : Sane m) (b : m.batch.isSome) (k) {a : Phase G} (u : a.wait.isSome → a.log ≠ []) :
    Sane { m with phases := update m.phases k (some a) } := by
  refine ⟨h.batch, fun j c e => ?_, fun _ _ => b, h.task⟩
  by_cases c' : j = k
  · subst c'; simp only [update_self] at e; cases e; exact u
  · simp only [update_of_ne c'] at e; exact h.phase j _ e
variable (level) (i : Party G) (l : Shares G) (c : Sessions.Coins G)
theorem leaves_begin (h : Sane m) (t) : Leaves (fun y => Sane y.2 ∧ y.2.phases = m.phases) (Sessions.step (V := V) level i l c m 0 (.inl (.other (.task t)))) := by
  show Leaves _ (begin t i l m)
  unfold begin; split_ifs with b
  · refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (leaves_send _ _ _ rfl _) fun _ u => ⟨h.setBatch u.1 ?_, rfl⟩
    rw [u.2.2]; cases t <;> first | exact ⟨_, _, _, rfl⟩ | cases b.2.2.1
  · exact ⟨h, rfl⟩
/-- A reply to the batch: after it the batch waits only if it has sent. -/
theorem leaves_reply (h : Sane m) (w : waiting m) {r : Broadcast G} (q : r.request.1 = []) (handed tags) :
    Leaves (fun y => Sane y.2 ∧ y.2.batch.isSome ∧ (waiting y.2 → isSent y.1) ∧ ∀ j, y.2.phases (j + 1) = m.phases (j + 1)) (Sessions.step (V := V) level i l c m 0 (.inr (.reply r handed tags))) := by
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (h.waits w)
  have b : m.batch.isSome := h.waits w
  simp only [Sessions.step, e, q, ne_eq, not_true, if_false, if_true]
  rcases e' : m.phases 0 with _ | p
  · have w' : a.wait.isSome := by simpa [waiting, e, e'] using w
    refine Rule.leaves_bind (leaves_hear ..) fun y u => ?_
    rcases y with _ | y | p
    · cases u w' (h.batch a e w')
    · exact ⟨h.setBatch nofun (h.task a e), rfl, by simp [waiting, e'], fun _ => rfl⟩
    cases p with
    | done κ =>
      show Leaves _ (commit ..); unfold commit; dsimp only; split
      · exact Rule.leaves_bind (leaves_proceed _ _ rfl _) fun y u =>
          ⟨Sane.setPhase (m := ⟨some _, m.phases⟩) (h.setBatch (by exact nofun) (by exact h.task a e)) rfl 0 u.1, rfl, by simpa [waiting] using u.2,
            fun j => by simp⟩
      · rename_i n
        obtain ⟨S, key, ⟨K, _ | k, w⟩, u⟩ := h.task a e
        all_goals exact (n _ _ _ (by unfold Transcript.afterCommit; dsimp only; rw [u]; rfl)).elim
    | _ => exact Rule.leaves_bind (leaves_send _ _ _ rfl _) fun y u =>
        ⟨h.setBatch u.1 (by rw [u.2.2]; exact h.task a e), rfl, by simpa [waiting, e'] using u.2.1, fun _ => rfl⟩
  · have w' : p.wait.isSome := by simpa [waiting, e'] using w
    refine Rule.leaves_bind (leaves_hear ..) fun y u => ?_
    rcases y with _ | y | y
    · cases u w' (h.phase 0 p e' w')
    · exact ⟨h.setPhase b 0 nofun, b, by simp [waiting], fun j => by simp⟩
    · exact Rule.leaves_bind (leaves_proceed _ _ rfl _) fun y u => ⟨h.setPhase b 0 u.1, b, by simpa [waiting] using u.2, fun j => by simp⟩
/-- A step of an online phase leaves the batch as it is. -/
theorem leaves_phase (h : Sane m) (k) (x : Command (types G V) ⊕ In G) :
    Leaves (fun y => Sane y.2 ∧ y.2.batch = m.batch ∧ waiting y.2 = waiting m ∧ (∀ j ≠ k, y.2.phases (j + 1) = m.phases (j + 1)) ∧
      (x.isLeft → (m.phases (k + 1)).isSome → isSent y.1 = false)) (Sessions.step level i l c m (k + 1) x) := by
  have idle' : Leaves (fun y => Sane y.2 ∧ y.2.batch = m.batch ∧ waiting y.2 = waiting m ∧ (∀ j ≠ k, y.2.phases (j + 1) = m.phases (j + 1)) ∧
      (x.isLeft → (m.phases (k + 1)).isSome → isSent y.1 = false)) (idle m) := ⟨h, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  unfold Sessions.step; split
  · rename_i e; cases e
  · rename_i e _
    rcases e' : m.phases 0 with _ | p
    · exact idle'
    show Leaves _ (Sessions.sign ..); unfold Sessions.sign; split
    · split_ifs with fr
      · refine Rule.leaves_bind (leaves_proceed _ _ rfl _) fun y u => ⟨Sane.setPhase (m := ⟨m.batch, update m.phases 0 (some _)⟩)
          (h.setPhase (by simp_all) 0 (by exact h.phase 0 p e')) (by simp_all) _ u.1, rfl, ?_, fun j n => ?_, fun _ v => ?_⟩
        · simp [waiting, e']
        · cases e; dsimp only; rw [update_of_ne (by omega), update_of_ne j.succ_ne_zero]
        · cases e; rw [fr.1] at v; cases v
      · exact idle'
    · exact idle'
  · split
    · exact idle'
    split
    · refine Rule.leaves_bind (Rule.leaves_true _) fun y _ => ?_
      have b : m.batch.isSome := by simp_all
      rcases y with _ | y | y
      · exact idle'
      · exact ⟨h.setPhase b _ nofun, rfl, by simp [waiting], fun j n => by dsimp only; exact update_of_ne (by omega) .., nofun⟩
      · exact Rule.leaves_bind (leaves_proceed _ _ rfl _) fun y u => ⟨h.setPhase b _ u.1, rfl, by simp [waiting], fun j n => by dsimp only; exact update_of_ne (by omega) .., nofun⟩
    · rw [if_neg (by omega)]; exact idle'
  · rename_i e _; cases e
  · exact idle'
/-- The number of the round that a step of four rounds belongs to, from 0. -/
def stageOf : Step → ℕ | .w .. => 0 | .testValue _ => 1 | .accept _ => 2 | .release _ => 3 | _ => 4
def Staged (n : ℕ) (p : PostCommit G β) : Prop := Along (fun n m => stageOf m.step = n) (fun _ _ => True) n p
theorem staged_fast (t : Task G) (p ts msg) : Staged 0 ((fun _ => none) <$> fastSigning t i p ts msg : PostCommit G (Option ReadyBatch)) := by
  have one {n l z x s o h} (e : stageOf s = n) :
      Along (fun n (m : Outgoing G OutputShares) => stageOf m.step = n) (fun k _ => k = n + 1) n (summed l z x s o h) := ⟨e, fun _ _ => rfl⟩
  refine Along.bind (E := fun _ _ => True) (fun mu => ?_) fun _ _ _ => trivial
  refine (one rfl).bind fun _ _ e₁ pick => ?_
  subst e₁
  refine (along_require ..).bind fun _ _ e₂ => ?_
  obtain ⟨rfl, -⟩ := e₂
  refine (one rfl).bind fun _ _ e₃ => ?_
  subst e₃
  refine (one rfl).bind fun _ _ e₄ => ?_
  subst e₄
  exact (one rfl).bind fun _ _ _ => trivial
theorem Staged.asked {n} {p : PostCommit G β} (h : Staged n p) : Leaves (Staged n) (asked p) := by
  induction p with
  | ask x k ih => exact Rule.leaves_bind (Rule.leaves_true _) fun y _ => ih y (h y)
  | _ => exact h
end MoulinHelped.Sealed.OnBytes
