import LargeTables.Proof.Wire.Ends.Always.Runs

/-! # The record follows a message -/
noncomputable section
namespace LargeTables.Wire.Ends.Always
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed Valid Bound listed Lists send_called send_lists)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {key : Key} {s s' : State R} {B B' : Rec R}

theorem mem_who {l l' : Label p} {j k : p.Party} (who : B'.who = update B.who l (insert j (B.who l))) : k ∈ B'.who l' ↔ (l' = l ∧ k = j) ∨ k ∈ B.who l' := by
  rw [who]
  by_cases e : l' = l
  · subst e; simp
  · simp [update_of_ne e, e]
theorem jobs_none (F : Follows g key s B) {l : Label p} {j : p.Party} {y} (who : B'.who = update B.who l (insert j (B.who l)))
    (jobs : B'.jobs = update B.jobs l (some y)) (l') : B'.jobs l' = none ↔ B'.who l' = ∅ := by
  rw [who, jobs]
  by_cases e : l' = l
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e]; exact (F.jobs l').1

/-- The label of a view. -/
def Under (l : Label p) (v : View p) : Prop :=
  (l = .list v.list ∧ v = baseOf v.list) ∨ (l = .number v ∧ v.toss ≠ none ∧ v.counts = []) ∨ (l = .release v ∧ v.toss ≠ none ∧ v.counts ≠ [])
theorem follows_send (F : Follows g key s B) (h : Kept g C C' key s) (f : Frame s s') {j v l} {y : Job R × List Chal}
    (hm : s'.desk.committed = s.desk.committed) (hc : ∀ k u, u ∈ s'.desk.book.called k ↔ (k = j ∧ u = v) ∨ u ∈ s.desk.book.called k)
    (hl : ∀ k n o, s'.desk.book.lists k n = some o → if k = j ∧ n = v.list.coin then o.view = v else s.desk.book.lists k n = some o)
    (lab : Under l v) (who : B'.who = update B.who l (insert j (B.who l))) (jobs : B'.jobs = update B.jobs l (some y))
    (last : B'.last = update B.last j (update (B.last j) v.list.coin (some v)))
    (bases : B'.bases = if v.toss = none then update B.bases v.list (some y.1) else B.bases) (cl : B'.cleared = B.cleared)
    (job : y.1 = s'.listJob key v.list ∧ (v.toss = none → y.2 = []) ∧ ∀ t, v.toss = some t → Picked g key s'.desk.shifts v.list t y.2)
    (clr : j ∈ keepers v.list.signers → v.counts.length = 1 → (j, v) ∈ B.cleared) : Follows g key s' B' := by
  have tn : v.toss = none ↔ l = .list v.list := by
    rcases lab with ⟨a, b⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩
    · exact iff_of_true (by rw [b]) a
    all_goals exact iff_of_false b (by rw [a]; nofun)
  refine ⟨fun k a => ?_, fun k l' => ?_, fun k u => ?_, fun k u => ?_, fun k n => ⟨fun u e => ?_, fun o e => ?_⟩, fun l' => ⟨jobs_none F who jobs l', fun z e => ?_⟩,
    fun l' => ⟨?_, fun J e => ?_⟩, fun k u e a b => ?_⟩
  · rw [mem_who who, hm, F.commits]
    rcases lab with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · rw [mem_who who, hc, F.lists]
    refine or_congr_left ?_
    rcases lab with ⟨rfl, b⟩ | ⟨rfl, b, -⟩ | ⟨rfl, b, -⟩
    · refine ⟨fun ⟨x, w⟩ => ⟨w, by rw [b, Label.list.inj x]⟩, fun ⟨w, x⟩ => ⟨by rw [← x], w⟩⟩
    all_goals exact iff_of_false (by simp) fun x => b (by rw [← x.2])
  · rw [mem_who who, hc, F.numbers, or_and_right]
    refine or_congr_left ?_
    rcases lab with ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, -, b⟩
    · exact iff_of_false (by simp) fun x => x.2.1 (by rw [x.1.2, b])
    · exact ⟨fun ⟨x, w⟩ => by cases x; exact ⟨⟨w, rfl⟩, b⟩, fun x => ⟨by rw [x.1.2], x.1.1⟩⟩
    · exact iff_of_false (by simp) fun x => b (x.1.2 ▸ x.2.2)
  · rw [mem_who who, hc, F.releases, or_and_right]
    refine or_congr_left ?_
    rcases lab with ⟨rfl, b⟩ | ⟨rfl, -, b⟩ | ⟨rfl, -, b⟩
    · exact iff_of_false (by simp) fun x => x.2 (by rw [x.1.2, b])
    · exact iff_of_false (by simp) fun x => x.2 (x.1.2 ▸ b)
    · exact ⟨fun ⟨x, w⟩ => by cases x; exact ⟨⟨w, rfl⟩, b⟩, fun x => ⟨by rw [x.1.2], x.1.1⟩⟩
  · rw [last, Option.mem_def] at e
    by_cases z : k = j ∧ n = v.list.coin
    · obtain ⟨rfl, rfl⟩ := z
      obtain rfl : v = u := by simpa using e
      exact ⟨(hc ..).2 (.inl ⟨rfl, rfl⟩), rfl⟩
    · have : B.last k n = some u := by
        by_cases a : k = j
        · subst a; rwa [update_self, update_of_ne fun b => z ⟨rfl, b⟩] at e
        · rwa [update_of_ne a] at e
      exact ((F.last k n).1 u this).imp (fun a => (hc ..).2 (.inr a)) id
  · have := hl k n o e
    rw [last]
    split_ifs at this with z
    · obtain ⟨rfl, rfl⟩ := z; simp [this]
    · rw [← (F.last k n).2 o this]
      by_cases a : k = j
      · subst a; rw [update_self, update_of_ne fun b => z ⟨rfl, b⟩]
      · rw [update_of_ne a]
  · rw [jobs] at e
    by_cases a : l' = l
    · subst a
      obtain rfl : y = z := by simpa using e
      rcases lab with ⟨rfl, b⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Prod.ext job.1 (job.2.1 (by rw [b]))
      all_goals exact ⟨job.1, job.2.2⟩
    · rw [update_of_ne a] at e; exact F.jobs_frame h f l' z e
  · rw [bases, who]
    split_ifs with a
    · rw [tn.1 a]
      by_cases b : l' = v.list
      · subst b; simp
      · rw [update_of_ne b, update_of_ne (by simpa using b)]; exact (F.bases l').1
    · rw [update_of_ne (by
        rcases lab with ⟨-, b⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [(a (by rw [b])).elim, nofun, nofun])]
      exact (F.bases l').1
  · rw [bases] at e
    split_ifs at e with a
    · by_cases b : l' = v.list
      · subst b; obtain rfl : y.1 = J := by simpa using e
        exact job.1
      · rw [update_of_ne b] at e; exact F.bases_frame h f l' J e
    · exact F.bases_frame h f l' J e
  · rw [cl]
    rcases (mem_who who).1 e with ⟨x, rfl⟩ | e
    · obtain rfl : u = v := by rcases lab with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases x; rfl
      exact clr a b
    · exact F.cleared k u e a b

/-- A job in the record is the job of the state. -/
theorem job_same (F : Follows g key s B) {l : Label p} {v : View p} {chals} (lab : Under l v)
    (pk : (v.toss = none → chals = []) ∧ ∀ t, v.toss = some t → Picked g key s.desk.shifts v.list t chals) :
    B.jobs l = none ∨ B.jobs l = some (s.listJob key v.list, chals) := by
  cases e : B.jobs l with
  | none => exact .inl rfl
  | some y =>
    have := (F.jobs l).2 y e
    refine .inr (congrArg some ?_)
    rcases lab with ⟨rfl, b⟩ | ⟨rfl, b, -⟩ | ⟨rfl, b, -⟩
    · rw [pk.1 (by rw [b])]; exact this
    all_goals
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 b
      exact Prod.ext this.1 ((this.2 t ht).unique (pk.2 t ht))
/-- A test changes cleared alone. -/
theorem follows_test (F : Follows g key s B) (j v π r) : Follows g key s (B.after C (.test j v π) r) :=
  { F with cleared := fun k u a b c => .inl (F.cleared k u a b c) }

end LargeTables.Wire.Ends.Always
