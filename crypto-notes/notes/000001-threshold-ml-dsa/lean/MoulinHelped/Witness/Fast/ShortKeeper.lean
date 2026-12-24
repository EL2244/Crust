import MoulinHelped.Witness.Fast.ShortMoves
import MoulinHelped.Witness.Runs.Spec
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem after_mem' (w : World G) (s : State G) (b : Bool) (x : OnlineMove G) (y : x.Reply) (s' : State G)
    (h : (y, s') ∈ (fixed g (State.answer realHooks x s)).support) :
    ((y, w, (s', b)) : (Move.online x : Move G).Reply × World G × (later G g).σ) ∈
      (step Task.plan (at' Task.plan g) (.online x) (w, (s, b))).support :=
  (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨_,
    (PMF.mem_support_map_iff _ _ _).2 ⟨(y, s'), h, rfl⟩, rfl⟩, rfl⟩

theorem path_one {x : Move G} {z : Play G} {r : x.Reply} {y : Play G}
    (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) : Witness.Path Task.plan g z [x] y :=
  .cons x z r y [] y h (.nil y)
theorem path_append {z z' z'' : Play G} {xs ys : List (Move G)} (h : Witness.Path Task.plan g z xs z')
    (h' : Witness.Path Task.plan g z' ys z'') : Witness.Path Task.plan g z (xs ++ ys) z'' := by
  induction h with
  | nil => exact h'
  | cons x z r y xs z' hx _ ih => exact .cons x z r y _ _ hx (ih h')

section Facts
variable (s : State G) (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (x : Vals)
  (r : Broadcast G)
@[simp] theorem briefed_tags : (briefed s c a f k x).tags = s.tags := rfl
@[simp] theorem briefed_recs : (briefed s c a f k x).stored = s.stored := rfl
@[simp] theorem briefed_reports : (briefed s c a f k x).reports = s.reports := rfl
@[simp] theorem briefed_waves : (briefed s c a f k x).sessions = s.sessions := rfl
@[simp] theorem briefed_met : (briefed s c a f k x).attemptsSpent = s.attemptsSpent := rfl
@[simp] theorem briefed_length : (briefed s c a f k x).runs.length = s.runs.length := List.length_set ..
@[simp] theorem briefed_marks : (briefed s c a f k x).fast.marks = ((a.party, a.transcript), formedAt s a f x) :: s.fast.marks := rfl
@[simp] theorem briefed_waits : (briefed s c a f k x).fast.waits.lookup c = some k := by simp [briefed]
theorem briefed_ne {i : ℕ} (h : i ≠ c) : (briefed s c a f k x).runs[i]? = s.runs[i]? := List.getElem?_set_ne (Ne.symm h)
theorem briefed_at (h : c < s.runs.length) :
    (briefed s c a f k x).runs[c]? = some { a with log := (f, { sum := f.shown (formedAt s a f x) }) :: a.log } := by
  simp [briefed, List.getElem?_set_self h]
@[simp] theorem heard_tags : (heard s c a r).tags = s.tags := rfl
@[simp] theorem heard_recs : (heard s c a r).stored = s.stored := rfl
@[simp] theorem heard_reports : (heard s c a r).reports = s.reports := rfl
@[simp] theorem heard_waves : (heard s c a r).sessions = s.sessions := rfl
@[simp] theorem heard_met : (heard s c a r).attemptsSpent = s.attemptsSpent := rfl
@[simp] theorem heard_length : (heard s c a r).runs.length = s.runs.length := List.length_set ..
@[simp] theorem heard_marks : (heard s c a r).fast.marks = s.fast.marks := rfl
theorem heard_ne {i : ℕ} (h : i ≠ c) : (heard s c a r).runs[i]? = s.runs[i]? := List.getElem?_set_ne (Ne.symm h)
end Facts

def dOf (a : OnlineRun G) (msg : Bytes) : Transcript G := (shortRun a [0] msg).transcript
def cancel (s : State G) (j : Party G) (d : Transcript G) : Broadcast G := { sum := -(s.fast.marks.lookup (j, d)).getD 0 }

theorem cancel_holds (s : State G) (c : ℕ) (a : OnlineRun G) (t : Task G) (i : Party G) (live : List ℕ) :
    ∀ k, ownAt t i live k → ((cancel s a.party a.transcript).sum k).2 +
      ((heard s c a (cancel s a.party a.transcript)).last (heardRun a (cancel s a.party a.transcript)) k).2 = 0 := by
  intro k _
  simp only [cancel, State.last, heard_marks, heardRun, List.tail_cons, Pi.neg_apply, Prod.snd_neg]
  exact neg_add_cancel _

theorem keeper_wave (hH : ∀ y, g (Ora.h y) = Chain.full) (w : World G) (b : Bool) (s : State G) (c : ℕ) (a : OnlineRun G)
    (hc : s.runs[c]? = some a) (pool : ReadyBatch) (hk : a.result = some (some pool)) (msg : Bytes) (h0 : pool.image 0 ≠ none)
    (hmet : s.attemptsSpent + 1 ≤ G.maxAttempts) (hkeep : a.party ∈ a.transcript.task.signers) :
    ∃ xs s', Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.tags = s.tags ∧ s'.stored = s.stored ∧
      s'.reports = s.reports ∧ s'.sessions = (pool.key.keyNo, dOf a msg, msg, muOf g pool msg) :: s.sessions ∧
      s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧ s'.runs.length = s.runs.length + 1 ∧ (∀ i, i ≠ c → i < s.runs.length → s'.runs[i]? = s.runs[i]?) ∧
      (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧ (a.party, dOf a msg) ∈ s'.fast.marks.map (·.1) ∧
      ∃ e, s'.runs[s.runs.length]? = some e ∧ e.party = a.party ∧ e.transcript.task = a.transcript.task ∧ (dOf a msg).past <:+ e.transcript.past ∧
        e.log.length = 4 ∧ (a.party, e.transcript) ∈ s'.fast.marks.map (·.1) := by
  have hlt : c < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  set n := s.runs.length with hn
  set mu := muOf g pool msg
  set t := a.transcript.task
  set j := a.party
  have hts : [0] ≠ [] ∧ [0].Pairwise (· < ·) ∧ (∀ τ ∈ [0], pool.image τ ≠ none) ∧
      s.attemptsSpent + (if t.IsSpender j then [0].length else 0) ≤ G.maxAttempts ∧ j ∈ t.signers :=
    ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, by simpa using h0, by split_ifs <;> simp <;> omega, hkeep⟩
  set o := opened g s c a pool [0] msg with ho
  set fW := sentW (G := G) pool.A [0] (pool.on [0])
  set b0 := shortRun a [0] msg
  set s1 := briefed o n b0 fW (afterW t j pool [0] mu) 0 with hs1
  have h1 := brief_open g s c a hc pool hk [0] msg 0 hts
  have ho_len : o.runs.length = n + 1 := by simp [o, opened, List.length_set, n]
  have hon : n < o.runs.length := by omega
  set b1 := { b0 with log := (fW, { sum := fW.shown (formedAt o b0 fW 0) }) :: b0.log }
  have hb1 : s1.runs[n]? = some b1 := briefed_at o n b0 fW _ 0 hon
  set r0 : Broadcast G := {}
  set ch := chOf (pickAt g t.row pool.A mu (tildes pool [0] r0.sum))
  set live := [0].filter (ch · ≠ none)
  set fGv := sentGv t pool.maskedKey ch [0] live r0.sum
  set h2s := heard s1 n b1 r0
  set s2 := briefed h2s n (heardRun b1 r0) fGv (fun r' _ => shortAcc t j ch live r'.sum) 0
  have h2 := onward_gv g s1 n b1 hb1 t j pool [0] mu (briefed_waits ..) r0 0 hH ⟨0, List.mem_singleton_self _, by norm_num⟩
  have hn2 : n < h2s.runs.length := by simp [h2s, s1, ho_len]
  set b2 := { heardRun b1 r0 with log := (fGv, { sum := fGv.shown (formedAt h2s (heardRun b1 r0) fGv 0) }) :: (heardRun b1 r0).log }
  have hb2 : s2.runs[n]? = some b2 := briefed_at h2s n (heardRun b1 r0) fGv _ 0 hn2
  set fAcc := sentAcc t j ch live r0.sum
  set h3s := heard s2 n b2 r0
  set s3 := briefed h3s n (heardRun b2 r0) fAcc (fun r' _ => shortShut t j ch live r0.sum r'.sum) 0
  have h3 := onward_acc g s2 n b2 hb2 t j ch live (briefed_waits ..) r0 0
  have hn3 : n < h3s.runs.length := by simp [h3s, s2, h2s, s1, ho_len]
  set b3 := { heardRun b2 r0 with log := (fAcc, { sum := fAcc.shown (formedAt h3s (heardRun b2 r0) fAcc 0) }) :: (heardRun b2 r0).log }
  have hb3 : s3.runs[n]? = some b3 := briefed_at h3s n (heardRun b2 r0) fAcc _ 0 hn3
  set r3 := cancel s3 b3.party b3.transcript
  have hT := cancel_holds s3 n b3 t j live
  set fShut := sentShut t j ch live r0.sum r3.sum
  set h4s := heard s3 n b3 r3
  set s4 := briefed h4s n (heardRun b3 r3) fShut (fun _ _ => .fail) 0
  have h4 := onward_shut g s3 n b3 hb3 t j ch live r0.sum (briefed_waits ..) r3 0 hT
  have hn4 : n < h4s.runs.length := by simp [h4s, s3, h3s, s2, h2s, s1, ho_len]
  refine ⟨_, s4, path_append g (path_one g (after_mem' g w s b _ _ s1 h1)) (path_append g
    (path_one g (after_mem' g w s1 b _ _ s2 h2)) (path_append g (path_one g (after_mem' g w s2 b _ _ s3 h3))
      (path_one g (after_mem' g w s3 b _ _ s4 h4)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened]
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened]
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened]
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, dOf, b0]; rfl
  · simp only [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, briefed_met, heard_met]; split_ifs <;> simp
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, ho_len]
  · intro i hi hin
    have hin' : i ≠ n := by omega
    rw [briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin', briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin',
      briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin', briefed_ne _ _ _ _ _ _ hin']
    show (s.runs.set c _ ++ [shortRun a [0] msg])[i]? = s.runs[i]?
    rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_set_ne (Ne.symm hi)]
  · intro m hm
    simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, hm]
  · exact List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
  · refine ⟨{ heardRun b3 r3 with log := (fShut, { sum := fShut.shown (formedAt h4s (heardRun b3 r3) fShut 0) }) :: (heardRun b3 r3).log },
      briefed_at h4s n (heardRun b3 r3) fShut _ 0 hn4, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [heardRun, b3, b2, b1, b0, dOf, shortRun]
      exact (List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
    · simp [heardRun, b3, b2, b1, b0, shortRun]
    · exact List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
end MoulinHelped.Fast.Witness
