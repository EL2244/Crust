import Moulin.Clock
import Moulin.Hidden
import Moulin.Wiped
import Moulin.Wire
import Moulin.Hits
import Moulin.Heard
import Moulin.Refuses
/-! Controls: families fit and can start a batch, a session is borne by gap holders and not by fewer, the premise on windows can hold and can fail, the true bytes of a share win, and a store that keeps a secret is not wiped. -/
namespace Threshold.Moulin
open Classical
/-- Two of three with the overlap 2, with no or with one corrupt party; three of four; 17 of 25 with three overlaps. -/
def W3 (bad : List Nat) : Num → Com := fun _ => ⟨2, 1, 3, 2, bad⟩
theorem fit_none (d : Num) : (W3 [] d).Fit := by unfold Com.Fit W3; decide
theorem fit_one (d : Num) : (W3 [0] d).Fit := by unfold Com.Fit W3; decide
def W4 (b : Nat) : Num → Com := fun _ => ⟨3, 1, 4, b, [0]⟩
theorem fit_four (d : Num) : (W4 2 d).Fit ∧ (W4 3 d).Fit ∧ ¬ (W4 1 d).Fit ∧ ¬ (W4 4 d).Fit ∧ (W4 2 d).gap 4 = 2 ∧ (W4 3 d).gap 4 = 4 := by
  unfold Com.Fit W4; decide
theorem fit_large : ∀ b ∈ [9, 13, 17], let c : Com := ⟨17, 8, 25, b, List.range 8⟩; c.Fit ∧ c.gap 25 = b ∧ c.gap 17 = 17 := by
  unfold Com.Fit; decide
/-- Two parties act in second processes, one window apart or less. -/
theorem calm_apart : Calm (W3 []) ⟨1, 5⟩ { acts := [((0, 1), 0), ((0, 2), 5)] } := by
  intro d u
  have e : List.range (W3 [] d).N = [0, 1, 2] := rfl
  rw [e]
  simp only [List.filter]
  split <;> split <;> split <;> simp_all [W3] <;> omega
theorem not_calm_of {bad : List Nat} {t : Time} {a b : Nat} (h : a < b ∧ b < 3)
    (k : ∀ i, i = a ∨ i = b → i ∈ bad ∨ ∃ v, 0 ≤ v ∧ v < 0 + max 1 5 ∧ (((0 : Num), i), v) ∈ t.acts) : ¬ Calm (W3 bad) ⟨1, 5⟩ t := fun c => by
  have n : [a, b].Nodup := by simp; omega
  refine Nat.not_le.2 (c 0 0) (n.length_le_of_subset fun i m => ?_)
  have m : i = a ∨ i = b := by simpa using m
  exact List.mem_filter.2 ⟨List.mem_range.2 (show i < 3 by omega), decide_eq_true (k i m)⟩
theorem not_calm : ¬ Calm (W3 []) ⟨1, 5⟩ { acts := [((0, 1), 0), ((0, 2), 4)] } := not_calm_of (a := 1) (b := 2) (by decide) fun _ m => by
  rcases m with rfl | rfl
  · exact .inr ⟨0, by decide, by decide, by simp⟩
  · exact .inr ⟨4, by decide, by decide, by simp⟩
/-- With one corrupt party, the windows are calm until one honest party acts in a second process. -/
theorem calm_one : Calm (W3 [0]) ⟨1, 5⟩ {} := by
  intro d u
  have e : List.range (W3 [0] d).N = [0, 1, 2] := rfl
  rw [e]
  simp [W3]
theorem not_calm_one : ¬ Calm (W3 [0]) ⟨1, 5⟩ { acts := [((0, 2), 3)] } := not_calm_of (a := 0) (b := 2) (by decide) fun _ m => by
  rcases m with rfl | rfl
  · exact .inl List.mem_cons_self
  · exact .inr ⟨3, by decide, by decide, by simp⟩
/-- A batch of all four is taken at each place with three or four holders, and refused with two. -/
def task4 (w : Nat) : Bytes := List.replicate 64 0 ++ [32, 1, w, 4, 0, 1, 2, 3]
theorem task_taken (x : Spec.File) (me : Fin 4) {w : Nat} (h : w = 3 ∨ w = 4) :
    (Spec.taskOf .batch me 0 0 (W4 2 0) (W4 2 0) (some x) (task4 w) 0).isSome := by
  simp only [Spec.taskOf, Option.bind_some]
  rw [if_pos (by unfold Spec.SetOk W4; rcases h with rfl | rfl <;> revert me <;> decide +kernel)]; rfl
theorem task_refused (x : Spec.File) (me : Nat) : Spec.taskOf .batch me 0 0 (W4 2 0) (W4 2 0) (some x) (task4 2) 0 = none := by
  simp only [Spec.taskOf, Option.bind_some, W4]
  exact if_neg fun c => absurd c.2.2.2.2.2.2.1 (by decide +kernel)
/-- Among four holders with the overlap 2, two carry a batch and one does not; with the overlap 3, three do not. -/
theorem supports_gap : Supports (W4 2) (true, 0, 0, task4 4) [(0, 1), (0, 2)] ∧ ¬ Supports (W4 2) (true, 0, 0, task4 4) [(0, 2)] ∧
    ¬ Supports (W4 3) (true, 0, 0, task4 4) [(0, 1), (0, 2), (0, 3)] := by
  have e : holders (task4 4) = [0, 1, 2, 3] := by decide +kernel
  simp [Supports, e, W4, Com.gap, Com.least]
/-- Party 0 is corrupt, and two processes of party 1 have taken different requests: this breaks the batch at the overlap 2 only. -/
def held (i : Nat) (l : List Nat) : Proc Unit :=
  let c : List Call := ⟨.first, 0, [], [], []⟩ :: l.map fun n => ⟨.begin, 0, [n], [], []⟩
  ⟨(0, i), ⟨.batch, 0, task4 4, [], []⟩, c, c, ()⟩
def copied : World Unit := { start Unit with procs := [held 1 [0], held 1 [1], held 2 [], held 3 []] }
theorem noGood_at_gap : copied.NoGood (W4 2) ∧ ¬ copied.NoGood (W4 3) := by
  have e : holders (task4 4) = [0, 1, 2, 3] ∧ setOf (task4 4) = [0, 1, 2, 3] := by decide +kernel
  have z : ∀ i l, (held i l).In (W4 2) (0, i) (true, 0, 0, task4 4) [] := fun i l => ⟨rfl, rfl, _, rfl, List.take_nil⟩
  refine ⟨⟨(true, 0, 0, task4 4), [], [(0, 0), (0, 1)], by simp only [Supports, if_true, e.1]; decide, fun p m h => ?_, fun p m h => ?_⟩, fun h => ?_⟩
  · simp only [places, if_true, e.2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact absurd List.mem_cons_self h.2
    · exact ⟨_, by simp [copied], z 1 [0]⟩
    · exact ⟨_, by simp [copied], z 2 []⟩
    · exact ⟨_, by simp [copied], z 3 []⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact absurd List.mem_cons_self h.2
    · exact ⟨_, by simp [copied], _, by simp [copied], z 1 [0], z 1 [1], rfl, by simp [held], by simp [held]⟩
  · obtain ⟨d, L, n, q, k⟩ := hits (W4 3) copied (fun d => (fit_four d).2.1) (by simp [copied, held]) h
    have one : ∀ P ∈ copied.procs, ∀ P' ∈ copied.procs, P.who = P'.who → P.calls ≠ P'.calls → P.who.2 = 1 := by simp [copied, held]
    refine absurd (Nat.le_trans q (n.length_le_of_subset (l₂ := [0, 1]) fun i m => ?_)) (show ¬ 3 ≤ 2 by decide)
    by_cases c : i = 0
    · simp [c]
    · obtain ⟨P, p, P', p', a, a', -, y⟩ := (k i m).2 ⟨(k i m).1, by simpa [W4] using c⟩
      have := one P p P' p' (a.trans a'.symm) y
      rw [a] at this
      simp [show i = 1 from this]
/-- Steps 0 and 3 of a phase and replies without an answer do not count; other calls do. -/
theorem counts (a : Bool) : ¬ Call.Counts ⟨.phase, 0, [5, 0], [], []⟩ a ∧ ¬ Call.Counts ⟨.phase, 0, [5, 3], [], []⟩ a ∧
    ¬ Call.Counts ⟨.phase, 0, [5, 1], [], []⟩ false ∧ Call.Counts ⟨.phase, 0, [5, 2], [], []⟩ true ∧ Call.Counts ⟨.free, 0, [5, 0], [], []⟩ a := by
  simp [Call.Counts]
/-- Two of four with party 0 corrupt: a message is signed with one approval and one assistant, and not without the assistant. -/
def W2 : Num → Com := fun _ => ⟨2, 1, 4, 2, [0]⟩
def wS (l : List Nat) : World Unit := { start Unit with begun := l.map fun i => ((0, i), [0, 1], [7], [9]) }
theorem signed_yes : (wS [1, 2]).Signed W2 [7] [9] := ⟨0, [0, 1], [0, 1, 2], by unfold Quorum W2 Com.least; decide, fun i m h => by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by simpa using m
  rcases this with rfl | rfl | rfl
  · exact absurd List.mem_cons_self h.2
  · simp [wS]
  · simp [wS]⟩
theorem signed_no : ¬ (wS [1]).Signed W2 [7] [9] := fun h => by
  obtain ⟨d, A, H, n, a, -, c⟩ := (needs_honest W2 (wS [1]) (fun d => by unfold Com.Fit W2; decide)).1 _ _ h
  have : H.length ≤ [1].length := n.length_le_of_subset fun i m => by have := (c i m).2; simp [wS] at this; simp [this.1.2]
  simp [W2] at a this; omega
/-- An answer to a show on a claim of an honest party wins. -/
def inpS : Octets := List.replicate 65 0 ++ [3] ++ List.replicate 65 0 ++ [1]
theorem exposed_yes (w : World Unit) (h : ¬ w.NoGood W2) : exposed W2 w ((0, 2), inpS, 0) (.seen [.reply [5] []]) :=
  .inr ⟨h, .inl ⟨by decide +kernel, by unfold Honest W2; decide +kernel, _, rfl, .inl ⟨([5], []), by simp [replies], by simp⟩⟩⟩
/-- InRange on a true head is Fit without the clause on bad. -/
theorem inRange_head (W : Num → Com) (d : Num) (rest : Bytes) : InRange (head W d ++ rest) 0 ↔
    (1 ≤ (W d).f ∧ (W d).f < (W d).T ∧ (W d).least ≤ (W d).N ∧ (W d).N ≤ 128 ∧ (W d).f < (W d).b ∧ (W d).b ≤ (W d).least) := by
  have e : head W d ++ rest = (d.val / 256 ^ 0 % 256) :: (d.val / 256 ^ 1 % 256) :: (d.val / 256 ^ 2 % 256) :: (d.val / 256 ^ 3 % 256) ::
    (d.val / 256 ^ 4 % 256) :: (d.val / 256 ^ 5 % 256) :: (d.val / 256 ^ 6 % 256) :: (d.val / 256 ^ 7 % 256) :: (W d).T :: (192 + (W d).f) ::
    (W d).N :: (W d).b :: rest := rfl
  rw [e]
  simp only [InRange, Com.least, List.getD_cons_succ, List.getD_cons_zero, Nat.zero_add]
  omega
theorem found_share {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (l : List (Past σ)) (h : ¬ w.NoGood W) (o : Guess) {z}
    (e : (w.files.filter (·.1 = o.1))[o.2.1]? = some z) {x pk} (hx : x ∈ l) (c : x.P.who.1 = o.1.1) (r : x.Reports m (nameIn z) pk)
    (s : o.2.2.nat = z.2.2.take 8064) : found m W (w, l) o := .inr ⟨h, z, e, ⟨x, hx, c, pk, r⟩, .inl s⟩
/-- Without a report, nothing is found. -/
theorem found_needs {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (h : w.flag = false) (o : Guess) : ¬ found m W (w, []) o :=
  fun f => f.elim (fun a => by rw [show w.flag = true from a] at h; cases h) fun ⟨_, _, _, ⟨_, hx, _⟩, _⟩ => nomatch hx
theorem not_wiped : ¬ Wiped ([6], [1]) := fun h => absurd (h.2.2 (.inr (.inr rfl)) 0 (by decide) (by decide)) (by decide)
end Threshold.Moulin
