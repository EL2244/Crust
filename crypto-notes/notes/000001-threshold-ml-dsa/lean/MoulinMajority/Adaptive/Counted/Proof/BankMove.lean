import MoulinMajority.Adaptive.Counted.Proof.BankLate
import MoulinMajority.Adaptive.Counted.Proof.BankDeep
/-! # A move raises the credit by a fixed amount at most -/
noncomputable section
namespace MoulinMajority.Adaptive.Code
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α : Type} (P H S L R U : ℕ) (F : Finset (Party G))

/-- The credit of a run before the commit point. -/
def runCredit (a : PrepRun G) : ℕ := (if a.transcript.past = [] then 256 * S else 0) + (if a.party ∈ F then 0 else S) + L
/-- The credit of the state before the commit point, beside the patches. -/
def earlyCredit (w : World G) : ℕ := (R - w.runs.length) * (257 * S + L) + (w.runs.map (runCredit S L F)).sum +
  (w.tables.map fun y => (seats y.1.1).countP (· ∉ F) * S).sum
/-- The credit of a run of party j after the commit point. -/
def lateCredit (j : Party G) : ℕ := left F (G.committee j) * H + if j ∈ F then 0 else S
theorem credit_eq (n : ℕ) (z : Stand G) : credit P H S L R U n z = banked U z.fallen z.w * P + earlyCredit S L R z.fallen z.w +
    ((z.s.runs.map (·.party)).map (lateCredit H S z.fallen)).sum + (n - z.s.stored.countP (·.1 ∈ z.fallen)) * S + z.opened.length * L := by
  rw [List.map_map]; rfl
theorem sum_set (f : α → ℕ) {l : List α} {c : ℕ} {a : α} (h : l[c]? = some a) (b : α) : ((l.set c b).map f).sum + f a = (l.map f).sum + f b := by
  induction l generalizing c with
  | nil => cases h
  | cons x l ih =>
    cases c with
    | zero => cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ c => have := ih h; simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega
theorem count_grows {p q : α → Bool} {l l' : List α} (h : ∀ (c : ℕ) a, l[c]? = some a → p a → ∃ b, l'[c]? = some b ∧ q b) :
    l.countP p ≤ l'.countP q := by
  induction l generalizing l' with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    cases l' with
    | nil => exact (List.countP_eq_zero.2 fun b m g => by obtain ⟨c, e⟩ := List.getElem?_of_mem m; simpa using h c b e g).le
    | cons b l' => have := ih fun c => h (c + 1); have := h 0 a rfl; grind
theorem count_apart {p q r : α → Bool} {l : List α} (h : ∀ a, (p a ∨ q a → r a) ∧ ¬ (p a ∧ q a)) : l.countP p + l.countP q ≤ l.countP r := by
  induction l with
  | nil => rfl
  | cons a l ih => have := h a; grind
theorem cashed_le (w : World G) : 16 * cashed w ≤ runMoves w ∧ w.runs.length ≤ runMoves w := by
  rw [cashed, runMoves]
  induction w.runs with
  | nil => simp
  | cons a l ih => grind
variable [Fair G]
/-- At its first commit a session cashes two runs for each fall that its committee may still bear. -/
theorem banked_step {z z' : Stand G} (h : z.Tidy) (s : z.Steps z') (hU : cashed z'.w ≤ U) : banked U z.fallen z'.w ≤ banked U z.fallen z.w := by
  have old : cashed z.w ≤ z'.w.runs.countP fun a => 16 ≤ a.transcript.past.length ∧ a.transcript.sid ∈ z.w.committed.map (some ·.1) :=
    count_grows fun c a e g => by
      obtain ⟨b, e', -, task, more, -⟩ := (h.grows s).runs c a e
      obtain ⟨long, mem⟩ := of_decide_eq_true g
      exact ⟨b, e', decide_eq_true ⟨long.trans more.length_le,
        Fallen.sid_of_suffix task more (List.ne_nil_of_length_pos (by omega)) ▸ mem⟩⟩
  rcases h.first s with same | ⟨c, a, κ, I, v, hc, -, kept, hI, new, more, -⟩
  · have : cashed z.w ≤ cashed z'.w := by rw [← same] at old; exact old
    rw [banked, banked, same]; omega
  have cash : _ + z'.w.runs.countP (fun b => 16 ≤ b.transcript.past.length ∧ b.transcript.sid = a.transcript.sid) ≤ cashed z'.w :=
    (Nat.add_le_add_right old _).trans (count_apart fun b => by
      have : some I ∉ z.w.committed.map (some ·.1) := by simpa using fun x m => by simpa using List.lookup_eq_none_iff.1 new (I, x) m
      simp only [more, hI, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton, decide_eq_true_eq]; grind)
  have task : I.1 = a.transcript.task := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hI; rfl
  rw [banked, banked, more, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, task]
  split_ifs with plain
  swap; · omega
  have tidy := (h.step s).tidy
  rw [show z'.fallen = z.fallen from congrArg List.toFinset s.1] at tidy
  have ok := Fair.ok (G := G)
  let _ := Bad.of z.fallen
  have long := tidy.long ⟨ok.1, fun ρ => ⟨(ok.2 ρ).1, by rw [corrupt_of]; exact h.bears ρ, (ok.2 ρ).2.2⟩⟩ (List.mem_of_getElem? hc) kept plain
  have fit := (tidy.runs c a hc).task.1
  have := task_f fit
  have := card_sdiff_add_card_inter a.transcript.task.parties z.fallen
  have := card_le_card (inter_subset_inter fit.1 (Subset.refl z.fallen))
  rw [corrupt_of] at long
  unfold left Task.f at *; omega
theorem seats_le {t : Task G} (h : t.Ok) : (seats t).length ≤ 256 := by
  have := card_old h; have := card_new t
  simp only [seats, Task.partyList, Task.receiverList, List.length_append, length_sort]; omega
theorem early_step [Bad] {w w' : World G} {N : ℕ} (hw : w.TidyF Task.plan) (s : w.StepF Task.plan w') (h : w.runs.length < N) :
    earlyCredit S L (min N G.maxRuns) F w' ≤ earlyCredit S L (min N G.maxRuns) F w ∧ w'.tags.length ≤ w.tags.length + 1 ∧
      runMoves w' ≤ runMoves w + 1 := by
  have quiet {c} {a : PrepRun G} (ha : w.runs[c]? = some a) : let w' : World G := { w with runs := w.runs.set c { a with wait := none } }
      earlyCredit S L (min N G.maxRuns) F w' ≤ earlyCredit S L (min N G.maxRuns) F w ∧ w'.tags.length ≤ w.tags.length + 1 ∧
        runMoves w' ≤ runMoves w + 1 :=
    ⟨by simp only [earlyCredit, List.length_set, Stored.map_set (f := runCredit S L F) (b := { a with wait := none }) ha rfl, le_rfl],
      Nat.le_succ _, (congrArg List.sum (Stored.map_set (f := fun b : PrepRun G => b.transcript.past.length + 1)
        (b := { a with wait := none }) ha rfl)).trans_le (Nat.le_succ _)⟩
  cases s with
  | same => exact ⟨le_rfl, Nat.le_succ _, Nat.le_succ _⟩
  | quiet ha => exact quiet ha
  | @begun j t _ _ hn =>
    refine ⟨?_, Nat.le_succ _, by simp [World.begun, runMoves]⟩
    have e : min N G.maxRuns - w.runs.length = min N G.maxRuns - (w.runs.length + 1) + 1 := by omega
    simp only [earlyCredit, World.begun, List.length_append, List.length_singleton, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, runCredit, e, add_mul, if_true]
    split_ifs <;> omega
  | @reply μ c r p _ =>
    rcases Fallen.reply_cases hw μ c r p with e | ⟨a, ha, e⟩ | ⟨a, q, W, v, I, T, d1, d2, d3, hI, d4, -, e⟩ <;> rw [e]
    · exact ⟨le_rfl, Nat.le_succ _, Nat.le_succ _⟩
    · exact quiet ha
    obtain ⟨s1, s2, s3, -⟩ := settle_form μ (W := W) (c := c) (b := Adaptive.heard a r p v) q
    obtain ⟨f1, f2, -⟩ := finish_fields W (Adaptive.heard a r p v) q
    have f := hw.runs c a T.get
    have runs := sum_set (runCredit S L F) T.get (finish W (Adaptive.heard a r p v) q)
    rw [runCredit, runCredit, f1, f2, if_neg (show ¬ (Adaptive.heard a r p v).transcript.past = [] from List.cons_ne_nil _ _)] at runs
    have tabs : (W.tables.map fun y => (seats y.1.1).countP (· ∉ F) * S).sum ≤
        (w.tables.map fun y => (seats y.1.1).countP (· ∉ F) * S).sum + if a.transcript.past = [] then 256 * S else 0 := by
      rcases d4 with ⟨e, -⟩ | ⟨hn, U, e⟩ <;> rw [e]
      · exact Nat.le_add_right ..
      have nil : a.transcript.past = [] := by
        by_contra hp
        obtain ⟨J, e0, hl⟩ := World.index_isSome_iff.1 (f.mate hp).2
        rw [Transcript.rid_cons hp] at hI
        cases e0.symm.trans hI
        rw [hn] at hl; cases hl
      have task : I.1 = a.transcript.task := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hI; rfl
      rw [if_pos nil, List.map_cons, List.sum_cons, add_comm]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (List.countP_le_length.trans (seats_le (task ▸ f.task.1)))) _
    refine ⟨?_, ?_, ?_⟩
    · rw [earlyCredit, earlyCredit, s1, s2, List.length_set, d1]
      change _ + (_ + (if a.party ∈ F then 0 else S) + _) = _ + (_ + (if a.party ∈ F then 0 else S) + _) at runs
      omega
    · rw [s3, d2, List.length_append, add_comm]
      refine Nat.add_le_add_left ?_ _
      cases q <;> simp only [addedTags, List.length_nil, Nat.zero_le]
      split_ifs; exacts [le_rfl, Nat.zero_le _]
    · have := sum_set (·.transcript.past.length + 1) T.get (finish W (Adaptive.heard a r p v) q)
      rw [f2, show (Adaptive.heard a r p v).transcript.past.length = a.transcript.past.length + 1 from rfl] at this
      rw [runMoves, runMoves, s1, d1]; omega
theorem bank_move (N n : ℕ) (z : Stand G) (h : z.Tidy) (few : Few n z) (lt : runMoves z.w < N) (x : Move G) :
    let φ := credit P H S L (min N G.maxRuns) (min (N / 16) G.maxRuns)
    Leaves (fun y => y.2.Tidy ∧ Few (n + 4) y.2 ∧ runMoves y.2.w ≤ runMoves z.w + 1 ∧ φ (n + 4) y.2 ≤ φ n z + (63 * H + 5 * S + L))
      (Stored.answer (.move x) z) := by
  refine ((z.move_steps _ _ x).leaves.and (Stored.grows_move x z)).mono fun y ⟨s, o, l, hl, g1, g2, g3⟩ => ?_
  obtain ⟨e1, e2, e3⟩ := @early_step G S L z.fallen _ (Bad.of z.fallen) _ _ _ h.tidy s.2 ((cashed_le _).2.trans_lt lt)
  refine ⟨h.step s, ⟨by have := few.1; omega, by have := few.2; omega⟩, e3, ?_⟩
  have := Nat.mul_le_mul_right L o
  have := Nat.mul_le_mul_right P (banked_step (min (N / 16) G.maxRuns) h s (le_min (by have := (cashed_le y.2.w).1; omega)
    (List.countP_le_length.trans (letI := Bad.of y.2.fallen; (h.step s).tidy.count.1))))
  have := Nat.mul_le_mul_right S (show n + 4 - y.2.s.stored.countP (·.1 ∈ z.fallen) ≤ n - z.s.stored.countP (·.1 ∈ z.fallen) + 4 by
    have := g2.sublist.countP_le (p := fun b => b.1 ∈ z.fallen); omega)
  have : (l.map (lateCredit H S z.fallen)).sum ≤ 63 * H + S := by
    match l, hl with
    | [], _ => exact Nat.zero_le _
    | [j], _ =>
      rw [List.map_singleton, List.sum_singleton]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (f_le ⟨j, by simp [Setup.members]⟩))) (by split_ifs; exacts [Nat.zero_le _, le_rfl])
  rw [credit_eq, credit_eq, show y.2.fallen = z.fallen from congrArg List.toFinset s.1, g1, List.map_append, List.sum_append]
  simp only [add_mul, one_mul] at *
  omega
end MoulinMajority.Adaptive.Code
