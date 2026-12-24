import MoulinHelped.Adaptive.Counted.Proof.BankLate
import MoulinHelped.Adaptive.Counted.Proof.BankDeep
/-! # A move raises the credit by a fixed amount at most -/
noncomputable section
namespace MoulinHelped.Adaptive.Code
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α : Type} (P H S K Q T R U : ℕ) (F : Finset (Party G))

/-- The credit of a run before the commit point. -/
def runCredit (a : PrepRun G) : ℕ := if a.party ∈ F then 0 else S
/-- The credit of the state before the commit point, beside the patches. -/
def earlyCredit (w : World G) : ℕ := (R - heardRuns w) * (256 * S + T) + (w.runs.map (runCredit S F)).sum +
  (w.tables.map fun y => (seats y.1.1).countP (· ∉ F) * S).sum
/-- The credit of a run of party j after the commit point. -/
def lateCredit (j : Party G) : ℕ := left F (G.committee j) * H + if j ∈ F then 0 else S
/-- The credit of the streams for the pads on d. -/
def linkCredit (m : Stored.Side G) (d : Transcript G) : ℕ := left F d.task.committee * (S + K) + if Awaits F m d then Q else 0
theorem left_le (ρ : ℕ) : left F ρ ≤ 63 := (Nat.sub_le ..).trans (min_le_left ..)
theorem credit_eq (n : ℕ) (z : Stand G) (m) : credit P H S K Q T R U n z m = banked U z.fallen z.w * P + earlyCredit S T R z.fallen z.w +
    ((z.s.runs.map (·.party)).map (lateCredit H S z.fallen)).sum + (n - z.s.stored.countP (·.1 ∈ z.fallen)) * S +
    ((z.links.map (·.1)).map (linkCredit S K Q z.fallen m)).sum + z.s.fast.marks.countP (·.1.1 ∉ z.fallen) * S := by
  rw [List.map_map, List.map_map]; rfl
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
theorem cashed_le (w : World G) : 16 * cashed w ≤ runMoves w ∧ 2 * heardRuns w ≤ runMoves w := by
  rw [cashed, runMoves, heardRuns]
  induction w.runs with
  | nil => simp
  | cons a l ih => have := List.length_pos_iff (l := a.transcript.past); grind
/-- A move that draws adds streams. -/
theorem draws_adds {z : Stand G} {x : Move G} (h : z.Draws x) (m : Stored.Side G) :
    Leaves (fun y => z.w.tables.length < y.2.1.w.tables.length) (Stored.answer (.move x) (z, m)) := by
  let _ := Bad.of z.fallen
  obtain _ | ⟨c, r, p⟩ | _ | _ | _ := x <;> try exact h.elim
  obtain ⟨⟨q, hq⟩, new⟩ := h
  refine .map _ (.map _ ((sure_host _ (.reply c r (z.names c p)) (z.w, z.s)).leaves.mono fun y ⟨μ, e⟩ => ?_))
  obtain ⟨a, ha⟩ : ∃ a, z.w.runs[c]? = some a := by cases e : z.w.runs[c]? <;> simp [World.hears, e] at hq ⊢
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 ((Transcript.rid_isSome (d := ⟨a.transcript.task, r :: a.transcript.past⟩)).2 (List.cons_ne_nil _ _))
  simp only [Stored.session, ha, Option.bind_some, hI, Option.getD_some] at new
  obtain ⟨-, T, t⟩ := (drawn_form μ (w := z.w) _ I hI).2.2.2.resolve_left fun g => new g.2
  have := congrArg (·.2.tables.length) ((answer_reply_id μ ha hq).symm.trans e)
  simp only [(settle_form μ q).2.1, t, List.length_cons] at this
  exact this ▸ Nat.lt_succ_self _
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
  have hG : G.Ok := ⟨ok.1, fun ρ => ⟨(ok.2 ρ).1, by rw [corrupt_of]; exact h.bears ρ, (ok.2 ρ).2.2⟩⟩
  have long := tidy.long hG (List.mem_of_getElem? hc) kept plain
  have fit := (tidy.runs c a hc).task.1
  have := f_bounds hG fit plain
  have := card_sdiff_add_card_inter a.transcript.task.parties z.fallen
  have := card_le_card (inter_subset_inter fit.1 (Subset.refl z.fallen))
  rw [corrupt_of] at long
  unfold left Task.f at *; omega
theorem seats_le {t : Task G} (h : t.Ok) : (seats t).length ≤ 256 := by
  have := card_old h; have := card_new t
  simp only [seats, Task.partyList, Task.receiverList, List.length_append, length_sort]; omega
theorem early_step [Bad] {w w' : World G} (hw : w.TidyF Task.plan) (s : w.StepF Task.plan w') : w'.tags.length ≤ w.tags.length + 1 ∧
    runMoves w' ≤ runMoves w + 1 ∧ (heardRuns w' ≤ R →
      earlyCredit S T R F w' + (if w.tables.length < w'.tables.length then T else 0) ≤ earlyCredit S T R F w + S) := by
  have count (w : World G) : heardRuns w = (w.runs.map fun a => if a.transcript.past = [] then 0 else 1).sum := by
    unfold heardRuns; induction w.runs <;> grind
  have quiet {c} {a : PrepRun G} (ha : w.runs[c]? = some a) : let w' : World G := { w with runs := w.runs.set c { a with wait := none } }
      w'.tags.length ≤ w.tags.length + 1 ∧ runMoves w' ≤ runMoves w + 1 ∧ (heardRuns w' ≤ R →
        earlyCredit S T R F w' + (if w.tables.length < w'.tables.length then T else 0) ≤ earlyCredit S T R F w + S) := by
    have same {γ : Type} (f : PrepRun G → γ) := Stored.map_set (f := f) (b := { a with wait := none }) ha
    exact ⟨Nat.le_succ _, (congrArg List.sum (same _ rfl)).trans_le (Nat.le_succ _), fun _ => by
      simp only [earlyCredit, count, same (runCredit S F) rfl, same (fun a => if a.transcript.past = [] then 0 else 1) rfl]; simp⟩
  cases s with
  | same => simp
  | quiet ha => exact quiet ha
  | @begun j t _ _ hn => simp [World.begun, runMoves, earlyCredit, heardRuns, runCredit]; split_ifs <;> omega
  | @reply μ c r p _ =>
    rcases Fallen.reply_cases hw μ c r p with e | ⟨a, ha, e⟩ | ⟨a, q, W, v, I, took, d1, d2, d3, hI, d4, -, e⟩ <;> rw [e]
    · simp
    · exact quiet ha
    obtain ⟨s1, s2, s3, -⟩ := settle_form μ (W := W) (c := c) (b := Adaptive.heard a r p v) q
    obtain ⟨f1, f2, -⟩ := finish_fields W (Adaptive.heard a r p v) q
    have f := hw.runs c a took.get
    have runs := sum_set (runCredit S F) took.get (finish W (Adaptive.heard a r p v) q)
    have heard := sum_set (fun a => if a.transcript.past = [] then 0 else 1) took.get (finish W (Adaptive.heard a r p v) q)
    rw [runCredit, runCredit, f1] at runs
    rw [f2, if_neg (show ¬ (Adaptive.heard a r p v).transcript.past = [] from List.cons_ne_nil _ _), ← count] at heard
    have tabs : (W.tables.map fun y => (seats y.1.1).countP (· ∉ F) * S).sum + (if w.tables.length < W.tables.length then T else 0) ≤
        (w.tables.map fun y => (seats y.1.1).countP (· ∉ F) * S).sum + if a.transcript.past = [] then 256 * S + T else 0 := by
      rcases d4 with ⟨e, -⟩ | ⟨hn, U, e⟩ <;> rw [e]
      · simp
      have nil : a.transcript.past = [] := by
        by_contra hp
        obtain ⟨J, e0, hl⟩ := World.index_isSome_iff.1 (f.mate hp).2
        rw [Transcript.rid_cons hp] at hI
        cases e0.symm.trans hI
        rw [hn] at hl; cases hl
      have task : I.1 = a.transcript.task := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hI; rfl
      have := Nat.mul_le_mul_right S ((List.countP_le_length (p := (· ∉ F))).trans (seats_le (t := I.1) (task ▸ f.task.1)))
      rw [if_pos nil, List.map_cons, List.sum_cons]
      dsimp only; split_ifs <;> omega
    refine ⟨?_, ?_, fun le => ?_⟩
    · rw [s3, d2, List.length_append, add_comm]
      refine Nat.add_le_add_left ?_ _
      cases q <;> simp only [addedTags, List.length_nil, Nat.zero_le]
      split_ifs; exacts [le_rfl, Nat.zero_le _]
    · have := sum_set (·.transcript.past.length + 1) took.get (finish W (Adaptive.heard a r p v) q)
      rw [f2, show (Adaptive.heard a r p v).transcript.past.length = a.transcript.past.length + 1 from rfl] at this
      rw [runMoves, runMoves, s1, d1]; omega
    · change _ + (if a.party ∈ F then 0 else S) = _ + (if a.party ∈ F then 0 else S) at runs
      rw [count, s1, d1] at le
      rw [earlyCredit, earlyCredit, count, s1, s2, d1]
      generalize List.sum (List.map (fun a : PrepRun G => if a.transcript.past = [] then 0 else 1) _) = x at *
      by_cases nil : a.transcript.past = [] <;> simp only [nil, if_true, if_false] at heard tabs
      · rw [show R - heardRuns w = R - x + 1 by omega, add_one_mul]; omega
      · rw [show x = heardRuns w by omega]; omega
theorem bank_move (N n : ℕ) (z : Stand G) (m : Stored.Side G) (h : z.Tidy) (few : Few n z) (named : Named z m) (lt : runMoves z.w < N)
    (x : Move G) : let φ := credit P H S K Q T (min (N / 2) G.maxRuns) (min (N / 16) G.maxRuns)
    Leaves (fun y : _ × Stand G × Stored.Side G => (y.2.1.Tidy ∧ Few (n + 4) y.2.1 ∧ Named y.2.1 y.2.2) ∧ runMoves y.2.1.w ≤ runMoves z.w + 1 ∧
      φ (n + 4) y.2.1 y.2.2 + (if z.Draws x then T else 0) ≤ φ n z m + (63 * H + 7 * S + if InFour x then 63 * (S + K) + Q else 0))
      (Stored.answer (.move x) (z, m)) := by
  have drew : Leaves (fun y => z.Draws x → z.w.tables.length < y.2.1.w.tables.length) (Stored.answer (.move x) (z, m)) :=
    if e : z.Draws x then (draws_adds e m).mono fun _ g _ => g else .of_forall (fun _ g => absurd g e) _
  refine ((Stored.grows_move x z m).and drew).mono fun y ⟨⟨s, slow, ⟨⟨u, hu, e, t⟩, said⟩, l, hl, g⟩, drew⟩ => ?_
  have long := g.length
  obtain ⟨g1, g2, g3, v, hv, e'⟩ := g
  obtain ⟨e2, e3, e1⟩ := @early_step G S T (min (N / 2) G.maxRuns) z.fallen _ (Bad.of z.fallen) _ _ h.tidy s.2
  have cap := (letI := Bad.of y.2.1.fallen; (h.step s).tidy.count.1)
  have few' := cashed_le y.2.1.w
  replace e1 := (Nat.add_le_add_left (show (if z.Draws x then T else 0) ≤ _ by grind) _).trans
    (e1 (le_min (by omega) (List.countP_le_length.trans cap)))
  obtain ⟨f1, f2, f3, f4, f5⟩ := few
  dsimp only at e t said
  have new : ((z.links ++ u).map (·.1)).Nodup ∧
      ((u.map (·.1)).map (linkCredit S K Q z.fallen y.2.2)).sum ≤ if InFour x then 63 * (S + K) + Q else 0 := by
    match u, hu, t with
    | [], _, _ => exact ⟨by simpa using f5, Nat.zero_le _⟩
    | [d], _, t =>
      refine ⟨by rw [List.map_append]; exact List.nodup_append_comm.1 (List.nodup_cons.2 ⟨t d (.head _), f5⟩), ?_⟩
      rw [if_pos (by_contra fun q => by simp [slow q] at e)]
      exact (add_zero _).trans_le (Nat.add_le_add (Nat.mul_le_mul_right _ (left_le ..)) (by split_ifs; exacts [le_rfl, Nat.zero_le _]))
  have old : ((z.links.map (·.1)).map (linkCredit S K Q z.fallen y.2.2)).sum ≤ ((z.links.map (·.1)).map (linkCredit S K Q z.fallen m)).sum :=
    List.sum_le_sum fun d _ => Nat.add_le_add_left (by
      split_ifs with a b; exacts [le_rfl, absurd (a.imp fun i q => ⟨q.1, by have := said d i; grind⟩) b, Nat.zero_le _, le_rfl]) _
  refine ⟨⟨h.step s, ⟨by omega, by omega, by rw [e, List.length_append]; omega, by rw [e', List.length_append]; omega, e ▸ new.1⟩,
    fun d i p q => by have := said d i; have := named d i p; grind⟩, e3, ?_⟩
  have := Nat.mul_le_mul_right P (banked_step (min (N / 16) G.maxRuns) h s (le_min (by omega) (List.countP_le_length.trans cap)))
  have := Nat.mul_le_mul_right S (show n + 4 - y.2.1.s.stored.countP (·.1 ∈ z.fallen) ≤ n - z.s.stored.countP (·.1 ∈ z.fallen) + 4 by
    have := g2.sublist.countP_le (p := fun b => b.1 ∈ z.fallen); omega)
  have := Nat.mul_le_mul_right S ((List.countP_le_length (p := fun b => b.1.1 ∉ z.fallen)).trans hv)
  have : (l.map (lateCredit H S z.fallen)).sum ≤ 63 * H + S := by
    match l, hl with
    | [], _ => exact Nat.zero_le _
    | [j], _ =>
      rw [List.map_singleton, List.sum_singleton]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (left_le ..)) (by split_ifs; exacts [Nat.zero_le _, le_rfl])
  have := new.2
  rw [credit_eq, credit_eq, show y.2.1.fallen = z.fallen from congrArg List.toFinset s.1, g1, e, e']
  simp only [List.map_append, List.sum_append, List.countP_append, add_mul, one_mul] at *
  omega
end MoulinHelped.Adaptive.Code
