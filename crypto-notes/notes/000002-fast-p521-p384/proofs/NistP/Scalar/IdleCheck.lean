import NistP.Scalar.IdleThm

/-!
# A test for lanes

The points at hand are named by combinations of the schedule's registers and of the base point.  Each lane comes with
the number of a step as a hint.  `Plan.names` follows the names through the levels, and gives up at a lane that it does
not find harmless.  `Schedule.plan` proposes levels for a schedule; it is not trusted.
-/
namespace NistP.Sched

def Lin.scale (c : ℤ) (l : Lin) : Lin := l.map fun t => (c * t.1, t.2)

/-- `(l, c)` names the point `l + c H`. -/
abbrev Name := Lin × ℤ

def Name.neg (u : Name) : Name := (u.1.scale (-1), -u.2)

/-- The chords of step `i`, with names of their sums. -/
def Step.sums (i : ℕ) : Step → List (Lin × Lin × Lin)
  | .add a b false => [([(1, a)], [(1, b)], [(1, i)])]
  | .sub a b false => [([(1, a)], [(-1, b)], [(1, i)])]
  | .dblAdd r t false z =>
    ([(1, r)], [(1, t)], [(1, r), (1, t)]) :: if z then [] else [([(1, r), (1, t)], [(1, r)], [(1, i)])]
  | .add3 a b c z =>
    ([(1, a)], [(1, b)], [(1, a), (1, b)]) :: if z then [] else [([(1, a), (1, b)], [(1, c)], [(1, i)])]
  | .col r a b z =>
    ([(1, r)], [(1, a)], [(1, r), (1, a)]) :: ([(1, r)], [(1, b)], [(1, r), (1, b)]) ::
      if z then [] else [([(1, r), (1, a)], [(1, r), (1, b)], [(1, i)])]
  | _ => []

def matchSum (u v : Lin) (c : Lin × Lin × Lin) : Option Lin :=
  if u = c.1 ∧ v = c.2.1 then some c.2.2
  else if u = c.1.scale (-1) ∧ v = c.2.1.scale (-1) then some (c.2.2.scale (-1))
  else if (u = c.1 ∧ v = c.2.1.scale (-1)) ∨ (u = c.1.scale (-1) ∧ v = c.2.1) then some (u ++ v)
  else none

def sumName (n k : ℕ) (s : Option Step) (u v : Name) : Option Name :=
  if u.1 = [] ∧ v.1 = [] then
    if (u.2 - v.2) % n ≠ 0 ∧ (u.2 + v.2) % n ≠ 0 then some ([], u.2 + v.2) else none
  else if u.2 = 0 ∧ v.2 = 0 then
    s.bind fun s => ((s.sums k).findSome? fun c => (matchSum u.1 v.1 c).or (matchSum v.1 u.1 c)).map (·, 0)
  else none

def twiceName (k : ℕ) (s : Option Step) (u v : Name) : Option Name :=
  s.bind fun s => s.parabolas.findSome? fun c =>
    if u = (c.1, 0) ∧ v = (c.2, 0) then some ([(1, k)], 0)
    else if u = (c.1.scale (-1), 0) ∧ v = (c.2.scale (-1), 0) then some ([(-1, k)], 0)
    else none

def dblName (k : ℕ) : Option Step → Name → Name
  | some (.dbl a), u => if u.1 = [(1, a)] ∧ u.2 = 0 then ([(1, k)], 0) else (u.1.scale 2, 2 * u.2)
  | _, u => (u.1.scale 2, 2 * u.2)

def negName (k : ℕ) : Option Step → Name → Name
  | some (.neg a), u => if u.1 = [(1, a)] ∧ u.2 = 0 then ([(1, k)], 0) else u.neg
  | _, u => u.neg

/-- The names of the lane's results; `nm` gives the names of the points at hand. -/
def laneNames (S : Schedule) (n : ℕ) (nm : ℕ → Option Name) : Lane Unit × ℕ → Option (List Name)
  | (.add i j, k) => (nm i).bind fun u => (nm j).bind fun v => (sumName n k S.steps[k]? u v).map ([·])
  | (.conj i j, k) => (nm i).bind fun u => (nm j).bind fun v =>
    (sumName n k S.steps[k]? u v).bind fun w => (sumName n k S.steps[k]? u v.neg).map ([w, ·])
  | (.dbl i, k) => (nm i).map fun u => [dblName k S.steps[k]? u]
  | (.twice i j, k) => (nm i).bind fun u => (nm j).bind fun v => (twiceName k S.steps[k]? u v).map ([·])
  | (.neg i, k) => (nm i).map fun u => [negName k S.steps[k]? u]
  | (.factor _, _) => some []

/-- Name `i` of `len` names that are listed from the last one back. -/
def nameAt (rev : List Name) (len i : ℕ) : Option Name := if i < len then rev[len - 1 - i]? else none

/-- The names of the lanes' results are put before `rev`. -/
def addNames {α : Type} (S : Schedule) (n : ℕ) (nm : ℕ → Option Name) (k : List Name → ℕ → Option α) :
    List (Lane Unit × ℕ) → List Name → ℕ → Option α
  | [], rev, len => k rev len
  | l :: ls, rev, len =>
    match laneNames S n nm l with
    | some [] => addNames S n nm k ls rev len
    | some [u] => forceNat (len + 1) fun len => addNames S n nm k ls (u :: rev) len
    | some [u, v] => forceNat (len + 2) fun len => addNames S n nm k ls (v :: u :: rev) len
    | _ => none

/-- Levels of used and idle lanes, with hints. -/
abbrev Plan := List (List (Lane Unit × ℕ) × List (Lane Unit × ℕ))

/-- The names of the points in use and of the spare ones after all levels, each from the last one back. -/
def Plan.names (S : Schedule) (n : ℕ) : Plan → List Name → ℕ → List Name → ℕ → Option (List Name × List Name)
  | [], rev, _, rev', _ => some (rev, rev')
  | L :: net, rev, len, rev', len' =>
    addNames S n (fun i => if i < len then nameAt rev len i else nameAt rev' len' (i - len))
      (fun rev' len' => addNames S n (nameAt rev len) (fun rev len => Plan.names S n net rev len rev' len') L.1 rev len)
      L.2 rev' len'

/-- The lane, with the factor 1 if it has no point. -/
def _root_.NistP.Lane.one {R : Type*} [One R] : Lane Unit → Lane R
  | .add i j => .add i j
  | .conj i j => .conj i j
  | .dbl i => .dbl i
  | .twice i j => .twice i j
  | .neg i => .neg i
  | .factor _ => .factor 1

def Plan.levels {R : Type*} [One R] (p : Plan) : List (Level R) :=
  p.map fun L => ⟨L.1.map (·.1.one), L.2.map (·.1.one)⟩

/-! ## A proposal: each operation in the first level in which its operands are at hand -/

/-- An operation: its kind, the key of its result and those of its operands (`3 i` for register `i`, `3 i + 1` and
`3 i + 2` for sums on the way), its step and its level. -/
structure Op where
  (kind key a b step level : ℕ)

def Step.ops (k : ℕ) : Step → List (ℕ × ℕ × ℕ × ℕ)
  | .add a b false => [(0, 3 * k, 3 * a, 3 * b)]
  | .sub a b false => [(1, 3 * k, 3 * a, 3 * b)]
  | .dbl a => [(2, 3 * k, 3 * a, 3 * a)]
  | .dblAdd r t _ false => [(3, 3 * k, 3 * r, 3 * t)]
  | .neg a => [(4, 3 * k, 3 * a, 3 * a)]
  | .add3 a b c false => [(0, 3 * k + 1, 3 * a, 3 * b), (0, 3 * k, 3 * k + 1, 3 * c)]
  | .col r a b false => [(0, 3 * k + 1, 3 * r, 3 * a), (0, 3 * k + 2, 3 * r, 3 * b), (0, 3 * k, 3 * k + 1, 3 * k + 2)]
  | .lin [(4, r), (1, t)] _ => [(2, 3 * k + 1, 3 * r, 3 * r), (3, 3 * k, 3 * k + 1, 3 * t)]
  | _ => []

def find (key : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (k, v) :: l => bif Nat.beq k key then some v else find key l

def addOps {α : Type} (k : ℕ) (c : List (ℕ × ℕ) → List Op → ℕ → α) :
    List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → List Op → ℕ → α
  | [], lev, ops, top => c lev ops top
  | (kind, key, a, b) :: l, lev, ops, top =>
    forceNat key fun key => forceNat a fun a => forceNat b fun b =>
    match find a lev, find b lev with
    | some u, some v => forceNat (max u v + 1) fun t => forceNat (max t top) fun top =>
      addOps k c l ((key, t) :: lev) (⟨kind, key, a, b, k, t⟩ :: ops) top
    | _, _ => c lev ops top

/-- The operations, the last one first; the number of levels; the places of the look-ups and their number. -/
def allOps {α : Type} (c : List Op → ℕ → List (ℕ × ℕ) → ℕ → α) :
    List Step → ℕ → List (ℕ × ℕ) → List Op → ℕ → List (ℕ × ℕ) → ℕ → α
  | [], _, _, ops, top, pos, len => c ops top pos len
  | s :: ss, k, lev, ops, top, pos, len =>
    forceNat (k + 1) fun k' =>
    match s with
    | .look .. => forceNat (3 * k) fun key => forceNat (len + 1) fun len' =>
      allOps c ss k' ((key, 0) :: lev) ops top ((key, len) :: pos) len'
    | s => addOps k (fun lev ops top => allOps c ss k' lev ops top pos len) (s.ops k) lev ops top

def Op.lane (o : Op) (i j : ℕ) : Lane Unit :=
  match o.kind with
  | 0 => .add i j
  | 1 => .conj i j
  | 2 => .dbl i
  | 3 => .twice i j
  | _ => .neg i

/-- The lanes of level `t`, the last one first, and the operations that are left. -/
def levelOf {α : Type} (t : ℕ) (old : List (ℕ × ℕ))
    (c : List (Lane Unit × ℕ) → List Op → List (ℕ × ℕ) → ℕ → α) :
    List Op → List (Lane Unit × ℕ) → List Op → List (ℕ × ℕ) → ℕ → α
  | [], ls, rest, pos, len => c ls rest pos len
  | o :: ops, ls, rest, pos, len =>
    bif Nat.beq o.level t then
      forceNat ((find o.a old).getD 0) fun i => forceNat ((find o.b old).getD 0) fun j =>
      forceNat (bif Nat.beq o.kind 1 then len + 1 else len) fun p => forceNat (p + 1) fun len =>
      levelOf t old c ops ((o.lane i j, o.step) :: ls) rest ((o.key, p) :: pos) len
    else levelOf t old c ops ls (o :: rest) pos len

def levelsFrom : ℕ → ℕ → List Op → List (ℕ × ℕ) → ℕ → List (List (Lane Unit × ℕ))
  | 0, _, _, _, _ => []
  | f + 1, t, ops, pos, len =>
    levelOf t pos (fun ls rest pos len => forceNat (t + 1) fun t => ls.reverse :: levelsFrom f t rest pos len)
      ops [] [] pos len

/-- The used lanes of each level, from the points that the schedule looks up. -/
def Schedule.plan (S : Schedule) : List (List (Lane Unit × ℕ)) :=
  allOps (fun ops top pos len => levelsFrom top 1 ops pos len) S.steps 0 [] [] 0 [] 0

def forceList {α β : Type} : List α → (List α → β) → β
  | [], k => k []
  | a :: l, k => forceList l fun l => k (a :: l)

/-- The names of the points that the schedule looks up. -/
def Schedule.lookNames (S : Schedule) : List Name :=
  S.steps.zipIdx.filterMap fun s => match s.1 with
    | .look .. => some ([(1, s.2)], 0)
    | _ => none

/-- The plan passes the test, from the points looked up and the spare points `spare`, and its last point in use is the
schedule's result. -/
def Plan.ok (S : Schedule) (n : ℕ) (spare : List Name) (p : Schedule → Plan) : Bool :=
  forceList S.steps fun ss =>
  let S : Schedule := { S with steps := ss }
  forceList S.lookNames.reverse fun rev => forceNat rev.length fun len =>
  match (p S).names S n rev len spare.reverse spare.reverse.length with
  | some (u :: _, _) => u == ([(1, S.out)], 0)
  | _ => false

/-- The idle lanes of the first levels put beside the used ones. -/
def Plan.beside : List (List (Lane Unit × ℕ)) → List (List (Lane Unit × ℕ)) → Plan
  | [], _ => []
  | ls :: p, idle => (ls, idle.headD []) :: Plan.beside p idle.tail

/-! ## Soundness -/

section
variable {G : Type*} [AddCommGroup G] {S : Schedule} {T : ℕ → ℕ → G} {x n : ℕ} {H : G}

/-- The point of a name. -/
def Schedule.named (S : Schedule) (T : ℕ → ℕ → G) (x : ℕ) (H : G) (u : Name) : G := S.point T x u.1 + u.2 • H

theorem point_scale (c : ℤ) (l : Lin) : S.point T x (l.scale c) = c • S.point T x l := by
  simp only [Schedule.point, Lin.scale]
  induction l with
  | nil => simp [Lin.eval]
  | cons t l ih => obtain ⟨d, r⟩ := t; simp only [List.map_cons, Lin.eval, ih, smul_add, mul_smul]

theorem point_append (u v : Lin) : S.point T x (u ++ v) = S.point T x u + S.point T x v := by
  simp only [Schedule.point]
  induction u with
  | nil => simp [Lin.eval]
  | cons t l ih => obtain ⟨d, r⟩ := t; simp only [List.cons_append, Lin.eval, ih, add_assoc]

theorem named_neg (u : Name) : S.named T x H u.neg = -S.named T x H u := by
  simp only [Schedule.named, Name.neg, point_scale, neg_smul, one_smul]; abel

/-- A register holds the combination that its step puts out. -/
theorem point_step (hw : S.wf = true) {k : ℕ} {s : Step} (h : S.steps[k]? = some s)
    (hl : ∀ tab top low, s ≠ .look tab top low) : S.point T x [(1, k)] = S.point T x s.out := by
  rw [point_one, (Schedule.step_spec (T := T) (x := x) h).1, Schedule.point,
    ← Lin.eval_take _ (Schedule.wf_out hw h)]
  cases s <;> first | rfl | exact absurd rfl (hl _ _ _)

theorem Listed.neg_left {P Q : G} (h : Listed S T x P Q) : Listed S T x (-P) Q := h.swap.neg.swap

theorem sums_spec (hw : S.wf = true) {k : ℕ} {s : Step} (h : S.steps[k]? = some s) {c : Lin × Lin × Lin}
    (hc : c ∈ s.sums k) : Listed S T x (S.point T x c.1) (S.point T x c.2.1) ∧
      S.point T x c.2.2 = S.point T x c.1 + S.point T x c.2.1 := by
  have hs := List.mem_of_getElem? h
  have l := fun c => Listed.chord (T := T) (x := x) (c := c) hs
  have e := point_step (T := T) (x := x) hw h
  unfold Step.sums at hc
  split at hc
  · obtain rfl := List.mem_singleton.1 hc
    exact ⟨l (_, _) (by simp [Step.chords]), by rw [e nofun]; simp [Schedule.point, Step.out, Lin.eval]⟩
  · obtain rfl := List.mem_singleton.1 hc
    rename_i a b
    refine ⟨?_, by rw [e nofun]; simp [Schedule.point, Step.out, Lin.eval]⟩
    simpa [Schedule.point, Lin.eval] using (l ([(1, a)], [(1, b)]) (by simp [Step.chords])).neg
  rotate_right
  · cases hc
  all_goals
    rename_i z
    cases z <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl <;>
    refine ⟨l (_, _) (by simp [Step.chords]), ?_⟩ <;>
    first
      | exact point_append [_] [_]
      | (rw [e nofun]; simp only [Schedule.point, Step.out, Lin.eval]; module)

theorem matchSum_spec {u v w : Lin} {c : Lin × Lin × Lin}
    (hc : Listed S T x (S.point T x c.1) (S.point T x c.2.1) ∧
      S.point T x c.2.2 = S.point T x c.1 + S.point T x c.2.1) (h : matchSum u v c = some w) :
    Listed S T x (S.point T x u) (S.point T x v) ∧ S.point T x w = S.point T x u + S.point T x v := by
  unfold matchSum at h
  split_ifs at h with h1 h2 h3 <;> cases h
  · rw [h1.1, h1.2]; exact hc
  · simp only [h2.1, h2.2, point_scale, neg_smul, one_smul, hc.2]
    exact ⟨hc.1.neg.neg_left, neg_add _ _⟩
  · refine ⟨?_, point_append _ _⟩
    rcases h3 with h | h <;> simp only [h.1, h.2, point_scale, neg_smul, one_smul]
    · exact hc.1.neg
    · exact hc.1.neg_left

theorem sumName_spec (hw : S.wf = true) (hH : addOrderOf H = n) {k : ℕ} {u v w : Name}
    (h : sumName n k S.steps[k]? u v = some w) :
    ((S.named T x H u - S.named T x H v ≠ 0 ∧ S.named T x H u + S.named T x H v ≠ 0) ∨
      Listed S T x (S.named T x H u) (S.named T x H v)) ∧ S.named T x H w = S.named T x H u + S.named T x H v := by
  unfold sumName at h
  split_ifs at h with h1 h2 h3
  · cases h
    simp only [Schedule.named, h1.1, h1.2, Schedule.point, Lin.eval, zero_add, add_smul, and_true]
    exact .inl (multiples_ne hH (fun d => h2.1 (Int.emod_eq_zero_of_dvd d)) fun d => h2.2 (Int.emod_eq_zero_of_dvd d))
  · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w', h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some h'
    have := sums_spec (T := T) (x := x) hw hs hc
    simp only [Schedule.named, h3.1, h3.2, zero_smul, add_zero]
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact ⟨.inr (matchSum_spec this h).1, (matchSum_spec this h).2⟩
    · have := matchSum_spec this h
      exact ⟨.inr this.1.swap, by rw [this.2, add_comm]⟩

theorem twiceName_spec (hw : S.wf = true) {k : ℕ} {u v w : Name} (h : twiceName k S.steps[k]? u v = some w) :
    (∃ s ∈ S.steps, ∃ c ∈ s.parabolas, ∃ neg : Bool,
      S.named T x H u = sgn neg • S.point T x c.1 ∧ S.named T x H v = sgn neg • S.point T x c.2) ∧
    S.named T x H w = S.named T x H u + S.named T x H u + S.named T x H v := by
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some h
  have e : S.point T x [(1, k)] = S.point T x c.1 + S.point T x c.1 + S.point T x c.2 := by
    rcases mem_parabolas hc with ⟨r, t, o, rfl, rfl⟩ | ⟨r, t, rfl, rfl⟩ <;> rw [point_step hw hs nofun] <;>
      simp only [Schedule.point, Step.out, Step.quadAdd, Lin.eval] <;> module
  split_ifs at h with h1 h2 <;> cases h
  · exact ⟨⟨s, List.mem_of_getElem? hs, c, hc, false, by simp [h1.1, h1.2, Schedule.named, sgn]⟩,
      by simp [h1.1, h1.2, Schedule.named, e]⟩
  · refine ⟨⟨s, List.mem_of_getElem? hs, c, hc, true, by simp [h2.1, h2.2, Schedule.named, sgn, point_scale]⟩, ?_⟩
    have : S.point T x [(-1, k)] = -S.point T x [(1, k)] := by simp [Schedule.point, Lin.eval]
    simp only [h2.1, h2.2, Schedule.named, point_scale, this, e]; module

theorem dblName_spec (hw : S.wf = true) (k : ℕ) (u : Name) :
    S.named T x H (dblName k S.steps[k]? u) = S.named T x H u + S.named T x H u := by
  have : S.named T x H (u.1.scale 2, 2 * u.2) = S.named T x H u + S.named T x H u := by
    simp only [Schedule.named, point_scale]; module
  unfold dblName
  split
  · split_ifs with h
    · rename_i hs
      simp only [Schedule.named, point_step hw hs nofun, h.1, h.2]
      simp only [Schedule.point, Step.out, Lin.eval]; module
    · exact this
  · exact this

theorem negName_spec (hw : S.wf = true) (k : ℕ) (u : Name) :
    S.named T x H (negName k S.steps[k]? u) = -S.named T x H u := by
  unfold negName
  split
  · split_ifs with h
    · rename_i hs
      simp only [Schedule.named, point_step hw hs nofun, h.1, h.2]
      simp only [Schedule.point, Step.out, Lin.eval]; module
    · exact named_neg _
  · exact named_neg _

variable {R : Type*} [Zero R] [One R] [NeZero (1 : R)]

theorem laneNames_spec (hw : S.wf = true) (hH : addOrderOf H = n) {nm : ℕ → Option Name} {ps : List G}
    (hn : ∀ i u, nm i = some u → i < ps.length ∧ ps.getD i 0 = S.named T x H u) {l : Lane Unit × ℕ}
    {ws : List Name} (h : laneNames S n nm l = some ws) :
    (l.1.one : Lane R).Reads ps ∧ Harmless S T x ps (l.1.one : Lane R) ∧
      (l.1.one : Lane R).results ps = ws.map (S.named T x H) := by
  obtain ⟨l, k⟩ := l
  cases l <;> simp only [laneNames, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h <;>
    simp only [Lane.one, Lane.Reads, Lane.reads, Harmless, Lane.Ok, Lane.results, Bool.and_eq_true, decide_eq_true_eq]
  · obtain ⟨u, hu, v, hv, w, hs, rfl⟩ := h
    have := sumName_spec (T := T) (x := x) hw hH hs
    simp only [(hn _ _ hu).2, (hn _ _ hv).2, List.map_cons, List.map_nil, this.2]
    exact ⟨⟨(hn _ _ hu).1, (hn _ _ hv).1⟩, this.1, trivial⟩
  · obtain ⟨u, hu, v, hv, w, hs, w', hs', rfl⟩ := h
    have h1 := sumName_spec (T := T) (x := x) hw hH hs
    have h2 := sumName_spec (T := T) (x := x) hw hH hs'
    simp only [(hn _ _ hu).2, (hn _ _ hv).2, List.map_cons, List.map_nil, h1.2, h2.2, named_neg, ← sub_eq_add_neg]
    exact ⟨⟨(hn _ _ hu).1, (hn _ _ hv).1⟩, h1.1, trivial⟩
  · obtain ⟨u, hu, rfl⟩ := h
    simp only [(hn _ _ hu).2, List.map_cons, List.map_nil, dblName_spec hw]
    exact ⟨(hn _ _ hu).1, .inr trivial, trivial⟩
  · obtain ⟨u, hu, v, hv, w, hs, rfl⟩ := h
    have := twiceName_spec (T := T) (x := x) (H := H) hw hs
    simp only [(hn _ _ hu).2, (hn _ _ hv).2, List.map_cons, List.map_nil, this.2]
    exact ⟨⟨(hn _ _ hu).1, (hn _ _ hv).1⟩, .inr this.1, trivial⟩
  · obtain ⟨u, hu, rfl⟩ := h
    simp only [(hn _ _ hu).2, List.map_cons, List.map_nil, negName_spec hw]
    exact ⟨(hn _ _ hu).1, .inl trivial, trivial⟩
  · cases h
    exact ⟨trivial, .inl one_ne_zero, rfl⟩

theorem nameAt_spec {rev : List Name} {i : ℕ} {u : Name} (h : nameAt rev rev.length i = some u) :
    i < (rev.reverse.map (S.named T x H)).length ∧ (rev.reverse.map (S.named T x H)).getD i 0 = S.named T x H u := by
  unfold nameAt at h
  split_ifs at h with hi
  refine ⟨by simpa using hi, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_reverse hi, h]; rfl

theorem addNames_spec (hw : S.wf = true) (hH : addOrderOf H = n) {nm : ℕ → Option Name} {ps : List G}
    (hn : ∀ i u, nm i = some u → i < ps.length ∧ ps.getD i 0 = S.named T x H u) {α : Type}
    {k : List Name → ℕ → Option α} {r : α} :
    ∀ {ls : List (Lane Unit × ℕ)} {rev : List Name}, addNames S n nm k ls rev rev.length = some r →
      (∀ l ∈ ls.map fun l => (l.1.one : Lane R), l.Reads ps ∧ Harmless S T x ps l) ∧
      ∃ out : List Name, k out out.length = some r ∧ out.reverse.map (S.named T x H) = rev.reverse.map (S.named T x H) ++
        (ls.map fun l => (l.1.one : Lane R)).flatMap (Lane.results ps)
  | [], rev, h => ⟨nofun, rev, h, by simp⟩
  | l :: ls, rev, h => by
    have one := fun ws => laneNames_spec (R := R) (l := l) (ws := ws) hw hH hn
    unfold addNames at h
    split at h <;> rename_i e
    · obtain ⟨h1, out, h2, h3⟩ := addNames_spec hw hH hn h
      exact ⟨List.forall_mem_cons.2 ⟨⟨(one _ e).1, (one _ e).2.1⟩, h1⟩, out, h2, by simp [h3, (one _ e).2.2]⟩
    · obtain ⟨h1, out, h2, h3⟩ := addNames_spec hw hH hn (rev := _ :: rev) h
      exact ⟨List.forall_mem_cons.2 ⟨⟨(one _ e).1, (one _ e).2.1⟩, h1⟩, out, h2, by simp [h3, (one _ e).2.2]⟩
    · obtain ⟨h1, out, h2, h3⟩ := addNames_spec hw hH hn (rev := _ :: _ :: rev) h
      exact ⟨List.forall_mem_cons.2 ⟨⟨(one _ e).1, (one _ e).2.1⟩, h1⟩, out, h2, by simp [h3, (one _ e).2.2]⟩
    · cases h

/-- The points of two lists of names that begin with the last one. -/
def Schedule.namedRev (S : Schedule) (T : ℕ → ℕ → G) (x : ℕ) (H : G) (u : List Name × List Name) : List G × List G :=
  (u.1.reverse.map (S.named T x H), u.2.reverse.map (S.named T x H))

/-- STATUS: The test for lanes is sound: if it follows the names through all levels of a plan, then for all scalars every
lane reads points at hand and is harmless, and the points after the levels are those of the names that it returns. -/
theorem Plan.names_sound (hw : S.wf = true) (hH : addOrderOf H = n) :
    ∀ {p : Plan} {rev rev' : List Name} {out : List Name × List Name},
    p.names S n rev rev.length rev' rev'.length = some out →
    let ps := S.namedRev T x H (rev, rev')
    EveryLane Lane.Reads ps (p.levels : List (Level R)) ∧ EveryLane (Harmless S T x) ps (p.levels : List (Level R)) ∧
      levelPoints ps (p.levels : List (Level R)) = S.namedRev T x H out
  | [], _, _, _, h => by cases h; exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, rfl⟩
  | L :: p, rev, rev', out, h => by
    intro ps
    unfold Plan.names at h
    obtain ⟨i1, o', h, i2⟩ := addNames_spec (R := R) (T := T) (x := x) (ps := ps.1 ++ ps.2) hw hH (fun i u e => by
      have l1 : ps.1.length = rev.length := by simp [ps, Schedule.namedRev]
      split_ifs at e with c
      · have := nameAt_spec (S := S) (T := T) (x := x) (H := H) e
        exact ⟨by rw [List.length_append]; omega, by rw [List.getD_append _ _ _ _ (l1 ▸ c)]; exact this.2⟩
      · have := nameAt_spec (S := S) (T := T) (x := x) (H := H) e
        refine ⟨?_, by rw [List.getD_append_right _ _ _ _ (by omega), l1]; exact this.2⟩
        have : i - rev.length < ps.2.length := this.1
        rw [List.length_append]; omega) h
    obtain ⟨u1, o, h, u2⟩ := addNames_spec (R := R) (T := T) (x := x) (ps := ps.1) hw hH (fun i u => nameAt_spec) h
    obtain ⟨a, b, c⟩ := Plan.names_sound hw hH h
    have pts : S.namedRev T x H (o, o') = (⟨L.1.map (·.1.one), L.2.map (·.1.one)⟩ : Level R).points ps :=
      Prod.ext u2 i2
    rw [pts] at a b c
    exact ⟨everyLane_cons.2 ⟨⟨fun l hl => (u1 l hl).1, fun l hl => (i1 l hl).1⟩, a⟩,
      everyLane_cons.2 ⟨⟨fun l hl => (u1 l hl).2, fun l hl => (i1 l hl).2⟩, b⟩, c⟩

theorem forceList_eq {α β : Type} (l : List α) (k : List α → β) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [forceList, ih]

theorem looked_eq : S.lookedUp T x = S.lookNames.map (S.named T x H) := by
  rw [Schedule.lookedUp, Schedule.lookNames, List.map_filterMap]
  conv_lhs => rw [← List.zipIdx_map_fst 0 S.steps, List.filterMap_map]
  refine List.filterMap_congr fun s hs => ?_
  obtain ⟨s, i⟩ := s
  have := (Schedule.step_spec (T := T) (x := x) (List.mem_zipIdx_iff_getElem?.1 hs)).1
  cases s <;> first | rfl | skip
  simp only [Function.comp, Option.map_some, Schedule.named, point_one, this, zero_smul, add_zero]
  rfl

theorem Plan.ok_spec (hw : S.wf = true) (hH : addOrderOf H = n) {spare : List Name} {p : Schedule → Plan}
    (h : Plan.ok S n spare p = true) :
    let ps := (S.lookedUp T x, spare.map (S.named T x H))
    EveryLane Lane.Reads ps ((p S).levels : List (Level R)) ∧
      EveryLane (Harmless S T x) ps ((p S).levels : List (Level R)) ∧
      (levelPoints ps ((p S).levels : List (Level R))).1.getLast? = some (S.result T x) := by
  simp only [Plan.ok, forceList_eq, forceNat_eq] at h
  split at h
  · rename_i u l l' e
    obtain rfl : u = ([(1, S.out)], 0) := by simpa using h
    have := Plan.names_sound (T := T) (x := x) (R := R) hw hH e
    simp only [Schedule.namedRev, List.reverse_reverse, ← looked_eq] at this
    refine ⟨this.1, this.2.1, ?_⟩
    rw [this.2.2]
    simp [Schedule.named, point_one, Schedule.result]
  · cases h

omit [Zero R] [NeZero (1 : R)] in
theorem used_beside : ∀ (p idle : List (List (Lane Unit × ℕ))),
    ((Plan.beside p idle).levels : List (Level R)).map (·.used) = p.map (·.map (·.1.one))
  | [], _ => rfl
  | _ :: p, idle => congrArg (_ :: ·) (used_beside p idle.tail)

omit [Zero R] [NeZero (1 : R)] in
theorem levels_used (p : Plan) :
    (p.levels : List (Level R)).map (·.used) = (p.map (·.1.map (·.1))).map (·.map Lane.one) := by
  simp [Plan.levels]

omit [Zero R] [NeZero (1 : R)] in
theorem levels_idle (p : Plan) :
    (p.levels : List (Level R)).map (·.idle) = (p.map (·.2.map (·.1))).map (·.map Lane.one) := by
  simp [Plan.levels]

omit [Zero R] [NeZero (1 : R)] in
theorem everyIdle_beside_nil {q : List G → Lane R → Prop} :
    ∀ (p : List (List (Lane Unit × ℕ))) (s : List G × List G), EveryIdle q s (Plan.beside p []).levels
  | [], _ => trivial
  | _ :: p, _ => ⟨nofun, everyIdle_beside_nil p _⟩

omit [Zero R] [NeZero (1 : R)] in
theorem everyIdle_beside_one {q : List G → Lane R → Prop} {idle : List (Lane Unit × ℕ)} :
    ∀ {t : ℕ} {p : List (List (Lane Unit × ℕ))} {s : List G × List G}, t < p.length →
      (EveryIdle q s (Plan.beside p (List.replicate t [] ++ [idle])).levels ↔
        let s' := levelPoints s ((Plan.beside (p.take t) []).levels : List (Level R))
        ∀ l ∈ idle, q (s'.1 ++ s'.2) l.1.one)
  | 0, ls :: p, s, _ => by
    refine ⟨fun h l hl => h.1 _ (List.mem_map_of_mem hl), fun h => ⟨fun l hl => ?_, everyIdle_beside_nil p _⟩⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    exact h m hm
  | t + 1, ls :: p, s, ht =>
    (and_iff_right nofun).trans (everyIdle_beside_one (t := t) (p := p) (by simpa using ht))

end

variable {C : Curve} {S : Schedule}

theorem last_coOver {f : C.F} {ps : List C.Point} {cs : List (Co C.F)} (h : List.Forall₂ (CoOver f) ps cs)
    {P : C.Point} (hP : ps.getLast? = some P) : ∃ c ∈ cs.getLast?, CoOver f P c := by
  have h := List.rel_reverse h
  rw [← List.head?_reverse] at hP ⊢
  generalize ps.reverse = u, cs.reverse = v at h hP
  cases h with
  | nil => cases hP
  | cons h _ => cases hP; exact ⟨_, rfl, h⟩

theorem Plan.inLevels (hw : S.wf = true) (h : Plan.ok S C.n [] (fun S => Plan.beside S.plan []) = true) :
    InLevels C S (S.plan.map (·.map (·.1.one))) := by
  intro T x hS spare s hf hc net e hi
  obtain ⟨a, b, c⟩ := Plan.ok_spec (T := T) (x := x) (R := C.F) hw (C.addOrderOf_eq C.G_ne_zero) h
  rw [← used_beside _ []] at e
  obtain ⟨z, r⟩ := levels_of_safe hw hS hf hc (net := net)
    ⟨(everyUsed_congr e (by rfl)).2 a.1, hi.imp fun _ _ h => h.1⟩
    ⟨(everyUsed_congr e (by rfl)).2 b.1, hi.imp fun _ _ h => h.2⟩
  exact ⟨z, last_coOver r.1 ((congrArg _ (levelPoints_congr e (by rfl))).trans c)⟩

end NistP.Sched
