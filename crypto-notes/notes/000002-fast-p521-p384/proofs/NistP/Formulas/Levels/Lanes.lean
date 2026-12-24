import NistP.Formulas.Levels.Round

/-!
# Levels in lanes, used or idle

A program of levels over common denominators. Each level has any number of lanes. A lane adds, doubles or negates
points that are at hand, or brings a bare factor into the denominator. All points at hand are brought along to the new
denominator, and the results of the lanes join them. The results of idle lanes are kept apart, with other spare points:
only idle lanes read them. But the factors of all lanes go into the denominator. A lane that stays out of the product
is `factor 1`, or is not listed.
-/
namespace NistP

/-- What a lane does; `i` and `j` are slots in the list of the points at hand. -/
inductive Lane (R : Type*) where
  /-- `P i + P j` by the chord -/
  | add (i j : ℕ)
  /-- `P i + P j` and `P i - P j` -/
  | conj (i j : ℕ)
  /-- `2 P i` by the tangent -/
  | dbl (i : ℕ)
  /-- `2 P i + P j` by the parabola -/
  | twice (i j : ℕ)
  /-- `-P i` -/
  | neg (i : ℕ)
  /-- no point, and the factor `c` -/
  | factor (c : R)
  deriving DecidableEq, Repr

/-- The operands are among the first `n` points. -/
def Lane.reads {R : Type*} (n : ℕ) : Lane R → Bool
  | .add i j | .conj i j | .twice i j => i < n && j < n
  | .dbl i | .neg i => i < n
  | .factor _ => true

/-- The lanes of a level.  Used lanes read the list of the points in use.  Idle lanes read that list followed by the
list of the spare points. -/
structure Level (R : Type*) where
  used : List (Lane R)
  idle : List (Lane R) := []
  deriving DecidableEq, Repr

section
variable {R : Type*} [CommRing R]

/-- The lane's factor of the denominator. -/
def Lane.den (cs : List (Co R)) : Lane R → R
  | .add i j | .conj i j => (cs.getD i 0).1 - (cs.getD j 0).1
  | .dbl i => (cs.getD i 0).2
  | .twice i j =>
    let p := cs.getD i 0
    let q := cs.getD j 0
    (q.2 - p.2) ^ 2 - 4 * (q.1 - p.1) ^ 2 * (q.1 + 2 * p.1)
  | .neg _ => 1
  | .factor c => c

/-- The lane's results on the curve with coefficient `a`, from points over the denominator `f`; `E` is the product of
all factors of the level and `l` that of the other lanes' factors. -/
def Lane.run (a f : R) (cs : List (Co R)) (E l : R) : Lane R → List (Co R)
  | .add i j => Job.run (4 * E ^ 2) (4 * E ^ 2 * E) l (.add (cs.getD i 0) (cs.getD j 0))
  | .conj i j => Job.run (4 * E ^ 2) (4 * E ^ 2 * E) l (.conj (cs.getD i 0) (cs.getD j 0))
  | .dbl i => Job.run (4 * E ^ 2) (4 * E ^ 2 * E) l (.dbl (cs.getD i 0) (3 * (cs.getD i 0).1 ^ 2 + a * f ^ 4))
  | .twice i j =>
    let p := cs.getD i 0
    let q := cs.getD j 0
    let e := (Lane.twice i j).den cs
    let t := 4 * (q.1 - p.1) ^ 3 * p.2
    let k := (q.2 - p.2) * e + t
    [((q.1 * e ^ 2 + 4 * (q.1 - p.1) * p.2 * k) * (2 * l) ^ 2,
      (2 * k * (2 * p.2 * (k + t) + e ^ 2) - q.2 * e ^ 3) * (2 * l) ^ 3)]
  | .neg i => [Co.lift (4 * E ^ 2) (4 * E ^ 2 * E) ((cs.getD i 0).1, -(cs.getD i 0).2)]
  | .factor _ => []

/-- A denominator, and the numbers of the points in use and of the spare points over it. -/
structure Frame (R : Type*) where
  den : R
  used : List (Co R)
  spare : List (Co R) := []
  deriving DecidableEq

/-- One level on numbers. -/
def Level.run (a : R) (s : Frame R) (L : Level R) : Frame R :=
  let all := s.used ++ s.spare
  let o := others (L.used.map (Lane.den s.used) ++ L.idle.map (Lane.den all))
  let lift := Co.lift (4 * o.2 ^ 2) (4 * o.2 ^ 2 * o.2)
  { den := s.den * (2 * o.2)
    used := s.used.map lift ++ (List.zipWith (Lane.run a s.den s.used o.2) o.1 L.used).flatten
    spare := s.spare.map lift ++ (List.zipWith (Lane.run a s.den all o.2) (o.1.drop L.used.length) L.idle).flatten }

/-- The levels one after the other. -/
def runLevels (a : R) (s : Frame R) (net : List (Level R)) : Frame R := net.foldl (Level.run a) s

end

section
variable {G : Type*} [AddCommGroup G] {R : Type*}

/-- The lane's results on points. -/
def Lane.results (ps : List G) : Lane R → List G
  | .add i j => [ps.getD i 0 + ps.getD j 0]
  | .conj i j => [ps.getD i 0 + ps.getD j 0, ps.getD i 0 - ps.getD j 0]
  | .dbl i => [ps.getD i 0 + ps.getD i 0]
  | .twice i j => [ps.getD i 0 + ps.getD i 0 + ps.getD j 0]
  | .neg i => [-ps.getD i 0]
  | .factor _ => []

/-- The points in use and the spare points after a level. -/
def Level.points (s : List G × List G) (L : Level R) : List G × List G :=
  (s.1 ++ L.used.flatMap (Lane.results s.1), s.2 ++ L.idle.flatMap (Lane.results (s.1 ++ s.2)))

/-- The same after all levels. -/
def levelPoints (s : List G × List G) (net : List (Level R)) : List G × List G := net.foldl Level.points s

/-- The lane is not exceptional. -/
def Lane.Ok [Zero R] (ps : List G) : Lane R → Prop
  | .add i j | .conj i j => ps.getD i 0 - ps.getD j 0 ≠ 0 ∧ ps.getD i 0 + ps.getD j 0 ≠ 0
  | .dbl i => ps.getD i 0 + ps.getD i 0 ≠ 0
  | .twice i j => ps.getD j 0 - ps.getD i 0 ≠ 0 ∧ ps.getD i 0 + ps.getD i 0 + ps.getD j 0 ≠ 0
  | .neg _ => True
  | .factor c => c ≠ 0

/-- Every used lane has the property `p`, for the list of points that it reads. -/
def EveryUsed (p : List G → Lane R → Prop) : List G × List G → List (Level R) → Prop
  | _, [] => True
  | s, L :: net => (∀ l ∈ L.used, p s.1 l) ∧ EveryUsed p (L.points s) net

/-- The same for the idle lanes. -/
def EveryIdle (p : List G → Lane R → Prop) : List G × List G → List (Level R) → Prop
  | _, [] => True
  | s, L :: net => (∀ l ∈ L.idle, p (s.1 ++ s.2) l) ∧ EveryIdle p (L.points s) net

def EveryLane (p : List G → Lane R → Prop) (s : List G × List G) (net : List (Level R)) : Prop :=
  EveryUsed p s net ∧ EveryIdle p s net

/-- The lane's operands are in the list. -/
def Lane.Reads (ps : List G) (l : Lane R) : Prop := l.reads ps.length = true

/-- The levels without their idle lanes. -/
def dropIdle (net : List (Level R)) : List (Level R) := net.map fun L => { used := L.used }

theorem everyLane_cons {p : List G → Lane R → Prop} {s : List G × List G} {L : Level R} {net : List (Level R)} :
    EveryLane p s (L :: net) ↔
      ((∀ l ∈ L.used, p s.1 l) ∧ ∀ l ∈ L.idle, p (s.1 ++ s.2) l) ∧ EveryLane p (L.points s) net :=
  and_and_and_comm

theorem EveryIdle.imp {p q : List G → Lane R → Prop} (h : ∀ ps l, p ps l → q ps l) :
    ∀ {net : List (Level R)} {s : List G × List G}, EveryIdle p s net → EveryIdle q s net
  | [], _, _ => trivial
  | _ :: _, _, e => ⟨fun l hl => h _ _ (e.1 l hl), e.2.imp h⟩

/-- The points in use do not depend on the idle lanes or the spare points. -/
theorem levelPoints_congr : ∀ {u v : List (Level R)} {s t : List G × List G}, u.map (·.used) = v.map (·.used) →
    s.1 = t.1 → (levelPoints s u).1 = (levelPoints t v).1
  | [], [], _, _, _, h => h
  | L :: u, M :: v, s, t, e, h => by
    simp only [List.map_cons, List.cons.injEq] at e
    exact levelPoints_congr (s := L.points s) (t := M.points t) e.2 (by simp only [Level.points, e.1, h])

theorem everyUsed_congr {p : List G → Lane R → Prop} : ∀ {u v : List (Level R)} {s t : List G × List G},
    u.map (·.used) = v.map (·.used) → s.1 = t.1 → (EveryUsed p s u ↔ EveryUsed p t v)
  | [], [], _, _, _, _ => Iff.rfl
  | L :: u, M :: v, s, t, e, h => by
    simp only [List.map_cons, List.cons.injEq] at e
    simp only [EveryUsed, e.1, h]
    exact and_congr_right fun _ => everyUsed_congr e.2 (by simp only [Level.points, e.1, h])

theorem everyIdle_dropIdle {p : List G → Lane R → Prop} : ∀ (net : List (Level R)) (s : List G × List G),
    EveryIdle p s (dropIdle net)
  | [], _ => trivial
  | _ :: net, _ => ⟨nofun, everyIdle_dropIdle net _⟩

theorem everyLane_dropIdle {p : List G → Lane R → Prop} {net : List (Level R)} {s : List G × List G} :
    EveryLane p s (dropIdle net) ↔ EveryUsed p s net :=
  (and_iff_left (everyIdle_dropIdle net s)).trans (everyUsed_congr (by simp [dropIdle]) rfl)

end

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

omit [DecidableEq F] in
theorem coOver_getD {f : F} {ps : List (Pt a b)} {cs : List (Co F)} (h : List.Forall₂ (CoOver f) ps cs)
    {i : ℕ} (hi : i < ps.length) : CoOver f (ps.getD i 0) (cs.getD i 0) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons h₀ _ ih =>
    cases i with
    | zero => exact h₀
    | succ i => exact ih (by simpa using hi)

theorem Lane.den_ne_zero_iff (h2 : (2 : F) ≠ 0) {f : F} (hf : f ≠ 0) {ps : List (Pt a b)} {cs : List (Co F)}
    (h : List.Forall₂ (CoOver f) ps cs) {l : Lane F} (hl : l.Reads ps) :
    l.den cs ≠ 0 ↔ l.Ok ps := by
  cases l <;> simp only [Lane.Reads, Lane.reads, Bool.and_eq_true, decide_eq_true_eq] at hl
  · exact Over.sub_ne_zero_iff hf (coOver_getD h hl.1) (coOver_getD h hl.2)
  · exact Over.sub_ne_zero_iff hf (coOver_getD h hl.1) (coOver_getD h hl.2)
  · exact Over.n_ne_zero_iff hf (coOver_getD h hl)
  · exact Over.twice_add_ne_zero_iff h2 hf (coOver_getD h hl.1) (coOver_getD h hl.2)
  · simp [Lane.den, Lane.Ok]
  · rfl

theorem Lane.run_correct (h2 : (2 : F) ≠ 0) {f E c : F} (hf : f * (2 * E) ≠ 0) {ps : List (Pt a b)}
    {cs : List (Co F)} (h : List.Forall₂ (CoOver f) ps cs) {l : Lane F} (hl : l.Reads ps)
    (hc : c * l.den cs = E) :
    List.Forall₂ (CoOver (f * (2 * E))) (l.results ps) (l.run a f cs E c) := by
  cases l <;> simp only [Lane.Reads, Lane.reads, Bool.and_eq_true, decide_eq_true_eq] at hl
  · exact (Job.Holds.add (coOver_getD h hl.1) (coOver_getD h hl.2)).run h2 hf hc
  · exact (Job.Holds.conj (coOver_getD h hl.1) (coOver_getD h hl.2)).run h2 hf hc
  · exact (Job.Holds.dbl (coOver_getD h hl) rfl).run h2 hf hc
  · refine .cons (Over.twice_add h2 (coOver_getD h hl.1) (coOver_getD h hl.2) _ (2 * c) _ hf ?_ rfl rfl rfl rfl) .nil
    rw [← hc]; simp only [Lane.den]; ring
  · exact .cons (CoOver.lift (p := (_, _)) (Over.neg (coOver_getD h hl)) E) .nil
  · exact .nil

/-- The numbers stand for the points in use and the spare points. -/
def Frame.Holds (s : Frame F) (p : List (Pt a b) × List (Pt a b)) : Prop :=
  List.Forall₂ (CoOver s.den) p.1 s.used ∧ List.Forall₂ (CoOver s.den) p.2 s.spare

variable {s : Frame F} {p : List (Pt a b) × List (Pt a b)}

theorem Level.ne_zero_iff (h2 : (2 : F) ≠ 0) (h : s.Holds p) {L : Level F}
    (hl : (∀ l ∈ L.used, l.Reads p.1) ∧ ∀ l ∈ L.idle, l.Reads (p.1 ++ p.2)) :
    (L.run a s).den ≠ 0 ↔ s.den ≠ 0 ∧ (∀ l ∈ L.used, l.Ok p.1) ∧ ∀ l ∈ L.idle, l.Ok (p.1 ++ p.2) := by
  simp only [Level.run, mul_ne_zero_iff, (others_spec _).2, List.prod_append]
  refine and_congr_right fun hf => ?_
  simp only [ne_eq, h2, not_false_eq_true, true_and, List.prod_eq_zero_iff, List.mem_map, not_exists, not_and]
  exact and_congr (forall₂_congr fun l hm => Lane.den_ne_zero_iff h2 hf h.1 (hl.1 l hm))
    (forall₂_congr fun l hm => Lane.den_ne_zero_iff h2 hf (List.rel_append h.1 h.2) (hl.2 l hm))

theorem lanes_correct (h2 : (2 : F) ≠ 0) {f E : F} (hf : f * (2 * E) ≠ 0) {ps : List (Pt a b)} {cs : List (Co F)}
    (h : List.Forall₂ (CoOver f) ps cs) {rest : List F} : ∀ {ls : List (Lane F)} {u : List F}, (∀ l ∈ ls, l.Reads ps) →
    List.Forall₂ (fun l d => l * d = E) u (ls.map (Lane.den cs) ++ rest) →
    List.Forall₂ (CoOver (f * (2 * E))) (ls.flatMap (Lane.results ps)) (List.zipWith (Lane.run a f cs E) u ls).flatten ∧
      List.Forall₂ (fun l d => l * d = E) (u.drop ls.length) rest
  | [], _, _, hm => ⟨by simp, hm⟩
  | l :: ls, _, hl, .cons e hm => by
    have ih := lanes_correct h2 hf h (fun l hm => hl l (List.mem_cons_of_mem _ hm)) hm
    exact ⟨List.rel_append (Lane.run_correct h2 hf h (hl l List.mem_cons_self) e) ih.1, ih.2⟩

theorem Level.correct (h2 : (2 : F) ≠ 0) (h : s.Holds p) {L : Level F}
    (hl : (∀ l ∈ L.used, l.Reads p.1) ∧ ∀ l ∈ L.idle, l.Reads (p.1 ++ p.2)) (hf : (L.run a s).den ≠ 0) :
    (L.run a s).Holds (L.points p) := by
  have u := lanes_correct h2 hf h.1 hl.1 (others_mul _)
  have v := lanes_correct h2 hf (List.rel_append h.1 h.2) (rest := []) hl.2 (by rw [List.append_nil]; exact u.2)
  exact ⟨List.rel_append (List.forall₂_map_right_iff.2 (h.1.imp fun _ _ hp => hp.lift _)) u.1,
    List.rel_append (List.forall₂_map_right_iff.2 (h.2.imp fun _ _ hp => hp.lift _)) v.1⟩

omit [DecidableEq F] in
theorem runLevels_den (net : List (Level F)) (s : Frame F) (h : (runLevels a s net).den ≠ 0) : s.den ≠ 0 := by
  induction net generalizing s with
  | nil => exact h
  | cons L net ih => exact left_ne_zero_of_mul (ih (L.run a s) h)

/-- STATUS: Any program of levels over common denominators, with sums, conjugate pairs, doubles, steps `2 R + T` by a
parabola, negations and bare factors in its lanes, used or idle: if the last denominator is nonzero, the numbers stand
for the points that the group law gives. -/
theorem runLevels_correct (h2 : (2 : F) ≠ 0) {net : List (Level F)} (h : s.Holds p) (hw : EveryLane Lane.Reads p net)
    (hf : (runLevels a s net).den ≠ 0) : (runLevels a s net).Holds (levelPoints p net) := by
  induction net generalizing s p with
  | nil => exact h
  | cons L net ih =>
    rw [everyLane_cons] at hw
    exact ih (Level.correct h2 h hw.1 (runLevels_den net _ hf)) hw.2 hf

/-- STATUS: The last denominator of a program of levels is nonzero exactly if the first one is and no lane of any level,
used or idle, is exceptional. -/
theorem runLevels_ne_zero_iff (h2 : (2 : F) ≠ 0) {net : List (Level F)} (h : s.Holds p)
    (hw : EveryLane Lane.Reads p net) :
    (runLevels a s net).den ≠ 0 ↔ s.den ≠ 0 ∧ EveryLane Lane.Ok p net := by
  induction net generalizing s p with
  | nil => simp [runLevels, EveryLane, EveryUsed, EveryIdle]
  | cons L net ih =>
    rw [everyLane_cons] at hw ⊢
    constructor
    · intro hf
      have h1 := runLevels_den net (L.run a s) hf
      have h3 := (Level.ne_zero_iff h2 h hw.1).1 h1
      exact ⟨h3.1, h3.2, ((ih (Level.correct h2 h hw.1 h1) hw.2).1 hf).2⟩
    · rintro ⟨hf, h₁, h₃⟩
      have h1 := (Level.ne_zero_iff h2 h hw.1).2 ⟨hf, h₁⟩
      exact (ih (Level.correct h2 h hw.1 h1) hw.2).2 ⟨h1, h₃⟩

/-- STATUS: What idle lanes change: the last denominator is nonzero exactly if it is so without them and none of them
is exceptional.  So one exceptional idle lane makes it zero. -/
theorem runLevels_idle_iff (h2 : (2 : F) ≠ 0) {net : List (Level F)} (h : s.Holds p)
    (hw : EveryLane Lane.Reads p net) :
    (runLevels a s net).den ≠ 0 ↔ (runLevels a s (dropIdle net)).den ≠ 0 ∧ EveryIdle Lane.Ok p net := by
  rw [runLevels_ne_zero_iff h2 h hw, runLevels_ne_zero_iff h2 h (everyLane_dropIdle.2 hw.1), everyLane_dropIdle,
    EveryLane, and_assoc]

/-- On `y^2 = x^3 + 17`: `(-2, 3) + (-1, 4) = (4, -9)` beside a lane that stays out of the product. -/
example : runLevels (0 : ℤ) ⟨1, [(-2, 6), (-1, 8)], []⟩ [⟨[.add 0 1], [.factor 1]⟩] =
    ⟨-2, [(-2 * 4, 6 * -8), (-1 * 4, 8 * -8), (4 * 4, 2 * -9 * -8)], []⟩ := by decide

/-- The same sum beside a copy of itself, over the denominator `2`. -/
example : runLevels (0 : ℤ) ⟨1, [(-2, 6), (-1, 8)], []⟩ [⟨[.add 0 1], [.add 0 1]⟩] =
    ⟨2, [(-2 * 4, 6 * 8), (-1 * 4, 8 * 8), (4 * 4, 2 * -9 * 8)], [(4 * 4, 2 * -9 * 8)]⟩ := by decide

/-- The same sum beside an idle lane that adds a point to itself: nothing is left. -/
example : runLevels (0 : ℤ) ⟨1, [(-2, 6), (-1, 8)], []⟩ [⟨[.add 0 1], [.add 0 0]⟩] =
    ⟨0, [(0, 0), (0, 0), (0, 0)], [(0, 0)]⟩ := by decide

end NistP
