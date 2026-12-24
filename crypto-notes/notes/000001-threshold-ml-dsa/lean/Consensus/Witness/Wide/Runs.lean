import Consensus.Witness.Wide.Variant
/-! # Runs of the wider game: an honest run, and controls

Members hold the keys 0 to 3, and all views lie in epoch 0. -/
noncomputable section
namespace Consensus.Witness.Wide
open Common Consensus.Wide

/-- A header whose digest is `dig 3 tag`, with its parent given by its tag. -/
def blk (height : U64) (parent tag : Fin 256) : Header := ⟨height, dig 3 parent, dig 3 0, nothing, dig 2 tag⟩
def b0 : Header := ⟨0, nothing, nothing, names 4 3, dig 2 0⟩
def T4 : Term := ⟨b0, committee [(1, 0), (2, 1), (3, 2), (4, 3)]⟩
def d0 : Header := ⟨0, nothing, nothing, names 1 0, dig 2 0⟩
def T1 : Term := ⟨d0, committee [(1, 0)]⟩
/-- The proposal, or the context, of view w and parent view u that names the header h. -/
def pr (w u : U64) (h : Header) : Proposal := ⟨0, w, u, (digest toy₂ h).1⟩
def base (l : Log) : WLog := l.map fun x => (.base x.1, x.2)
def start (T : Term) (leak : List ℕ) : WLog := base (draws T.size ++ [(.launch T.turn, none)] ++ leaks leak)
def read (x : Header) (c : Proposal) : WLog := [(.read x c x.body.1, none)]
def notar (T : Term) (js : List ℕ) (w u : U64) (y x : Header) (l : List (Subject × Cert) := []) : WLog :=
  base (votes T 0 js (.notarize (pr w u x)) ⟨x, y, l⟩)
def nulls (T : Term) (js : List ℕ) (w : U64) : WLog := base (votes T 0 js (.nullify 0 w) ⟨T.turn, T.turn, []⟩)
/-- The members js certify on the notarization signed by ks. -/
def certs (T : Term) (js ks : List ℕ) (w u : U64) (y x : Header) : WLog :=
  js.map fun j => (.certify j T j (pr w u x) ⟨x, y, [(.notarize (pr w u x), cert T ks)]⟩, none)
def finals (T : Term) (js : List ℕ) (w u : U64) (x : Header) (l : List (Subject × Cert) := []) : WLog :=
  base (votes T 0 js (.finalize (pr w u x)) ⟨x, x, l⟩)
def takes (T : Term) (js : List ℕ) (w u : U64) (x : Header) : WLog := base (accepts T x (.finalized 0 w u (cert T js)))
/-- A whole view: the members js read, notarize, certify and finalize x, and x is accepted. -/
def view (T : Term) (js : List ℕ) (w u : U64) (y x : Header) (l : List (Subject × Cert) := []) : WLog :=
  read x (pr w u y) ++ notar T js w u y x l ++ certs T js js w u y x ++ finals T js w u x ++ takes T js w u x

def b1 := blk 1 0 1
def b2 := blk 2 1 2
def b3 := blk 3 2 3
def b4 := blk 4 3 4
def b5 := blk 5 4 5
/-- A rival of b1, and a child of the rival. -/
def c1 := blk 1 0 6
def c2 := blk 2 6 7
def us (T : Term) := [hd T.turn, hd b1, hd b2, hd b3, hd b4, hd b5, hd c1, hd c2, cd T.seats]

/-! ## An honest run

Spans of three views, epochs of six heights. View 2 is notarized before view 1 is certified. Member 2 nullifies view 2 and
finalizes view 3 once it has seen view 2 finalized. Member 1 leads from view 4 and votes there before view 3 is
certified. One nullification at view 5 covers view 6, and view 8 repeats the last block. -/
def steps : WLog :=
  start T4 [] ++ read b1 (pr 1 0 b0) ++ notar T4 [0, 1, 2, 3] 1 0 b0 b1 ++
  read b2 (pr 2 1 b1) ++ notar T4 [0, 1, 2, 3] 2 1 b1 b2 ++
  certs T4 [0, 1, 2, 3] [0, 1, 2] 1 0 b0 b1 ++ finals T4 [0, 1, 2, 3] 1 0 b1 ++ nulls T4 [2] 2 ++
  certs T4 [0, 1, 2, 3] [0, 1, 3] 2 1 b1 b2 ++ finals T4 [0, 1, 3] 2 1 b2 ++
  read b3 (pr 3 2 b2) ++ notar T4 [0, 1, 2] 3 2 b2 b3 ++ read b4 (pr 4 3 b3) ++ notar T4 [1] 4 3 b3 b4 ++
  certs T4 [0, 1, 2] [0, 1, 2] 3 2 b2 b3 ++ finals T4 [0, 1] 3 2 b3 ++
  finals T4 [2] 3 2 b3 [(.finalize (pr 2 1 b2), cert T4 [0, 1, 3])] ++
  notar T4 [0, 2] 4 3 b3 b4 ++ certs T4 [0, 1, 2] [0, 1, 2] 4 3 b3 b4 ++ finals T4 [0, 1, 2] 4 3 b4 ++
  nulls T4 [0, 1, 2] 5 ++ read b5 (pr 7 4 b4) ++ notar T4 [0, 1, 2] 7 4 b4 b5 [(.nullify 0 5, cert T4 [0, 1, 2])] ++
  certs T4 [0, 1, 2] [0, 1, 2] 7 4 b4 b5 ++ notar T4 [0, 1, 2] 8 7 b5 b5 ++ certs T4 [0, 1, 2] [0, 1, 2] 8 7 b5 b5 ++
  finals T4 [0, 1, 2] 8 7 b5 ++ takes T4 [0, 1, 2] 3 2 b3 ++ takes T4 [0, 1, 2] 8 7 b5
def hints := [pr 1 0 b0, pr 1 0 b1, pr 2 1 b1, pr 2 1 b2, pr 3 2 b2, pr 3 2 b3, pr 4 3 b3, pr 4 3 b4, pr 7 4 b4, pr 7 4 b5]
theorem good (d : Bool) : goodW whole (mode 3 1 d) (chain₂ 6) hints (us T4) steps.reverse = true := by
  cases d <;> decide +kernel
theorem taken {log : Log} {T : Term} {x : Header} (h : Trusted log T.turn)
    (a : (fewB real log T && acceptedB log T x) = true) : Trusted log x :=
  .few h ((acceptedB_iff ..).1 (Bool.and_eq_true_iff.1 a).2) (few (v := real) (Bool.and_eq_true_iff.1 a).1)
/-- At some time key i had voted for p while no validator had certified anything in the parent view. -/
def Early (W : WLog) (T : Term) (i : ℕ) (p : Proposal) : Prop :=
  ∃ e, e <:+ W ∧ Cast e T i i (.notarize p) ∧ ∀ i' j' r, Certified e T i' j' r → r.view < p.parent
theorem early {W : WLog} {T i p} (k : ℕ) (h : (decide (Cast (W.drop k) T i i (.notarize p)) && (W.drop k).all fun
    | (.certify _ _ _ r _, _) => decide (r.view < p.parent)
    | _ => true) = true) : Early W T i p := by
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨_, List.drop_suffix k W, of_decide_eq_true h.1, fun _ _ _ ⟨_, _, m⟩ => of_decide_eq_true (h.2 _ m)⟩
/-- With full or with deferred tests, the run is an outcome of the game with no forgery and no collision. It holds an early
vote inside a span and one at the start of a span, a finalize vote above a nullify vote of its span, and a trusted last
block. -/
theorem run (d : Bool) : ∃ (M : Mode) (G : Setting) (n : ℕ) (A : Wide.Adversary) (W : WLog) (T : Term) (h : Header)
    (p p' r : Proposal), M.deferred T 0 = d ∧ M.span T 0 = 3 ∧ W ∈ (Env.closed.law (Wide.play M G n A)).support ∧ Run M G W ∧
    Did W.calls (.launch T.turn) ∧ Few W.calls T ∧ Early W T 0 p ∧ p.view = 2 ∧ p.parent = 1 ∧ Early W T 1 p' ∧
    p'.view = 4 ∧ p'.parent = 3 ∧ Cast W T 2 2 (.nullify 0 2) ∧ Cast W T 2 2 (.finalize r) ∧ r.view = 3 ∧
    Accepted W.calls T h ∧ IsLast G.length h.height ∧ Trusted W.calls h := by
  have R := (runV (mode_fits _ _ _) (by decide) (good d)).run
  exact ⟨_, _, 4, _, _, T4, b5, pr 2 1 b2, pr 4 3 b4, pr 3 2 b3, rfl, rfl, in_supportW steps R (by decide +kernel), R,
    by decide +kernel, few (v := real) (by decide +kernel), early 57 (by decide +kernel), rfl, rfl,
    early 35 (by decide +kernel), rfl, rfl, by decide +kernel, by decide +kernel, rfl, by decide +kernel,
    by decide +kernel, taken (T := T4) (.genesis (by decide +kernel)) (by decide +kernel)⟩

/-! ## Controls -/

theorem broken {v M n x y} (T : Term) (ps) (steps : WLog) (hM : M.Fits) (hn : 2 ≤ n)
    (h : goodW v M (chain₂ n) ps (us T) steps.reverse = true) (hx : Trusted (WLog.calls steps.reverse) T.turn →
      Trusted (WLog.calls steps.reverse) x ∧ Trusted (WLog.calls steps.reverse) y)
    (h0 : Did (WLog.calls steps.reverse) (.launch T.turn)) (e : x.height = y.height ∧ x ≠ y) : ¬ CoreV v := fun c => by
  obtain ⟨a, b⟩ := hx (.genesis h0)
  refine (c _ _ _ (runV hM hn h)).1 ⟨x, y, a, b, fun c => ?_, fun c => ?_⟩ <;> rcases above_height c with c | c
  exacts [e.2 c, c.ne e.1, e.2 c.symm, c.ne' e.1]
def fetch (x y : Header) : WLog := base [(.fetch x y, none)]
def cs := [pr 1 0 b0, pr 1 0 b1, pr 2 1 b1, pr 2 1 b2, pr 2 1 c1, pr 2 0 b0, pr 3 2 c1, pr 1 0 d0]

/-- View 1 is nullified and certified too. View 2 is finalized on it, and view 4 skips the span. -/
def noGateRun : WLog := start T4 [3] ++ notar T4 [0, 1, 2] 1 0 b0 b1 ++ nulls T4 [0, 1] 1 ++
  certs T4 [0, 1, 2] [0, 1, 2] 1 0 b0 b1 ++ view T4 [0, 1, 2] 2 1 b1 b2 ++
  view T4 [0, 1, 2] 4 0 b0 c1 [(.nullify 0 1, cert T4 [0, 1, 3])] ++ fetch b2 b1
theorem noGate : ¬ CoreV { gate := false } :=
  broken (M := mode 3 9 false) (n := 8) (x := b1) (y := c1) T4 cs noGateRun (mode_fits _ _ _) (by decide) (by decide +kernel)
    (fun h => ⟨.parent (x := b2) (taken (T := T4) h (by decide +kernel)) (by decide +kernel),
      taken (T := T4) h (by decide +kernel)⟩) (by decide +kernel) (by decide +kernel)
/-- The same, with the nullify votes cast after the finalize votes. -/
def noOrderRun : WLog := start T4 [3] ++ notar T4 [0, 1, 2] 1 0 b0 b1 ++
  certs T4 [0, 1, 2] [0, 1, 2] 1 0 b0 b1 ++ view T4 [0, 1, 2] 2 1 b1 b2 ++ nulls T4 [0, 1] 1 ++
  view T4 [0, 1, 2] 4 0 b0 c1 [(.nullify 0 1, cert T4 [0, 1, 3])] ++ fetch b2 b1
theorem noOrder : ¬ CoreV { order := false } :=
  broken (M := mode 3 9 false) (n := 8) (x := b1) (y := c1) T4 cs noOrderRun (mode_fits _ _ _) (by decide) (by decide +kernel)
    (fun h => ⟨.parent (x := b2) (taken (T := T4) h (by decide +kernel)) (by decide +kernel),
      taken (T := T4) h (by decide +kernel)⟩) (by decide +kernel) (by decide +kernel)
/-- One nullification of the first span skips a block that is final in the second. -/
def noSpanRun : WLog := start T4 [] ++ nulls T4 [0, 1, 2] 1 ++
  view T4 [0, 1, 2] 4 0 b0 b1 [(.nullify 0 1, cert T4 [0, 1, 2])] ++
  view T4 [0, 1, 2] 7 0 b0 c1 [(.nullify 0 1, cert T4 [0, 1, 2])]
theorem noSpan : ¬ CoreV { span := false } :=
  broken (M := mode 3 9 false) (n := 8) (x := b1) (y := c1) T4 cs noSpanRun (mode_fits _ _ _) (by decide) (by decide +kernel)
    (fun h => ⟨taken (T := T4) h (by decide +kernel), taken (T := T4) h (by decide +kernel)⟩)
    (by decide +kernel) (by decide +kernel)
/-- Under deferred tests the rival is notarized in view 2 and never tested, and view 3 is finalized on it. -/
def untested (T : Term) (js : List ℕ) : WLog := start T [] ++ view T js 1 0 T.turn b1 ++ read c1 (pr 2 1 b1) ++
  notar T js 2 1 b1 c1 ++ view T js 3 2 c1 c2 ++ fetch c2 c1
theorem noInside : ¬ CoreV { inside := false } :=
  broken (M := mode 3 9 true) (n := 8) (x := b1) (y := c1) T4 cs (untested T4 [0, 1, 2]) (mode_fits _ _ _) (by decide)
    (by decide +kernel) (fun h => ⟨taken (T := T4) h (by decide +kernel),
      .parent (x := c2) (taken (T := T4) h (by decide +kernel)) (by decide +kernel)⟩) (by decide +kernel) (by decide +kernel)
theorem noLeader : ¬ CoreV { leader := false } :=
  broken (M := mode 2 3 true) (n := 8) (x := b1) (y := c1) T4 cs (untested T4 [0, 1, 2]) (mode_fits _ _ _) (by decide)
    (by decide +kernel) (fun h => ⟨taken (T := T4) h (by decide +kernel),
      .parent (x := c2) (taken (T := T4) h (by decide +kernel)) (by decide +kernel)⟩) (by decide +kernel) (by decide +kernel)
theorem noEarly : ¬ CoreV { early := false } :=
  broken (M := mode 2 0 true) (n := 8) (x := b1) (y := c1) T1 cs (untested T1 [0]) (mode_fits _ _ _) (by decide)
    (by decide +kernel) (fun h => ⟨taken (T := T1) h (by decide +kernel),
      .parent (x := c2) (taken (T := T1) h (by decide +kernel)) (by decide +kernel)⟩) (by decide +kernel) (by decide +kernel)
/-- The rival is proposed on view 1, and its context names the parent c. -/
def rival (c : Proposal) : WLog := start T4 [] ++ view T4 [0, 1, 2] 1 0 b0 b1 ++ read c1 c ++
  notar T4 [0, 1, 2] 2 1 b1 c1 ++ certs T4 [0, 1, 2] [0, 1, 2] 2 1 b0 c1 ++ finals T4 [0, 1, 2] 2 1 c1 ++
  takes T4 [0, 1, 2] 2 1 c1
theorem noContext : ¬ CoreV { context := false } :=
  broken (M := mode 3 9 true) (n := 8) (x := b1) (y := c1) T4 cs (rival (pr 2 0 b0)) (mode_fits _ _ _) (by decide)
    (by decide +kernel) (fun h => ⟨taken (T := T4) h (by decide +kernel), taken (T := T4) h (by decide +kernel)⟩)
    (by decide +kernel) (by decide +kernel)
theorem noTest : ¬ CoreV { test := false } :=
  broken (M := mode 3 9 true) (n := 8) (x := b1) (y := c1) T4 cs (rival (pr 2 1 b1)) (mode_fits _ _ _) (by decide)
    (by decide +kernel) (fun h => ⟨taken (T := T4) h (by decide +kernel), taken (T := T4) h (by decide +kernel)⟩)
    (by decide +kernel) (by decide +kernel)
theorem noCause : ¬ CoreV { cause := false } :=
  broken (M := mode 3 9 true) (n := 2) (x := b1) (y := c1) T4 cs (rival (pr 2 1 b1)) (mode_fits _ _ _) (by decide)
    (by decide +kernel) (fun h => ⟨taken (T := T4) h (by decide +kernel), taken (T := T4) h (by decide +kernel)⟩)
    (by decide +kernel) (by decide +kernel)

end Consensus.Witness.Wide
