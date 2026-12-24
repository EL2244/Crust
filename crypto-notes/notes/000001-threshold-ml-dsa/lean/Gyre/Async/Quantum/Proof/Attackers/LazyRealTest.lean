import Gyre.Async.Quantum.Proof.Attackers.LazyRealTree
open Gyre.Async.Hashed Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy.RealD
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ctx Classical
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
variable {D : ((i : ι) → X i) → Digs ℕ (V L)} {ok : Sd L → Prop} {c : C L} {o : ((i : ι) → X i) → C L} {u w μ₀ μ n : ℕ}
  {s : Sd L} {γ : Type}
def vals (c : C L) (s : Sd L) (prev : List Shape) : List Val := .mask 60 :: c.layout s prev
def cut (c : C L) (s : Sd L) (prev : List Shape) (x : Val → V L) (v : Val) : V L := if v ∈ vals c s prev then x v else 0
theorem cut_eq {prev} (x : Val → V L) : ∀ v ∈ Val.mask 60 :: c.layout s prev, x v = cut c s prev x v :=
  fun _ h => (if_pos h).symm
theorem cut_congr {prev} {x y : Val → V L} (h : ∀ v ∈ vals c s prev, x v = y v) : cut c s prev x = cut c s prev y :=
  funext fun v => by unfold cut; split <;> simp [*]
theorem mem_cols {prev col v} (h : col ∈ c.cols s prev) (hv : some v ∈ col) : v ∈ c.layout s prev := by
  simp only [Ctx.cols, List.mem_flatMap, List.mem_map] at h
  obtain ⟨vs, hvs, k, -, rfl⟩ := h
  obtain ⟨g, -, e⟩ := List.mem_map.1 hv
  have m := List.mem_of_getElem? e
  simp only [Ctx.parts, List.mem_cons, List.not_mem_nil, or_false] at hvs
  simp only [Ctx.layout, List.mem_append]
  rcases hvs with rfl | rfl | rfl
  · simp only [List.mem_singleton] at m; subst m; exact .inr (List.mem_map.2 ⟨_, by simp, rfl⟩)
  · rcases List.mem_append.1 m with m | m
    · exact .inl (.inl m)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
      exact .inr (List.mem_map.2 ⟨k, by simp at hk ⊢; omega, rfl⟩)
  · exact .inl (.inr m)
theorem colVals_congr {prev} {x y : Val → V L} (h : ∀ v ∈ c.layout s prev, x v = y v) :
    c.colVals s prev x = c.colVals s prev y :=
  List.map_congr_left fun col hc => List.map_congr_left fun z hz => by
    cases z
    exacts [rfl, h _ (mem_cols hc hz)]
def sums (s : Sd L) (W : ℕ → V L →ₗ[Fq] V L) (cv : List (List (V L))) : List (V L) :=
  (List.range (s.f + 1)).map fun g => weighCols W (cv.map (·.getD g 0))
variable (hD : RdD D) (hR : Rds ok c μ₀ μ o) (hz : Sized c u w s) (way : Way (V L))
include hR hz
omit hD in
theorem rd_stream (b i l κ prev) {g : ((i : ι) → X i) → γ} (e : ∀ t t', (∀ v ∈ vals c s prev,
    (o t).strm s b i l κ (.point v) = (o t').strm s b i l κ (.point v)) → g t = g t') : Rd u g := by
  simpa using Rd.list (L := vals c s prev) (k := u) (fun v _ => hR.strm s b i l κ (.point v)) (hz.layout prev) e
omit hD in
theorem rd_cols (b i l κ prev) : Rd u fun t => c.colVals s prev fun v => (o t).strm s b i l κ (.point v) :=
  rd_stream hR hz b i l κ prev fun _ _ e => colVals_congr fun v hv => e v (List.mem_cons_of_mem _ hv)
omit hD in
theorem rd_scored (i H l k) : Rd (2 * μ₀ + u) fun t => scored (tab c (o t)) way s i H l k := by
  have := ((hR.coefW s i H.prev H.N H.roots).pair (hR.colW s i H.prev H.N (H.roots.take s.n))).pair (rd_cols hR hz H.b i l k H.prev)
  rw [two_mul]
  exact this.comp fun y => decide (weighted y.1.1 (way.total l) + weighted y.1.1 (sums s y.1.2 y.2) =
    c.evalAt s.f (H.shown.getD 3 []) l)
include hD
theorem rd_agree (i H l h k) : Rd (1 + (2 * μ₀ + u)) fun t => Hashed.agree (D t) (tab c (o t)) way s i H l h k :=
  band ((hD.leaf (keyLeaf s H.b i l k) 0).comp fun d => decide ((way.leaf l h).getLast? = some d)) (rd_scored hR hz way i H l k)
theorem rd_valid (i H l h lf) : Rd (18 + μ₀) fun t => Hashed.valid (D t) (tab c (o t)) way s i H l h lf := by
  have h1 := Rd.app (m := 9) (fun t z => leads (D t) way s i H l z) (rd_stub hD lf) fun _ => rd_leads hD way hz.n i H l _
  exact ((h1.pair (rd_rooted hD c way hz.n i H l)).pair (hR.colW s i H.prev H.N (H.roots.take s.n))).comp fun y =>
    decide (lf.h = h) && y.1.1 && c.sliceOk s i H l lf.frag && y.1.2 && decide (weighCols y.2 lf.frag = evalCol (way.total l) h)
theorem rd_testHere (x i H l) (lvs : List (Leaf ℕ (V L))) : Rd (1 + (2 * μ₀ + u)) fun t => Hashed.testHere (D t) (tab c (o t)) x way s i H l lvs :=
  (rd_agree hD hR hz way i H l ((lvs.map fun z : Leaf ℕ (V L) => z.h).headD 0) ((c.keyFrom s lvs).headD 0)).comp (c.onHeld .none x s H && ·)
theorem rd_helpFrom (x b i H r h) : Rd (19 + 3 * μ₀ + 2 * u) fun t => Hashed.helpFrom (D t) (tab c (o t)) x way s b i H r h := by
  refine Rd.bind₀ (o := x.frame s h (6, none, b, i)) fun y _ => ?_
  cases y <;> try exact Rd.const _
  rename_i k lf _
  refine Rd.mono (n := 18 + μ₀ + (1 + (2 * μ₀ + u)) + u) ?_ (by omega)
  exact Rd.cond (band (rd_valid hD hR hz way i H h r lf) (rd_agree hD hR hz way i H h r k))
    ((rd_cols hR hz H.b i h k H.prev).comp fun cv => some (List.zipWith (· + ·) lf.frag (cv.map (evalCol · r))))
    (Rd.const none)
theorem rd_pass (hok : ok s) (hμ : μ₀ ≤ μ) (i H l key item) :
    Rd (393 + 3 * μ + 3 * μ₀ + 2 * u) fun t => Hashed.pass (D t) (tab c (o t)) way s i H l key item := by
  refine gate (a := nOk s i H.N) (fun e => ?_) fun e t => by simp [Hashed.pass, e]
  have hN : H.N.length ≤ 128 := by
    simp only [nOk, Bool.and_eq_true, decide_eq_true_eq] at e; have := hz.f; omega
  have f1 : Rd (3 * μ) fun t => (List.range 3).map fun k => (o t).forms s i H.prev H.N H.roots H.masked k :=
    Rd.map (fun k _ => (hR.forms s i H.prev H.N H.roots H.masked k hok hN).mono (by split <;> omega)) (by simp)
  have f2 : Rd u fun t => cut c s H.prev ((tab c (o t)).ptFrom s i H l key item) :=
    rd_stream hR hz H.b i l (key.headD 0) H.prev fun t t' e => cut_congr fun v hv => congrArg (· + _) (e v hv)
  have f3 := rd_rootOn hD hz.n H.b i l (r := c.mkRoot s i H.prev H.N l key item) (by
    have := members_le hz.n; simp [Ctx.mkRoot]; omega)
  have f4 : Rd (3 * μ + u) fun t => (List.range 3).map fun k =>
      ((o t).forms s i H.prev H.N H.roots H.masked k).ev ((tab c (o t)).ptFrom s i H l key item) :=
    (f1.pair f2).factor fun t t' e => List.map_congr_left fun k hk => by
      obtain ⟨e5, e6⟩ := Prod.mk.inj e
      unfold Form.ev
      rw [hR.formsDealt t _ _ _ _ _ _ _ _ _ (cut_eq _), hR.formsDealt t' _ _ _ _ _ _ _ _ _ (cut_eq _), e6,
        List.map_inj_left.1 e5 k hk]
  have := ((((hR.colW s i H.prev H.N (H.roots.take s.n)).pair (rd_rooted hD c way hz.n i H l)).pair
    (rd_scored hR hz way i H l (key.headD 0))).pair f3).pair f4
  refine (this.factor fun t t' e => ?_).mono (by omega)
  simp only [Prod.mk.injEq, List.map_inj_left] at e
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := e
  have key' (t) : Hashed.pass (D t) (tab c (o t)) way s i H l key item =
      ((decide (way.total l = c.total ((o t).colW s i H.prev H.N (H.roots.take s.n)) s H.prev (c.itemAt s i H.prev H.N l item) ∧
        (H.shown.getD 3 []).length = s.f + 1) && rooted (D t) c way s i H l && scored (tab c (o t)) way s i H l (key.headD 0)) &&
      decide (l ≠ i ∧ l ∈ s.members ∧ key.length = s.f + 1 ∧ item.length = (c.itemVals s i H.prev H.N l).length) &&
      nOk s i H.N && decide (rootOf H l = rootOn (D t) s H.b i l (c.mkRoot s i H.prev H.N l key item)) &&
      (List.range 3).all (fun k => decide ((H.shown.getD k []).length = s.f + 1 ∧ c.evalAt s.f (H.shown.getD k []) l =
        ((o t).forms s i H.prev H.N H.roots H.masked k).ev ((tab c (o t)).ptFrom s i H l key item))) &&
      decide ((H.shown.getD 0 []).headD 0 * (H.shown.getD 1 []).headD 0 = (H.shown.getD 2 []).headD 0)) := rfl
  rw [key', key', e1, e2, e3, e4]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil]
  rw [e5 0 (by simp), e5 1 (by simp), e5 2 (by simp)]
end Gyre.Async.Quantum.Lazy.RealD
