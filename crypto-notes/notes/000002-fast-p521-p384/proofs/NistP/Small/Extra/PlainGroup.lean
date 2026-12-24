import NistP.Small.Extra.Spare
import NistP.Small.Extra.Portable
/-! # One group of claims over the portable machine (statement) -/
namespace NistP.Small.Extra
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Expect.Batch
open Isa.Sym (Trie)
open NistP.SmallBase.Trace (Atoms Sig RTree Poly DT)
open NistP.SmallBase.Words.Modulus (Gives idFn)
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p} {F : Calls} {R : C.S} {x : List W}

def GroupedPlain (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (c : Case) : Prop :=
  ∀ ι x z, Batch.Given C ι c x z → AnswersPlain C X P (group D c) (groupGiven D c) ι fun out => ∃ o, out = [[o]] ∧ Batch.Outcome C D.consts c x z o

/-- fastp_group ends, keeps to the two arrays of its driver, and returns an outcome that is true of the claims; G's tables are given as they lie. -/
def CheckedPlain (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (c : Case) : Prop :=
  ∀ ι z, Claims C D ι c z → SmallBase.Words.ActsOn P (group D c).entry (fun w => ∀ g ∈ claimsGiven D c, g.Holds (Seam.flat X D.form.limbs) ι w) fun _ y =>
    ∃ o, Shows X (y.getLastD 0 :: y.dropLast) (resultWant 0) [[o]] ∧ Batch.Outcome C D.consts c (fun h => bigEndian (ι h)) z o

theorem GroupedPlain.checked {P c} (h : GroupedPlain C D X P c) (ok : spareOk C D = true) : CheckedPlain C D X P c := fun _ z I Y m args w ld ins pw G => by
  obtain ⟨ι', a, b⟩ := I.given (X := X) ok
  refine (h ι' _ z a Y m args w ld ins pw fun g hg => ?_).mono fun _ _ ⟨p, q, y, ⟨_, s, o, e, t⟩, r⟩ => ⟨p, q, y, ⟨o, e ▸ s, t⟩, r⟩
  have := b w G g hg
  simp only [groupGiven, Dump.bytesGiven, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | rfl | rfl <;> exact this

def laidLane (L k h : ℕ) : Lane := ⟨"table", (List.range k).map fun e => .elem 0 (List.range' (2 * L * e + h * L) L), [.data k (Text.spread L 0 k h) 0], []⟩
def keptLane (a L : ℕ) : Lane := ⟨"", [.elem 0 (List.range' a L)], [.elem 0 (List.range' a L) (.var 0)], []⟩
def placed (L k h : ℕ) : Bool := (List.range k).all fun i => (List.range L).all fun j => (Text.spread L 0 k h)[inFours L k i j]? == some (2 * L * i + h * L + j)

theorem id_words {n} {l : List ℕ} (h : ∀ i ∈ l, i < n) : words ((List.range n).map (((idFn n).eval F x).getD · 0)) l = words x l :=
  List.map_congr_left fun j hj => by simp [h j hj, idFn, Fn.eval, Cert.Inv.nodesTo, Atom.eval, Fn.nodes_in F (⟨n, [], _⟩ : Fn) x _ (h j hj)]

theorem laid_lane {cls L k h} (hk : k ≠ 0) (hh : h < 2) (l : (cls 0).most.length = L) (p : placed L k h = true) :
    (laidLane L k h).Holds (limbFormat C.p cls (inFours L)) (ideal C R) x ((List.range (2 * L * k)).map (((idFn (2 * L * k)).eval F x).getD · 0)) := by
  haveI : NeZero C.p := ⟨C.p_prime.ne_zero⟩
  refine Lane.named (by simp [laidLane]) ?_
  rintro vs hv - _ (_ | ⟨_, ⟨⟩⟩)
  have len : vs.length = k := by simpa [laidLane] using hv.length_eq.symm
  have at' (i) (hi : i < vs.length) : Arg.Holds (limbFormat C.p cls (inFours L)) x (.elem 0 (List.range' (2 * L * i + h * L) L)) vs[i] := by
    simpa [laidLane] using hv.get (i := i) (by simpa [laidLane, len] using hi) hi
  have fl : (vs.map (·.2)).flatten = vs.map (·.1.val) := by
    rw [show vs.map (·.2) = vs.map fun v => [v.1.val] from List.map_congr_left fun v hv => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv; exact (at' i hi).2]
    clear at' hv len; induction vs <;> simp_all
  simp only [laidLane, Out.Holds, Format.has, if_neg hk, ideal, gives, List.getD_cons_zero, fl, limbFormat, List.length_map, l]
  refine ⟨len.le, fun i hi => ?_⟩
  simp only [placed, List.all_eq_true, List.mem_range, beq_iff_eq] at p
  have e (y : List W) : words (words y (Text.spread L 0 k h)) ((List.range L).map (inFours L k i)) = words y (List.range' (2 * L * i + h * L) L) := by
    simp only [words, List.map_map, List.range'_eq_map_range]
    exact List.map_congr_left fun j hj => by simp [List.getD_eq_getElem?_getD, p i (len ▸ hi) j (List.mem_range.1 hj)]
  rw [e, id_words fun j hj => by
    have := List.mem_range'_1.1 hj; have := Nat.mul_le_mul_left (2 * L) (Nat.succ_le_of_lt (len ▸ hi : i < k)); have := Nat.mul_le_mul_right L (Nat.le_of_lt_succ hh); rw [Nat.mul_succ] at *; omega]
  exact ⟨(at' i hi).1.1, by rw [(at' i hi).1.2]; simp [hi]⟩

theorem kept_lane {a L n} (le : a + L ≤ n) : (keptLane a L).Holds X (ideal C R) x ((List.range n).map (((idFn n).eval F x).getD · 0)) := by
  refine Lane.plain ?_
  rintro _ (_ | ⟨h, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  simpa only [Out.Holds, Expr.value, List.getD_cons_zero, id_words fun _ h => (List.mem_range'_1.1 h).2.trans_le le] using h.1

omit rt in
theorem _root_.NistP.Small.Text.Units.wider {P T jobs jobs'} {aids : List Fn} (U : Units P T jobs) (w : wfTable 0 (T ++ aids.map some) = true) (s : ∀ j ∈ jobs', j ∈ jobs) : Units P (T ++ aids.map some) jobs' :=
  ⟨w, fun F M Y j hj => U.2 F ⟨M.1, fun i g e => M.2 i g (by
    have lt : i < T.length := by by_contra c; simp [fnAt, List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
    rwa [fnAt, List.getElem?_append_left lt])⟩ Y j (s j hj)⟩

/-- STATUS: if the checks on paths pass, fastp_group over the portable machine returns a true outcome. -/
theorem grouped_plain {R : ℕ} (ok : D.Ok C R) {P T jobs lanes le} {A : Atoms} {K : Key} {means inl laws late c} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true)
    (e : (groupTrees (K.consts true) c C.gx C.gy).bt A false = late) (h : (decide (D.key = K) && decide (c.count ≤ 100) && decide (C.gx < C.p) && decide (C.gy < C.p)) = true)
    (w : Covered inl P rules (taken true (jobs.map (·.sum))) (group D c).entry late.paths (context A le means laws .nil (numbered [])) (groupGiven D c)
      (plainAims 0 D.form.size (D.constant 4) [] late late)) : GroupedPlain C D X P c := fun ι x z g => by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, few⟩, gx⟩, gy⟩ := h
  rw [← D.consts_key] at e
  obtain ⟨a, b⟩ := g.base.2.2.unique C.G_isAff
  have a : x 4002 = C.gx := by simpa [Nat.mod_eq_of_lt g.base.1, Nat.mod_eq_of_lt gx] using congrArg ZMod.val a
  have b : x 4003 = C.gy := by simpa [Nat.mod_eq_of_lt (show x 4003 < C.p from g.base.2.1), Nat.mod_eq_of_lt gy] using congrArg ZMod.val b
  exact plain_covered (D := D) (E := groupTrees (D.consts true) c C.gx C.gy) (G := group D c) hl hb U L S ⟨e, e⟩ rfl w
    (fun ι' s => .inl (by rw [← a, ← b]; exact Batch.group_real (ok.of true) (g.congr few s)))

omit rt in
def groupSurvey (hunt : Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (jobs : List Job) (D : Dump) (P : Program) (c : Case) (x y : ℕ) : Stocks :=
  let tree (look) (S : Sig (Option Poly) (Option DT)) := BT.of look (Expect.Batch.group (Expect.lift (Expect.cap S)) (D.consts true) c x y)
  Text.survey [.mk hunt (context {} le means .nil .nil .nil) (·.ok inl 4 means) (groupGiven D c) (pathEnv P rules (taken true (jobs.map (·.sum))) (group D c).entry) (group D c).entry
    fun look S => ((tree look S).paths, plainAims 0 D.form.size (D.constant 4) [] (tree look S) (tree look S))]

end NistP.Small.Extra
