import NistP.Small.Rust.Over
import NistP.Small.Text.Survey
import NistP.Small.Check.Twice
/-! # Functions over the assembly that branch once more, on their status, from the statements of the executor -/
namespace NistP.Small.Text
variable [Routines]
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym
open NistP.SmallBase.Words.Modulus (Gives)
variable {C : Curve} {D : Dump} {X : Format C.p} {F : Calls}

theorem cat_value {σ : ℕ → W} {r : Rev} (S : Sats F σ r) {x c} (h : catOf r x = some c) : x.eval σ = catEval σ c := by
  cases x <;> [cases h; rename_i i]
  obtain ⟨⟨j, s⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases s <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact S _ m
theorem same_cells {σ τ : ℕ → W} {r s : Rev} {next} (S : Sats F σ r) (T : Sats F τ s) (agree : ∀ {y : Atom}, y.lt next = true → y.eval τ = y.eval σ) :
    ∀ {l m}, sameCells r s next l m = true → m.map (·.eval τ) = l.map (·.eval σ)
  | [], [], _ => rfl
  | x :: l, y :: m, h => by
    simp only [sameCells, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true] at h
    rw [List.map_cons, List.map_cons, same_cells S T agree h.2]
    congr 1
    rcases h.1 with ⟨rfl, b⟩ | ⟨c, e, e', b⟩
    · exact agree (by simpa using below_all b)
    · rw [cat_value S e, cat_value T e']
      exact den_congr (v := .cat c) fun q hq => agree (List.all_eq_true.1 (below_all b) q hq)

theorem twice_call {P Y} {u : Sum} {ws paths k π h m args x ks n out} (G : ∀ w ∈ ws, w.Good P Y F u) (c : twiceAt ws paths k π h = true) {a} (ea : ws[h.1]? = some a)
    (ld : P.Loaded m) (I : Sym.Ins m u.objs u.params args x) (pw : (u.params.zip args).Pairwise (PairOk u)) (lt : π.length < (turnedOut π.length a.π a.outs).length) (oc : Expect.Outcomes ks π)
    (s1 : Shows X (((turnedOut π.length a.π a.outs).take π.length).map (·.eval (a.at F x))) (testsWant π.length) ks)
    (s2 : Shows X ((results π.length (turnedOut π.length a.π a.outs)).map (·.eval (a.at F x))) (resultWant n) out) (sh : out.headD [] = [0] ∨ out = refusal n) :
    ∃ r, Shows X (r.getLastD 0 :: r.dropLast) (resultWant n) out ∧ Edge.Call P Y u.name args m (u.Gives m args r) := by
  have ga := G a (List.mem_of_getElem? ea)
  obtain ⟨_, _ | ⟨j, i, i'⟩⟩ := h <;> simp only [twiceAt, ea, Option.any_some, beq_iff_eq] at c
  · subst c
    rw [turnedOut, if_pos rfl] at lt s1 s2
    exact conclude' (g := a.fn) lt (ga.follows m args x ld I pw) oc s1 s2
  obtain ⟨b, eb, c⟩ := (Option.any_eq_true ..).1 c
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.beq_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pa, pb⟩, -⟩, te⟩, be⟩, re⟩, lo⟩, la⟩, z⟩, c⟩ := c
  have gb := G b (List.mem_of_getElem? eb)
  obtain ⟨next, ch, -⟩ := ga.chain
  have agree {y : Atom} (hy : y.lt (nextOf a.base (a.rev.drop i)) = true) : y.eval (b.at F x) = y.eval (a.at F x) :=
    Atom.eval_congr (agree_below (chain_drop i ch).1 (fun e he => ga.fine e (List.mem_of_mem_drop he)) ((ga.sats x).drop i) (sameRev_eq re ▸ (gb.sats x).drop i') fun q hq => by
      rw [Way.at, Way.at, Fn.nodes_in F a.fn x q hq, Fn.nodes_in F b.fn x q (show q < b.base from be ▸ hq)]) hy
  have last : (a.fn.eval F x).drop (π.length + 1 + k) = [0] := by
    have l : ((a.fn.eval F x).drop (π.length + 1 + k)).length = 1 := by simp [Fn.eval, Way.fn]; omega
    have := last_word (F := F) (x := x) (t := π.length + 1 + k) z (by omega)
    obtain ⟨v, e⟩ := List.length_eq_one_iff.1 l
    rw [e] at this ⊢; cases this; rfl
  obtain ⟨p, s, y, lp, ly, E⟩ := parts_of (E := a.fn.eval F x) (t := π.length) (k := k) (by simp [Fn.eval, Way.fn]; omega) last
  have E' : a.outs.map (·.eval (a.at F x)) = p ++ s :: (y ++ [0]) := E
  have T : (turnedOut π.length a.π a.outs).map (·.eval (a.at F x)) = p ++ (y ++ [s]) := by
    rw [turnedOut, if_neg (by simp [pa]), List.map_append, List.map_append, List.map_take, List.map_dropLast, List.map_drop, List.map_singleton,
      show (a.outs.getD π.length (.c 0)).eval (a.at F x) = (a.outs.map (·.eval (a.at F x))).getD π.length 0 by simp [List.getD_eq_getElem?_getD]; cases a.outs[π.length]? <;> rfl, E', ← lp]
    simp
  rw [List.map_take, T, List.take_left' lp] at s1
  have R : (results π.length (turnedOut π.length a.π a.outs)).map (·.eval (a.at F x)) = s :: y := by
    rw [results, List.map_cons, List.map_dropLast, List.map_drop, T, List.drop_left' lp, show (turnedOut π.length a.π a.outs).getLastD (.c 0) = a.outs.getD π.length (.c 0) by simp [turnedOut, pa],
      show (a.outs.getD π.length (.c 0)).eval (a.at F x) = (a.outs.map (·.eval (a.at F x))).getD π.length 0 by simp [List.getD_eq_getElem?_getD]; cases a.outs[π.length]? <;> rfl, E', ← lp]
    simp
  rw [R] at s2
  have on := tests_on (E := p) oc (by rwa [List.take_of_length_le lp.le])
  have rest {r : List W} {v} : (p ++ s :: r).drop (π ++ [v]).length = r := by
    rw [show p ++ s :: r = (p ++ [s]) ++ r by simp]; exact List.drop_left' (by simp; omega)
  have ca := ga.follows m args x ld I pw
  rw [pa, E, rest] at ca
  by_cases zs : s = 0
  · exact ⟨_, by simpa [zs] using s2, ca (on_last lp on (by simp [zs]))⟩
  have st := shows_status s2
  obtain rfl : out = refusal n := sh.resolve_left fun q => zs (BitVec.eq_of_toNat_eq (List.cons.inj (st.symm.trans q)).1)
  obtain rfl : s = 1 := BitVec.eq_of_toNat_eq (by simpa [refusal] using st.symm)
  have front : (b.fn.eval F x).take (π.length + 1) = p ++ [1] := by
    have h1 := gb.tests.2 x
    have h2 := ga.tests.2 x
    rw [pb, List.length_append, List.length_singleton, ← te] at h1
    rw [pa, List.length_append, List.length_singleton, E, show p ++ 1 :: (y ++ [0]) = (p ++ [1]) ++ (y ++ [0]) by simp, List.take_left' (by simp; omega)] at h2
    rw [h1, h2]
    exact List.map_congr_left fun v hv => den_congr fun q hq => agree (List.all_eq_true.1 (below_all lo) q (List.mem_flatMap.2 ⟨v, hv, hq⟩))
  have go {r : List W} (e : (b.fn.eval F x).drop (π.length + 1) = r) : Edge.Call P Y u.name args m (u.Gives m args r) := by
    have cb := gb.follows m args x ld I pw
    have : b.fn.eval F x = p ++ 1 :: r := by rw [← List.take_append_drop (π.length + 1) (b.fn.eval F x), front, e]; simp
    rw [pb, this, rest] at cb
    exact cb (on_last lp on (by simp))
  rcases c with c | c
  · exact ⟨_, by simpa using shows_refusal k n, go (drop_eval (g := b.fn) (l := .replicate k 0 ++ [1]) (c.trans (by simp)) x)⟩
  · refine ⟨y ++ [1], by simpa using s2, go ?_⟩
    have := congrArg (List.drop (π.length + 1)) E'
    rw [← List.map_drop, show π.length + 1 = (π ++ [true]).length by simp, rest, List.length_append, List.length_singleton] at this
    show (b.outs.map (·.eval (b.at F x))).drop _ = _
    rw [← List.map_drop, same_cells (fun e he => ga.sats x e (List.mem_of_mem_take he)) (fun e he => gb.sats x e (List.mem_of_mem_take he)) agree c, List.map_append, List.map_dropLast, this]
    simp [Atom.eval]

theorem twice_aims {ws paths k π h aims} (m : π ∈ paths) (c : twiceAt ws paths k π h = true) : ∃ a, ws[h.1]? = some a ∧ lastAims paths aims a.π a.outs = aims π (turnedOut π.length a.π a.outs) := by
  obtain ⟨_, _ | ⟨j, i, i'⟩⟩ := h <;> simp only [twiceAt] at c <;> obtain ⟨a, ea, c⟩ := (Option.any_eq_true ..).1 c <;> refine ⟨a, ea, ?_⟩
  · rw [beq_iff_eq] at c; simp [lastAims, turnedOut, c, m]
  · obtain ⟨b, -, c⟩ := (Option.any_eq_true ..).1 c
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pa, -⟩, no⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := c
    rw [lastAims, no, pa]; simp

theorem twice_ways {ws hs paths k aims c given} (r : ∀ w ∈ ws, Reaches c given w.base w.rev (lastAims paths aims w.π w.outs)) (tw : bothEnds paths k ws hs = true) :
    ∃ (q : List Bool → _) (w : List Bool → Way), ∀ π ∈ paths, twiceAt ws paths k π (q π) = true ∧ ws[(q π).1]? = some (w π) ∧ Reaches c given (w π).base (w π).rev (aims π (turnedOut π.length (w π).π (w π).outs)) := by
  simp only [bothEnds, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at tw
  have each (π) (hπ : π ∈ paths) : ∃ q w, twiceAt ws paths k π q = true ∧ ws[q.1]? = some w ∧ Reaches c given w.base w.rev (aims π (turnedOut π.length w.π w.outs)) := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hπ
    have e := tw.2 (paths[i], hs[i]'(tw.1 ▸ hi)) (List.mem_iff_getElem.2 ⟨i, by simp [← tw.1, hi], by simp⟩)
    obtain ⟨w, ew, z⟩ := twice_aims (aims := aims) hπ e
    exact ⟨_, w, e, ew, z ▸ r w (List.mem_of_getElem? ew)⟩
  haveI : Nonempty Way := ⟨default⟩
  choose! q w e using each
  exact ⟨q, w, e⟩

theorem gives_parts {T} {aids : List Fn} (G : Gives F (T ++ aids.map some)) : Gives F T ∧ Part F T.length aids :=
  ⟨fun i g e => G i g (by
    have lt : i < T.length := by by_contra c; simp [List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
    rwa [List.getElem?_append_left lt]), fun i g e => G _ g (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, e]; rfl)⟩

/-- STATUS: a function of the crate over the assembly that the checks accept satisfies `AnswersOver`, over units that mean their lanes. -/
theorem last_covered {R : ℕ} (ok : D.Ok C R) {P T} {aids : List Fn} {jobs lanes le a l n r A} {K : Key} {means inl laws known fine early late p} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (E : Trees (K.consts false) A a n fine early late) (h : overReady D P K r a l n = true)
    (c : Together inl P rules ((jobs.map (·.sum) ++ outsides D n r).filter p) (entry D a l) (context A le means laws (keyed (infos D n r)) known) (givenOver D a n)
      (lastAims late.paths (overAims a (outBytes D.form.size a) fine early late)) (bothEnds late.paths (cellsOf (outBytes D.form.size a)))) : AnswersOver C D R X P a l := by
  simp only [overReady, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, k⟩, hn⟩, size⟩, low⟩, out⟩ := h
  subst k
  rw [← D.consts_key] at S E
  obtain ⟨more, mo, ws, hs', c, tw⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ := E
  intro Y f J control O Lv ι d k h x y r' s valid St m args v ld I pw giv
  rw [hn] at St giv
  obtain ⟨F, t, G, GT, -, hs, op⟩ := world' size hr.symm U wf (List.all_eq_true.1 out) O Lv
  have V := L.valid (X := Seam.flat X D.form.limbs) (runs := keyed (infos D n _)) S rfl hl G (hb F GT) fun g r e => by
    have m := keyed_mem e
    obtain ⟨hi, hm, ev⟩ := op _ m
    obtain ⟨q, -, e⟩ := List.mem_map.1 m
    have lo := List.all_eq_true.1 low _ hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo; exact lo.2, fun x => ⟨_, computes_flat lo ((O _ hm).2 x).1, ((O _ hm).2 x).2, ev x⟩⟩
  replace V := V.also (L.inlines G) mo
  have good (w) (hw : w ∈ ws) : w.Good P Y F (entry D a l) := (c w hw).1.good t rules_ok fun u hu => hs u (List.mem_filter.1 hu).1
  obtain ⟨q, w, e⟩ := twice_ways (fun w hw => (c w hw).2) tw
  rw [treeFor_paths] at e
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := over_paths ok ha St V giv (σ := fun π => (w π).at F v) (rev := fun π => (w π).rev) (outs := fun π => turnedOut π.length (w π).π (w π).outs) (base := fun π => (w π).base)
    fun π hπ => ⟨(good _ (List.mem_of_getElem? (e π hπ).2.1)).sats v, Fn.nodes_in F (w π).fn v, (e π hπ).2.2⟩
  obtain ⟨res, s, call⟩ := twice_call good (e π hπ).1 (e π hπ).2.1 ld I pw lt oc s1 s2 (answer_shape ha ans)
  exact ⟨res, o, call, (shows_flat (by simp [resultWant, lowArg])).1 s, ans⟩

/-- STATUS: a function of the crate on its portable machine that the checks accept satisfies `Answers`, over units that mean their lanes. -/
theorem call_twice {R : ℕ} (ok : D.Ok C R) {P T jobs lanes le a l n A} {K : Key} {means inl laws fine early late} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true) (E : Trees (K.consts true) A a n fine early late) (h : callReady D K a l n = true)
    (c : Together inl P rules (jobs.map (·.sum)) (entry D a l) (context A le means laws .nil (numbered [])) (given D a n)
      (lastAims late.paths (portableAims a (outBytes D.form.size a) D.form.size (D.constant 4) early late)) (bothEnds late.paths (cellsOf (outBytes D.form.size a)))) : Answers C D X P a l := by
  simp only [callReady, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, k⟩, hn⟩, nt⟩ := h
  subst k
  rw [← D.consts_key] at E
  obtain ⟨more, mo, ws, hs', c, tw⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ := E
  intro ι d k h x y r s valid St Y m args v ld I pw giv
  rw [hn] at St giv
  obtain ⟨F, t, G, hs⟩ := U.world
  have V := L.valid (D := D) (R := (R : C.S)) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G (hb F G) (by simp)
  replace V := V.also (L.inlines G) mo
  have good (w) (hw : w ∈ ws) : w.Good P Y F (entry D a l) := (c w hw).1.good t rules_ok (hs Y)
  obtain ⟨q, w, e⟩ := twice_ways (fun w hw => (c w hw).2) tw
  rw [treeFor_paths] at e
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := portable_paths ok ha St V giv nt (σ := fun π => (w π).at F v) (rev := fun π => (w π).rev) (outs := fun π => turnedOut π.length (w π).π (w π).outs) (base := fun π => (w π).base)
    fun π hπ => ⟨(good _ (List.mem_of_getElem? (e π hπ).2.1)).sats v, Fn.nodes_in F (w π).fn v, (e π hπ).2.2⟩
  obtain ⟨res, s, call⟩ := twice_call good (e π hπ).1 (e π hπ).2.1 ld I pw lt oc s1 s2 (answer_shape ha ans)
  exact call.mono fun v m' ⟨a, b, y, e, r⟩ => ⟨a, b, y, ⟨o, e ▸ s, ans⟩, r⟩

/-- The ways for the paths of function a (a choice). -/
def lastPaths (D : Dump) (a n : ℕ) (l : List (List Bool)) : List (List Bool) := l.flatMap fun π => if settledAt D a n π then [π] else [π ++ [false], π ++ [true]]
def lastSurvey (D : Dump) (hunt : ℕ → ℕ → Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Isa.Sym.Trie (ℕ × List Lane)) (inl : Isa.Sym.Trie Fn) (jobs : List Job) (r : ℕ) (p : ℕ → Sum → Bool) (l : List (Program × ℕ × ℕ)) : Stocks :=
  survey <| l.map fun (P, a, l) => let n := min l D.form.size
    .mk (hunt a n) (context {} le means .nil (keyed (infos D n r)) .nil) (·.ok inl 4 means) (givenOver D a n) (pathEnv P rules ((jobs.map (·.sum) ++ outsides D n r).filter (p a)) (entry D a l)) (entry D a l)
      fun look S => let late := tree D.consts a n look S false
        (lastPaths D a n late.paths, lastAims late.paths (overAims a (outBytes D.form.size a) (bitsAny look (Expect.fine S) 0) (tree D.consts a n look S true) late))

end NistP.Small.Text
