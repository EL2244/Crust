import NistP.Small.Port.Sound
import NistP.Small.Text.Survey
/-! # prepare_key and prepare_peer on the portable machine (statement and soundness of the check) -/
namespace NistP.Small.Port
variable [Routines]
open Classical Isa NistP.Word Isa.Word NistP.Arith NistP.Edge NistP.Edge.Sym NistP.Small.Text Expect
open NistP.SmallBase.Words (ActsOn)
open NistP.SmallBase.Words.Modulus (Gives)
open NistP.SmallBase.Trace (real RTree)
variable {C : Curve}

/-- For a point of the curve the status is 0, the tables are its comb i as in Text.Writes (z stands for T3), a key keeps the point and a peer the seed of its random scale; else the status is 1. -/
def Made (C : Curve) (X : Format C.p) (D : Dump) (i : ℕ) (x y seed : Bytes) (o : List W) : Prop :=
  if ∃ P, Names C x y P then o.drop (Seam.words D i + 17) = [1, 0] ∧ ∃ P r z, Names C x y P ∧ Spread C D.consts (if i = 3 then (factorFor true seed : ℕ) else 1) i P r ∧ z.length = 9 ∧
    Shows X (z ++ o) (madeWant D i) (r ++ (values (if i = 0 then x ++ y else seed)).map ([·]))
  else o.drop (Seam.words D i + 17) = [0, 1]

def Prepares (C : Curve) (X : Format C.p) (D : Dump) (P : Program) (i : ℕ) : Prop :=
  ∀ ι (x y seed : Bytes), ι 3 = values x → ι 4 = values y → ι 5 = values seed → x.length = C.bytes → y.length = C.bytes → seed.length = 32 →
    ActsOn P (Prep.entry D i) (fun w => ∀ g ∈ given D i, g.Holds X ι w) fun _ o => Made C X D i x y seed o

theorem onPoint_hom {α δ β ε : Type} {S : SmallBase.Trace.Sig α δ} {T : SmallBase.Trace.Sig β ε} {φ g} (H : SmallBase.Trace.SigHom S T φ g) (K i) : SmallBase.Trace.SigHom (onPoint K S i) (onPoint K T i) φ g := by
  have := with_hom H [(10, load S K 3), (11, load S K 4), (13, S.num K.b), (12, seeded S (i != 0))] H.inp
  simpa only [onPoint, pairs, List.map, load_map H, H.num, seeded_map H] using this

theorem items {R : C.S} {ι h n} {b : Bytes} (e : ι h = values b) (l : b.length = n) :
    (List.range n).map ((real C.p (ideal C R) ι).call "items" · [(real C.p (ideal C R) ι).inp h]) = (values b).map ([·]) := by
  apply List.ext_getElem (by simp [values, l])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  show ((ι h).map ([·])).getD i [] = _
  rw [e, List.getD_eq_getElem _ _ h2, List.getElem_map]

/-- The tests, the status, and on the last path T3 (the nodes t3) and the entries. -/
def prepAims (n : ℕ) (want : List Arg) (t3 : List Node) (tests : List (Option (ℕ × List (Option SmallBase.Trace.DT)))) (made : Option (ℕ × List (Option SmallBase.Trace.DT))) (π : List Bool) (outs : List Node) : List Aim :=
  ⟨some (outs.take π.length), [(0, fun _ => .full)], fun c s => outs.drop (π.length + n + 17) == (if π.all id then [.c 1, .c 0] else [.c 0, .c 1]) &&
    c.gives (outs.take π.length) (testsWant π.length) (fun _ _ => false) (tests.getD π.length none) s⟩ ::
  if π.all id then [⟨none, [(0, fun _ => .full)], fun c => c.gives (t3 ++ outs.drop 3) want (fun _ _ => false) made⟩] else []
def prepTrees (K : Consts) (i : ℕ) (tree : RTree (Option SmallBase.Trace.DT) → Option (ℕ × List (Option SmallBase.Trace.DT))) (S : SmallBase.Trace.Sig (Option SmallBase.Trace.Poly) (Option SmallBase.Trace.DT)) :=
  ((List.range 4).map fun t => tree (testsTree K S t), tree (madeTree K S i))
/-- What is tested for zero (a search) -/
def tested (P : Program) (D : Dump) (jobs : List Job) (zero i : ℕ) : List Node :=
  ((runWay P rules (jobs.map (·.sum)) (Prep.entry D i) [true, true, true]).bind (·.rev.reverse.findSome? fun | (_, .app f l _) => if f == zero then some l else none | _ => none)).getD []
def prepSurvey (P : Program) (D : Dump) (h : Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Isa.Sym.Trie (ℕ × List Lane)) (inl : Isa.Sym.Trie Fn) (jobs : List Job) (zero i : ℕ) : Stocks :=
  survey [.mk h (context {} le means .nil .nil .nil) (·.ok inl 4 means) (given D i) (pathEnv P rules (jobs.map (·.sum)) (Prep.entry D i)) (Prep.entry D i) fun look S =>
    let e := prepTrees D.consts i (Text.plain look) S; (Prep.paths, prepAims (Seam.words D i) (madeWant D i) (tested P D jobs zero i) e.1 e.2)]

/-- STATUS: if the check passes for a program over units that mean their lanes, its prepare_key or prepare_peer meets `Prepares`. -/
theorem prep_covered {R : ℕ} {D : Dump} {X : Format C.p} (ok : D.Ok C R) {P T jobs lanes le i A n want t3 e} {K' : Key} {means inl laws} (hi : i = 0 ∨ i = 3) (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true)
    (E : prepTrees (K'.consts false) i (plainly A) A.sig = e) (k : D.key = K') (hn : Seam.words D i = n) (hw : madeWant D i = want) (l9 : t3.length = 9)
    (c : Covered inl P rules (jobs.map (·.sum)) (Prep.entry D i) Prep.paths (context A le means laws .nil (numbered [])) (given D i) (prepAims n want t3 e.1 e.2)) : Prepares C X D P i := by
  subst k E hn hw
  rw [← D.consts_key] at c
  obtain ⟨more, mo, c⟩ := c
  obtain ⟨F, t, G, hs⟩ := U.world
  have V := L.valid (D := D) (R := (R : C.S)) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G (hb F G) (by simp)
  replace V := V.also (L.inlines G) mo
  intro ι x y seed ex ey es lx ly ls Y m args w ld I pw giv
  have K := ok.of false
  have lo (ι' : ℕ → List ℕ) (s : ∀ i < rawBase, ι' i = ι i) (j) : onPoint D.consts (real C.p (ideal C R) ι') j = real C.p (ideal C R) (laid [(10, [beNat x]), (11, [beNat y]), (13, [D.consts.b]), (12, [factorFor (j != 0) seed])] ι') ∧
      load (real C.p (ideal C R) ι') D.consts 3 = [beNat x] ∧ load (real C.p (ideal C R) ι') D.consts 4 = [beNat y] := by
    have a := load_real (C := C) (R := R) (K := D.consts) ((s 3 (by decide)).trans ex) (lx.trans K.size.symm)
    have b := load_real (C := C) (R := R) (K := D.consts) ((s 4 (by decide)).trans ey) (ly.trans K.size.symm)
    exact ⟨by rw [onPoint, a, b, (seeded_real K fun _ => ⟨(s 5 (by decide)).trans es, ls.ge⟩).1]; rfl, a, b⟩
  let on : Prop := ((beNat y : ℕ) : C.F) ^ 2 = (beNat x : ℕ) ^ 3 + -3 * (beNat x : ℕ) + C.b
  let ks : List (List ℕ) := [[if beNat x < C.p then 1 else 0], [if beNat y < C.p then 1 else 0], [if on then 1 else 0]]
  have path (π) (hπ : π ∈ Prep.paths) (h3 : π.length = 3 → beNat x < C.p ∧ beNat y < C.p) (oc : Outcomes (ks.take π.length) π) :
      ∃ o, Edge.Call P Y (Prep.entry D i).name args m ((Prep.entry D i).Gives m args o) ∧ o.drop (Seam.words D i + 17) = (if π.all id then [1, 0] else [0, 1]) ∧
        (π.all id → π.length = 3 → ∀ Q, IsAff Q (beNat x : C.F) (beNat y) → ∃ r z, Spread C D.consts (if i = 3 then (factorFor true seed : ℕ) else 1) i Q r ∧ z.length = 9 ∧
          Shows X (z ++ o) (madeWant D i) (r ++ (values (if i = 0 then x ++ y else seed)).map ([·]))) := by
    obtain ⟨outs, bld, wk, c⟩ := c π hπ
    have call := wk.follows t rules_ok (hs Y) m args w ld I pw
    obtain ⟨v, c5⟩ := c _ (.head _)
    obtain ⟨_, -, c3⟩ := id c5
    replace c3 := beq_iff_eq.1 (Bool.and_eq_true_iff.1 c3).1
    have lt : π.length < 4 := by revert hπ; simp only [Prep.paths, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl) <;> simp
    obtain ⟨_, s1, rfl⟩ := gives_takes (V.but v) (fine_sats wk.fine outs w) (Fn.nodes_in F (Bld.fn bld outs) w) c5 (fun _ z => (Bool.and_eq_true_iff.1 z).2) (E := (testsTree D.consts · π.length)) (fun H => by
        simp only [testsTree, RTree.map, List.map_take, List.map_append, List.map, Expect.isZero, f_map H, load_map H, H.num, H.get, off_map (onPoint_hom H _ _)]
        split <;> simp [offNeeds_map (onPoint_hom H _ _)]) (by simpa [prepTrees, lt] using expects_plainly) ι giv (· = ks.take π.length) fun ι' s => ⟨_, by
        obtain ⟨a, b, d⟩ := lo ι' s 0
        have e3 : laid [(10, [beNat x]), (11, [beNat y]), (13, [D.consts.b]), (12, [factorFor ((0 : ℕ) != 0) seed])] ι' 13 = [(4 * C.b : C.F).val] := congrArg ([·]) K.b
        refine ⟨?_, ?_⟩
        · split
          · rw [a]; exact offNeeds_real (h3 ‹_›).1 (h3 ‹_›).2 rfl rfl e3
          · simp
        · simp only [List.map, a, b, d, off_real (R := R) rfl rfl e3, get_real, zero_real, ZMod.val_eq_zero, offBy_zero, num_real, K.p]; rfl, rfl⟩
    rw [List.map_take] at s1
    refine ⟨_, call (tests_on oc s1), ?_, fun all l3 Q hQ => ?_⟩
    · rw [List.drop_drop, ← Nat.add_assoc]
      split at c3 <;> rename_i q <;> simp only [q, if_true, if_false, Bool.false_eq_true]
      exacts [drop_eval (g := Bld.fn bld outs) (l := [1, 0]) c3 w, drop_eval (g := Bld.fn bld outs) (l := [0, 1]) c3 w]
    · obtain ⟨v, c6⟩ := c _ (.tail _ (by rw [if_pos all]; exact .head _))
      obtain ⟨r, s, q, wr, rfl⟩ := gives_takes (V.but v) (fine_sats wk.fine outs w) (Fn.nodes_in F (Bld.fn bld outs) w) c6 (fun _ => id) (E := (madeTree D.consts · i)) (fun H => by
          simp only [madeTree, ← writer_natural _ i (onPoint_hom H _ _), needs_map, vals_map, RTree.map, List.map_append, onNeeds]
          split <;> simp [H.call, H.inp, Function.comp_def]) expects_plainly ι giv
          (fun r => ∃ q, Spread C D.consts (if i = 3 then (factorFor true seed : ℕ) else 1) i Q q ∧ r = q ++ (values (if i = 0 then x ++ y else seed)).map ([·])) fun ι' s => by
        obtain ⟨a, -, -⟩ := lo ι' s i
        obtain ⟨q, hq, wr⟩ := Small.written ok (by omega : i < 4) (h3 l3).1 (h3 l3).2 (ι := laid [(10, [beNat x]), (11, [beNat y]), (13, [D.consts.b]), (12, [factorFor (i != 0) seed])] ι') rfl rfl (congrArg ([·]) K.b) hQ
          (fun _ => ⟨_, rfl, (seeded_real (ι := ι') K fun _ => ⟨(s 5 (by decide)).trans es, ls.ge⟩).2⟩) _ fun _ _ => rfl
        obtain ⟨v, n⟩ := vals_of hq ⟨_, _, rfl⟩
        refine ⟨_, ⟨by rw [a]; exact n, rfl⟩, q, by rcases hi with rfl | rfl <;> exact wr, ?_⟩
        rw [a, v]
        congr 1
        split
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, items ((s 3 (by decide)).trans ex) (lx.trans K.size.symm), items ((s 4 (by decide)).trans ey) (ly.trans K.size.symm), values, List.map_append]
        · exact items ((s 5 (by decide)).trans es) ls
      refine ⟨q, t3.map (·.eval ((Bld.fn bld outs).nodes F.fn w)), wr, by simpa using l9, ?_⟩
      simpa only [Fn.eval, Bld.fn, List.map_append, List.map_drop, l3] using s
  have bit {p : Prop} [Decidable p] {b : Bool} (h : p ↔ b = true) : ∃ v, [if p then 1 else 0] = [v] ∧ (v ≠ 0 ↔ b = true) := ⟨_, rfl, by by_cases p <;> simp_all⟩
  suffices ∃ o, Edge.Call P Y (Prep.entry D i).name args m ((Prep.entry D i).Gives m args o) ∧ Made C X D i x y seed o by
    obtain ⟨o, call, h⟩ := this
    exact call.mono fun v m' ⟨a, b, y', e, r⟩ => ⟨a, b, y', e ▸ h, r⟩
  by_cases hx : beNat x < C.p; swap
  · obtain ⟨o, call, s, -⟩ := path [false] (by decide) (by simp) (.cons (bit (by simp [hx])) .nil)
    exact ⟨o, call, by rw [Made, if_neg fun ⟨_, h⟩ => hx h.1]; exact s⟩
  by_cases hy : beNat y < C.p; swap
  · obtain ⟨o, call, s, -⟩ := path [true, false] (by decide) (by simp) (.cons (bit (by simp [hx])) (.cons (bit (by simp [hy])) .nil))
    exact ⟨o, call, by rw [Made, if_neg fun ⟨_, h⟩ => hy h.2.1]; exact s⟩
  by_cases k : on; swap
  · obtain ⟨o, call, s, -⟩ := path [true, true, false] (by decide) (fun _ => ⟨hx, hy⟩) (.cons (bit (by simp [hx])) (.cons (bit (by simp [hy])) (.cons (bit (by simp [k])) .nil)))
    exact ⟨o, call, by rw [Made, if_neg fun ⟨_, h⟩ => k h.2.2.eqn]; exact s⟩
  obtain ⟨o, call, s, fin⟩ := path [true, true, true] (by decide) (fun _ => ⟨hx, hy⟩) (.cons (bit (by simp [hx])) (.cons (bit (by simp [hy])) (.cons (bit (by simp [k])) .nil)))
  obtain ⟨Q, hQ⟩ := Curve.exists_isAff_of_eqn k
  obtain ⟨r, z, a⟩ := fin rfl rfl Q hQ
  exact ⟨o, call, by rw [Made, if_pos ⟨Q, hx, hy, hQ⟩]; exact ⟨s, Q, r, z, ⟨hx, hy, hQ⟩, a⟩⟩

end NistP.Small.Port
