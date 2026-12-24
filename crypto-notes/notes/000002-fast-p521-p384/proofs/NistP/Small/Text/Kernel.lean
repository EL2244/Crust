import NistP.Small.Text.Forget
import NistP.Small.Paths
/-! # Whole calls from the statements of the executor -/
namespace NistP.Small.Text
variable [rt : Routines]
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym
open Isa.Sym (Trie)
open NistP.SmallBase.Trace (Atoms)
open NistP.SmallBase.Words.Modulus (Gives)
set_option maxHeartbeats 400000
variable {C : Curve} {D : Dump} {X : Format C.p} {F : Calls}

/-- The functions of the jobs do what the table says. -/
def Units (P : Program) (T : Table) (jobs : List Job) : Prop := wfTable 0 T = true ∧ ∀ F, Sym.Means F T → ∀ Y, ∀ j ∈ jobs, j.sum.Holds P Y F
omit rt in
theorem Units.of {P T jobs} (c : unitsOk P T jobs = true) : Units P T jobs := by
  simp only [unitsOk, Bool.and_eq_true] at c
  exact ⟨c.1, fun F M Y j hj => checkJobs_sound ⟨rfl, rfl, rules_ok⟩ M (by simp) c.2 j hj⟩
omit rt in
theorem Units.world {P T jobs} (c : Units P T jobs) : ∃ F : Calls, (∀ i x, F.pre i x) ∧ Gives F T ∧ ∀ Y, ∀ v ∈ jobs.map (·.sum), v.Holds P Y F := by
  have M := Sym.Means.of (close_implements ⟨fun _ _ => [], fun _ _ => True⟩ _ c.1)
  exact ⟨_, M.1, M.2, fun Y v hv => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv; exact c.2 _ M Y j hj⟩

def infos (D : Dump) (n r : ℕ) : List (ℕ × Info) := (used n).zipIdx.map fun i => (r + 2 * i.2 + 1, ⟨i.1, D.givenOf i.1, D.wantOf i.1, (D.runOf i.1).results⟩)

theorem world' {R : C.S} {P T} {aids : List Fn} {jobs n r0 Y f J control} (hn : n ≤ D.form.size) (hr : r0 = T.length + aids.length) (c : Units P T jobs) (w : wfTable 0 (T ++ aids.map some) = true)
    (out : ∀ u ∈ outsides D n r0, (P.funcs.lookup u.name).isNone = true) (O : Obeys Y C D R X f) (Lv : Leaves Y D J control) :
    ∃ F : Calls, (∀ i x, F.pre i x) ∧ Gives F (T ++ aids.map some) ∧ Gives F T ∧ Part F T.length aids ∧ (∀ u ∈ jobs.map (·.sum) ++ outsides D n r0, u.Holds P Y F) ∧
      ∀ e ∈ infos D n r0, e.2.i ∈ used n ∧ e.2.i ∈ D.numbers ∧ ∀ x, F.fn e.1 x = (f e.2.i x).tail ++ [(f e.2.i x).headD 0] := by
  have mem {i} (hi : i ∈ used n) : i ∈ D.numbers := by simp only [used, Dump.numbers, List.mem_append, List.mem_range'_1, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega
  let B : Calls := ⟨fun i x => if i < r0 + 40 then let y := f ((used n).getD ((i - r0) / 2) 0) x; y.tail ++ [y.headD 0] else if i = r0 + 40 then [control] else J ((used n).getD (i - (r0 + 41)) 0) x, fun _ _ => True⟩
  have M := Sym.Means.of (close_implements B _ w)
  have op (i) (hi : r0 ≤ i) (x) : (total (close B 0 (T ++ aids.map some))).fn i x = B.fn i x := by
    show (close B 0 _).fn _ x = _
    rw [(close_open B _ _ fun g' k => ?_).1]
    rw [List.getElem?_eq_none (by rw [List.length_append, List.length_map]; omega)] at k; cases k
  generalize total _ = F at M op
  have G : Gives F (T ++ aids.map some) := M.2
  have GT : Gives F T := fun i g e => G i g (by
    have lt : i < T.length := by by_contra c; simp [List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
    rwa [List.getElem?_append_left lt])
  have GA : Part F T.length aids := fun i g e => G _ g (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, e]; rfl)
  have run {i q} (e : (used n)[q]? = some i) (x) : F.fn (r0 + 2 * q + 1) x = (f i x).tail ++ [(f i x).headD 0] := by
    have lt : q < 20 := by simpa [used] using (List.getElem?_eq_some_iff.1 e).1
    simp only [op _ (show r0 ≤ r0 + 2 * q + 1 by omega), B, show r0 + 2 * q + 1 < r0 + 40 by omega, if_true, show (r0 + 2 * q + 1 - r0) / 2 = q by omega, List.getD_eq_getElem?_getD, e, Option.getD_some]
  refine ⟨F, M.1, G, GT, GA, fun u hu => ?_, fun e he => ?_⟩
  · rcases List.mem_append.1 hu with hu | hu'
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu; exact c.2 F ⟨M.1, GT⟩ Y q hq
    have no := Option.isNone_iff_eq_none.1 (out u hu')
    simp only [outsides, List.cons_append, List.mem_cons, List.mem_append] at hu'
    rcases hu' with rfl | hu | hu
    · exact Lv.2.holds (fun x => by simp [op _ (show r0 ≤ r0 + 40 by omega), B]) no
    · obtain ⟨⟨i, q⟩, hq, rfl⟩ := List.mem_map.1 hu
      have e := List.mem_zipIdx_iff_getElem?.1 hq
      exact (Lv.1 i (mem (List.mem_of_getElem? e))).holds (fun x => by
        simp only [op _ (show r0 ≤ r0 + 41 + q by omega), B, show ¬ r0 + 41 + q < r0 + 40 by omega, show r0 + 41 + q ≠ r0 + 40 by omega, if_false, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, e, Option.getD_some]) no
    · obtain ⟨⟨i, q⟩, hq, rfl⟩ := List.mem_map.1 hu
      have e := List.mem_zipIdx_iff_getElem?.1 hq
      exact (O i (mem (List.mem_of_getElem? e))).1.holds (run e) no
  · obtain ⟨⟨i, q⟩, hq, rfl⟩ := List.mem_map.1 he
    have e := List.mem_zipIdx_iff_getElem?.1 hq
    exact ⟨List.mem_of_getElem? e, mem (List.mem_of_getElem? e), run e⟩

omit rt in
theorem conclude' {P Y} {u : Sum} {m args w} {π : List Bool} {ks out want} {g : Fn} (lt : π.length < g.outs.length)
    (call : (∀ y ∈ (g.eval F w).zip π, (y.1 ≠ 0 ↔ y.2 = true)) → Edge.Call P Y u.name args m (u.Gives m args ((g.eval F w).drop π.length))) (oc : Expect.Outcomes ks π)
    (s1 : Shows X ((g.outs.take π.length).map (·.eval (g.nodes F.fn w))) (testsWant π.length) ks) (s2 : Shows X ((results π.length g.outs).map (·.eval (g.nodes F.fn w))) want out) :
    ∃ r, Shows X (r.getLastD 0 :: r.dropLast) want out ∧ Edge.Call P Y u.name args m (u.Gives m args r) := by
  have l : (g.outs.take π.length).length = π.length := by simp; omega
  refine conclude (F := F) (if_pos lt) call oc ?_ ?_
  · rwa [Fn.eval, ← List.map_take, List.take_left' l]
  · rwa [Fn.eval, ← List.map_drop, List.drop_left' l]

def context (A : Atoms) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (laws : Trie Law) (runs : Trie Info) (known : Trie Known) : Small.Ctx :=
  ⟨A.look, A.back, le, means, fun _ => true, true, laws, runs, known⟩

/-- Atoms, what runs give, and the expected trees -/
structure Stocked (K : Consts) (A : Atoms) (known : Trie Known) : Prop where
  ordered : A.ordered = true
  known : ∃ l, numbered l = known ∧ ∀ e ∈ l, Known.found A K e.i e.l = some (e.bits, e.v)
def Trees (K : Consts) (A : Atoms) (a n fine : ℕ) (early late : BT) : Prop :=
  bitsAny A.look (Expect.fine A.sig) 0 = fine ∧ treeFor A K a n true = early ∧ treeFor A K a n false = late
def Lawful (U : Table) (lanes : List (ℕ × ℕ × List Lane)) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (laws : Trie Law) : Prop :=
  keyed lanes = means ∧ (∃ p, pickTable p U 0 = inl) ∧ ∃ l, numbered l = laws ∧ ∀ L ∈ l, L.ok inl 4 means = true
omit rt in
theorem Lawful.inlines {U lanes means inl laws} (h : Lawful U lanes means inl laws) (G : Gives F U) : Inlines F inl := let ⟨p, e⟩ := h.2.1; e ▸ G.inlines p

theorem Lawful.valid {U lanes means inl laws A le runs known K} {R : C.S} (h : Lawful U lanes means inl laws) (s : Stocked K A known) (k : D.consts = K) (hl : le = X.le) (G : Gives F U) (M : ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (r : ∀ f r, runs.get f = some r → r.given = D.givenOf r.i ∧ r.want = D.wantOf r.i ∧ 0 < r.results ∧ ∀ x, ∃ y, Computes C D R X r.i x y ∧ y.length = r.results ∧ F.fn f x = y.tail ++ [y.headD 0]) :
    (context A le means laws runs known).Valid A D X R F := by
  have J := h.inlines G
  obtain ⟨rfl, -, l, rfl, h⟩ := h
  obtain ⟨o, l', rfl, s⟩ := s
  have m (f e) (h : (keyed lanes).get f = some e) := M _ (keyed_mem h)
  exact ⟨rfl, rfl, o, hl, m, fun _ L e => Law.good (h L (numbered_mem e)) J m, r, fun _ e q => k ▸ s e (numbered_mem q)⟩

def taken (a : ℕ) (l : List Sum) : List Sum := l.filter fun v => a < 3 || v.name != "fastp_set_bytes"

def overReady (D : Dump) (P : Program) (K : Key) (r a l n : ℕ) : Bool :=
  a < 6 && D.key = K && min l D.form.size = n && n ≤ D.form.size && (used n).all (lowRun D) && (outsides D n r).all fun u => (P.funcs.lookup u.name).isNone
def callReady (D : Dump) (K : Key) (a l n : ℕ) : Bool := a < 6 && D.key = K && min l D.form.size = n && D.has 3 = false

omit rt in
theorem Trees.public {K A a n fine late} (h : a = 3 ∨ a = 4) (f : bitsAny A.look (Expect.fine A.sig) 0 = fine) (e : treeFor A K a n false = late) : Trees K A a n fine late late :=
  ⟨f, by rcases h with rfl | rfl <;> exact e, e⟩

theorem means_one {R : C.S} {cls} {S : Scans} (fit : S.Fit C.p cls) {T bases judges} (G : Gives F T)
    (hb : ∀ e ∈ bases, Small.Means (limbFormat C.p cls S.place) (ideal C R) (F.fn e.1) (width T e.1) e.2) {e : ℕ × ℕ × List Lane} (h : (width T e.1, means T S bases judges e.1) = e.2) :
    Small.Means (limbFormat C.p cls S.place) (ideal C R) (F.fn e.1) e.2.1 e.2.2 := by
  rw [← h]
  by_cases lt : e.1 < T.length
  · simpa [allMeans, lt] using means_sound (judges := judges) fit G hb (g := ⟨0, [.app e.1 [] (width T e.1)], []⟩) (by simp [calls]) e.1 [] _ (.head _)
  · have : fnAt T e.1 = none := by simp [fnAt, List.getElem?_eq_none (Nat.le_of_not_lt lt)]
    simp only [means, this]
    split
    · rename_i q; cases q
    unfold lanesOf
    cases q : bases.lookup e.1 with
    | none => exact fun _ _ => nofun
    | some l => exact hb (e.1, l) (by obtain ⟨a, b, q, -⟩ := List.lookup_eq_some_iff.1 q; simp [q])

/-- STATUS: if the checks on paths pass, a function of fastp.h over the assembly answers as the specification says. -/
theorem over_covered {R : ℕ} (ok : D.Ok C R) {P T aids jobs lanes le a l n r A} {K : Key} {means inl laws known fine early late} (hl : le = X.le)
    (hb : ∀ F, Gives F T → Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (E : Trees (K.consts false) A a n fine early late) (h : overReady D P K r a l n = true)
    (c : Covered inl P rules (taken a (jobs.map (·.sum) ++ outsides D n r)) (entry D a l) late.paths (context A le means laws (keyed (infos D n r)) known) (givenOver D a n)
      (overAims a (outBytes D.form.size a) fine early late)) : AnswersOver C D R X P a l := by
  simp only [overReady, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, k⟩, hn⟩, size⟩, low⟩, out⟩ := h
  subst k
  rw [← D.consts_key] at S E
  obtain ⟨more, mo, c⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ := E
  intro Y f J control O Lv ι d k h x y r s valid St m args v ld I pw giv
  rw [hn] at St giv
  obtain ⟨F, t, G, GT, GA, hs, op⟩ := world' size hr.symm U wf (List.all_eq_true.1 out) O Lv
  have V := L.valid (X := Seam.flat X D.form.limbs) (runs := keyed (infos D n _)) S rfl hl G (hb F GT GA) fun g r e => by
    have m := keyed_mem e
    obtain ⟨hi, hm, ev⟩ := op _ m
    obtain ⟨q, -, e⟩ := List.mem_map.1 m
    have lo := List.all_eq_true.1 low _ hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo; exact lo.2, fun x => ⟨_, computes_flat lo ((O _ hm).2 x).1, ((O _ hm).2 x).2, ev x⟩⟩
  replace V := V.also (L.inlines G) mo
  rw [Reached, treeFor_paths] at c
  choose! outs b e1 e2 using c
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := over_paths ok ha St V giv (σ := fun π => (Bld.fn (b π) (outs π)).nodes F.fn v) (rev := fun π => (b π).rev) (outs := outs) (base := fun π => (b π).base)
    fun π hπ => ⟨fine_sats (e1 π hπ).fine _ _, Fn.nodes_in F (Bld.fn (b π) (outs π)) v, e2 π hπ⟩
  obtain ⟨res, s, call⟩ := conclude' (g := Bld.fn (b π) (outs π)) lt ((e1 π hπ).follows t rules_ok (fun u hu => hs u (List.mem_filter.1 hu).1) m args v ld I pw) oc s1 s2
  exact ⟨res, o, call, (shows_flat (by simp [resultWant, lowArg])).1 s, ans⟩

/-- STATUS: if the checks on paths pass, a function of fastp.h over the portable machine answers as the specification says. -/
theorem call_covered {R : ℕ} (ok : D.Ok C R) {P T jobs lanes le a l n A} {K : Key} {means inl laws fine early late} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true) (E : Trees (K.consts true) A a n fine early late)
    (h : callReady D K a l n = true)
    (c : Covered inl P rules (taken a (jobs.map (·.sum))) (entry D a l) late.paths (context A le means laws .nil (numbered [])) (given D a n)
      (portableAims a (outBytes D.form.size a) D.form.size (D.constant 4) early late)) : Answers C D X P a l := by
  simp only [callReady, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, k⟩, hn⟩, nt⟩ := h
  subst k
  rw [← D.consts_key] at E
  obtain ⟨more, mo, c⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ := E
  intro ι d k h x y r s valid St Y m args w ld I pw giv
  rw [hn] at St giv
  obtain ⟨F, t, G, hs⟩ := U.world
  have V := L.valid (D := D) (R := (R : C.S)) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G (hb F G) (by simp)
  replace V := V.also (L.inlines G) mo
  rw [Reached, treeFor_paths] at c
  choose! outs b e1 e2 using c
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := portable_paths ok ha St V giv nt (σ := fun π => (Bld.fn (b π) (outs π)).nodes F.fn w) (rev := fun π => (b π).rev) (outs := outs) (base := fun π => (b π).base)
    fun π hπ => ⟨fine_sats (e1 π hπ).fine _ _, Fn.nodes_in F (Bld.fn (b π) (outs π)) w, e2 π hπ⟩
  obtain ⟨res, s, call⟩ := conclude' (g := Bld.fn (b π) (outs π)) lt ((e1 π hπ).follows t rules_ok (fun u hu => hs Y u (List.mem_filter.1 hu).1) m args w ld I pw) oc s1 s2
  exact call.mono fun v m' ⟨a, b, y, e, r⟩ => ⟨a, b, y, ⟨o, e ▸ s, ans⟩, r⟩

/-! ## What calls leave -/

def On (F : Calls) (w : Way) (π : List Bool) (x : List W) : Prop := ∀ i b, π[i]? = some b → (den (w.at F x) (w.tests.getD i .poison) ≠ 0 ↔ b = true)

omit rt in
theorem on_snoc' {w π b x} : On F w (π ++ [b]) x ↔ On F w π x ∧ (den (w.at F x) (w.tests.getD π.length .poison) ≠ 0 ↔ b = true) := by
  refine ⟨fun h => ⟨fun i c e => h i c (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e), h _ _ (by simp)⟩, fun h i c e => ?_⟩
  rcases Nat.lt_or_ge i π.length with l | l
  · exact h.1 i c (by rwa [List.getElem?_append_left l] at e)
  · have := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : i = π.length := by simp at this; omega
    obtain rfl : b = c := by simpa using e
    exact h.2

omit rt in
theorem Way.Good.on {P Y u} {w : Way} (g : w.Good P Y F u) {x} (o : On F w w.π x) : ∀ z ∈ (w.fn.eval F x).zip w.π, (z.1 ≠ 0 ↔ z.2 = true) := fun z hz => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
  obtain ⟨p, q⟩ := List.getElem?_zip_eq_some.1 hi
  have lt := (List.getElem?_eq_some_iff.1 q).1
  have := congrArg (·[i]?) (g.tests.2 x)
  simp only [List.getElem?_take, lt, if_true, p, List.getElem?_map, List.getElem?_eq_getElem (g.tests.1 ▸ lt), Option.map_some, Option.some.injEq] at this
  simpa [this, List.getD_eq_getElem?_getD, g.tests.1 ▸ lt] using o i _ q

omit rt in
theorem clean_same {P Y u} {w : Way} (g : w.Good P Y F u) {k x x'} (s : ∀ i, k ≤ i → x.getD i 0 = x'.getD i 0) {a next} (c : Isa.Sym.Chain w.base w.rev next) (lt : a.lt next = true)
    (h : dirty k w.base (taint k w.base w.rev) a = false) : a.eval (w.at F x) = a.eval (w.at F x') := by
  cases a with
  | c => rfl
  | n i => exact (taint_same (fun i hi hk => by rw [Way.at, Way.at, Fn.nodes_in F w.fn x i hi, Fn.nodes_in F w.fn x' i hi, s i hk]) c g.fine (g.sats x) (g.sats x')).2 i (by simpa [Atom.lt] using lt) h

omit rt in
theorem cleanBut_get {k base t but} : ∀ {l j}, cleanBut k base t but l j = true → ∀ i, i + 1 < l.length → but (j + i) = false → dirty k base t (l.getD i (.c 0)) = false
  | a :: b :: r, j, h, i, hi, hb => by
    simp only [cleanBut] at h
    cases c : but j || !dirty k base t a <;> simp only [c, cond_true, cond_false, reduceCtorEq] at h
    cases i with
    | zero => simpa [show but j = false from hb] using c
    | succ i => exact cleanBut_get h i (by simpa using hi) (by rw [← hb]; congr 1; omega)

omit rt in
theorem last_word {w : Way} {v x t} (h : lastWord w.outs = some v) (lt : t < w.outs.length) : ((w.fn.eval F x).drop t).getLast? = some v := by
  unfold lastWord at h
  split at h <;> cases h
  rename_i q
  rw [List.getLast?_drop, if_neg (by simp [Fn.eval, Way.fn]; omega)]
  simp [Fn.eval, Way.fn, List.getLast?_map, q, Atom.eval]

omit rt in
theorem fanned_sound {P Y u ws k first but more} (G : ∀ x ∈ ws, x.1.Good P Y F u ∧ x.2 = taint k x.1.base x.1.rev) {Q : List W → List W → Prop}
    (hf : ∀ w : Way, w.Good P Y F u → more w = true → ∀ x, On F w w.π x → Q x ((w.fn.eval F x).drop w.π.length)) :
    ∀ (t : Fan) π a, fanned ws k first but more t π = some a → a ∈ ws ∧ ∃ φ : List W → List W, (∀ x, On F a.1 π x → Q x (φ x)) ∧
      (∀ x x', (∀ i, k ≤ i → x.getD i 0 = x'.getD i 0) → On F a.1 π x → On F a.1 π x' → (φ x).getLast? = (φ x').getLast? → Equally first but (φ x) (φ x')) ∧
      (t.isLeaf = true → ∀ v, lastWord a.1.outs = some v → ∀ x, (φ x).getLast? = some v)
  | .leaf n, π, a, h => by
    simp only [fanned, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨e, ⟨⟨rfl, lt⟩, m⟩, c⟩ := h
    obtain ⟨g, et⟩ := G a (List.mem_of_getElem? e)
    refine ⟨List.mem_of_getElem? e, fun x => (a.1.fn.eval F x).drop a.1.π.length, hf _ g m, fun x x' s _ _ _ j hj l => ?_, fun _ v hv x => last_word hv lt⟩
    have l : a.1.π.length + (first + j) + 1 < a.1.outs.length := by simp [Fn.eval, Way.fn] at l; omega
    have d (y : List W) : (y.drop a.1.π.length).getD (first + j) 0 = y.getD (a.1.π.length + (first + j)) 0 := by simp [List.getD_eq_getElem?_getD]
    obtain ⟨next, ch, lo⟩ := g.chain
    rw [d, d, eval_getD (g := a.1.fn) (by show _ < a.1.outs.length; omega), eval_getD (g := a.1.fn) (by show _ < a.1.outs.length; omega)]
    have := cleanBut_get c j (by simp; omega) (by simpa using hj)
    refine clean_same g s ch (List.all_eq_true.1 (below_all lo) _ (by rw [List.getD_eq_getElem _ _ (by show _ < a.1.outs.length; omega)]; exact List.getElem_mem _)) ?_
    simpa [et, Way.fn, List.getD_eq_getElem?_getD, Nat.add_assoc] using this
  | .fork i j s t, π, a, h => by
    simp only [fanned, Option.bind_eq_some_iff] at h
    obtain ⟨a', ea, b, eb, h⟩ := h
    rw [Bool.cond_eq_ite] at h
    split at h <;> cases h
    rename_i c
    simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists, bne_iff_ne, beq_iff_eq, Nat.beq_eq, Bool.not_eq_true'] at c
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
    obtain ⟨ma, φ, a1, a2, a3⟩ := fanned_sound G hf s _ _ ea
    obtain ⟨mb, ψ, b1, b2, b3⟩ := fanned_sound G hf t _ _ eb
    obtain ⟨ga, ta⟩ := G a ma
    obtain ⟨next, ch, -⟩ := ga.chain
    have src {q} (hq : q ≤ π.length) : ∀ y ∈ sources (a.1.tests.getD q .poison), y.lt (nextOf a.1.base (a.1.rev.drop i)) = true := fun y hy => by
      refine List.all_eq_true.1 (below_all c4) y (List.mem_flatMap.2 ⟨_, ?_, hy⟩)
      cases e : a.1.tests[q]? with
      | none => simp [List.getD_eq_getElem?_getD, e, sources] at hy
      | some v => simpa [List.getD_eq_getElem?_getD, e] using List.mem_of_getElem? (l := a.1.tests.take (π.length + 1)) (i := q) (by rw [List.getElem?_take, if_pos (by omega), e])
    have same (x q) (hq : q ≤ π.length) : den (a.1.at F x) (a.1.tests.getD q .poison) = den (b.1.at F x) (b.1.tests.getD q .poison) := by
      rw [show b.1.tests.getD q .poison = a.1.tests.getD q .poison by simpa [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.lt_succ_of_le hq] using congrArg (·.getD q .poison) c1.symm]
      refine den_congr fun y hy => Atom.eval_congr (agree_below (chain_drop i ch).1 (fun e he => ga.fine e (List.mem_of_mem_drop he)) (sameRev_eq c3 ▸ ((G b mb).1.sats x).drop j) ((ga.sats x).drop i) fun q hq => ?_) (src hq y hy)
      rw [Way.at, Way.at, Fn.nodes_in F a.1.fn x q hq, Fn.nodes_in F b.1.fn x q (show q < b.1.base from c2 ▸ hq)]
    have yes {x} (o : On F a.1 π x) (t : den (a.1.at F x) (a.1.tests.getD π.length .poison) ≠ 0) : On F a.1 (π ++ [true]) x := on_snoc'.2 ⟨o, by simp only [iff_true]; exact t⟩
    have no {x} (o : On F a.1 π x) (t : ¬ den (a.1.at F x) (a.1.tests.getD π.length .poison) ≠ 0) : On F b.1 (π ++ [false]) x :=
      on_snoc'.2 ⟨fun i c e => same x i (List.getElem?_eq_some_iff.1 e).1.le ▸ o i c e, by rw [← same x _ le_rfl]; simpa using t⟩
    refine ⟨ma, fun x => if den (a.1.at F x) (a.1.tests.getD π.length .poison) ≠ 0 then φ x else ψ x, fun x o => ?_, fun x x' s o o' e => ?_, nofun⟩
    · dsimp only; split
      exacts [a1 x (yes o ‹_›), b1 x (no o ‹_›)]
    · have clash {y y'} (s : ∀ i, k ≤ i → y.getD i 0 = y'.getD i 0) (t : den (a.1.at F y) (a.1.tests.getD π.length .poison) ≠ 0) (t' : ¬ den (a.1.at F y') (a.1.tests.getD π.length .poison) ≠ 0)
          (e : (φ y).getLast? = (ψ y').getLast?) : False := by
        rcases c5 with q | ⟨⟨⟨⟨p1, p2⟩, v, hv⟩, w, hw⟩, ne⟩
        · rw [show (a.1.tests.take (π.length + 1)).getD π.length .poison = a.1.tests.getD π.length .poison by simp [List.getD_eq_getElem?_getD, List.getElem?_take], ta] at q
          refine t' (den_congr (fun z hz => clean_same ga s ch ?_ (anyDirty_false q z hz)) ▸ t)
          have := src le_rfl z hz
          have := (chain_drop i ch).2
          cases z <;> simp_all [Atom.lt]; omega
        · rw [a3 p1 v hv, b3 p2 w hw] at e; exact ne (by rw [hv, hw, e])
      dsimp only at e ⊢
      by_cases t : den (a.1.at F x) (a.1.tests.getD π.length .poison) ≠ 0 <;> by_cases t' : den (a.1.at F x') (a.1.tests.getD π.length .poison) ≠ 0 <;> simp only [t, t', if_true, if_false, not_false_eq_true, ne_eq] at e ⊢
      · exact a2 x x' s (yes o t) (yes o' t') e
      · exact (clash s t t' e).elim
      · exact (clash (fun i h => (s i h).symm) t' t e.symm).elim
      · exact b2 x x' s (no o t) (no o' t') e

omit rt in
theorem fans_sound {P Y u sums k first but more} (t : ∀ i x, F.pre i x) (hs : ∀ v ∈ sums, v.Holds P Y F) (c : Walks P rules sums u (fans k first but more)) {Q : List W → List W → Prop}
    (hf : ∀ w : Way, w.Good P Y F u → more w = true → ∀ x, On F w w.π x → Q x ((w.fn.eval F x).drop w.π.length)) :
    ∃ φ : List W → List W, (∀ x, Q x (φ x)) ∧ ∀ x x', (∀ i, k ≤ i → x.getD i 0 = x'.getD i 0) → (φ x).getLast? = (φ x').getLast? → Equally first but (φ x) (φ x') := by
  obtain ⟨ws, h, w, c⟩ := c
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 c
  obtain ⟨-, φ, h1, h2, -⟩ := fanned_sound (F := F) (Y := Y) (List.forall_mem_map.2 fun x hx => ⟨(w x hx).good t rules_ok hs, rfl⟩) hf _ _ _ e
  exact ⟨φ, fun x => h1 x nofun, fun x x' s => h2 x x' s nofun nofun⟩

omit rt in
/-- The paths make a whole tree, and on each the results are as R says. -/
theorem fans_call {P Y u sums more} (t : ∀ i x, F.pre i x) (hs : ∀ v ∈ sums, v.Holds P Y F) (c : Walks P rules sums u (fans 0 0 (fun _ => true) more)) {R : List W → List W → Prop}
    (h : ∀ w : Way, more w = true → ∀ x, OnWay F w.fn w.π x → R x ((w.fn.eval F x).drop w.π.length)) (m args x) (ld : P.Loaded m) (I : Sym.Ins m u.objs u.params args x)
    (pw : (u.params.zip args).Pairwise (PairOk u)) : ∃ y, Edge.Call P Y u.name args m (u.Gives m args y) ∧ R x y := by
  obtain ⟨φ, h1, -⟩ := fans_sound t hs c (Q := fun x y => (∀ m args, P.Loaded m → Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → Edge.Call P Y u.name args m (u.Gives m args y)) ∧ R x y)
    fun w g k x o => ⟨fun m args ld I pw => g.follows m args x ld I pw (Way.Good.on g o), h w k x fun i b e => by
      have lt := (List.getElem?_eq_some_iff.1 e).1
      have := congrArg (·.getD i 0) (g.tests.2 x)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, lt, if_true, List.getElem?_map, List.getElem?_eq_getElem (g.tests.1 ▸ lt), Option.map_some, Option.getD_some] at this
      rw [List.getD_eq_getElem?_getD, this]
      simpa [List.getD_eq_getElem?_getD, g.tests.1 ▸ lt] using o i b e⟩
  exact ⟨φ x, (h1 x).1 m args ld I pw, (h1 x).2⟩

omit rt in
theorem forgets_ways {P Y u sums k first but} (t : ∀ i x, F.pre i x) (hs : ∀ v ∈ sums, v.Holds P Y F) (c : Walks P rules sums u (fans k first but fun _ => true)) : Forgets P Y u k first but := by
  obtain ⟨φ, h1, h2⟩ := fans_sound t hs c (Q := fun x y => ∀ m args, P.Loaded m → Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → Edge.Call P Y u.name args m (u.Gives m args y))
    fun w g _ x o m args ld I pw => g.follows m args x ld I pw (Way.Good.on g o)
  exact ⟨φ, fun m args x => h1 x m args, h2⟩

omit rt in
/-- STATUS: if the check on paths passes, a call over the portable machine `Forgets` its first k words. -/
theorem forgets_text' {P T jobs u k first but} (U : Units P T jobs) (c : Walks P rules (jobs.map (·.sum)) u (fans k first but fun _ => true)) (Y) : Forgets P Y u k first but := by
  obtain ⟨F, t, -, h⟩ := U.world
  exact forgets_ways t (h Y) c

/-- STATUS: if the check on paths passes, a call over machines that obey `Forgets` its first k words. -/
theorem forgets_over' {R : C.S} {P T} {aids : List Fn} {jobs n r u k first but Y f J control} (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true)
    (h : (decide (n ≤ D.form.size) && (outsides D n r).all fun u => (P.funcs.lookup u.name).isNone) = true)
    (c : Walks P rules (jobs.map (·.sum) ++ outsides D n r) u (fans k first but fun _ => true)) (O : Obeys Y C D R X f) (Lv : Leaves Y D J control) : Forgets P Y u k first but := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨F, t, -, -, -, h, -⟩ := world' h.1 hr.symm U wf (List.all_eq_true.1 h.2) O Lv
  exact forgets_ways t h c

omit rt in
theorem bytesBefore_eval {w : Way} {first x} (S : Sats F (w.at F x) w.rev) : ∀ {l c j}, bytesBefore w first c j l = true →
    l.map (·.eval (w.at F x)) = ((List.range (cellsOf c)).map fun q => catEval (x.getD · 0) [⟨.n (first + j / 8 + q), 0, 8 * min 8 (c - 8 * q)⟩]) ++ [1] := by
  intro l
  induction l with
  | nil => intro c j h; cases c <;> simp [bytesBefore] at h
  | cons a l ih =>
    intro c j h
    cases c with
    | zero => simp only [bytesBefore, beq_iff_eq] at h; rw [h]; rfl
    | succ c =>
      cases a with
      | c => simp [bytesBefore] at h
      | n i =>
        simp only [bytesBefore, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, List.any_eq_true] at h
        obtain ⟨⟨lt, h⟩, rest⟩ := h
        have inp : w.at F x (first + j / 8) = x.getD (first + j / 8) 0 := Fn.nodes_in F w.fn x _ lt
        rw [List.map_cons, ih rest, show cellsOf (c + 1) = cellsOf (c - 7) + 1 by unfold cellsOf; omega, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
        congr 1
        · rcases h with ⟨rfl, le⟩ | ⟨e, he, rfl, q⟩
          · simp [Atom.eval, inp, catEval, catNat, show min 8 (c + 1) = 8 by omega, Nat.mod_eq_of_lt (BitVec.isLt _)]
          · have := S e he
            rw [Isa.Sym.Stmt.eq_of_same q] at this
            simpa [Atom.eval, catEval, catNat, inp, Stmt.Sat] using this
        · congr 1
          refine List.map_congr_left fun q _ => ?_
          simp only [Function.comp, show first + (j + 8) / 8 + q = first + j / 8 + (q + 1) by omega, show c - 7 - 8 * q = c + 1 - 8 * (q + 1) by omega]

def refusing (first bytes : ℕ) (ws : List Way) (_ : Unit) : Bool := ws.any fun w => w.π.isEmpty && bytesBefore w first bytes 0 w.outs

omit rt in
/-- STATUS: if the check on paths passes, the call is refused, and the output stays as it was. -/
theorem refuses' {P a n} (lo : outBytes D.form.size a ≤ 8 * (17 + givenWords))
    (c : Walks P rules [] (entry D a n) (refusing (72 + (tableWords D a).1 + (tableWords D a).2.1 + (tableWords D a).2.2) (outBytes D.form.size a))) :
    SmallBase.Words.Acts P (entry D a n) fun x y => y = (untouched D a).eval ⟨fun _ _ => [], fun _ _ => True⟩ x := by
  generalize hf : 72 + _ + _ + _ = first, hb : outBytes _ _ = bytes at c lo
  obtain ⟨ws, _, w, c⟩ := c
  simp only [refusing, List.any_eq_true, Bool.and_eq_true, List.isEmpty_iff] at c
  obtain ⟨v, hv, e, c⟩ := c
  intro Y m args x ld I pw _
  let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  have g := (w v hv).good (F := F) (Y := Y) (fun _ _ => trivial) rules_ok (by simp)
  refine (g.follows m args x ld I pw (by simp [e])).mono fun _ m' ⟨a1, b, y, ey, q⟩ => ⟨a1, b, y, ey.symm.trans ?_, q⟩
  rw [e, List.length_nil, List.drop_zero, show v.fn.eval F x = _ from bytesBefore_eval (g.sats x) c]
  simp only [untouched, hf, hb, Fn.eval, List.map_append, List.map_map, List.range'_eq_map_range]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have lt := List.mem_range.1 hq
  have S := Seam.sat_map _ (fun _ => rfl) _ _ (Fn.nodes_sat F ⟨first + (17 + givenWords), (List.range (cellsOf bytes)).map fun j => .cat [⟨.n (first + j), 0, 8 * min 8 (bytes - 8 * j)⟩], []⟩ x
    (Seam.wf_map (n := first + (17 + givenWords)) _ _ _ le_rfl fun j hj => by have := List.mem_range.1 hj; simp [Stmt.atoms, Atom.lt]; unfold cellsOf at this; omega)) q (by simpa using lt)
  simp only [List.getElem_range, Stmt.Sat] at S
  refine Eq.trans ?_ S.symm
  simp only [catEval, catNat, Atom.eval, Nat.zero_div, Nat.add_zero]
  rw [Fn.nodes_in F _ x _ (by show _ < first + (17 + givenWords); unfold cellsOf at lt; omega)]

def straight (ws : List Way) (_ : Unit) : Bool := ws.any (·.π.isEmpty)
omit rt in
theorem Units.less {P T jobs} (U : Units P T jobs) (p) : Units P T (jobs.filter p) := ⟨U.1, fun F M Y j h => U.2 F M Y j (List.mem_filter.1 h).1⟩

omit rt in
/-- STATUS: if the checks pass, these calls show nothing of their data. -/
theorem time_ways {P T jobs} {l : List Sum} (U : Units (without P "modulus.c:all_zero") T jobs) (c : ∀ u ∈ l, Walks (without P "modulus.c:all_zero") rules (jobs.map (·.sum)) u straight)
    (q : Planned (without P "modulus.c:all_zero") ["modulus.c:all_zero"] (l.map fun u => (u.name, [])) ["modulus.c:all_zero"]) : ∀ u ∈ l, Steady P u := by
  obtain ⟨F, t, -, hs⟩ := U.world
  refine time_of (fun u hu m args x ld I pw => ?_) q
  obtain ⟨ws, _, w, c⟩ := c u hu
  obtain ⟨v, hv, e⟩ := List.any_eq_true.1 c
  exact (((w v hv).good t rules_ok (hs _)).follows m args x ld I pw (by simp [List.isEmpty_iff.1 e])).mono fun _ _ _ => trivial

/-- The results are these atoms of the inputs. -/
def exactly (l : List Atom) (ws : List Way) (_ : Unit) : Bool := ws.any fun w => w.π.isEmpty && sameNodes w.outs l && below w.base l
omit rt in
theorem exactly_acts {P u n l} (lt : below n l = true) (c : Walks P rules [] u (exactly l)) : SmallBase.Words.Acts P u fun x y => y = Fn.eval ⟨fun _ _ => [], fun _ _ => True⟩ ⟨n, [], l⟩ x := by
  obtain ⟨ws, _, w, c⟩ := c
  simp only [exactly, List.any_eq_true, Bool.and_eq_true, List.isEmpty_iff, sameNodes_iff] at c
  obtain ⟨v, hv, ⟨e, o⟩, b⟩ := c
  intro Y m args x ld I pw _
  let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  refine (((w v hv).good (F := F) (Y := Y) (fun _ _ => trivial) rules_ok (by simp)).follows m args x ld I pw (by simp [e])).mono fun _ m' ⟨a1, a2, y, ey, q⟩ => ⟨a1, a2, y, ey.symm.trans ?_, q⟩
  rw [e, List.length_nil, List.drop_zero, Fn.eval, Fn.eval, show v.fn.outs = l from o]
  exact List.map_congr_left fun a ha => (Atom.eval_congr (τ := (x.getD · 0)) (Fn.nodes_in F v.fn x) (List.all_eq_true.1 (below_all b) a ha)).trans
    (Atom.eval_congr (τ := (x.getD · 0)) (Fn.nodes_in F ⟨n, [], l⟩ x) (List.all_eq_true.1 (below_all lt) a ha)).symm

/-- Statements whose results are zero, and the cells given by their places -/
structure Zeros where
  laws : List (Law × Back × List ℕ)
  cells : Rope
def zeroAt (inl : Trie Fn) (w : Way) (x : Law × Back × List ℕ) : Bool := x.1.formed && sameFn inl 1 x.1.fn ⟨x.1.n, [], x.1.outs.map fun _ => .c 0⟩ && x.2.1.body x.1.body x.1.top x.2.2 w.rev
def kept (given : ℕ → Atom) (n k : ℕ) : Atom → Bool
  | .n j => Nat.ble fieldAt k && Nat.blt j n && (given j).same (.n k)
  | _ => false
def cleared (zero : List Atom) (given : ℕ → Atom) (n : ℕ) : List Atom → ℕ → Bool
  | [], k => Nat.beq k memoryWords
  | a :: l, k => bif a.same (.c 0) || kept given n k a || zero.any a.same then cleared zero given n l (k + 1) else false
def clearing (inl : Trie Fn) (memIn : List ℕ) (out : ℕ) (ws : List Way) (h : Zeros) : Bool :=
  let cells := memIn.map .n
  ws.any fun w => w.π.isEmpty && h.laws.all (zeroAt inl w) && Nat.ble memIn.length w.base && (h.cells.eats 0 memIn.length cells).isSome &&
    cleared (h.laws.flatMap fun x => x.1.outs.map x.2.1.atom) (h.cells.over memIn.length cells) memIn.length (w.outs.drop (1 + out)) 0

omit rt in
theorem cleared_get {zero given n} : ∀ {l k}, cleared zero given n l k = true → ∀ i, k + i < memoryWords → ∃ a, l[i]? = some a ∧ (a = .c 0 ∨ (∃ j, a = .n j ∧ fieldAt ≤ k + i ∧ j < n ∧ given j = .n (k + i)) ∨ a ∈ zero)
  | [], k, h, i, lt => by have := Nat.eq_of_beq_eq_true h; omega
  | a :: l, k, h, i, lt => by
    rw [cleared, Bool.cond_eq_ite] at h
    split at h <;> [skip; cases h]
    rename_i c
    cases i with
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using cleared_get h i (by omega)
    | zero =>
      simp only [Bool.or_eq_true, List.any_eq_true, same_iff] at c
      refine ⟨a, rfl, or_assoc.1 (c.imp (·.imp_right fun c => ?_) fun ⟨_, m, e⟩ => e ▸ m)⟩
      cases a <;> simp_all [kept, same_iff]

omit rt in
/-- STATUS: if the check on paths passes, the run leaves zeros below FIELD_AT, and from there on zeros or the words as they were. -/
theorem clears_ways {P T jobs p inl r i} (U : Units P T jobs) (e : pickTable p T 0 = inl) (c : Walks P rules (jobs.map (·.sum)) (whole r i 0) (clearing inl r.memIn (cellsOf r.out))) : Clears P r i := by
  obtain ⟨F, t, G, hs⟩ := U.world
  obtain ⟨ws, h, w, c⟩ := c
  simp only [clearing, List.any_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Nat.ble_eq] at c
  obtain ⟨v, hv, ⟨⟨⟨e0, z⟩, n⟩, ro⟩, c⟩ := c
  intro Y m args x ld I pw _
  have g := (w v hv).good (Y := Y) t rules_ok (hs Y)
  refine (g.follows m args x ld I pw (by simp [e0])).mono fun _ m' ⟨a1, a2, y, ey, q⟩ => ⟨a1, a2, y, fun k hk => ?_, q⟩
  obtain ⟨a, ea, ha⟩ := cleared_get c k (by omega)
  erw [← ey]
  have val : (((v.fn.eval F x).drop v.π.length).drop (1 + cellsOf r.out)).getD k 1 = a.eval (v.at F x) := by
    rw [e0, List.length_nil, List.drop_zero, Fn.eval, ← List.map_drop, List.getD_eq_getElem?_getD, List.getElem?_map, show (v.fn.outs.drop _)[k]? = _ from ea]; rfl
  rw [val]
  rcases ha with rfl | ⟨j, rfl, f, lt, q⟩ | ha
  · exact .inl rfl
  · rw [Rope.over_eq ro] at q
    exact .inr ⟨by omega, j, by simpa [lt] using q, Fn.nodes_in F v.fn x j (Nat.lt_of_lt_of_le lt n)⟩
  · obtain ⟨L, hL, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have := z L hL
    simp only [zeroAt, Bool.and_eq_true] at this
    have s := sameFn_sound (e ▸ G.inlines p) this.1.2 ((List.range L.1.n).map (L.2.1.val (v.at F x)))
    rw [Law.eval this.1.1 (Back.body_sat this.2 (g.sats x) _ (by have := this.1.1; simp only [Law.formed, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1)), Fn.eval, List.map_map] at s
    exact .inl ((Back.atom_eval b).symm.trans (List.map_inj_left.1 s b hb))

def runAims (want few : List Arg) (e : Option (ℕ × List (Option SmallBase.Trace.DT))) (refuse : List ℕ) (size order : ℕ) (_ : List Bool) (outs : List Node) : List Aim :=
  ⟨none, [(0, fun _ => .full)], fun c => c.gives outs want (fun _ _ => false) e⟩ :: refuse.map fun h => ⟨none, [(2, fun _ => .full)], fun c s => c.refuses s outs few (loaded h size, .num order)⟩

def rowAims (want : List Arg) (e : Option (ℕ × List (Option SmallBase.Trace.DT))) (rows : List ℕ) (size order : ℕ) (_ : List Bool) (outs : List Node) : List Aim :=
  [⟨none, [(0, fun _ => .full)], fun c => c.gives outs want (fun _ _ => false) e⟩,
    ⟨none, [(2, fun _ => .full)], fun c s => c.refusesAll s outs want (rows.flatMap fun h => Expect.eight.map fun j => (loadedAt h size j, .num order))⟩]

def writerAims (want : List Arg) (e : Option (ℕ × List (Option SmallBase.Trace.DT))) (_ : List Bool) (outs : List Node) : List Aim :=
  [⟨none, [(0, fun _ => .full)], fun c => c.gives (outs.drop 1) want (fun _ _ => false) e⟩]

/-- STATUS: if the checks on paths pass, run i of the portable machine keeps the promise of its program. -/
theorem run_covered {R : ℕ} (ok : D.Ok C R) {P T jobs lanes le i A} {K : Key} {means inl laws e} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true)
    (E : plainly A (Expect.program A.sig (K.consts true) i) = e) (k : D.key = K)
    (c : Covered inl P rules (jobs.map (·.sum)) (whole (D.run i) i 0) [[]] (context A le means laws .nil (numbered [])) (D.run i).given (runAims (D.run i).want (if i = 3 then [.data 0 [0]] else (D.run i).want) e
      (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else []) D.form.size (D.constant 4)))
    (h8 : inRows i = [] := by rfl) : SmallBase.Words.Acts P (whole (D.run i) i 0) (Promise C D X i) := by
  subst k E
  rw [← D.consts_key] at c
  obtain ⟨more, mo, c⟩ := c
  obtain ⟨F, t, G, hs⟩ := U.world
  have V := L.valid (D := D) (R := (R : C.S)) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G (hb F G) (by simp)
  replace V := V.also (L.inlines G) mo
  obtain ⟨outs, b, w, c⟩ := c [] (.head _)
  intro Y m args x ld I pw _
  refine (w.follows t rules_ok (hs Y) m args x ld I pw (by simp)).mono fun v m' ⟨s, f, y, e, r⟩ => ⟨s, f, y, e ▸ judged_core ok true ?_ (fun h hh => ?_) (by rw [h8]; nofun), r⟩
  · obtain ⟨v, c⟩ := c _ (.head _)
    exact gives_takes (V.but v) (fine_sats w.fine outs x) (Fn.nodes_in F (Bld.fn b outs) x) c (fun _ => id) (Expect.natural _ i) expects_plainly
  · obtain ⟨v, c⟩ := c _ (.tail _ (List.mem_map_of_mem hh))
    exact fun ι G => refuses_sound (V.but v) (fine_sats w.fine outs x) (Fn.nodes_in F (Bld.fn b outs) x) G c

/-- STATUS: if the checks on paths pass, a run on eight of the portable machine keeps the promise of its program. -/
theorem rows_covered {R : ℕ} (ok : D.Ok C R) {P T jobs lanes le i A} {K : Key} {means inl laws e} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true)
    (E : plainly A (Expect.program A.sig (K.consts true) i) = e) (k : D.key = K)
    (c : Covered inl P rules (jobs.map (·.sum)) (whole (D.run i) i 0) [[]] (context A le means laws .nil (numbered [])) (D.run i).given (rowAims (D.run i).want e (inRows i) D.form.size (D.constant 4)))
    (hi : i = 21 ∨ i = 22 := by decide) : SmallBase.Words.Acts P (whole (D.run i) i 0) (Promise C D X i) := by
  subst k E
  rw [← D.consts_key] at c
  obtain ⟨more, mo, c⟩ := c
  obtain ⟨F, t, G, hs⟩ := U.world
  have V := L.valid (D := D) (R := (R : C.S)) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G (hb F G) (by simp)
  replace V := V.also (L.inlines G) mo
  obtain ⟨outs, b, w, c⟩ := c [] (.head _)
  intro Y m args x ld I pw _
  refine (w.follows t rules_ok (hs Y) m args x ld I pw (by simp)).mono fun v m' ⟨s, f, y, e, r⟩ => ⟨s, f, y, e ▸ judged_core ok true ?_ (by rw [if_neg (by omega), if_neg (by omega)]; nofun) fun h hh => ?_, r⟩
  · obtain ⟨v, c⟩ := c _ (.head _)
    exact gives_takes (V.but v) (fine_sats w.fine outs x) (Fn.nodes_in F (Bld.fn b outs) x) c (fun _ => id) (Expect.natural _ i) expects_plainly
  · obtain ⟨v, c⟩ := c _ (.tail _ (.head _))
    exact fun ι G ⟨l, j, hj, bad⟩ => refusesAll_sound (V.but v) (fine_sats w.fine outs x) (Fn.nodes_in F (Bld.fn b outs) x) G c
      (List.mem_flatMap.2 ⟨h, hh, List.mem_map.2 ⟨j, mem_eight.2 hj, rfl⟩⟩) (by unfold inRows at hh; split_ifs at hh <;> simp at hh <;> unfold rawBase <;> omega) (by rw [l]; nlinarith) bad

/-- STATUS: if the checks on paths pass, the writer of comb i on the portable machine writes it. -/
theorem writer_covered {R : ℕ} (ok : D.Ok C R) {P T jobs lanes le i A} {K : Key} {means inl laws e} (hi : i < 4) (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true)
    (E : plainly A (Expect.writer A.sig (K.consts false) i) = e) (k : D.key = K)
    (c : Covered inl P rules (jobs.map (·.sum)) (writes D i) [[]] (context A le means laws .nil (numbered [])) D.writer.given (writerAims (entriesWant D i) e)) : Writes C D X P i := by
  subst k E
  rw [← D.consts_key] at c
  obtain ⟨more, mo, c⟩ := c
  obtain ⟨F, t, G, hs⟩ := U.world
  have V := L.valid (D := D) (R := (R : C.S)) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G (hb F G) (by simp)
  replace V := V.also (L.inlines G) mo
  obtain ⟨outs, b, w, c⟩ := c [] (.head _)
  obtain ⟨v, c⟩ := c _ (.head _)
  intro ι a b' Q ha hb' e0 e1 e3 hQ hF Y m args x ld I pw giv
  obtain ⟨r, s, wr⟩ := gives_takes (V.but v) (fine_sats w.fine outs x) (Fn.nodes_in F (Bld.fn b outs) x) c (fun _ => id) (Expect.writer_natural _ i) expects_plainly ι giv _ (Small.written ok hi ha hb' e0 e1 e3 hQ hF)
  refine (w.follows t rules_ok (hs Y) m args x ld I pw (by simp)).mono fun v m' ⟨a, b, y, e, q⟩ => ⟨a, b, y, ⟨r, ?_, wr⟩, q⟩
  obtain ⟨vs, h1, rfl⟩ := s
  rw [List.take_of_length_le (by rw [List.length_map, h1.length_eq]), ← e]
  exact ⟨vs, by simpa [Fn.eval, Bld.fn, List.map_drop] using h1, rfl⟩

end NistP.Small.Text
