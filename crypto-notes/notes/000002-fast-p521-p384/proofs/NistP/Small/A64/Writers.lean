import NistP.Small.A64.Whole
import NistP.Small.Prep.Builds
/-! # The runs that C writes as it goes: combs and digests -/
namespace NistP.Small.A64
variable [Routines]
set_option maxRecDepth 100000
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.SmallBase NistP.SmallBase.Trace
variable {env : Env} {p : Program} {C : Curve} {R : ℕ} {X : Format C.p} {U : Setup} {dit : W} {d : Done}

/-- The runs of the writer of comb i are steps on the state.  Taken in turn, the first shows whether (a, b) lies on the curve, and all show the tables. -/
def Writes (env : Env) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (dit : W) (D : Dump) (i : ℕ) : Prop :=
  ∃ steps : List Step, List.Forall₂ (fun x a => a.want = x.2.map inState ∧
      Keeps env p dit (call p F (writerRun D x.1)) fun x y => ∃ σ, a.Leads X (ideal C R) state.length x (y.drop 1) σ) (D.pieces i) steps ∧
    ∀ x ι, (∀ g ∈ writerGiven, g.Holds X ι x) → ∀ a b : ℕ, a < C.p → b < C.p → ι 10 = [a] → ι 11 = [b] → ι 13 = [(4 * C.b : C.F).val] →
      (∀ ys, Ran X (ideal C R) state.length (steps.take 1) x ys → ShowAll X (steps.take 1) ys [[(offBy C a b).val]]) ∧
      ∀ ys P, Ran X (ideal C R) state.length steps x ys → IsAff P (a : C.F) b → Factor C ι i → ∃ r, ShowAll X steps ys r ∧ Spread C D.consts (factorOf C ι i) i P r

theorem writtenPasses_steps (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) {D ms i} (h : writtenPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms) (le : U.le = X.le) (ok : D.Ok C R) (hi : i < 4)
    (k cpu v) : Prep.Stepped (fun l f => ∀ m ∈ ms, ∀ cpu pace, Runs env p public' (call p U.F (writerRun (inMode D m.1 cpu pace) l)) m f) C R X (inMode D k cpu v) state inState i := by
  unfold writtenPasses at h
  obtain ⟨t, h⟩ := foundOk_elim h
  simp only [writerOk, Bool.and_eq_true, le, List.all_eq_true, beq_iff_eq, Option.any_eq_true, List.mem_range] at h
  obtain ⟨hs, w, ⟨-, c1⟩, c2⟩ := h.2 i hi
  replace h := h.1
  refine ⟨writerSteps d D i hs, ?_, fun x ι h a b ha hb e0 e1 e3 => ⟨fun ys r => onCurve_sound c2 r h ha hb e0 e1 e3, fun ys P r hP hF => consts_in D k cpu v false ▸ writer_sound ok hi c1 r h ha hb e0 e1 e3 hP hF⟩⟩
  clear c1 c2
  rw [writerSteps, show (inMode D k cpu v).pieces i = D.pieces i from rfl]
  generalize D.pieces i = l at w
  induction l generalizing hs with
  | nil => cases w; exact .nil
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at w
    obtain ⟨f, e, hs, w, rfl⟩ := w
    obtain ⟨F, M, r⟩ := runPasses_sound hl P (h _ (lookup_mem e))
    exact .cons ⟨rfl, f.eval F, fun m hm _ _ => (call_in (writerRun D x.1)).symm ▸ r m hm, fun x => ⟨_, F, x, fun _ _ => rfl, M, rfl, rfl⟩⟩ (ih hs w)

theorem writtenPasses_sound (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) {D ms i} (h : writtenPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms) (le : U.le = X.le) (ok : D.Ok C R) (hi : i < 4) :
    ∀ m ∈ ms, ∀ cpu pace, Writes env p C R X U.F m.2 (inMode D m.1 cpu pace) i := fun m hm cpu pace =>
  let ⟨steps, a, b⟩ := writtenPasses_steps hl P h le ok hi m.1 cpu pace
  ⟨steps, a.imp fun _ _ ⟨w, f, r, s⟩ => let ⟨⟨c, v, o, t, k, _⟩, _⟩ := r m hm cpu pace; ⟨w, c, f, v, o, t, k, s⟩, b⟩

/-- The n bytes are read as a big-endian number into T2.  An observer sees addresses only, and no other cell of the memory is written. -/
def Digests (env : Env) (p : Program) {C : Curve} (X : Format C.p) (F : Field) (dit : W) (D : Dump) (n : ℕ) : Prop :=
  let g := call p F (digestRun D n)
  ∃ c f, Isa.Valid env p c f (fun _ => True) ∧ g.opens (aapcs dit) p.data.length c ∧ g.returns (aapcs dit) p.data.length c ∧ keeps dit c ∧ g.unwritten p.data.length c ∧
    ∀ x ι (b : Bytes), (∀ g ∈ Dump.bytesGiven 0 0 n, g.Holds X ι x) → ι 0 = values b → b.length = n → Shows X (f x) [.data 0 [0], .data 0 (nine 1)] [[0], [beNat b]]

theorem placeTrie_key : ∀ {l : List Place} {k pl}, (placeTrie l).get k = some pl → pl.key = k
  | [], _, _, h => by simp [placeTrie] at h
  | a :: t, k, pl, h => by
    simp only [placeTrie, Trie.get_set] at h
    split at h
    · cases h; simp [*]
    · exact placeTrie_key h

theorem unwritten_of {F D n nD c} (h : confined nD c) (l : D.constants.length ≤ slot 19) : (call p F (digestRun D n)).unwritten nD c := by
  refine List.all_eq_true.2 fun k hk => Option.isNone_iff_eq_none.2 (Option.eq_none_iff_forall_ne_some.2 fun pl e => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (placeTrie_mem e)
  have a := List.all_eq_true.1 h x hx
  have b : k < slot 19 ∨ slot 19 + 9 ≤ k := by
    simp only [call, digestRun, List.mem_append, List.mem_cons, List.mem_filter, List.mem_map, Bool.or_eq_true, decide_eq_true_eq] at hk
    rcases hk with (h | h) | ⟨_, ⟨⟨y, hy, rfl⟩, -⟩, rfl⟩
    exacts [.inl (by unfold unasked at h; split at h <;> simp at h <;> unfold slot <;> omega), h.2, .inl ((List.snd_lt_of_mem_zipIdx hy).trans_le (by simpa using l))]
  rw [placeTrie_key e] at a
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, List.contains_nil, Bool.false_eq_true, or_false] at a
  simp only [Place.key, slot] at a b
  omega

theorem Runs.keeping {k m f l} {g : Call} (s : g.secret) (h : Runs env p k { g with keeps := l } m f) : Runs env p k g m f :=
  have z {c} (t : Call.returns { g with keeps := l } (aapcs m.2) p.data.length c) : g.returns (aapcs m.2) p.data.length c := by
    simpa [Call.returns, Call.outs, Call.back, Call.nArg, Call.atControl, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, s] using t
  let ⟨⟨c, v, o, t, r⟩, d, c', f', v', o', t'⟩ := h
  ⟨⟨c, v, o, z t, r⟩, d, c', f', v', o', z t'⟩

set_option maxRecDepth 8000 in
theorem digestPasses_sound (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) {D ms n} (h : digestPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms n) (le : U.le = X.le) :
    ∀ m ∈ ms, ∀ cpu pace, let E := inMode D m.1 cpu pace; let g := call p U.F (digestRun E n)
      Digests env p X U.F m.2 E n ∧ (m.1.testBit 3 → UnderDit env p (aapcs m.2) g false) ∧ (∃ f, Performs env p (aapcs m.2) g (100 + n) f ∧ ∀ x, Computes C E R X (100 + n) x (f x)) ∧ Offered env p g m := fun m hm cpu pace => by
  intro E g
  unfold digestPasses at h
  obtain ⟨h, e⟩ := foundOk_elim h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨short, e⟩, net⟩ := e
  obtain ⟨F, m', r⟩ := runPasses_sound hl P e
  have r : Runs env p digest g m (h.eval F) := by
    have := call_in (p := p) (F := U.F) (D := D) (m := m.1) (a := cpu) (b := pace) { digestRun D n with keeps := [] }
    refine Runs.keeping rfl (l := unasked (digestRun D n) ++ []) ?_
    simp only [digestRun] at this
    have r := r m hm
    simp only [digestRun, ← this] at r
    exact r
  rw [digestOk, le] at net
  obtain ⟨⟨c, v, o, r, kp, -, un, -⟩, dit, off⟩ := r
  replace un (z) : g.unwritten p.data.length c := unwritten_of (un z) (by simpa [E, inMode] using short)
  refine ⟨?_, dit rfl, ⟨_, ⟨c, .inr ⟨v, by omega⟩, o, r, fun _ => un rfl⟩, digest_computes (tree_digest _ _ ▸ net) m'⟩, off⟩
  refine ⟨c, _, v, o, r, kp, un rfl, fun x ι b given eb lb => netCheck_sound (E := digestTree n) basic (fun H => ?_) free_asks net m' given fun ι' same => ⟨fine_real, ?_⟩⟩
  · simp [digestTree, RTree.map, Expect.fine_map H, Expect.f_map H, Expect.all_map H, H.call, H.inp, Function.comp_def]
  · have := load_real (C := C) (R := R) (K := { D.consts with size := n }) ((same 0 (by decide)).trans eb) lb
    exact congrArg (fun z => [[0], z]) this

/-- The program that is only END 1 clears as the programs on secrets do, with status 0; the elements stay, and the registers that need not be kept are zero. -/
def Wipes (env : Env) (p : Program) (F : Field) (dit : W) (D : Dump) : Prop :=
  let g := call p F (wipeRun D)
  ∃ c, Isa.Valid env p c (fun _ => [0]) (fun _ => True) ∧ g.opens (aapcs dit) p.data.length c ∧ g.returns (aapcs dit) p.data.length c ∧ keeps dit c ∧ g.wipes (aapcs dit) p.data.length 16384 c ∧
    g.spares p.data.length c ∧ zeroed (scratch (aapcs dit) false) c

theorem deep_wipe (p F D) : deep (call p F (wipeRun D)).toRun = 16384 := by simp [deep, call, wipeRun, decode]

theorem wipePasses_sound (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) {D ms} (h : wipePasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms) :
    ∀ m ∈ ms, ∀ cpu pace, Wipes env p U.F m.2 (inMode D m.1 cpu pace) ∧ Offered env p (call p U.F (wipeRun (inMode D m.1 cpu pace))) m := fun m hm cpu pace => by
  unfold wipePasses at h
  obtain ⟨h, e⟩ := foundOk_elim h
  obtain ⟨e, z⟩ := Bool.and_eq_true_iff.1 e
  obtain ⟨F, -, r⟩ := runPasses_sound hl P e
  obtain ⟨⟨c, v, o, t, kp, y, -, b⟩, -, off⟩ : Runs env p wiping (call p U.F (wipeRun (inMode D m.1 cpu pace))) m (h.eval F) := (call_in (wipeRun D)).symm ▸ r m hm
  rw [show h.eval F = fun _ => [0] from funext fun _ => by simp [Fn.eval, eq_of_beq z, Isa.Atom.eval]] at v
  exact ⟨⟨c, v, o, t, kp, deep_wipe p U.F _ ▸ (y rfl).1, b rfl⟩, off⟩

theorem written_of {pe ps p0 p8 p16 D ms} {t : List (List ℕ × Fn)} {k} (a : (t.take k).all fun x => runPasses p pe ps p0 p8 p16 U d public' (writerRun · x.1) D ms x.2) (b : (t.drop k).all fun x => runPasses p pe ps p0 p8 p16 U d public' (writerRun · x.1) D ms x.2)
    (c : (List.range 4).all fun i => ((D.pieces i).mapM (t.lookup ·.1)).any (writerOk U d D i)) : writtenPasses p pe ps p0 p8 p16 U d D ms :=
  foundOk_of (a := t) (Bool.and_eq_true_iff.2 ⟨by rw [← t.take_append_drop k, List.all_append, a, b]; rfl, c⟩)

theorem Runs.serves {D : Dump} {F m cpu pace i f} (lt : i < 100) (r : Runs env p (kind D i) (call p F ((inMode D m.1 cpu pace).run i)) m f) (s : ∀ x, Computes C (inMode D m.1 cpu pace) R X i x (f x)) :
    Serves env p (aapcs m.2) (call p F) C (inMode D m.1 cpu pace) R X i := by
  obtain ⟨⟨c, v, o, t, -⟩, -⟩ := r
  simp only [Serves, Dump.runOf, if_pos lt]
  refine ⟨f, ⟨c, ?_, o, t, by omega⟩, s⟩
  have e : (call p F ((inMode D m.1 cpu pace).run i)).secret = (D.run i).secret := by simp only [call, inMode, run_with]
  unfold kind at v
  cases z : (D.run i).secret <;> simp only [z, secret, public', if_true, if_false, Bool.false_eq_true] at v
  exacts [.inr ⟨v, by simp [e, z]⟩, .inl v]

/-! ## All runs of a field -/

/-- The checks of a field, in groups of modes. -/
structure Checked (p : Program) (U : Setup) (d : Done) (D : Dump) (groups : List (List Mode)) : Prop where
  programs : groups.all fun ms => (List.range 19).all (programPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms)
  writers : groups.all (writtenPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D)
  digests : groups.all fun ms => (List.range (D.form.size + 1)).all (digestPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms)
  wipe : groups.all (wipePasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D)

theorem of_groups {groups : List (List Mode)} {l : List ℕ} {q : List Mode → ℕ → Bool} (h : groups.all fun ms => l.all (q ms)) {m} (hm : m ∈ groups.flatten) {i} (hi : i ∈ l) : ∃ ms, m ∈ ms ∧ q ms i :=
  let ⟨ms, a, b⟩ := List.mem_flatten.1 hm
  ⟨ms, b, List.all_eq_true.1 (List.all_eq_true.1 h ms a) i hi⟩

variable (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) {D groups} (h : Checked p U d D groups) (le : U.le = X.le) (ok : D.Ok C R) {m} (hm : m ∈ groups.flatten) (cpu pace : ℕ)
include hl P h le hm

include ok in
theorem Checked.runs : ∀ i < 19, let E := inMode D m.1 cpu pace; let g := call p U.F (E.run i)
    Keeps env p m.2 g (Promise C E X i) ∧ (g.secret → m.1.testBit 3 → UnderDit env p (aapcs m.2) g true) := fun i hi =>
  let ⟨_, a, b⟩ := of_groups h.programs hm (List.mem_range.2 hi)
  let r := programPasses_sound hl P b le ok m a cpu pace
  ⟨r.1, r.2.1⟩

include ok in
theorem Checked.written : let E := inMode D m.1 cpu pace
    (∀ i < 4, Writes env p C R X U.F m.2 E i) ∧ ∀ n ≤ D.form.size, Digests env p X U.F m.2 E n ∧ (m.1.testBit 3 → UnderDit env p (aapcs m.2) (call p U.F (digestRun E n)) false) :=
  ⟨fun i hi => let ⟨ms, a, b⟩ := List.mem_flatten.1 hm; writtenPasses_sound hl P (List.all_eq_true.1 h.writers ms a) le ok hi m b cpu pace,
    fun n hn => let ⟨_, a, b⟩ := of_groups h.digests hm (List.mem_range.2 (Nat.lt_succ_of_le hn)); let r := digestPasses_sound hl P b le m a cpu pace; ⟨r.1, r.2.1⟩⟩

omit hm in
include ok in
theorem Checked.stepped {ms} (hs : ms ∈ groups) (k) : ∀ i < 4, Prep.Stepped (fun l f => ∀ m ∈ ms, ∀ v, Performs env p (aapcs m.2) (call p U.F (writerRun (inMode D m.1 cpu v) l)) 0 f)
    C R X (inMode D k cpu pace) state inState i := fun i hi =>
  let ⟨steps, a, b⟩ := writtenPasses_steps hl P (List.all_eq_true.1 h.writers ms hs) le ok hi k cpu pace
  ⟨steps, a.imp fun _ _ ⟨w, f, r, s⟩ => ⟨w, f, fun m hm u => let ⟨⟨c, v, o, t, _⟩, _⟩ := r m hm cpu u; ⟨c, .inr ⟨v, fun q => nomatch q.1⟩, o, t, by omega⟩, s⟩, b⟩

omit le in
theorem Checked.wipes : Wipes env p U.F m.2 (inMode D m.1 cpu pace) :=
  let ⟨ms, a, b⟩ := List.mem_flatten.1 hm
  (wipePasses_sound hl P (List.all_eq_true.1 h.wipe ms a) m b cpu pace).1

include ok in
theorem Checked.serves : ∀ i ∈ D.numbers, Serves env p (aapcs m.2) (call p U.F) C (inMode D m.1 cpu pace) R X i := fun i hi => by
  rcases List.mem_append.1 hi with k | k
  · have lt : i < 100 := (List.mem_range.1 k).trans (by decide)
    obtain ⟨_, a, b⟩ := of_groups h.programs hm k
    obtain ⟨f, r, s⟩ := (programPasses_sound hl P b le ok m a cpu pace).2.2 lt
    exact Runs.serves lt r s
  · obtain ⟨n, hn, rfl⟩ := List.mem_range'.1 k
    obtain ⟨_, a, b⟩ := of_groups h.digests hm (List.mem_range.2 hn)
    simp only [Serves, Dump.runOf, Nat.one_mul, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left]
    exact (digestPasses_sound hl P b le m a cpu pace).2.2.1

include ok in
theorem Checked.offered : let E := inMode D m.1 cpu pace
    ∀ r ∈ (List.range 19).map E.run ++ ((List.range 4).flatMap E.pieces).map (writerRun E ·.1) ++ (List.range (D.form.size + 1)).map (digestRun E) ++ [wipeRun E], Offered env p (call p U.F r) m := by
  intro E r hr
  obtain ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hr
  rcases hr with ((⟨i, hi, rfl⟩ | ⟨x, ⟨i, hi, hx⟩, rfl⟩) | ⟨n, hn, rfl⟩) | rfl
  · obtain ⟨_, a, b⟩ := of_groups h.programs hm hi
    obtain ⟨f, k, -⟩ := (programPasses_sound hl P b le ok m a cpu pace).2.2 ((List.mem_range.1 hi).trans (by decide))
    exact k.2.2
  · obtain ⟨steps, a, -⟩ := writtenPasses_steps hl P (List.all_eq_true.1 h.writers ms s) le ok (List.mem_range.1 hi) m.1 cpu pace
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨-, f, w, -⟩ := (List.forall₂_iff_get.1 a).2 k hk (a.length_eq ▸ hk)
    exact (w m hs cpu pace).2.2
  · obtain ⟨_, a, b⟩ := of_groups h.digests hm hn
    exact (digestPasses_sound hl P b le m a cpu pace).2.2.2
  · exact (wipePasses_sound hl P (List.all_eq_true.1 h.wipe ms s) m hs cpu pace).2

end NistP.Small.A64
