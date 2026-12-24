import NistP.Small.Text.Time
import NistP.Small.Check.Shim
import NistP.Small.Served.Obeys
import NistP.Small.Seam.Lanes
/-! # The functions of fastp.h over the assembly (statement and soundness of the check) -/
namespace NistP.Small.Text
variable [rt : Routines]
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym
open NistP.SmallBase.Words.Modulus (Gives)
variable {C : Curve} {D : Dump} {X : Format C.p}

/-- As Answers, with the functions Y outside the text. -/
def AnswersWith (Y : Outside) (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (a n : ℕ) : Prop :=
  ∀ ι d k h x y r s valid, Strings C D.consts ι (min n D.form.size) d k h x y r s valid a →
    ∀ m args w, P.Loaded m → Sym.Ins m (entry D a n).objs (entry D a n).params args w → ((entry D a n).params.zip args).Pairwise (PairOk (entry D a n)) →
      (∀ g ∈ givenOver D a (min n D.form.size), g.Holds (Seam.flat X D.form.limbs) ι w) →
      ∃ o out, Edge.Call P Y (entry D a n).name args m ((entry D a n).Gives m args o) ∧
        Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s valid a out

/-- As Answers, where the functions outside the text do what the assembly does. -/
def AnswersOver (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (a n : ℕ) : Prop :=
  ∀ Y f J control, Obeys Y C D R X f → Leaves Y D J control → AnswersWith Y C D X P a n

def used (n : ℕ) : List ℕ := List.range 19 ++ [100 + n]
def runsOf (D : Dump) (n : ℕ) : List (ℕ × Run) := (used n).map fun i => (i, D.runOf i)
def runsFor (D : Dump) (a n : ℕ) : List (ℕ × Run) := (runsOf D n).filter (allowed D a ·.1)
def machines (D : Dump) (n r : ℕ) : Table := (used n).zipIdx.flatMap fun i => [none, some (turned (r + 2 * i.2) (D.runOf i.1).all (D.runOf i.1).results)]
def runAt (n r id : ℕ) : Option ℕ := if r ≤ id ∧ (id - r) % 2 = 0 then (used n)[(id - r) / 2]? else none
def outsides (D : Dump) (n r : ℕ) : List Sum := controlSum (r + 40) :: (used n).zipIdx.map (fun i => leftSum D i.1 (r + 41 + i.2)) ++ (used n).zipIdx.map fun i => machineSum D i.1 (r + 2 * i.2 + 1)
def lowArg : Arg → Bool | .data k _ => k < 1000 | _ => true
def lowRun (D : Dump) (i : ℕ) : Bool :=
  (D.givenOf i).all (fun | .data k .. => k < 1000 | _ => true) && (D.wantOf i).all lowArg && (D.refusing i).all lowArg && 0 < (D.runOf i).results

/-- T: the functions on numbers and their parts; aids: those for table and pick. -/
def overOk (P : Program) (D : Dump) (T : Table) (aids : List Fn) (jobs : List Job) (z : Aids) (lanes : List (ℕ × ℕ × List Lane)) (le : ℕ → ℕ → Bool) (a length : ℕ) : Bool :=
  let n := min length D.form.size
  let r := T.length + aids.length
  let U := T ++ aids.map some ++ machines D n r
  let sums := outsides D n r
  a < 6 && unitsOk P U jobs && sums.all (fun u => (P.funcs.lookup u.name).isNone) && (used n).all (lowRun D) &&
    acrossOk P D U (jobs.map (·.sum) ++ sums) z T.length (fun i => T.length ≤ i || [z.failed, z.status, z.byte, z.mark, z.load].contains i || 3 ≤ a && z.load ≤ i && i ≤ z.load + 72) (runAt n r)
      (fun i => match runAt n r i with | some j => (D.runOf j).results | none => ((lanes.lookup i).map (·.1)).getD (if i = r + 40 then 1 else if r + 40 < i then memoryWords else width U i)) le
      (fun i => match runAt n r i with | some _ => [] | none => ((lanes.lookup i).map (·.2)).getD []) a length

omit rt in
theorem shows_flat {L y want r} (c : want.all lowArg) : Shows (Seam.flat X L) y want r ↔ Shows X y want r := by
  have one {a v} (c : lowArg a) : Arg.Holds (Seam.flat X L) y a v ↔ Arg.Holds X y a v := by
    cases a <;> first | rfl | simp_all [lowArg, Arg.Holds, Format.has, Seam.flat, Nat.not_le.2]
  refine exists_congr fun vs => and_congr_left' ?_
  induction want generalizing vs with
  | nil => simp
  | cons a l ih => simp only [List.all_cons, Bool.and_eq_true] at c; cases vs <;> simp [one c.1, ih c.2]

theorem computes_flat {R L i x y} (c : lowRun D i) (h : Computes C D R X i x y) : Computes C D R (Seam.flat X L) i x y := fun ι G => by
  simp only [lowRun, Bool.and_eq_true, List.all_eq_true (l := D.givenOf i)] at c
  have := h ι fun g hg => by
    have a := c.1.1.1 g hg; have b := G g hg
    cases g <;> first | exact b | simp_all [Given.Holds, Format.has, Seam.flat, Nat.not_le.2]
  exact ⟨fun r k => (shows_flat c.1.1.2).2 (this.1 r k), fun j hj b => (shows_flat c.1.2).2 (this.2 j hj b)⟩

omit rt in
theorem turned_eval {F : Calls} {id nIn k} {x : List W} (l : (F.fn id (words x (List.range nIn))).length = k) (hk : 0 < k) :
    (turned id nIn k).eval F x = (F.fn id (words x (List.range nIn))).tail ++ [(F.fn id (words x (List.range nIn))).headD 0] := by
  have S := ((turned id nIn k).nodes_sat F x (by simp [turned, wfBody, Stmt.atoms, Atom.lt])).1
  have ea : (List.range nIn).map ((turned id nIn k).nodes F.fn x) = words x (List.range nIn) := List.map_congr_left fun i hi => Fn.nodes_in F _ x i (List.mem_range.1 hi)
  simp only [turned, Stmt.Sat, List.map_map, Function.comp_def, Atom.eval] at S ea
  rw [ea] at S
  generalize F.fn id _ = y at *
  simp only [Fn.eval, turned, List.map_append, List.map_map, Function.comp_def, Atom.eval, List.map_cons, List.map_nil]
  congr 1
  · refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range'] at h1
    simpa [Nat.add_assoc, Nat.add_comm 1, show i + 1 < y.length by omega] using S (i + 1) (by omega)
  · cases y with
    | nil => simp at l; omega
    | cons a _ => simpa using S 0 hk

theorem world {R : C.S} {P T} {aids : List Fn} {jobs n r0 Y f J control} (hn : n ≤ D.form.size) (hr : r0 = T.length + aids.length) (c : unitsOk P (T ++ aids.map some ++ machines D n r0) jobs = true)
    (out : ∀ u ∈ outsides D n r0, (P.funcs.lookup u.name).isNone = true) (low : ∀ i ∈ used n, lowRun D i = true) (O : Obeys Y C D R X f) (Lv : Leaves Y D J control) :
    ∃ F : Calls, (∀ i x, F.pre i x) ∧ Gives F (T ++ aids.map some ++ machines D n r0) ∧ Gives F T ∧ Part F T.length aids ∧ (∀ u ∈ jobs.map (·.sum) ++ outsides D n r0, u.Holds P Y F) ∧
      ∀ id j, runAt n r0 id = some j → j ∈ used n ∧ j ∈ D.numbers ∧ ∀ x, F.fn id x = f j x := by
  simp only [unitsOk, Bool.and_eq_true] at c
  obtain ⟨w, j⟩ := c
  have mem {i} (hi : i ∈ used n) : i ∈ D.numbers := by simp only [used, Dump.numbers, List.mem_append, List.mem_range'_1, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega
  let B : Calls := ⟨fun i x => ((runAt n r0 i).map fun j => f j x).getD (if i = r0 + 40 then [control] else J ((used n).getD (i - (r0 + 41)) 0) x), fun _ _ => True⟩
  have M := Sym.Means.of (close_implements B _ w)
  have len : (T ++ aids.map some).length = r0 := by simp [hr]
  have at' (q e : ℕ) (he : e < 2) {i} (hq : (used n)[q]? = some i) : (T ++ aids.map some ++ machines D n r0)[r0 + 2 * q + e]? =
      [none, some (turned (r0 + 2 * q) (D.runOf i).all (D.runOf i).results)][e]? := by
    rw [List.getElem?_append_right (by omega), len, show r0 + 2 * q + e - r0 = 2 * q + e by omega]
    have lt : q < 20 := by simpa [used] using (List.getElem?_eq_some_iff.1 hq).1
    simp only [machines, used, List.range, List.range.loop] at hq ⊢
    interval_cases q <;> interval_cases e <;> cases hq <;> rfl
  have op (id j) (e : runAt n r0 id = some j) : j ∈ used n ∧ ∀ x, (total (close B 0 (T ++ aids.map some ++ machines D n r0))).fn id x = f j x := by
    have e' := e
    unfold runAt at e'
    split at e' <;> [skip; cases e']
    rename_i g
    refine ⟨List.mem_of_getElem? e', fun x => ?_⟩
    show (close B 0 _).fn id x = _
    rw [(close_open B _ id fun g' k => ?_).1]
    · simp only [B, e, Option.map_some, Option.getD_some]
    · rw [show id = r0 + 2 * ((id - r0) / 2) + 0 by omega, at' _ 0 (by decide) e'] at k; cases k
  have junk (i) (hi : r0 + 40 ≤ i) (x) : (total (close B 0 (T ++ aids.map some ++ machines D n r0))).fn i x = if i = r0 + 40 then [control] else J ((used n).getD (i - (r0 + 41)) 0) x := by
    show (close B 0 _).fn _ x = _
    rw [(close_open B _ _ fun g' k => ?_).1]
    · have : runAt n r0 i = none := by
        unfold runAt; split
        · exact List.getElem?_eq_none (by simp only [used, List.length_append, List.length_range, List.length_singleton]; omega)
        · rfl
      simp only [B, this, Option.map_none, Option.getD_none]
    · rw [List.getElem?_eq_none (by rw [List.length_append, len]; exact hi)] at k; cases k
  generalize total _ = F at M op junk
  have G : Gives F (T ++ aids.map some ++ machines D n r0) := M.2
  have GT : Gives F T := fun i g e => G i g (by
    have lt : i < T.length := by by_contra c; simp [List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
    rwa [List.append_assoc, List.getElem?_append_left lt])
  have GA : Part F T.length aids := fun i g e => G _ g (by
    have lt := (List.getElem?_eq_some_iff.1 e).1
    rw [List.getElem?_append_left (by rw [len]; omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, e]; rfl)
  have hs : ∀ u ∈ jobs.map (·.sum) ++ outsides D n r0, u.Holds P Y F := fun u hu => by
    rcases List.mem_append.1 hu with hu | hu'
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu; exact checkJobs_sound ⟨rfl, rfl, rules_ok⟩ M (by simp) j q hq
    have no := Option.isNone_iff_eq_none.1 (out u hu')
    simp only [outsides, List.cons_append, List.mem_cons, List.mem_append] at hu'
    rcases hu' with rfl | hu | hu
    · exact Lv.2.holds (fun x => (junk _ le_rfl x).trans (if_pos rfl)) no
    · obtain ⟨⟨i, q⟩, hq, rfl⟩ := List.mem_map.1 hu
      have e := List.mem_zipIdx_iff_getElem?.1 hq
      exact (Lv.1 i (mem (List.mem_of_getElem? e))).holds (fun x => by rw [junk _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, e]; rfl) no
    · obtain ⟨⟨i, q⟩, hq, rfl⟩ := List.mem_map.1 hu
      have e := List.mem_zipIdx_iff_getElem?.1 hq
      have hi := List.mem_of_getElem? e
      have ra : runAt n r0 (r0 + 2 * q) = some i := by simp [runAt, e]
      intro m args x ld I pw z
      have lx : words x (List.range (D.runOf i).all) = x := Cert.Inv.range_map_getD (by
        match args, I with
        | [_, _], ⟨_, _, l, _, e1, _, _, _, _, e2, _, e3, _, _, l', _, _, _, _, _, _, e4, _, e5, e6⟩ =>
          cases e1; cases (e6 : _ = []); subst e3 e5; simp_all [Sym.width])
      refine Yields.holds (F := ⟨fun _ y => (f i y).tail ++ [(f i y).headD 0], F.pre⟩) (id := r0 + 2 * q + 1) (O i (mem hi)).1 (fun _ => rfl) no m args x ld I pw nofun |>.mono ?_
      rintro v m' ⟨b1, b2, y, b3, b4⟩
      refine ⟨b1, b2, y, Eq.trans ?_ b3, b4⟩
      have lo := low i hi
      simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo
      show F.fn (r0 + 2 * q + 1) x = _
      rw [G _ _ (by rw [at' q 1 (by decide) e]; rfl), turned_eval (by rw [(op _ _ ra).2]; exact ((O i (mem hi)).2 _).2) lo.2, (op _ _ ra).2, lx]
  exact ⟨F, M.1, G, GT, GA, hs, fun id j e => ⟨(op id j e).1, mem (op id j e).1, (op id j e).2⟩⟩

theorem over_sound {R : ℕ} (ok : D.Ok C R) {P T aids jobs z lanes le a l} (c : overOk P D T aids jobs z lanes le a l = true) (hl : le = X.le)
    (hb : ∀ F, Gives F T → Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2) : AnswersOver C D R X P a l := by
  subst hl
  simp only [overOk, acrossOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Option.any_eq_true] at c
  obtain ⟨⟨⟨⟨ha, w⟩, out⟩, low⟩, c⟩ := c
  intro Y f J control O Lv ι d k h x y r s valid St m args v ld I pw giv
  have hn := Nat.min_le_right l D.form.size
  generalize min l D.form.size = n at *
  set r0 := T.length + aids.length
  obtain ⟨F, t, G, GT, GA, hs, op⟩ := world hn rfl w out low O Lv
  choose! fn e1 e2 e3 using c
  obtain ⟨π, hπ, ks, o, oc, s1, s2, ans⟩ := Small.runs_sound (X := Seam.flat X D.form.limbs) (F := F) ok ha e3 (fun π hπ g l k hg => by
    have kw := e2 π hπ _ hg
    simp only [beq_iff_eq] at kw
    cases ra : runAt n r0 g with
    | some i =>
      simp only [ra] at kw ⊢
      refine ⟨fun _ _ => nofun, fun _ e x => ?_⟩
      cases e
      obtain ⟨hi, hm, ev⟩ := op g i ra
      rw [ev, kw]
      exact ⟨computes_flat (low i hi) ((O i hm).2 _).1, ((O i hm).2 _).2⟩
    | none =>
      simp only [ra] at kw ⊢
      refine ⟨?_, nofun⟩
      cases e : lanes.lookup g with
      | none => exact fun _ _ => nofun
      | some l =>
        simp only [e, Option.map_some, Option.getD_some] at kw ⊢
        exact kw ▸ hb F GT GA (g, l) (by obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 e; simp [e])) giv St
  have e := e1 π hπ
  simp only [across, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, guard] at e
  obtain ⟨g0, p0, g1, p1, g2, -, _, q, p2⟩ := e
  split at q
  case isFalse => cases q
  rename_i q'
  rw [← p2, ← sameFn_sound (G.inlines _) q'] at s1 s2
  obtain ⟨res, s, call⟩ := conclude p1 (pathFn_sound t rules_ok (fun u hu => hs u (List.mem_filter.1 hu).1) p0 ld I pw) oc s1 s2
  exact ⟨res, o, call, (shows_flat (by simp [resultWant, lowArg])).1 s, ans⟩

end NistP.Small.Text
