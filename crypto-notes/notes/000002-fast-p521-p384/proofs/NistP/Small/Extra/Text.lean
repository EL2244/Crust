import NistP.Small.Text.Kernel
import NistP.Small.Extra.Paths
/-! # The further calls over the assembly (statements, and soundness of the check) -/
namespace NistP.Small.Extra
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text
open Isa.Sym (Trie)
open NistP.SmallBase.Trace (Atoms)
open NistP.SmallBase.Words.Modulus (Gives)
set_option maxHeartbeats 400000
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- Obeys and Leaves for the runs of l -/
def Obeying (l : List ℕ) (Y : Outside) (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (f J : ℕ → List W → List W) (control : W) : Prop :=
  (∀ i ∈ l, (Yields Y (machineSum D i 0) (f i) ∧ ∀ x, Computes C D R X i x (f i x) ∧ (f i x).length = (D.runOf i).results) ∧ Returns Y (leftSum D i 0) (J i)) ∧ Returns Y (controlSum 0) fun _ => [control]

/-- From inputs that hold ι, the call ends with a status and an output of which Q holds, if the functions outside the text do what the assembly does. -/
def Answers (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (F : Form) (given : List Given) (ι : ℕ → List ℕ) (Q : List (List ℕ) → Prop) : Prop :=
  ∀ Y f J control, Obeying F.runs Y C D R X f J control → ∀ m args w, P.Loaded m → Sym.Ins m F.entry.objs F.entry.params args w → (F.entry.params.zip args).Pairwise (PairOk F.entry) →
    (∀ g ∈ given, g.Holds (Seam.flat X D.form.limbs) ι w) →
    ∃ o out, Edge.Call P Y F.entry.name args m (F.entry.Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (resultWant F.bytes) out ∧ Q out

def outsides (D : Dump) (l : List ℕ) (r : ℕ) : List Sum := controlSum (r + 64) :: l.zipIdx.map (fun i => leftSum D i.1 (r + 65 + i.2)) ++ l.zipIdx.map fun i => machineSum D i.1 (r + 2 * i.2 + 1)
def infos (D : Dump) (l : List ℕ) (r : ℕ) : List (ℕ × Info) := l.zipIdx.map fun i => (r + 2 * i.2 + 1, ⟨i.1, D.givenOf i.1, D.wantOf i.1, (D.runOf i.1).results⟩)
def free (D : Dump) (P : Program) (l : List ℕ) (r : ℕ) : Bool := l.length ≤ 32 && (outsides D l r).all fun u => (P.funcs.lookup u.name).isNone
def ready (D : Dump) (P : Program) (K : Key) (l : List ℕ) (r : ℕ) : Bool := free D P l r && D.key = K && l.all (lowRun D)
def taken (bytes : Bool) (l : List Sum) : List Sum := l.filter fun v => bytes || v.name != "fastp_set_bytes"

theorem worldWith {R : C.S} (g : List W → List W) {P T} {aids : List Fn} {jobs l r0 Y f J control} (hr : r0 = T.length + aids.length) (c : Units P T jobs) (w : wfTable 0 (T ++ aids.map some) = true)
    (fr : free D P l r0 = true) (O : Obeying l Y C D R X f J control) :
    ∃ F : Calls, (∀ i x, F.pre i x) ∧ Gives F (T ++ aids.map some) ∧ Gives F T ∧ Text.Part F T.length aids ∧ (∀ u ∈ jobs.map (·.sum) ++ outsides D l r0, u.Holds P Y F) ∧
      (∀ e ∈ infos D l r0, e.2.i ∈ l ∧ ∀ x, F.fn e.1 x = (f e.2.i x).tail ++ [(f e.2.i x).headD 0]) ∧ F.fn (r0 + 100) = g := by
  simp only [free, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at fr
  obtain ⟨few, out⟩ := fr
  let B : Calls := ⟨fun i x => if i < r0 + 64 then let y := f (l.getD ((i - r0) / 2) 0) x; y.tail ++ [y.headD 0] else if i = r0 + 64 then [control] else if i = r0 + 100 then g x else J (l.getD (i - (r0 + 65)) 0) x, fun _ _ => True⟩
  have M := Sym.Means.of (close_implements B _ w)
  have op (i) (hi : r0 ≤ i) (x) : (total (close B 0 (T ++ aids.map some))).fn i x = B.fn i x := by
    show (close B 0 _).fn _ x = _
    rw [(close_open B _ _ fun g' k => ?_).1]
    rw [List.getElem?_eq_none (by rw [List.length_append, List.length_map]; omega)] at k; cases k
  have last := funext (op (r0 + 100) (by omega))
  generalize total _ = F at M op last
  have G : Gives F (T ++ aids.map some) := M.2
  have GT : Gives F T := fun i g e => G i g (by
    have lt : i < T.length := by by_contra c; simp [List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
    rwa [List.getElem?_append_left lt])
  have GA : Text.Part F T.length aids := fun i g e => G _ g (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, e]; rfl)
  have run {i q} (e : l[q]? = some i) (x) : F.fn (r0 + 2 * q + 1) x = (f i x).tail ++ [(f i x).headD 0] := by
    have lt : q < 32 := (List.getElem?_eq_some_iff.1 e).1.trans_le few
    simp only [op _ (show r0 ≤ r0 + 2 * q + 1 by omega), B, show r0 + 2 * q + 1 < r0 + 64 by omega, if_true, show (r0 + 2 * q + 1 - r0) / 2 = q by omega, List.getD_eq_getElem?_getD, e, Option.getD_some]
  refine ⟨F, M.1, G, GT, GA, fun u hu => ?_, fun e he => ?_, by simp [last, B]⟩
  · rcases List.mem_append.1 hu with hu | hu'
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu; exact c.2 F ⟨M.1, GT⟩ Y q hq
    have no := Option.isNone_iff_eq_none.1 (out u hu')
    simp only [outsides, List.cons_append, List.mem_cons, List.mem_append] at hu'
    rcases hu' with rfl | hu | hu
    · exact O.2.holds (fun x => by simp [op _ (show r0 ≤ r0 + 64 by omega), B]) no
    · obtain ⟨⟨i, q⟩, hq, rfl⟩ := List.mem_map.1 hu
      have e := List.mem_zipIdx_iff_getElem?.1 hq
      have lt : q < 32 := (List.getElem?_eq_some_iff.1 e).1.trans_le few
      exact (O.1 i (List.mem_of_getElem? e)).2.holds (fun x => by
        simp only [op _ (show r0 ≤ r0 + 65 + q by omega), B, show ¬ r0 + 65 + q < r0 + 64 by omega, show r0 + 65 + q ≠ r0 + 64 by omega, show r0 + 65 + q ≠ r0 + 100 by omega, if_false, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, e, Option.getD_some]) no
    · obtain ⟨⟨i, q⟩, hq, rfl⟩ := List.mem_map.1 hu
      have e := List.mem_zipIdx_iff_getElem?.1 hq
      exact (O.1 i (List.mem_of_getElem? e)).1.1.holds (run e) no
  · obtain ⟨⟨i, q⟩, hq, rfl⟩ := List.mem_map.1 he
    have e := List.mem_zipIdx_iff_getElem?.1 hq
    exact ⟨List.mem_of_getElem? e, run e⟩

theorem world {R : C.S} {P T} {aids : List Fn} {jobs l r0 Y f J control} (hr : r0 = T.length + aids.length) (c : Units P T jobs) (w : wfTable 0 (T ++ aids.map some) = true)
    (fr : free D P l r0 = true) (O : Obeying l Y C D R X f J control) :
    ∃ F : Calls, (∀ i x, F.pre i x) ∧ Gives F (T ++ aids.map some) ∧ Gives F T ∧ Text.Part F T.length aids ∧ (∀ u ∈ jobs.map (·.sum) ++ outsides D l r0, u.Holds P Y F) ∧
      ∀ e ∈ infos D l r0, e.2.i ∈ l ∧ ∀ x, F.fn e.1 x = (f e.2.i x).tail ++ [(f e.2.i x).headD 0] :=
  let ⟨F, a, b, c, d, e, f, _⟩ := worldWith id hr c w fr O; ⟨F, a, b, c, d, e, f⟩

/-- If the checks on paths pass, the call answers as its trees decide. -/
theorem covered {R : C.S} {P T aids jobs lanes le r A} {K : Key} {means inl laws known fine early late} {E : Trees} {G : Form} {given stops secrets bytes} (hl : le = X.le)
    (hb : ∀ F, Gives F T → Text.Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (e : bitsAny A.look (Expect.fine A.sig) 0 = fine ∧ E.bt A true = early ∧ E.bt A false = late) (h : ready D P K G.runs r = true)
    (c : Covered inl P rules (taken bytes (jobs.map (·.sum) ++ outsides D G.runs r)) G.entry late.paths (context A le means laws (keyed (infos D G.runs r)) known) given
      (aims G.bytes fine stops secrets early late))
    {ι Q} (H : Decided E C D R ι G.bytes secrets Q) (sig : stops = true → (ι 5).length = D.form.size ∧ (ι 6).length = D.form.size) : Answers C D R X P G given ι Q := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨fr, k⟩, low⟩ := h
  subst k
  rw [← D.consts_key] at S
  obtain ⟨more, mo, c⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ := e
  intro Y f J control O m args v ld I pw giv
  obtain ⟨F, t, G', GT, GA, hs, op⟩ := world hr.symm U wf fr O
  have V := L.valid (X := Seam.flat X D.form.limbs) (runs := keyed (infos D G.runs _)) S rfl hl G' (hb F GT GA) fun g r e => by
    have m := keyed_mem e
    obtain ⟨hi, ev⟩ := op _ m
    obtain ⟨q, -, e⟩ := List.mem_map.1 m
    have lo := List.all_eq_true.1 low _ hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo; exact lo.2, fun x => ⟨_, computes_flat lo ((O.1 _ hi).1.2 x).1, ((O.1 _ hi).1.2 x).2, ev x⟩⟩
  replace V := V.also (L.inlines G') mo
  rw [Reached, E.bt_paths] at c
  choose! outs b e1 e2 using c
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := over_paths H sig (A := fun _ => A) (fun _ _ => V) giv (σ := fun π => (Bld.fn (b π) (outs π)).nodes F.fn v) (rev := fun π => (b π).rev) (outs := outs) (base := fun π => (b π).base)
    fun π hπ => ⟨fine_sats (e1 π hπ).fine _ _, Fn.nodes_in F (Bld.fn (b π) (outs π)) v, e2 π hπ⟩
  obtain ⟨res, s, call⟩ := conclude' (g := Bld.fn (b π) (outs π)) lt ((e1 π hπ).follows t rules_ok (fun u hu => hs u (List.mem_filter.1 hu).1) m args v ld I pw) oc s1 s2
  exact ⟨res, o, call, (shows_flat (by simp [resultWant, lowArg])).1 s, ans⟩

/-- If the check on paths passes, the call `Forgets` its first k words. -/
theorem forgets {R : C.S} {P T} {aids : List Fn} {jobs l r u k first but Y f J control} (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true)
    (h : free D P l r = true) (c : Walks P rules (jobs.map (·.sum) ++ outsides D l r) u (fans k first but fun _ => true)) (O : Obeying l Y C D R X f J control) : Forgets P Y u k first but := by
  obtain ⟨F, t, -, -, -, h, -⟩ := world hr.symm U wf h O
  exact forgets_ways t h c

/-- The status is 1, and the output is as it was. -/
def Refuses (P : Program) (G : Form) : Prop := SmallBase.Words.Acts P G.entry fun x y =>
  y = ((List.range (cellsOf G.bytes)).map fun q => catEval (x.getD · 0) [⟨.n (G.outAt + q), 0, 8 * min 8 (G.bytes - 8 * q)⟩]) ++ [1]

omit rt in
theorem refuses {P} {G : Form} (c : Walks P rules [] G.entry (refusing G.outAt G.bytes)) : Refuses P G := by
  obtain ⟨ws, _, w, c⟩ := c
  simp only [refusing, List.any_eq_true, Bool.and_eq_true, List.isEmpty_iff] at c
  obtain ⟨v, hv, e, c⟩ := c
  intro Y m args x ld I pw _
  let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  have g := (w v hv).good (F := F) (Y := Y) (fun _ _ => trivial) rules_ok (by simp)
  refine (g.follows m args x ld I pw (by simp [e])).mono fun _ m' ⟨a1, b, y, ey, q⟩ => ⟨a1, b, y, ey.symm.trans ?_, q⟩
  rw [e, List.length_nil, List.drop_zero, show v.fn.eval F x = _ from bytesBefore_eval (g.sats x) c]
  simp

end NistP.Small.Extra
