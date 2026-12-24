import NistP.Small.X86.Sound
import NistP.Small.Main
import NistP.Small.Public
import NistP.Small.Over
import NistP.Small.Early
/-! # Whole calls of machine_x86_64.S -/
namespace NistP.Small.X86
variable [rt : Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word
variable {env : Env} {p : Program} {C : Curve} {R : ℕ} {X : Format C.p} {F : Field} {t : List (Option Fn)}

/-- The call keeps the promise of its program; on secrets also in constant time, with all cleared, and with out on the inputs. -/
def Keeps (env : Env) (p : Program) (C : Curve) (X : Format C.p) (F : Field) (D : Dump) (i : ℕ) : Prop :=
  if (D.run i).secret then SecretOver env p sysV (call p F (D.run i)) (depth (call p F (D.run i)).toRun) (Promise C D X i) F.ifma else PublicCall env p sysV (call p F (D.run i)) (Promise C D X i)

/-- The units of d do what d says, and the machine has only instructions that may run on secrets. -/
def Planned (env : Env) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (d : Done) : Prop :=
  (∃ G : Calls, (∀ i x, G.pre i x) ∧ d.Good X (ideal C R) G env p) ∧ ∀ r : Run, r.secret → p.forSecrets (call p F r).entry

theorem Planned.of (hl : Loaded env p) {rs l d} (h : unitsOf p F C.p C.n t rs l = some d) (ok : d.ok) (f : p.forSecrets (call p F { prog := [], consts := [], secret := true }).entry) (s : Sound C R X F t)
    (hr : ∀ r ∈ rs, r.Ok X (ideal C R) env p) : Planned env p C R X F d := ⟨plan_sound hl h ok hr s, fun r h => by simpa only [call, h, Bool.not_true, Bool.false_and] using f⟩

variable {d : Done} {D : Dump} {vs : List ℕ} {v i : ℕ}

omit rt in
/-- Every value of PACE below 16 lies in a group. -/
theorem Field.each_elim {l} {q : List ℕ × ℕ → Bool} (h : (F.each l).all q) (hv : v < 16) (hi : i ∈ l) : ∃ vs, v ∈ vs ∧ q (vs, i) := by
  obtain ⟨vs, a, b, c⟩ : ∃ vs ∈ F.paces, v ∈ vs ∧ vs.headD 0 < 16 := by unfold Field.paces; split_ifs <;> revert v <;> decide
  exact ⟨vs, b, List.all_eq_true.1 h _ (List.mem_flatMap.2 ⟨vs, a, List.mem_map_of_mem (List.mem_filter.2 ⟨hi, by simp only [c, decide_true, Bool.true_or]⟩)⟩)⟩

omit rt in
theorem Field.every_elim {l} {q : List ℕ × ℕ → Bool} (h : (F.every l).all q) (hv : v ∈ pacesOf 2) (hi : i ∈ l) : ∃ vs, v ∈ vs ∧ q (vs, i) := by
  obtain ⟨vs, a, b⟩ : ∃ vs ∈ (if F.ifma then [0, 16, 128, 144].map (List.range' · 16) else [pacesOf 2]), v ∈ vs := by split_ifs <;> revert v <;> decide
  exact ⟨vs, b, List.all_eq_true.1 h _ (List.mem_flatMap.2 ⟨vs, a, List.mem_map_of_mem hi⟩)⟩

omit rt in
theorem Field.each_paired {l} {q : List ℕ × ℕ → Bool} (h : (F.each l).all q) (hv : v ∈ pacesOf 2) (hi : 2 ∈ l) : ∃ vs, v ∈ vs ∧ q (vs, 2) := by
  obtain ⟨vs, a, b⟩ : ∃ vs ∈ F.paces, v ∈ vs := by unfold Field.paces; split_ifs <;> revert v <;> decide
  exact ⟨vs, b, List.all_eq_true.1 h _ (List.mem_flatMap.2 ⟨vs, a, List.mem_map_of_mem (List.mem_filter.2 ⟨hi, by simp⟩)⟩)⟩

omit rt in
theorem Field.each_all {l} {q : List ℕ × ℕ → Bool} (h : ∀ i ∈ l, (F.each [i]).all q) : (F.each l).all q := List.all_eq_true.2 fun _ hx =>
  let ⟨vs, a, b⟩ := List.mem_flatMap.1 hx
  let ⟨i, hi, e⟩ := List.mem_map.1 b
  List.all_eq_true.1 (h i (List.mem_filter.1 hi).1) _ (List.mem_flatMap.2 ⟨vs, a, e ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨.head _, (List.mem_filter.1 hi).2⟩)⟩)

omit rt in
/-- A value of PACE that was tried gives the same calls. -/
theorem Field.tried_elim (hv : v ∈ vs) : ∃ w ∈ F.tried vs, ∀ r : Run, call p F { r with consts := (D.paced v).constants.zipIdx.map (·.swap) } = call p F { r with consts := (D.paced w).constants.zipIdx.map (·.swap) } := by
  unfold Field.tried
  split
  · exact ⟨v, hv, fun _ => rfl⟩
  · refine ⟨0, .head _, fun r => ?_⟩
    have (q : ℕ → Bool) (l : List ℕ) (k n a b) : ((l.set k a).zipIdx n |>.map (·.swap)).filter (fun e => e.1 != 109 && e.1 != 129 && e.1 != n + k && q e.1) = ((l.set k b).zipIdx n |>.map (·.swap)).filter fun e => e.1 != 109 && e.1 != 129 && e.1 != n + k && q e.1 := by
      induction l generalizing k n with
      | nil => rfl
      | cons x l ih => cases k <;> simp [List.filter_cons, ← Nat.add_assoc, Nat.add_right_comm n _ 1, ih]
    simp only [call, routed, Dump.paced, *, Bool.false_or]
    rw [this (fun i => _ || i != 169) _ 119 0 v 0]; rfl

theorem askOk_sound (hl : Loaded env p) {c} (h : askOk p F c) : (askReady c).Ok X (ideal C R) env p := ⟨fun _ => [], by unfold askOk at h; split at h; exacts [Inv.lined_sound hl h, Inv.skips_sound hl h], fun _ _ => nofun⟩

omit rt in
theorem wholly_elim {g q} (h : wholly p d g q) : ∃ n c f, d.whole p sysV g n = some (c, f) ∧ q (c, f) :=
  let ⟨n, h⟩ := foundOk_elim h
  let ⟨r, h⟩ := (Option.any_eq_true ..).1 h
  ⟨n, r.1, r.2, h⟩

theorem ok_paced (h : D.Ok C R) (v) : (D.paced v).Ok C R := by
  simp only [Dump.Ok, Dump.Fine, Dump.consts, constant_paced, Dump.run_paced] at h ⊢
  exact h

omit rt in
theorem caseOk_elim (h : caseOk p F X.le d D (vs, i)) (hv : v ∈ vs) : ∃ f, (D.paced v).judged i X.le d.means f (F.lanes == 0) ∧ runOk p F d (D.paced v) i f := by
  unfold caseOk at h
  obtain ⟨f, h⟩ := foundOk_elim h
  rw [Bool.and_eq_true] at h
  obtain ⟨w, hw, e⟩ := Field.tried_elim (p := p) (F := F) (D := D) hv
  refine ⟨f, (judged_paced ..).trans h.1, ?_⟩
  have := List.all_eq_true.1 h.2 w hw
  simp only [runOk, Dump.run_paced] at this ⊢
  rwa [e]

theorem caseOk_sound (hl : Loaded env p) (P : Planned env p C R X F d) (ok : (D.paced v).Ok C R) (h : caseOk p F X.le d D (vs, i)) (hv : v ∈ vs) : Keeps env p C X F (D.paced v) i := by
  obtain ⟨⟨G, hp, g⟩, s⟩ := P
  obtain ⟨f, j, h⟩ := caseOk_elim h hv
  unfold Keeps
  unfold runOk at h
  dsimp only at h
  split <;> rename_i z <;> simp only [z, if_true, Bool.false_eq_true, if_false] at h
  · obtain ⟨n, h⟩ := foundOk_elim h
    simp only [Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨c, f⟩, w, rfl, y, z'⟩ := h
    obtain ⟨v, o, r, M⟩ := Done.over_sound hl hp g w
    exact ⟨c, _, v, o, r, y, z', s _ z, judged_sound ok j M⟩
  · obtain ⟨n, c, f, w, e⟩ := wholly_elim h
    cases of_decide_eq_true e
    exact Done.public_call hl hp g w fun M => judged_sound ok j M

/-- The n bytes are read as a big-endian number into T2, whether bit 2 of PACE asks for the code or not. -/
def Digests (env : Env) (p : Program) (C : Curve) (X : Format C.p) (F : Field) (D : Dump) (n : ℕ) : Prop :=
  let g := call p F (digestRun D n)
  ∀ cold, QuietCall env p sysV g (fun y => F.ifma ∨ (y.getD (g.atControl + 1 + 119) 0).getLsbD 2 = cold) fun y z =>
    ∀ ι (b : Bytes), (∀ g ∈ Dump.bytesGiven 0 0 n, g.Holds X ι y) → ι 0 = values b → b.length = n → Shows X z [.data 0 [0], .data 0 (number9 1)] [[0], [beNat b]]

omit rt in
theorem digestOk_elim (h : digestOk p F X.le d D (vs, i)) (hv : v ∈ vs) : let g := call p F (digestRun (D.paced v) i); ∃ n c f, d.whole p sysV g n = some (c, f) ∧
    readsDigest X.le d i f ∧ (F.ifma → g.tidy sysV p.data.length c) ∧ g.unwritten p.data.length c := by
  obtain ⟨f, h⟩ := foundOk_elim (Bool.and_eq_true_iff.1 h).2
  rw [Bool.and_eq_true] at h
  obtain ⟨w, hw, e⟩ := Field.tried_elim (p := p) (F := F) (D := D) hv
  obtain ⟨n, c, f, w, k⟩ := wholly_elim (List.all_eq_true.1 h.2 w hw)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at k
  rw [digestRun_paced, e, ← digestRun_paced]
  exact ⟨n, c, f, w, k.1.1 ▸ h.1, fun a => k.1.2.resolve_left (by simp [a]), k.2⟩

omit rt in
theorem asked_ok {G σ k n b r} (S : Sat G σ n (asked k n b ++ r)) (h : (σ k).getLsbD 2 = b) : Ok G σ (asked k n b) := by
  have e : σ n = 0 ↔ b = false := by
    have : σ n = _ := S.1
    rw [this, ← h, ← BitVec.toNat_inj, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    simp [catEval, catNat, Atom.eval, Nat.shiftRight_eq_div_pow]; omega
  cases b <;> simp_all [asked, Sat, Stmt.Sat, Stmt.width, Ok, Stmt.Ok, Atom.eval, Op.eval, W.ofBool]

theorem digestOk_sound (hl : Loaded env p) (P : Planned env p C R X F d) (h : digestOk p F X.le d D (vs, i)) (hv : v ∈ vs) : Digests env p C X F (D.paced v) i := by
  obtain ⟨⟨G, hp, g⟩, s⟩ := P
  have spec {f} (net : readsDigest X.le d i f) (M : ∀ j args k, .app j args k ∈ f.body → Means X (ideal C R) (G.fn j) k (d.means j)) (y ι) (b : Bytes)
      (given : ∀ g ∈ Dump.bytesGiven 0 0 i, g.Holds X ι y) (eb : ι 0 = values b) (lb : b.length = i) : Shows X (f.eval G y) [.data 0 [0], .data 0 (number9 1)] [[0], [beNat b]] := by
    refine netCheck_sound (E := digestTree i) basic (fun H => ?_) free_asks net M given fun ι' same => ⟨fine_real, ?_⟩
    · simp [digestTree, SmallBase.Trace.RTree.map, Expect.fine_map H, Expect.f_map H, Expect.all_map H, H.call, H.inp, Function.comp_def]
    · have := load_real (C := C) (R := R) (K := { D.consts with size := i }) ((same 0 (by decide)).trans eb) lb
      exact congrArg (fun z => [[0], z]) this
  intro cold
  by_cases a : F.ifma
  · obtain ⟨n, c, f, w, net, b, k⟩ := digestOk_elim h hv
    obtain ⟨v, o, r, M⟩ := Done.whole_sound hl hp g w
    exact ⟨c, _, v.mono (fun _ _ => trivial) fun _ _ => rfl, rfl, o, r, b a, k, s _ rfl, spec net M⟩
  obtain ⟨w, hw, e⟩ := Field.tried_elim (p := p) (F := F) (D := D) hv
  have q := List.all_eq_true.1 ((Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).resolve_left a) cold (by cases cold <;> simp)
  obtain rfl : w = 0 := by simpa [Field.tried, a] using hw
  replace e := e (digestRun D i)
  rw [← digestRun_paced, ← digestRun_paced] at e
  unfold quietOk at q
  obtain ⟨n, q⟩ := foundOk_elim q
  simp only [Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ← e] at q
  obtain ⟨⟨c, f⟩, w, ⟨⟨⟨⟨⟨⟨⟨t, k⟩, wf⟩, lt⟩, o⟩, r⟩, y⟩, u⟩, net⟩ := q
  have body := List.take_append_drop (asked ((call p F (digestRun (D.paced v) i)).atControl + 120) f.nIn cold).length f.body
  rw [t] at body
  have rest := List.all_eq_true.1 k
  refine ⟨c, _, (check_sound hl w fun u hu => g.uses u (List.mem_filter.1 hu).1).mono (fun x hx s hs => ?_) fun _ _ => rfl, rfl, o, r, y, u, s _ rfl, spec net fun j args k m => ?_⟩
  · rcases List.mem_append.1 (body ▸ hs) with hs | hs
    · exact asked_ok (body ▸ f.nodes_sat G x wf) (f.nodes_in G x _ lt ▸ hx.resolve_left a) s hs
    · have := rest s hs
      cases s <;> first | trivial | exact hp _ _ | cases this
  · have := rest _ ((List.mem_append.1 (body ▸ m)).resolve_left (by cases cold <;> simp [asked]))
    unfold Done.means
    cases e : d.lanes.get j with
    | none => exact fun _ _ h => nomatch h
    | some r => simp only [e, Option.all_some, Bool.and_eq_true, beq_iff_eq] at this; exact this.1 ▸ g.lanes j r.1 r.2 e

/-- The program that is only END 1 clears as the programs on secrets do. -/
def Wipes (env : Env) (p : Program) (F : Field) (D : Dump) : Prop :=
  let g := call p F (wipeRun D)
  ∃ c f, Valid env p c f (fun _ => True) ∧ g.opens sysV p.data.length c ∧ g.returns sysV p.data.length c ∧ g.wipes sysV p.data.length margin c

theorem wipeOk_sound (hl : Loaded env p) (P : Planned env p C R X F d) (h : (F.tried (pacesOf 2)).all (wipeOk p F d D)) (v) (hv : v ∈ pacesOf 2) : Wipes env p F (D.paced v) := by
  obtain ⟨⟨G, hp, g⟩, -⟩ := P
  obtain ⟨u, hu, e⟩ := Field.tried_elim (p := p) (F := F) (D := D) hv
  obtain ⟨n, c, f, w, y⟩ := wholly_elim (List.all_eq_true.1 h u hu)
  obtain ⟨v, o, r, -⟩ := Done.whole_sound hl hp g w
  unfold Wipes
  rw [show call p F (wipeRun (D.paced _)) = _ from e (wipeRun D)]
  exact ⟨c, _, v, o, r, y⟩

/-- The runs of the writer of comb i are steps on the state, the same for all the values vs of PACE.  Taken in turn, the first shows whether (a, b) lies on the curve, and all show the tables. -/
def Writes (env : Env) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (D : Dump) (vs : List ℕ) (i : ℕ) : Prop :=
  ∃ steps : List Step, List.Forall₂ (fun x a => a.want = x.2.map (inState D) ∧
      ∀ v ∈ vs, PublicCall env p sysV (call p F (writerRun (D.paced v) x.1)) fun x y => ∃ σ, a.Leads X (ideal C R) (state D).length x (y.drop 1) σ) (D.pieces i) steps ∧
    ∀ x ι, (∀ g ∈ writerGiven, g.Holds X ι x) → ∀ a b : ℕ, a < C.p → b < C.p → ι 10 = [a] → ι 11 = [b] → ι 13 = [(4 * C.b : C.F).val] →
      (∀ ys, Ran X (ideal C R) (state D).length (steps.take 1) x ys → ShowAll X (steps.take 1) ys [[(offBy C a b).val]]) ∧
      ∀ ys P, Ran X (ideal C R) (state D).length steps x ys → IsAff P (a : C.F) b → Factor C ι i → ∃ r, ShowAll X steps ys r ∧ Spread C D.consts (factorOf C ι i) i P r

end NistP.Small.X86
