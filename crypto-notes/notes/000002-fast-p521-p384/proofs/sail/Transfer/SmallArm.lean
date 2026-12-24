import Transfer.Ways
import NistP.Small.Methods.A64Runs
import NistP.Small.A64.Machine
/-! # The statements on calls of machine_aarch64.S, on a processor -/
namespace Compose.Arm
open NistP Isa Isa.Core Isa.Sym NistP.Word NistP.SmallBase NistP.SmallBase.Trace NistP.Small NistP.Small.A64
open Isa.A64 (xLoc spLoc)
set_option maxRecDepth 10000

/-! ## Statements (trusted): those of A64/Whole.lean, A64/Writers.lean and RoutineA64/Sound.lean, without the observer -/

def KeepsOn (E : Cpu) (sym : Sym → W) (p : Program) (dit : W) (g : Small.Call) (spec : List W → List W → Prop) : Prop :=
  ∃ c f, (if g.secret then ValidOverOn E sym p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f ∧ g.wipes (aapcs dit) p.data.length (deep g.toRun) c ∧ zeroed (scratch (aapcs dit) false) c else ValidOn E sym p c f fun _ => True) ∧
    g.opens (aapcs dit) p.data.length c ∧ g.returns (aapcs dit) p.data.length c ∧ keeps dit c ∧ ∀ x, spec x (f x)

def WritesOn [Routines] (E : Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (dit : W) (D : Dump) (i : ℕ) : Prop :=
  ∃ steps : List Step, List.Forall₂ (fun x a => a.want = x.2.map inState ∧
      KeepsOn E sym p dit (call p F (writerRun D x.1)) fun x y => ∃ σ, a.Leads X (ideal C R) state.length x (y.drop 1) σ) (D.pieces i) steps ∧
    ∀ x ι, (∀ g ∈ writerGiven, g.Holds X ι x) → ∀ a b : ℕ, a < C.p → b < C.p → ι 10 = [a] → ι 11 = [b] → ι 13 = [(4 * C.b : C.F).val] →
      (∀ ys, Ran X (ideal C R) state.length (steps.take 1) x ys → ShowAll X (steps.take 1) ys [[(offBy C a b).val]]) ∧
      ∀ ys P, Ran X (ideal C R) state.length steps x ys → IsAff P (a : C.F) b → Factor C ι i → ∃ r, ShowAll X steps ys r ∧ Spread C D.consts (factorOf C ι i) i P r

def DigestsOn (E : Cpu) (sym : Sym → W) (p : Program) {C : Curve} (X : Format C.p) (F : Field) (dit : W) (D : Dump) (n : ℕ) : Prop :=
  let g := call p F (digestRun D n)
  ∃ c f, ValidOn E sym p c f (fun _ => True) ∧ g.opens (aapcs dit) p.data.length c ∧ g.returns (aapcs dit) p.data.length c ∧ keeps dit c ∧ g.unwritten p.data.length c ∧
    ∀ x ι (b : Bytes), (∀ g ∈ Dump.bytesGiven 0 0 n, g.Holds X ι x) → ι 0 = values b → b.length = n → Shows X (f x) [.data 0 [0], .data 0 (nine 1)] [[0], [beNat b]]

def WipesOn (E : Cpu) (sym : Sym → W) (p : Program) (F : Field) (dit : W) (D : Dump) : Prop :=
  let g := call p F (wipeRun D)
  ∃ c, ValidOn E sym p c (fun _ => [0]) (fun _ => True) ∧ g.opens (aapcs dit) p.data.length c ∧ g.returns (aapcs dit) p.data.length c ∧ keeps dit c ∧ g.wipes (aapcs dit) p.data.length 16384 c ∧
    g.spares p.data.length c ∧ zeroed (scratch (aapcs dit) false) c

/-- The entry of a field, in the modes m on E m.1: its 19 programs, the writers of combs, digests, the program that only clears, and what the proofs of the C and the Rust take. -/
def FieldOn [Routines] (E : ℕ → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (D₀ : Dump) (groups : List (List A64.Mode)) : Prop :=
  (∀ m ∈ modes, ∀ cpu pace, let D := inMode D₀ m.1 cpu pace
    (∀ i < 19, KeepsOn (E m.1) sym p m.2 (call p F (D.run i)) (Promise C D X i)) ∧ (∀ i < 4, WritesOn (E m.1) sym p C R X F m.2 D i) ∧ (∀ n ≤ D₀.form.size, DigestsOn (E m.1) sym p X F m.2 D n) ∧
    WipesOn (E m.1) sym p F m.2 D ∧ ∀ i ∈ D₀.numbers, ComputesOn (fun _ => E m.1) sym p (aapcs m.2) (call p F) C D R X i) ∧
  groups.flatten = modes ∧ ∀ ms ∈ groups, ∀ k cpu pace, ∀ i < 4,
    Prep.Stepped (fun l f => ∀ m ∈ ms, ∀ v, RunsOn (E m.1) sym p (aapcs m.2) (call p F (writerRun (inMode D₀ m.1 cpu v) l)) 0 f) C R X (inMode D₀ k cpu pace) state inState i

/-- The programs l of the dump: those that a set of routines changes, or those of a method -/
def ProgramsOn [Routines] (E : ℕ → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (D₀ : Dump) (l : List ℕ) : Prop :=
  ∀ m ∈ modes, ∀ cpu pace, ∀ i ∈ l, let D := inMode D₀ m.1 cpu pace
    KeepsOn (E m.1) sym p m.2 (call p F (D.run i)) (Promise C D X i) ∧ ComputesOn (fun _ => E m.1) sym p (aapcs m.2) (call p F) C D R X i

/-- As Carried; with the output on an input only if ov -/
def CarriedAs (ov : Bool) (E : Cpu) (sym : Sym → W) (p : Program) (A : NistP.Small.Abi) (g : Small.Call) : Prop := let n := p.data.length; ∀ K : Contract → (List W → List W) → Prop,
  (∀ P, (∀ env, Loaded env p → ∃ c f, Valid env p c f P ∧ g.opens A n c ∧ g.returns A n c ∧ K c f) → ∃ c f, ValidOn E sym p c f P ∧ g.opens A n c ∧ g.returns A n c ∧ K c f) ∧
  (ov → (∀ env, Loaded env p → ∃ c f, ValidOver env p c (n + 6) [n + 4, n + 5] f ∧ g.opens A n c ∧ g.returns A n c ∧ K c f) →
    ∃ c f, ValidOverOn E sym p c (n + 6) [n + 4, n + 5] f ∧ g.opens A n c ∧ g.returns A n c ∧ K c f)
/-- The same for the programs l of the dump in all modes -/
def ProgramsCarried (E : ℕ → Cpu) (sym : Sym → W) (p : Program) (F : Field) (D₀ : Dump) (l : List ℕ) : Prop :=
  ∀ m ∈ modes, ∀ cpu pace, ∀ i ∈ l, let r := (inMode D₀ m.1 cpu pace).run i; CarriedAs r.secret (E m.1) sym p (aapcs m.2) (call p F r)
/-- And for the writers of combs, the runs that read digests and the program that only clears, whatever words of the memory they are said to keep -/
def OthersCarried (E : ℕ → Cpu) (sym : Sym → W) (p : Program) (F : Field) (D₀ : Dump) : Prop :=
  ∀ m ∈ modes, ∀ cpu pace, let D := inMode D₀ m.1 cpu pace
    ∀ r ∈ ((List.range 4).flatMap D.pieces).map (writerRun D ·.1) ++ (List.range (D.form.size + 1)).map (digestRun D) ++ [wipeRun D], ∀ l, CarriedAs false (E m.1) sym p (aapcs m.2) (call p F { r with keeps := l })

/-- The text, with traps in the place of SVE instructions unless sve -/
def view (sve : Bool) : Program := if sve then machine else base

/-! ## Proofs -/
variable {env : Env} {E : Cpu} {p q : Program} {g : Small.Call} {c : Contract} {Z : Plan} {sym : Sym → W} {ws : ℕ → W}

theorem keeps_on (t : Link env E p (aapcs d) g g.secret fun _ => True) (v : A64.Keeps env p d g spec) : KeepsOn E env.sym p d g spec := by
  obtain ⟨c, f, v, o, r, k⟩ := v
  refine ⟨c, f, ?_, o, r, k⟩
  cases s : g.secret <;> simp only [s, if_true, Bool.false_eq_true, if_false] at v t ⊢
  exacts [t.valid o r v, ⟨t.lap o r v.1, v.2⟩]

theorem carried_as {A ov} (L : Loaded env p) (t : Link env E p A g ov fun _ => True) : CarriedAs ov E env.sym p A g := fun _ =>
  have t' : Link env E p A g false fun _ => True := by cases ov; exacts [t, t.less]
  ⟨fun _ h => let ⟨c, f, v, o, r, k⟩ := h _ L; ⟨c, f, Link.valid (fun β x s c o l a _ => t' β x s c o l a trivial) o r v, o, r, k⟩,
    fun z h => let ⟨c, f, v, o, r, k⟩ := h _ L; ⟨c, f, Link.lap (z ▸ t :) o r v, o, r, k⟩⟩
/-- What the processor has to run in the mode m -/
def allowed (sve : Bool) (m : ℕ) (x : Instr) : Bool := offered m x && (sve || plain x)
def Allowed (sve : Bool) (m i : ℕ) : Prop := ∃ x, machine.code[i]? = some x ∧ allowed sve m x = true
theorem view_sub (sve) : Sub (view sve) machine (fun i => ∃ x, machine.code[i]? = some x ∧ (sve || plain x) = true) ∧ (view sve).code.length = machine.code.length ∧ (view sve).data = machine.data := by
  cases sve
  · rw [view, if_neg nofun, ← base_eq]; exact ⟨only_sub' _ _, only_len .., rfl⟩
  · exact ⟨fun i x h => .inr ⟨h, x, h, rfl⟩, rfl, rfl⟩
theorem mode_sub (sve m) : Sub (only (offered m) (view sve)) machine (Allowed sve m) := fun i x h =>
  (only_sub' _ _ i x h).elim .inl fun ⟨a, _, b, c⟩ => ((view_sub sve).1 i x a).imp id fun ⟨d, _, e, f⟩ => ⟨d, x, d, by cases a.symm.trans b; cases d.symm.trans e; simp only [allowed, c, f, Bool.and_self]⟩

def Static (Z : Plan) (p : Program) : Prop := ∃ D D0, Z.ok D D0 p = true ∧ (∀ i x, p.code[i]? = some x → Z.fine D D0 p.code.length x i = true) ∧
  ∃ τ, (∀ i x, p.code[i]? = some x → Z.tagged τ p.code.length x i = true) ∧ ∀ z ∈ Z.sites, τ.starts z.pac z.aut = true
abbrev signs (Z : Plan) (sym : Sym → W) (ws : ℕ → W) (sve : Bool) (m : ℕ) : Cpu := Signing Z machine sym ws fun i => Allowed sve m i ∧ Z.special i = false ∨ i = Z.leave + 1

/-- The general lemma for a core that signs -/
theorem link_signed {sve m d ov} (S : Static Z machine) (L : Inj machine sym) (L' : Inj machine (Z.placed sym ws)) (h : Comes Z (view sve) (only (offered m) (view sve)) (Z.placed sym ws) g d ov) :
    Link (envOf (view sve) (Z.placed sym ws)) (signs Z sym ws sve m) (view sve) (aapcs d) g ov fun _ => True := fun β x s c o l a _ may Q hq G => by
  obtain ⟨_, _, ok, fine, -⟩ := S
  have x30 : s.reg (xLoc 30) = x.getD g.nArg 0 := a.3 (.reg (xLoc 30), .inp g.nArg) (by rw [(opened o).2.2.2]; simp [Call.pre, Call.back, aapcs])
  refine signing ok fine L L' (mode_sub sve m) ((only_len ..).trans (view_sub sve).2.1) (h.2 c β x s o l a) (fun u => ?_) (fun t q => x30 ▸ hq t q) ⟨_, h.1.1, ?_⟩
  · obtain ⟨n, t, es, r, z⟩ := G u; exact ⟨n, t, es, (sub_run L' (view_sub sve).1 r).1, z⟩
  · have := a.1; rw [(opened o).1] at this; exact this.trans (if_neg (by simp [h.1.2]))

/-- Calls that come through the guards carry over to E. -/
structure Follows (Z : Plan) (E : ℕ → Cpu) (sym : Sym → W) (q : Program) : Prop where
  inj : Inj machine sym
  loaded : Loaded (envOf q sym) q
  link {m g d ov} : Comes Z q (only (offered m) q) sym g d ov → Link (envOf q sym) (E m) q (aapcs d) g ov fun _ => True
theorem Comes.keeping {F r d ov l} (h : Comes Z p q sym (call p F r) d ov) : Comes Z p q sym (call p F { r with keeps := l }) d ov := h
theorem cut_all {α} {l : List α} {f} (n) (a : (l.take n).all f = true) (b : (l.drop n).all f = true) : l.all f = true := by rw [← List.take_append_drop n l, List.all_append, a, b]; rfl
theorem cut_groups {α β} {g : List β} {l : List α} {f : β → α → Bool} (n) (a : (g.all fun x => (l.take n).all (f x)) = true) (b : (g.all fun x => (l.drop n).all (f x)) = true) : (g.all fun x => l.all (f x)) = true :=
  List.all_eq_true.2 fun x h => cut_all n (List.all_eq_true.1 a x h) (List.all_eq_true.1 b x h)
theorem view_base : view false = base := if_neg nofun
theorem view_machine : view true = machine := if_pos rfl
theorem base_inj (L : Inj machine sym) : Inj base sym := view_base ▸ Inj.of L (view_sub false).2.1
theorem machine_inj (L : Inj machine sym) : Inj machine sym := L
theorem base_sub : Sub (only (offered 0) base) machine (Allowed false 0) ∧ (only (offered 0) base).code.length = machine.code.length := view_base ▸ ⟨mode_sub false 0, (only_len ..).trans (view_sub false).2.1⟩
theorem machine_sub : Sub (only (offered 0) machine) machine (Allowed true 0) ∧ (only (offered 0) machine).code.length = machine.code.length := ⟨by have := mode_sub true 0; rwa [view_machine] at this, only_len ..⟩
theorem guarded_loaded {a} (L : Inj p sym) : Loaded (envOf (Z.guarded (only a p)) sym) (Z.guarded (only a p)) := envOf_loaded (Inj.of L (guarded_len.trans (only_len ..)))

/-- The general lemma for a core that does not sign, with the output apart from the inputs -/
theorem link_plain {sve} {m : A64.Mode} {Away : W → Prop} (L : Inj machine sym) (aw : ∀ a, Away a → Out machine sym a) (T : Takes machine sym (Allowed sve m.1) fun s may Q => (∀ t, Q t → Away t.rip) → E s may Q)
    (h : Offered (envOf (view sve) sym) (view sve) g m) : Link (envOf (view sve) sym) (fun s may Q => (∀ t, Q t → Away t.rip) → E s may Q) (view sve) (aapcs m.2) g false fun _ => True := fun β x s c o l a _ may Q hq G w => by
  have Lv : Inj (view sve) sym := Inj.of L (view_sub sve).2.1
  refine T s may Q (fun u => ?_) w
  obtain ⟨n, t, es, r, z⟩ := G u
  obtain ⟨c', f, v, o', r'⟩ := h
  obtain ⟨_, v⟩ := v.elim over_valid id
  obtain ⟨e1, e2, e3, e4⟩ := opened o; obtain ⟨e1', e2', e3', e4'⟩ := opened o'
  have l' := layout_move (env := bare sym) (env' := envOf (view sve) sym) (c' := c') (fun _ => rfl) (e2.trans e2'.symm) (e3.trans e3'.symm) l
  obtain ⟨k, t', b, po, -⟩ := v β x s u ⟨l'.1, l'.2, l'.3, l'.4⟩ ⟨by rw [e1', ← e1]; exact a.1, a.2, fun e m => by
    have := place_bare.1 (a.3 e (e4 ▸ e4' ▸ m)); rw [show c.all (view sve) = c'.all (view sve) by simp only [Contract.all, e2, e2']] at this; exact place_bare.1 (place_bare.2 this)⟩ trivial
  obtain ⟨b, q⟩ := only_run b
  have out : ∀ i < (view sve).code.length, t.rip ≠ sym (.code i) := fun i hi => aw _ (w t z.1) i ((view_sub sve).2.1 ▸ hi)
  have sub := (run_split r b fun _ => stuck (by rw [post_rip r' po, ← hq t z.1]; exact out)).1
  obtain ⟨r1, ins⟩ := sub_run L (view_sub sve).1 r
  refine ⟨n, t, es, r1, z, fun e m => ?_⟩
  obtain ⟨i, y, hy, ⟨y', hy', pl⟩, ri⟩ := ins e m
  obtain ⟨j, y2, h2, -, rj⟩ := (sub_run (G := fun i => ∃ x, (view sve).code[i]? = some x ∧ sem x ≠ none) Lv (fun i x hx => (Classical.em _).imp_right fun q => ⟨hx, x, hx, q⟩) r).2 e m
  obtain ⟨j', y3, h3, ⟨y4, h4, live⟩, rj'⟩ := (sub_run (G := fun i => ∃ x, (view sve).code[i]? = some x ∧ sem x ≠ none) Lv (fun i x hx => (Classical.em _).imp_right fun q => ⟨hx, x, hx, q⟩) r).2 e m
  obtain rfl := L i (List.getElem?_eq_some_iff.1 hy).1 j' ((view_sub sve).2.1 ▸ (List.getElem?_eq_some_iff.1 h3).1) (ri.symm.trans rj')
  cases hy.symm.trans hy'; cases hy.symm.trans (((view_sub sve).1 _ _ h4).resolve_left live).1
  refine ⟨i, y, hy, ⟨y, hy, ?_⟩, ri⟩
  rw [allowed, pl, q y (List.mem_filterMap.2 ⟨e, sub e m, by rw [ri, show (envOf (view sve) sym).code (sym (.code i)) = _ from envOf_loaded Lv i y h4]; rfl⟩)]; rfl

section
variable [Routines] {E : ℕ → Cpu} {C : Curve} {R : ℕ} {X : Format C.p} {F : Field} {D₀ : Dump}
theorem programs {l : List ℕ} (lt : ∀ i ∈ l, i < 100) (t : ∀ m ∈ modes, ∀ cpu pace, ∀ i ∈ l, let r := (inMode D₀ m.1 cpu pace).run i; Link env (E m.1) p (aapcs m.2) (call p F r) r.secret fun _ => True)
    (h : ∀ m ∈ modes, ∀ cpu pace, ∀ i ∈ l, let D := inMode D₀ m.1 cpu pace; A64.Keeps env p m.2 (call p F (D.run i)) (Promise C D X i) ∧ Serves env p (aapcs m.2) (call p F) C D R X i) :
    ProgramsOn E env.sym p C R X F D₀ l := fun m hm cpu pace i hi =>
  let ⟨a, f, b, c⟩ := h m hm cpu pace i hi
  ⟨keeps_on (t m hm cpu pace i hi) a, f, Link.runs (by simp only [Dump.runOf, lt i hi, if_true, decide_true, Bool.and_true]; exact t m hm cpu pace i hi) b, c⟩

theorem field {U : Setup} {d groups} (L : Loaded env p) (t : ∀ m ∈ modes, ∀ cpu pace, let D := inMode D₀ m.1 cpu pace; let a r ov := Link env (E m.1) p (aapcs m.2) (call p U.F r) ov fun _ => True
      (∀ i < 19, a (D.run i) (D.run i).secret) ∧ ∀ r ∈ ((List.range 4).flatMap D.pieces).map (writerRun D ·.1) ++ (List.range (D.form.size + 1)).map (digestRun D) ++ [wipeRun D], a r false)
    (h : Checked p U d D₀ groups) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) (le : U.le = X.le) (ok : D₀.Ok C R) (gs : groups.flatten = modes) :
    FieldOn E env.sym p C R X U.F D₀ groups := by
  have writer m (hm : m ∈ modes) cpu pace i (hi : i < 4) (x) (hx : x ∈ D₀.pieces i) := (t m hm cpu pace).2 (writerRun (inMode D₀ m.1 cpu pace) x.1)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hx⟩))))
  have digest m (hm : m ∈ modes) cpu pace n (hn : n ≤ D₀.form.size) := (t m hm cpu pace).2 (digestRun (inMode D₀ m.1 cpu pace) n)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hn)))))
  refine ⟨fun m hm cpu pace => ⟨fun i hi => keeps_on ((t m hm cpu pace).1 i hi) (h.runs L P le ok (gs ▸ hm) cpu pace i hi).1, fun i hi => ?_, fun n hn => ?_, ?_, fun i hi => ?_⟩, gs,
    fun ms hs k cpu pace i hi => stepped (h.stepped L P le ok cpu pace hs k i hi) fun x hx _ z m hm v => (writer m (gs ▸ List.mem_flatten.2 ⟨ms, hs, hm⟩ :) cpu v i hi x hx).runs (i := 0) (z m hm v)⟩
  · obtain ⟨steps, a, b⟩ := (h.written L P le ok (gs ▸ hm) cpu pace).1 i hi
    refine ⟨steps, ?_, b⟩
    have w := writer m hm cpu pace i hi
    clear b; rw [show (inMode D₀ m.1 cpu pace).pieces i = D₀.pieces i from rfl] at a ⊢; generalize D₀.pieces i = l at a w
    induction a with
    | nil => exact .nil
    | cons x _ ih => exact .cons ⟨x.1, keeps_on (w _ (.head _)) x.2⟩ (ih fun y m => w y (.tail _ m))
  · obtain ⟨c, f, v, o, r, z⟩ := ((h.written L P le ok (gs ▸ hm) cpu pace).2 n hn).1; exact ⟨c, f, Link.valid (digest m hm cpu pace n hn) o r v, o, r, z⟩
  · obtain ⟨c, v, o, r, z⟩ := h.wipes L P (gs ▸ hm) cpu pace
    exact ⟨c, Link.valid ((t m hm cpu pace).2 _ (List.mem_append_right _ (.head _))) o r v, o, r, z⟩
  · obtain ⟨f, a, b⟩ := h.serves L P le ok (gs ▸ hm) cpu pace i hi
    refine ⟨f, Link.runs ?_ a, b⟩
    rcases List.mem_append.1 hi with k | k
    · have := List.mem_range.1 k
      simp only [Dump.runOf, show i < 100 by omega, if_true, decide_true, Bool.and_true]; exact (t m hm cpu pace).1 i this
    · obtain ⟨n, hn, rfl⟩ := List.mem_range'.1 k
      simpa only [Dump.runOf, Nat.one_mul, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left, decide_false, Bool.and_false] using digest m hm cpu pace n (by omega)
end

theorem ok_up [Routines] {C : Curve} {R : C.S} {X : Format C.p} {r : Ready} (L : Inj machine sym) (h : r.Ok X (ideal C R) (envOf (Z.guarded (only (offered 0) base)) sym) (Z.guarded (only (offered 0) base))) :
    r.Ok X (ideal C R) (envOf (Z.guarded (only (offered 0) machine)) sym) (Z.guarded (only (offered 0) machine)) := by
  obtain ⟨g, v, k⟩ := h
  rw [← base_eq] at v; generalize machine = p at v L
  rw [(only_comm (env := bare sym)).2] at v
  exact ⟨g, guarded_valid (Inj.of L (only_len ..)) (only_sub' _ _) (only_len ..) rfl v, k⟩
theorem ok_same [Routines] {C : Curve} {R : C.S} {X : Format C.p} {a b : List Ready} (e : a.map (fun r => (r.c, r.nArg, r.nOut, r.lanes.length)) = b.map fun r => (r.c, r.nArg, r.nOut, 0))
    (h : ∀ r ∈ b, r.Ok X (ideal C R) env p) : ∀ r ∈ a, r.Ok X (ideal C R) env p := fun r hr => by
  obtain ⟨z, hz, e⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem hr)
  simp only [Prod.mk.injEq] at e
  obtain ⟨g, v, -⟩ := h z hz
  exact ⟨g, e.1 ▸ e.2.1 ▸ v, by rw [List.length_eq_zero_iff.1 e.2.2.2.symm]; exact fun _ _ => nofun⟩
def suits (Z : Plan) (t t' : Trie Instr) (n : ℕ) (u : Sym.Use) : Bool := let z := siteOf Z u
  Z.sites.any (·.pac == u.c.entry) && z.fits u.c u.nArg && n < 2 ^ 32 && u.f == 0 && [z.pac, z.aut, z.aut + 1].all fun i => t.get i == t'.get i
/-- A routine under the guards is a unit. -/
theorem ready_ok [Routines] {C : Curve} {R : C.S} {X : Format C.p} {H} {u : Sym.Use} (S : Static Z machine) (L : Inj machine sym) (sub : Sub q machine H) (len : q.code.length = machine.code.length)
    {t t' n} (e : t = Trie.ofList q.code) (e' : t' = Trie.ofList machine.code) (hn : machine.code.length = n) (k : suits Z t t' n u = true) (h : ∀ env, Loaded env q → ∃ f, ∀ F : Calls, F.fn 0 = f → u.Valid env q F) :
    (ready Z u).Ok X (ideal C R) (envOf (Z.guarded q) sym) (Z.guarded q) := by
  obtain ⟨_, _, ok, -, _, tags, st⟩ := S
  simp only [suits, e, e', ← hn, Trie.get_ofList, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  have m : siteOf Z u ∈ Z.sites := by obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (List.any_eq_true.1 k.1.1.1.1)); rw [siteOf, hz]; exact List.mem_of_find?_eq_some hz
  obtain ⟨g, v⟩ := routine ok tags m (st _ m) L k.1.1.2 sub len k.2 k.1.1.1.2 fun env l => let ⟨f, v⟩ := h env l; ⟨f, v ⟨fun _ => f, fun _ _ => True⟩ rfl⟩
  exact ⟨g, v, fun _ _ => nofun⟩

end Compose.Arm
