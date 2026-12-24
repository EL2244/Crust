import Transfer.Tags
/-! # Calls on a processor that signs return addresses

Our machine has no pointer authentication: paciasp and autiasp are nop.  Its theorems hold wherever the instructions lie.  So we place the instruction behind the call of a routine at the signed word,
where the routine's return finds it, and run a copy of the text with guards, which fault unless each word is signed and taken back in its place. -/
namespace Compose.Arm
open Isa Isa.Core
open Isa.A64 (xLoc spLoc)

/-! ## Statements (trusted) -/

def put (r : Loc → W) (l : Loc) (v : W) : Loc → W := fun x => if x = l then v else r x
/-- a is not the address of an instruction -/
def Out (p : Program) (sym : Sym → W) (a : W) : Prop := ∀ i < p.code.length, a ≠ sym (.code i)
/-- A routine that signs: its paciasp and autiasp, and the instruction behind its call -/
structure Site where
  (pac aut back : Nat)
/-- The entries (bti), paciasp and autiasp of the call, the routines, and the bytes between sp at the call and at the routines -/
structure Plan where
  entries : List Nat
  (enter leave : Nat)
  sites : List Site
  depth : Nat
/-- The instruction i behind the call of a routine has the address ws i. -/
def Plan.placed (Z : Plan) (sym : Sym → W) (ws : Nat → W) : Sym → W
  | .code i => if Z.sites.any (·.back == i) then ws i else sym (.code i)
  | s => sym s

/-! ## Proofs -/

/-- A processor with states α, which R relates to ours.  It takes the steps of the instructions with G that end in the code or at Fin; by Sg r sp w it signs r at sp as w. -/
structure Obeys {α : Type} (Z : Plan) (p : Program) (sym : Sym → W) (G : Nat → Prop) (may : May) (R : State → α → Prop) (Sg : W → W → W → Prop) (Fin : W → Prop) : Prop where
  step : ∀ {t a}, R t a → ∃ u, ∀ i r, Does p sym i u t r → G i → Keeps may [r.2] → (Fin r.1.rip ∨ ∃ j < p.code.length, r.1.rip = sym (.code j)) → ∃ b, R r.1 b
  pac : ∀ {t a i w}, R t a → i ∈ Z.enter :: Z.sites.map (·.pac) → t.rip = sym (.code i) → Sg (t.reg (xLoc 30)) (t.reg spLoc) w → ∃ b, R ⟨put t.reg (xLoc 30) w, t.mem, sym (.code (i + 1))⟩ b
  aut : ∀ {t a i r}, R t a → i ∈ Z.leave :: Z.sites.map (·.aut) → t.rip = sym (.code i) → Sg r (t.reg spLoc) (t.reg (xLoc 30)) → ∃ b, R ⟨put t.reg (xLoc 30) r, t.mem, sym (.code (i + 1))⟩ b
/-- All such processors, from behind bti on -/
def Signing (Z : Plan) (p : Program) (sym : Sym → W) (ws : Nat → W) (G : Nat → Prop) : Cpu := fun s may Q => Out p (Z.placed sym ws) (s.reg (xLoc 30)) →
  ∃ e ∈ Z.entries, s.rip = sym (.code e) ∧ ∀ (α : Type) (R : State → α → Prop) Sg Fin r a, Obeys Z p sym G may R Sg Fin → Fin r → Sg r (s.reg spLoc) (s.reg (xLoc 30)) →
    (∀ z ∈ Z.sites, Sg (sym (.code z.back)) (s.reg spLoc - .ofNat 64 Z.depth) (ws z.back)) → R ⟨put s.reg (xLoc 30) r, s.mem, sym (.code (e + 1))⟩ a → ∃ t b, Q t ∧ R ⟨put t.reg (xLoc 30) r, t.mem, r⟩ b

/-! The guards keep two words in places that AArch64 does not use: sp at the routines, and a flag, which is 3 at the call, 2 behind bti, 1 behind autiasp of a routine, else 0. -/
def gS : Loc := Loc.v 0 5
def gF : Loc := Loc.v 0 6
def same (a b : E) : E := .op1 .eqz (.sub a b)
def flag (v : W) : E := same (.reg gF) (.c v)
def home (z : Site) : List E := [same (.reg (xLoc 30)) (.sym (.code z.back)), same (.reg spLoc) (.reg gS)]
def micro (μ : Micro) : Instr := { mn := .micro μ, sees := [] }
def Plan.special (Z : Plan) (i : Nat) : Bool := i == Z.leave || i == Z.enter || Z.entries.contains i || Z.sites.any fun z => z.pac == i || z.aut == i
def Plan.backs (Z : Plan) (i : Nat) : Bool := Z.sites.any (·.back == i)
def atEntry : Instr := micro { require := [flag 3], sets := [(gF, .c 2)] }
def atEnter (n : Nat) : Instr := micro { require := [flag 2, same (.sub (.reg spLoc) (.nat n)) (.reg gS)], sets := [(gF, .c 0)] }
def atPac (z : Site) : Instr := micro { require := home z }
def atAut (z : Site) : Instr := micro { require := home z, sets := [(gF, .c 1)] }
def atBack (μ : Micro) : Micro := { μ with require := flag 1 :: μ.require, sets := μ.sets ++ [(gF, .c 0)] }
def Plan.fixed (Z : Plan) (i : Nat) : Instr :=
  if i = Z.leave then { mn := .a .udf } else if Z.entries.contains i then atEntry else if i = Z.enter then atEnter Z.depth
  else ((Z.sites.find? (·.pac == i)).map atPac).getD (((Z.sites.find? (·.aut == i)).map atAut).getD { mn := .a .udf })
def Plan.guard (Z : Plan) (i : Nat) (x : Instr) : Instr := bif Z.special i then Z.fixed i else bif Z.backs i then ((sem x).map fun μ => micro (atBack μ)).getD x else x
def Plan.guarded (Z : Plan) (q : Program) : Program := { q with code := q.code.zipIdx.map fun x => Z.guard x.2 x.1 }
def Plan.start (Z : Plan) (s : State) : State := { s with reg := put (put s.reg gS (s.reg spLoc - .ofNat 64 Z.depth)) gF 3 }
/-- With the guards, the call gets to autiasp with x30 and sp as they were. -/
def Arrival (Z : Plan) (q : Program) (sym : Sym → W) (s : State) : Prop :=
  Gets (envOf (Z.guarded q) sym) (Z.start s) fun t _ => t.rip = sym (.code Z.leave) ∧ t.reg (xLoc 30) = s.reg (xLoc 30) ∧ t.reg spLoc = s.reg spLoc
def Plan.usual (Z : Plan) (j : Nat) : Bool := !Z.backs j && Z.sites.all (·.pac != j)
/-- x30 is not read in D, behind the returns, until it is written, nor touched in D0, on the way to paciasp. -/
def Plan.plain (Z : Plan) (D D0 len : Nat) (μ : Micro) (i : Nat) : Bool :=
  let c := clean (!Z.backs ·) true (gS :: gF :: if D.testBit i || D0.testBit i then [xLoc 30] else [])
  !touches μ gS && !touches μ gF && firm c μ && μ.sets.all (c ·.2) && (!D0.testBit i || !touches μ (xLoc 30)) && match direct μ i with
    | some l => l.all fun j => j < len && Z.usual j && (!D.testBit i || touches μ (xLoc 30) || D.testBit j) && (!D0.testBit i || D0.testBit j || j == Z.enter)
    | none => returns μ && !D.testBit i && !D0.testBit i && !touches μ (xLoc 30)
/-- The check of instruction i -/
def Plan.fine (Z : Plan) (D D0 len : Nat) (x : Instr) (i : Nat) : Bool :=
  bif Z.special i || Z.backs (i + 1) then !D0.testBit i else (!D0.testBit i || !Z.backs i) && (sem x).all (Z.plain D D0 len · i)
def does (p : Program) (i : Nat) (μ : Micro) : Bool := (p.code[i]?.bind sem).any fun ν => ν == { μ with leaks := ν.leaks } && ν.leaks.all (clean (fun _ => true) true [gF])
def idles (p : Program) (i : Nat) : Bool := p.code[i]?.bind sem == some {}
def retM : Micro := { next := .jump (.reg (xLoc 30)) }
def Plan.ok (Z : Plan) (D D0 : Nat) (p : Program) : Bool :=
  (idles p Z.leave && does p (Z.leave + 1) retM && !Z.backs (Z.leave + 1) && Z.usual Z.leave && !D.testBit Z.leave) && (idles p Z.enter && Z.fixed Z.enter == atEnter Z.depth && !Z.backs Z.enter && Z.usual (Z.enter + 1) && Z.enter + 1 < p.code.length) &&
  Z.entries.all (fun e => idles p e && Z.fixed e == atEntry && !Z.backs e && !Z.backs (e + 1) && e + 1 < p.code.length && (D0.testBit (e + 1) || e + 1 == Z.enter)) && Z.sites.all fun z =>
    (idles p z.pac && idles p z.aut && does p (z.aut + 1) retM && does p (z.back - 1) { sets := [(xLoc 30, .next)], next := .jump (.sym (.code z.pac)) }) && (Z.fixed z.pac == atPac z && Z.fixed z.aut == atAut z) &&
    (0 < z.back && z.back < p.code.length && z.pac + 1 < p.code.length) && (!Z.special z.back && !Z.backs (z.back + 1) && D.testBit z.back) && (!Z.special (z.aut + 1) && !Z.backs (z.aut + 1) && !Z.backs z.aut && !D.testBit z.aut) && !Z.backs z.pac && Z.usual (z.pac + 1)

variable {Z : Plan} {p q : Program} {sym : Sym → W}
theorem placed_eq (h : Z.backs i = false) : Z.placed sym ws (.code i) = sym (.code i) := if_neg (by simpa [Plan.backs] using h)
theorem placed_back (h : z ∈ Z.sites) : Z.placed sym ws (.code z.back) = ws z.back := if_pos (List.any_eq_true.2 ⟨z, h, by simp⟩)
theorem backs_of (h : z ∈ Z.sites) : Z.backs z.back = true := List.any_eq_true.2 ⟨z, h, by simp⟩
theorem put_same : put r l v l = v := if_pos rfl
theorem put_30 : (State.mk (put r (xLoc 30) v) m a).reg (xLoc 30) = v := put_same (r := r) (l := xLoc 30)
theorem put_put : put (put r l v) l w = put r l w := funext fun x => by unfold put; split <;> rfl
theorem put_self : put r l (r l) = r := funext fun x => by unfold put; split <;> simp [*]
theorem same_iff {a b : W} : Op.eval .eqz (Op.eval .sub a b 0) 0 0 ≠ 0 ↔ a = b := by
  simp only [Op.eval, W.ofBool]; by_cases h : a = b
  · simp [h]
  · have : a - b ≠ 0 := fun e => h (by rw [← BitVec.sub_add_cancel a b, e]; exact BitVec.zero_add _)
    simp_all
theorem guarded_at (h : (Z.guarded q).code[i]? = some y) : ∃ x, q.code[i]? = some x ∧ y = Z.guard i x := by
  simp only [Plan.guarded, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨x, a, b⟩ := h; exact ⟨x, a, by simpa using b.symm⟩
theorem at_guarded (h : q.code[i]? = some x) : (Z.guarded q).code[i]? = some (Z.guard i x) := by simp [Plan.guarded, List.getElem?_zipIdx, h]
theorem guarded_length : (Z.guarded q).code.length = q.code.length := by simp [Plan.guarded]
/-- A step without access that sets one place or none -/
theorem guard_step {g : List E} {z : List (Loc × E)} : Micro.step { require := g, sets := z } a n u s = some (s1, e) ↔
    (∀ x ∈ g, x.eval a n s.reg (fun _ => 0) ≠ 0) ∧ s1 = ⟨setAll s.reg (z.map fun y => (y.1, y.2.eval a n s.reg fun _ => 0)), s.mem, n⟩ ∧ e = ⟨s.rip, 0, 0, false, []⟩ := by
  simp only [Micro.step, Option.ite_none_right_eq_some, Bool.true_and, List.all_eq_true, List.forall_mem_map, bne_iff_ne, Option.some.injEq, Prod.mk.injEq, List.map_nil, List.append_nil]
  exact and_congr_right' (and_congr eq_comm eq_comm)
theorem sem_micro : sem (micro μ) = some μ := congrArg (fun l => some ({ μ with leaks := l } : Micro)) (List.append_nil μ.leaks)
theorem call_step : Micro.step { sets := [(xLoc 30, .next)], leaks := l, next := .jump (.sym (.code j)) } a n u s = some (⟨put s.reg (xLoc 30) n, s.mem, a (.code j)⟩, ⟨s.rip, 0, 0, false, l.map (E.eval a n s.reg fun _ => 0)⟩) := rfl
theorem ret_step : Micro.step { leaks := l, next := .jump (.reg (xLoc 30)) } a n u s = some (⟨s.reg, s.mem, s.reg (xLoc 30)⟩, ⟨s.rip, 0, 0, false, l.map (E.eval a n s.reg fun _ => 0)⟩) := rfl
theorem at_home {z : Site} (x : r (xLoc 30) = a (.code z.back)) (y : r spLoc = r gS) : ∀ e ∈ home z, e.eval a n r ld ≠ 0 := by
  intro e h; cases h with | head => exact same_iff.2 x | tail _ h => cases List.mem_singleton.1 h; exact same_iff.2 y
theorem raised {g : List E} (h : ∀ x ∈ flag v :: g, x.eval a n r ld ≠ 0) : r gF = v := same_iff.1 (h _ (.head _))
theorem idle_does (h : idles p i = true) (r : s.rip = sym (.code i)) : Does p sym i u s (⟨s.reg, s.mem, sym (.code (i + 1))⟩, ⟨s.rip, 0, 0, false, []⟩) := by
  obtain ⟨x, a, b⟩ := Option.bind_eq_some_iff.1 (eq_of_beq h); exact ⟨x, _, a, r, b, rfl⟩
theorem does_of (h : does p i μ = true) : ∃ x l, p.code[i]? = some x ∧ sem x = some { μ with leaks := l } := by
  obtain ⟨ν, a, b⟩ := (Option.any_eq_true ..).1 h; obtain ⟨x, c, d⟩ := Option.bind_eq_some_iff.1 a; exact ⟨x, _, c, eq_of_beq (Bool.and_eq_true_iff.1 b).1 ▸ d⟩
theorem does_leaks (h : does p i μ = true) (a : p.code[i]? = some x) (b : sem x = some { μ with leaks := l }) : ∀ e ∈ l, clean (fun _ => true) true [gF] e = true := by
  simp only [does, a, Option.bind_some, b, Option.any_some, Bool.and_eq_true, List.all_eq_true] at h; exact h.2
theorem ret_does (h : does p i retM = true) (r : s.rip = sym (.code i)) : ∃ l, Does p sym i u s (⟨s.reg, s.mem, s.reg (xLoc 30)⟩, ⟨s.rip, 0, 0, false, l⟩) :=
  let ⟨x, _, a, b⟩ := does_of h; ⟨_, x, _, a, r, b, rfl⟩
theorem _root_.Compose.Does.same (L : Inj p sym) (a : Does p sym i u s r) (b : Does p sym j u s r') : r = r' := by
  have := (a.step (env := envOf p sym) (envOf_loaded L)).symm.trans (b.step (env := envOf p sym) (envOf_loaded L)); cases this; rfl
theorem back_step (k : touches μ gF = false) (h : (atBack μ).step a n u s = some (s1, e)) : s.reg gF = 1 ∧ ∃ r, μ.step a n u s = some ({ s1 with reg := r }, e) ∧ s1.reg = put r gF 0 := by
  obtain ⟨acc, st, undef, leaks, req, next⟩ := μ
  simp only [touches, Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not] at k
  unfold atBack Micro.step at *
  obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  simp only [List.map_cons, List.all_cons, Bool.and_eq_true, bne_iff_ne] at c
  refine ⟨same_iff.1 c.2.1, _, if_pos (Bool.and_eq_true_iff.2 ⟨c.1, c.2.2⟩), funext fun x => ?_⟩
  simp only [List.map_append, setAll_append, put]
  by_cases z : x = gF <;> simp only [z, if_true, if_false]
  · rw [setAll_other _ _ (List.forall_mem_map.2 fun y m (w : y = gF) => k.2 (w ▸ m))]; simp [setAll, E.c, E.eval, Src.eval]
  · refine setAll_both id u u undef _ _ (fun _ _ _ => rfl) (.inl ?_); simp [setAll, *]

set_option maxHeartbeats 1000000 in
/-- q is p with traps in some places. -/
theorem signing {H : Nat → Prop} (ok : Z.ok D D0 p = true) (fine : ∀ i x, p.code[i]? = some x → Z.fine D D0 p.code.length x i = true) (L : Inj p sym) (L' : Inj p (Z.placed sym ws)) (S : Sub q p H) (len : q.code.length = p.code.length)
    (A : Arrival Z q (Z.placed sym ws) s) (B : Gets (envOf p (Z.placed sym ws)) s fun t es => Q t ∧ Keeps may es) (hq : ∀ t, Q t → t.rip = s.reg (xLoc 30)) (e : ∃ e ∈ Z.entries, s.rip = sym (.code e)) :
    Signing Z p sym ws (fun i => H i ∧ Z.special i = false ∨ i = Z.leave + 1) s may Q := fun out => by
  obtain ⟨e, he, re⟩ := e
  refine ⟨e, he, re, fun α R Sg Fin r a O fin sg sgs R0 => ?_⟩
  generalize hs : Z.placed sym ws = sym' at *
  have eq {i} (h : Z.backs i = false) : sym' (.code i) = sym (.code i) := hs ▸ placed_eq h
  have bk {z} (h : z ∈ Z.sites) : sym' (.code z.back) = ws z.back := hs ▸ placed_back h
  simp only [Plan.ok, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, en⟩, si⟩ := ok
  have L0 : Inj (Z.guarded q) sym' := fun i a j b => L' i (by rwa [guarded_length, len] at a) j (by rwa [guarded_length, len] at b)
  have lt {i} (h : idles p i = true) : i < p.code.length := let ⟨_, _, a, _⟩ := idle_does (sym := sym) (u := fun _ => 0) (s := ⟨s.reg, s.mem, _⟩) h rfl; (List.getElem?_eq_some_iff.1 a).1
  let Was (t : State) := ∃ n u es, run (envOf p sym') n u s = some (t, es)
  have more {t u i r} (w : Was t) (d : Does p sym' i u t r) : Was r.1 ∧ Keeps may [r.2] := by
    obtain ⟨n, u', es, w⟩ := w
    obtain ⟨u2, w⟩ := run_snoc w (d.step (env := envOf p sym') (envOf_loaded L'))
    obtain ⟨_, t', _, b, x, y⟩ := B u2
    exact ⟨⟨_, _, _, w⟩, List.forall_mem_singleton.2 (y _ ((run_split w b fun _ => stuck (hq _ x ▸ out)).1 _ (by simp)))⟩
  let Lost (x : State) := (∀ u, step (envOf (Z.guarded q) sym') u x = none) ∧ x.rip ≠ sym' (.code Z.leave)
  let At (i : Nat) (f w v : W) := f = 2 ∧ (D0.testBit i = true ∨ i = Z.enter) ∧ w = s.reg (xLoc 30) ∧ v = r ∨ f = 0 ∧ Z.usual i = true ∧ (D.testBit i = true ∨ v = w) ∨
    ∃ z ∈ Z.sites, f = 0 ∧ i = z.pac ∧ v = sym (.code z.back) ∨ f = 1 ∧ (i = z.aut + 1 ∧ w = ws z.back ∧ v = sym (.code z.back) ∨ i = z.back)
  let Good (x : State) (b : α) := ∃ i t v, i < p.code.length ∧ x.rip = sym' (.code i) ∧ Was t ∧ (t.rip = x.rip ∧ t.mem = x.mem ∧ Off [gS, gF] x.reg t.reg) ∧ x.reg gS = s.reg spLoc - .ofNat 64 Z.depth ∧
    R ⟨put t.reg (xLoc 30) v, t.mem, sym (.code i)⟩ b ∧ At i (x.reg gF) (t.reg (xLoc 30)) v
  have gg : gS ≠ gF := by decide
  have off {x t : State} (o : Off [gS, gF] x.reg t.reg) : x.reg (xLoc 30) = t.reg (xLoc 30) ∧ x.reg spLoc = t.reg spLoc := ⟨o _ (by decide), o _ (by decide)⟩
  have flagged {x t : State} (o : Off [gS, gF] x.reg t.reg) (v) : Off [gS, gF] (setAll x.reg [(gF, v)]) t.reg := fun l h => (if_neg fun z => h (by simp [z])).trans (o l h)
  have sp (ρ : Loc → W) (v) : put ρ (xLoc 30) v spLoc = ρ spLoc := if_neg (by decide)
  -- what the guarded text does at i
  have fetch {x u r i} (hi : i < p.code.length) (ri : x.rip = sym' (.code i)) (h : step (envOf (Z.guarded q) sym') u x = some r) :
      ∃ y μ, q.code[i]? = some y ∧ sem (Z.guard i y) = some μ ∧ μ.step sym' (sym' (.code (i + 1))) u x = some r := by
    obtain ⟨j, y, μ, a, b, c, d⟩ := step_does h
    cases L' _ hi _ (by rw [← len, ← guarded_length (Z := Z)]; exact (List.getElem?_eq_some_iff.1 a).1) (ri.symm.trans b)
    obtain ⟨y, a', rfl⟩ := guarded_at a; exact ⟨y, μ, a', c, d⟩
  have fixed {i y w} (h : Z.special i = true) (k : Z.fixed i = micro w) {μ} (c : sem (Z.guard i y) = some μ) : μ = w := by rw [Plan.guard, h, cond_true, k, sem_micro] at c; cases c; rfl
  have sEnter : Z.special Z.enter = true := by simp [Plan.special]
  have sPac {z} (h : z ∈ Z.sites) : Z.special z.pac = true ∧ Z.special z.aut = true := by
    simp only [Plan.special, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]; exact ⟨.inr ⟨z, h, .inl rfl⟩, .inr ⟨z, h, .inr rfl⟩⟩
  have real {i y μ} (a : q.code[i]? = some y) (c : sem y = some μ) : p.code[i]? = some y ∧ H i := (S i y a).resolve_left (by simp [c])
  obtain ⟨x, b, ⟨xr, x30, xsp⟩, G⟩ := adapt (Inv := fun x b => x = Z.start s ∧ b = a ∨ Lost x ∨ Good x b) A (.inl ⟨rfl, rfl⟩) fun x b G => by
    rcases G with ⟨rfl, rfl⟩ | G | ⟨i, t, v, hi, ri, was, ⟨tr, tm, o⟩, gs, Rt, at'⟩
    · obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := en e he
      refine ⟨fun _ => 0, fun x1 ev h => ⟨b, .inr (.inr ?_)⟩⟩
      obtain ⟨y, μ, -, c, d⟩ := fetch (x := Z.start s) (lt e1) (re.trans (eq e3).symm) h
      cases fixed (by simp [Plan.special, he]) e2 c
      obtain ⟨-, rfl, -⟩ := guard_step.1 d
      exact ⟨e + 1, _, r, e5, rfl, (more ⟨0, fun _ _ => 0, _, rfl⟩ (idle_does (u := fun _ => 0) e1 (re.trans (eq e3).symm))).1, ⟨rfl, rfl, fun l h => by simp at h; simp [setAll, Plan.start, put, h]⟩,
        by simp [setAll, Plan.start, put, gg], R0, .inl ⟨by simp [setAll, E.c, E.eval, Src.eval], e6, rfl, rfl⟩⟩
    · exact ⟨fun _ => 0, fun _ _ h => by rw [G.1] at h; cases h⟩
    obtain ⟨u, Ou⟩ := O.step Rt
    refine ⟨u, fun x1 ev h => ?_⟩
    obtain ⟨y, μ, hy, c, d⟩ := fetch hi ri h
    have tri : t.rip = sym' (.code i) := tr.trans ri
    -- a step without guard
    have plain {μ x0 x1} (hp : sem y = some μ) (ns : Z.special i = false) (nb : Z.backs (i + 1) = false) (d : μ.step sym' (sym' (.code (i + 1))) u x = some (x0, ev)) (e1 : x1.rip = x0.rip ∧ x1.mem = x0.mem ∧ Off [gF] x1.reg x0.reg)
        (at' : x1.reg gF = 2 ∧ D0.testBit i = true ∧ t.reg (xLoc 30) = s.reg (xLoc 30) ∧ v = r ∨ x1.reg gF = 0 ∧ (D.testBit i = true ∨ v = t.reg (xLoc 30))) : ∃ b, x1 = Z.start s ∧ b = a ∨ Lost x1 ∨ Good x1 b := by
      obtain ⟨py, hH⟩ := real hy hp
      have k := fine i y py
      simp only [Plan.fine, ns, nb, Bool.or_self, cond_false, hp, Option.all_some, Plan.plain, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at k
      obtain ⟨-, ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := k
      obtain ⟨t1, e1', d1, m1, -, g1, dir1, ret1⟩ := step_tag (b := sym') (t := t) (fun e ld => eval_clean ⟨fun _ _ => rfl, fun _ => rfl⟩ (fun _ => rfl) (fun l h => o l fun z => h (List.mem_append_left _ z)) e ld) tm k3 d
      obtain ⟨t2, e2', d2, m2, ⟨a1, a2, a3⟩, g2, dir2, ret2⟩ := step_tag (b := sym) (s := t) (t := ⟨put t.reg (xLoc 30) v, t.mem, sym (.code i)⟩)
        (fun e ld => eval_clean ⟨fun j h => eq (by simpa using h), fun _ => by rw [← hs]; rfl⟩ (fun _ => eq nb) (fun l h => by
          by_cases w : l = xLoc 30
          · subst w; rcases at' with z | ⟨-, z | z⟩ <;> simp_all [put]
          · exact (if_neg w).symm) e ld) rfl k3 d1
      obtain ⟨was1, kp⟩ := more was (r := (t1, e1')) ⟨y, μ, py, tri, hp, d1⟩
      have o1 : Off [gS, gF] x1.reg t1.reg := fun l h => (e1.2.2 l fun z => h (.tail _ z)).trans (g1 l (.inl (o l h)) fun z m _ => k4 z m)
      have s1 : x1.reg gS = s.reg spLoc - .ofNat 64 Z.depth := (e1.2.2 _ (by decide)).trans ((step_kept d k1).trans gs)
      have t2e : t2 = ⟨put t1.reg (xLoc 30) (t2.reg (xLoc 30)), t1.mem, t2.rip⟩ := by
        obtain ⟨ρ, _, _⟩ := t2; cases m2; congr; funext l; unfold put; split
        · simp [*]
        · exact (g2 l (.inl (if_neg ‹_›).symm) fun z m _ => k4 z m).symm
      have fin {j} (hj : j < p.code.length) (r1 : x0.rip = sym' (.code j)) (r2 : t1.rip = sym' (.code j)) (r3 : t2.rip = sym (.code j)) (z : At j (x1.reg gF) (t1.reg (xLoc 30)) (t2.reg (xLoc 30))) : ∃ b, x1 = Z.start s ∧ b = a ∨ Lost x1 ∨ Good x1 b := by
        obtain ⟨b1, R1⟩ := Ou i (t2, e2') ⟨y, μ, py, rfl, hp, d2⟩ (.inl ⟨hH, ns⟩) (List.forall_mem_singleton.2 fun n hn => by simpa only [a1, a3] using kp _ (.head _) n (a2 ▸ hn)) (.inr ⟨j, hj, r3⟩)
        exact ⟨b1, .inr (.inr ⟨j, t1, _, hj, e1.1.trans r1, was1, ⟨r2.trans (e1.1.trans r1).symm, m1.trans e1.2.1.symm, o1⟩, s1, by rw [← r3, ← t2e]; exact R1, z⟩)⟩
      have both (z : v = t.reg (xLoc 30) ∨ touches μ (xLoc 30) = true) : t2.reg (xLoc 30) = t1.reg (xLoc 30) := (g2 _ (z.imp_left fun z => z.symm.trans (put_same (r := t.reg) (l := xLoc 30)).symm) fun z m _ => k4 z m).symm
      split at k6
      · rename_i l hl
        obtain ⟨j, hj, r1, r2⟩ := dir1 l hl
        obtain ⟨j', hj', r2', r3⟩ := dir2 l hl
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at k6
        cases L' _ (k6 j hj).1.1.1 _ (k6 j' hj').1.1.1 (r2.symm.trans r2')
        obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := k6 j hj
        refine fin q1 r1 r2 r3 (at'.elim (fun ⟨z1, z2, z3, z4⟩ => ?_) fun ⟨z1, z2⟩ => .inr (.inl ⟨z1, q2, ?_⟩))
        · have k5 := k5.resolve_left (by simp [z2])
          exact .inl ⟨z1, by simpa [z2] using q4, (step_kept d1 k5).trans z3, (step_kept d2 k5).trans (put_30.trans z4)⟩
        · rcases z2 with z2 | z2
          · exact ((or_assoc.1 q3).resolve_left (by simp [z2])).elim (fun w => .inr (both (.inr w))) .inl
          · exact .inr (both (.inl z2))
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at k6
        obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := k6
        obtain ⟨z1, z2⟩ := at'.resolve_left (by simp [q3])
        replace z2 := z2.resolve_left (by simp [q2])
        have w : x1.rip = x1.reg (xLoc 30) := e1.1.trans ((ret1 q1).1.trans ((e1.2.2 _ (by decide)).trans (step_kept d q4)).symm)
        by_cases c : ∃ j < p.code.length, x1.rip = sym' (.code j) ∧ Z.usual j = true
        · obtain ⟨j, hj, r1, uj⟩ := c
          have r2 : t1.rip = sym' (.code j) := (ret1 q1).2.trans ((off o).1.symm.trans ((ret1 q1).1.symm.trans (e1.1.symm.trans r1)))
          exact fin hj (e1.1.symm.trans r1) r2 ((ret2 q1).2.trans (put_30.trans (z2.trans ((ret2 q1).1.symm.trans (r2.trans (eq (by simp [Plan.usual] at uj; exact uj.1))))))) (.inr (.inl ⟨z1, uj, .inr (both (.inl z2))⟩))
        refine ⟨b, .inr (.inl ⟨fun u => ?_, fun z => c ⟨_, lt l1, z, l4⟩⟩)⟩
        cases st : step _ u x1 with
        | none => rfl
        | some r =>
          exfalso
          obtain ⟨j, _, _, a, rj, -⟩ := step_does st
          have hj : j < p.code.length := by rw [← len, ← guarded_length (Z := Z)]; exact (List.getElem?_eq_some_iff.1 a).1
          obtain ⟨y, μ, hy, c', d⟩ := fetch hj rj st
          have : Z.usual j = false := by simpa using fun z => c ⟨j, hj, rj, z⟩
          simp only [Plan.usual, Plan.backs, Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_true, beq_iff_eq, List.all_eq_false, bne_iff_ne, Decidable.not_not] at this
          rcases this with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> obtain ⟨⟨⟨⟨⟨⟨-, p1, -⟩, ⟨-, p2⟩, -⟩, ⟨p3, p4⟩, -⟩, -⟩, p5⟩, -⟩ := si z hz
          · rw [Plan.guard, p3, backs_of hz] at c'
            cases f : sem y <;> simp only [f, cond_false, cond_true, Option.map, Option.getD, sem_micro] at c' <;> cases c'
            have k := fine _ y (real hy f).1
            simp only [Plan.fine, p3, p4, Bool.or_self, cond_false, f, Option.all_some, Plan.plain, Bool.and_eq_true, Bool.not_eq_true'] at k
            exact absurd ((back_step k.2.1.1.1.1.2 d).1.symm.trans z1) (by decide)
          · cases fixed (sPac hz).1 p1 c'
            have := same_iff.1 ((guard_step.1 d).1 _ (.head _))
            rw [L' _ hj _ p2 (rj.symm.trans (w.trans this)), backs_of hz] at p5; cases p5
    have idle (h : idles p i = true) := more was (idle_does (u := u) h tri)
    have bare (ns : Z.special i = false) (nb : Z.backs i = false) : sem y = some μ := by rwa [Plan.guard, ns, nb] at c
    rcases at' with ⟨f, z | rfl, w, rfl⟩ | ⟨f, ui, z⟩ | ⟨z, hz, at'⟩
    · have k := fine i _ (List.getElem?_eq_getElem hi)
      unfold Plan.fine at k
      cases n : Z.special i || Z.backs (i + 1) <;> simp only [n, z, cond_true, cond_false, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at k
      · rw [Bool.or_eq_false_iff] at n
        have hp := bare n.1 k.1
        have k := fine i y (real hy hp).1
        simp only [Plan.fine, n.1, n.2, Bool.or_self, cond_false, hp, Option.all_some, Plan.plain, Bool.and_eq_true, Bool.not_eq_true'] at k
        exact plain hp n.1 n.2 d ⟨rfl, rfl, fun _ _ => rfl⟩ (.inl ⟨(step_kept d k.2.1.1.1.1.2).trans f, z, w, rfl⟩)
      · cases k
    · cases fixed sEnter n2 c
      obtain ⟨g, rfl, -⟩ := guard_step.1 d
      have : x.reg spLoc - .ofNat 64 Z.depth = _ := (same_iff.1 (g _ (.tail _ (.head _)))).trans gs
      have : t.reg spLoc = s.reg spLoc := (off o).2.symm.trans (by simpa using congrArg (· + BitVec.ofNat 64 Z.depth) this)
      obtain ⟨b1, R1⟩ := O.pac Rt (.head _) rfl (by simpa only [put_same, sp, this] using sg)
      exact ⟨b1, .inr (.inr ⟨_, _, _, n5, rfl, (idle n1).1, ⟨rfl, tm, flagged o _⟩, gs, put_put ▸ R1, .inr (.inl ⟨rfl, n4, .inr w.symm⟩)⟩)⟩
    · simp only [Plan.usual, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne] at ui
      cases ns : Z.special i
      · have hp := bare ns ui.1
        obtain ⟨py, hH⟩ := real hy hp
        cases nb : Z.backs (i + 1)
        · have k := fine i y py
          simp only [Plan.fine, ns, nb, Bool.or_self, cond_false, hp, Option.all_some, Plan.plain, Bool.and_eq_true, Bool.not_eq_true'] at k
          exact plain hp ns nb d ⟨rfl, rfl, fun _ _ => rfl⟩ (.inr ⟨(step_kept d k.2.1.1.1.1.2).trans f, z⟩)
        obtain ⟨z, hz, zi⟩ := List.any_eq_true.1 nb
        replace zi := eq_of_beq zi
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨p0, -⟩, -⟩, p1⟩, -⟩, -⟩, -⟩, -⟩, p2⟩, -⟩ := si z hz
        obtain ⟨y', l, a, b'⟩ := does_of p1
        rw [zi, Nat.add_sub_cancel, py] at a; cases a; rw [hp] at b'; cases b'; cases call_step.symm.trans d
        obtain ⟨b1, R1⟩ := Ou i _ ⟨y, _, py, rfl, hp, call_step⟩ (.inl ⟨hH, ns⟩) (List.forall_mem_singleton.2 nofun) (.inr ⟨_, lt p0, rfl⟩)
        refine ⟨b1, .inr (.inr ⟨z.pac, _, sym (.code z.back), lt p0, rfl, (more (u := u) was ⟨y, _, py, tri, hp, call_step⟩).1, ⟨rfl, tm, fun l h => ?_⟩, gs, ?_, .inr (.inr ⟨z, hz, .inl ⟨f, rfl, rfl⟩⟩)⟩)⟩
        · simp only [put, o l h]
        · simpa only [zi, put_put] using R1
      simp only [Plan.special, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true] at ns
      rcases ns with ((rfl | rfl) | ns) | ⟨w, hw, rfl | rfl⟩
      · rw [Plan.guard, show Z.special Z.leave = true by simp [Plan.special], cond_true, Plan.fixed, if_pos rfl] at c; cases c
      · cases fixed sEnter n2 c; exact absurd ((raised (guard_step.1 d).1).symm.trans f) (by decide)
      · cases fixed (by simp [Plan.special, ns]) (en i ns).1.1.1.1.2 c; exact absurd ((raised (guard_step.1 d).1).symm.trans f) (by decide)
      · exact absurd rfl (ui.2 w hw)
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, p0⟩, p1⟩, -⟩, -, p2⟩, -⟩, -⟩, -, p3⟩, -⟩, -⟩ := si w hw
      cases fixed (sPac hw).2 p2 c
      obtain ⟨g, rfl, -⟩ := guard_step.1 d
      have g1 : t.reg (xLoc 30) = ws w.back := (off o).1.symm.trans ((same_iff.1 (g _ (.head _))).trans (bk hw))
      have g2 : t.reg spLoc = _ := (off o).2.symm.trans ((same_iff.1 (g _ (.tail _ (.head _)))).trans gs)
      obtain ⟨b1, R1⟩ := O.aut Rt (.tail _ (List.mem_map_of_mem hw)) rfl (by simpa only [put_same, sp, g2, (z.resolve_left (by simp [p3])).trans g1] using sgs w hw)
      obtain ⟨_, _, a, -⟩ := does_of p1
      exact ⟨b1, .inr (.inr ⟨_, _, _, (List.getElem?_eq_some_iff.1 a).1, rfl, (idle p0).1, ⟨rfl, tm, flagged o _⟩, gs, put_put ▸ R1, .inr (.inr ⟨w, hw, .inr ⟨rfl, .inl ⟨rfl, g1, rfl⟩⟩⟩)⟩)⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨p0, -⟩, p1⟩, -⟩, p2, -⟩, ⟨-, p3⟩, p4⟩, ⟨p5, p6⟩, p7⟩, ⟨⟨p8, p9⟩, -⟩, -⟩, -⟩, p10⟩ := si z hz
    rcases at' with ⟨f, rfl, rfl⟩ | ⟨f, ⟨rfl, w, rfl⟩ | rfl⟩
    · cases fixed (sPac hz).1 p2 c
      obtain ⟨g, rfl, -⟩ := guard_step.1 d
      have g1 : t.reg (xLoc 30) = ws z.back := (off o).1.symm.trans ((same_iff.1 (g _ (.head _))).trans (bk hz))
      have g2 : t.reg spLoc = _ := (off o).2.symm.trans ((same_iff.1 (g _ (.tail _ (.head _)))).trans gs)
      obtain ⟨b1, R1⟩ := O.pac Rt (.tail _ (List.mem_map_of_mem hz)) rfl (by simpa only [put_same, sp, g2] using sgs z hz)
      exact ⟨b1, .inr (.inr ⟨_, _, _, p4, rfl, (idle p0).1, ⟨rfl, tm, o⟩, gs, put_put ▸ R1, .inr (.inl ⟨f, p10, .inr g1.symm⟩)⟩)⟩
    · have hp := bare p8 p9
      obtain ⟨py, hH⟩ := real hy hp
      obtain ⟨y', l, a, b'⟩ := does_of p1
      rw [py] at a; cases a; rw [hp] at b'; cases b'; cases ret_step.symm.trans d
      obtain ⟨b1, R1⟩ := Ou _ _ ⟨y, _, py, rfl, hp, ret_step⟩ (.inl ⟨hH, p8⟩) (List.forall_mem_singleton.2 nofun) (.inr ⟨_, p3, by simp only [put_same]⟩)
      exact ⟨b1, .inr (.inr ⟨z.back, _, sym (.code z.back), p3, (off o).1.trans (w.trans (bk hz).symm), (more (u := u) was ⟨y, _, py, tri, hp, ret_step⟩).1, ⟨(off o).1.symm, tm, o⟩, gs,
        by simpa only [put_same] using R1, .inr (.inr ⟨z, hz, .inr ⟨f, .inr rfl⟩⟩)⟩)⟩
    · rw [Plan.guard, p5, backs_of hz] at c
      cases hp : sem y <;> simp only [hp, cond_false, cond_true, Option.map, Option.getD, sem_micro] at c <;> cases c
      have k := fine _ y (real hy hp).1
      simp only [Plan.fine, p5, p6, Bool.or_self, cond_false, hp, Option.all_some, Plan.plain, Bool.and_eq_true, Bool.not_eq_true'] at k
      obtain ⟨-, ρ, d', x1e⟩ := back_step k.2.1.1.1.1.2 d
      exact plain hp p5 p6 d' ⟨rfl, rfl, fun l h => by rw [x1e]; exact if_neg (by simpa using h)⟩ (.inr ⟨by rw [x1e]; exact put_same, .inl p7⟩)
  have sL : Z.special Z.leave = true := by simp [Plan.special]
  have nL {w} (h : Z.fixed Z.leave = micro w) : False := by rw [Plan.fixed, if_pos rfl] at h; cases h
  rcases G with ⟨rfl, -⟩ | G | ⟨i, t, v, hi, ri, was, ⟨tr, tm, o⟩, gs, Rt, at'⟩
  · obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, -⟩, -⟩, -⟩ := en e he
    cases L' _ (lt e1) _ (lt l1) ((eq e3).trans (re.symm.trans xr)); exact (nL e2).elim
  · exact absurd xr G.2
  cases L' _ hi _ (lt l1) (ri.symm.trans xr)
  have t30 := (off o).1.symm.trans x30
  have hv : v = s.reg (xLoc 30) := by
    rcases at' with ⟨-, z | z, -⟩ | ⟨-, -, z⟩ | ⟨z, hz, at'⟩
    · have k := fine _ _ (List.getElem?_eq_getElem hi); simp [Plan.fine, sL, z] at k
    · exact (nL (z ▸ n2)).elim
    · exact (z.resolve_left (by simp [l5])).trans t30
    obtain ⟨⟨⟨⟨⟨⟨-, p2, -⟩, -⟩, ⟨p5, -⟩, -⟩, ⟨⟨p8, -⟩, -⟩, -⟩, -⟩, -⟩ := si z hz
    rcases at' with ⟨-, w, -⟩ | ⟨-, ⟨w, -⟩ | w⟩
    exacts [(nL (w ▸ p2)).elim, by simp [← w, sL] at p8, by simp [← w, sL] at p5]
  obtain ⟨b1, R1⟩ := O.aut Rt (.head _) rfl (r := r) (by simpa only [put_same, sp, hv, (off o).2.symm.trans xsp] using sg)
  obtain ⟨u, Ou⟩ := O.step R1
  obtain ⟨_, d⟩ := ret_does (u := u) (sym := sym) (s := ⟨put (put t.reg (xLoc 30) v) (xLoc 30) r, t.mem, _⟩) l2 rfl
  obtain ⟨b2, R2⟩ := Ou _ _ d (.inr rfl) (List.forall_mem_singleton.2 nofun) (.inl (by simpa only [put_same] using fin))
  obtain ⟨_, d'⟩ := ret_does (u := u) (sym := sym') (s := ⟨t.reg, t.mem, _⟩) l2 rfl
  obtain ⟨n, u', es, w⟩ := (more (more was (idle_does (u := u) l1 (tr.trans ri))).1 d').1
  obtain ⟨_, t', _, w', x, -⟩ := B u'
  cases run_unique w w' (fun _ => stuck (t30 ▸ out)) fun _ => stuck (hq _ x ▸ out)
  exact ⟨_, b2, x, by simpa only [put_put, put_same] using R2⟩

/-- The contract of a routine under the guards; n is the number of the input that holds the return address. -/
def Site.contract (z : Site) (c : Contract) : Contract :=
  { c with pre := (.reg gS, (c.pre.lookup (.reg spLoc)).getD .any) :: c.pre.map (fun e => if e.1 = .reg (xLoc 30) then (e.1, .code z.back) else e), post := (.reg gF, .c 1) :: c.post, exit := .code z.back }
def below (k : Nat) : Val → Bool | .inp i | .low i _ => i < k | .code _ => false | _ => true
def Site.fits (z : Site) (c : Contract) (k : Nat) : Bool := c.entry == z.pac && c.exit == .inp k && c.pub == [] && c.pre.contains (.reg (xLoc 30), .inp k) &&
  c.pre.all (fun e => if e.1 = .reg (xLoc 30) then e.2 == .inp k else below k e.2) && c.post.all (fun e => below k e.2 && e.1 != .reg gS && e.1 != .reg gF) &&
  (c.pre.lookup (.reg spLoc)).any fun v => (v matches .ptr ..) && c.post.contains (.reg spLoc, v)
/-- The check of instruction i of the routines, with the tags τ -/
def Plan.tagged (Z : Plan) (τ : Tags) (len : Nat) (x : Instr) (i : Nat) : Bool :=
  (τ.at i).all fun T => if i = T.stop then T.dirty == [] else !Z.special i && !Z.backs i && (sem x).all (τ.row len · i T)
theorem _root_.Compose.Inj.less (L : Inj p sym) (l : q.code.length = p.code.length) : Inj q sym := fun i a j b => L i (l ▸ a) j (l ▸ b)
theorem twins {H : Nat → Prop} {τ : Tags} (tags : ∀ i x, p.code[i]? = some x → Z.tagged τ p.code.length x i = true) (S : Sub q p H) (len : q.code.length = p.code.length) (La : Inj p a) (Lb : Inj p b) (D : ∀ j, a (.data j) = b (.data j))
    (oa : ∀ i < p.code.length, Z.backs i = false → w ≠ a (.code i)) (ob : Out p b w) {n n' i T s t u es es' s' t'} (hi : i < p.code.length) (c : Twin τ a b i T s t) (r : run (envOf q a) n u s = some (s', es)) (r' : run (envOf q b) n' u t = some (t', es'))
    (x : s'.rip = w) (x' : t'.rip = w) : ∃ m e1 y k k' e2 e3, run (envOf (Z.guarded q) a) m u s = some (y, e1) ∧ run (envOf q a) m u s = some (y, e1) ∧ y.rip = a (.code T.stop) ∧ n = k + m ∧ n' = k' + m ∧
      run (envOf q a) k (fun j => u (j + m)) y = some (s', e2) ∧ run (envOf q b) k' (fun j => u (j + m)) { y with rip := b (.code T.stop) } = some (t', e3) := by
  induction n' generalizing n i T s t u es es' with
  | zero => cases r'; exact absurd (x'.symm.trans c.rip.2) (ob i hi)
  | succ n' ih =>
    have k := tags i _ (List.getElem?_eq_getElem hi)
    replace k := List.all_eq_true.1 k _ c.tag
    split at k
    · rename_i e
      refine ⟨0, _, s, _, _, _, es', rfl, rfl, e ▸ c.rip.1, rfl, rfl, r, ?_⟩
      obtain ⟨ρ, μ, _⟩ := t
      obtain ⟨-, ⟨-, rfl⟩, rfl, o, -⟩ := c
      rwa [← e, show s.reg = ρ from funext fun l => o l (by simp [eq_of_beq k])]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
    obtain _ | n := n
    · cases r; exact absurd (x.symm.trans c.rip.1) (oa i hi k.1.2)
    obtain ⟨s1, e, _, a1, a2, rfl⟩ := run_succ r
    obtain ⟨_, _, _, b1, b2, rfl⟩ := run_succ r'
    obtain ⟨j, y, μ, hy, ry, hp, d⟩ := step_does a1
    cases La _ hi _ (len ▸ (List.getElem?_eq_some_iff.1 hy).1) (c.rip.1.symm.trans ry)
    have py := ((S i y hy).resolve_left (by simp [hp])).1
    rw [(List.getElem?_eq_some_iff.1 py).2, hp, Option.all_some] at k
    obtain ⟨t1, e', j, T', d', hj, st, c'⟩ := c.step D k.2 d
    cases b1.symm.trans (Does.step (env := envOf q b) (envOf_loaded (Lb.less len)) ⟨y, μ, hy, c.rip.2, hp, d'⟩)
    obtain ⟨m, e1, z, k1, k2, _, _, g1, g2, g3, rfl, rfl, g4, g5⟩ := ih hj c' a2 b2
    have g0 := Does.step (env := envOf (Z.guarded q) a) (envOf_loaded (La.less (guarded_length.trans len))) ⟨_, μ, at_guarded hy, ry, by rw [Plan.guard, k.1.1, k.1.2]; exact hp, d⟩
    exact ⟨m + 1, e :: e1, z, k1, k2, _, _, by simp only [run, g0, g1], by simp only [run, a1, g2], st ▸ g3, rfl, rfl, g4, st ▸ g5⟩
theorem val_below {v : Val} (h : below k v = true) (e : ∀ i < k, x'.getD i 0 = x.getD i 0) (a : v.Is env β x y w) : v.Is env' β x' y w := by
  cases v <;> simp only [below, decide_eq_true_eq, Val.Is, reduceCtorEq] at h a ⊢ <;> first | exact a | rwa [e _ h]
theorem place_below {z : Place × Val} (h : below k z.2 = true) (e : ∀ i < k, x'.getD i 0 = x.getD i 0) (a : Place.Is env β rs x y s z) : Place.Is env' β rs x' y s z := by
  obtain ⟨_ | _, v⟩ := z
  exacts [val_below h e a, a.imp fun _ a => ⟨val_below h e a.1, a.2⟩]
theorem routine {H : Nat → Prop} {τ : Tags} {z : Site} (ok : Z.ok D D0 p = true) (tags : ∀ i x, p.code[i]? = some x → Z.tagged τ p.code.length x i = true) (hz : z ∈ Z.sites) (t : τ.starts z.pac z.aut = true) (L : Inj p sym) (small : p.code.length < 2 ^ 32)
    (S : Sub q p H) (len : q.code.length = p.code.length) (same : ∀ i ∈ [z.pac, z.aut, z.aut + 1], q.code[i]? = p.code[i]?) (f : z.fits c k = true) (h : ∀ env, Loaded env q → ∃ g : List W → List W, Valid env q c (fun x => g (x.take k)) fun _ => True) :
    ∃ g : List W → List W, Valid (envOf (Z.guarded q) sym) (Z.guarded q) (z.contract c) (fun x => g (x.take k)) fun _ => True := by
  obtain ⟨b, Lb, db, ob⟩ := elsewhere (p := p) sym small
  obtain ⟨_, T1, v1⟩ := h _ (envOf_loaded (L.less len))
  obtain ⟨g, T2, v2⟩ := h _ (envOf_loaded (Lb.less len))
  simp only [Plan.ok, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p0, p1⟩, p2⟩, -⟩, p3, p4⟩, ⟨-, p5⟩, p6⟩, -⟩, ⟨⟨p7, p8⟩, p9⟩, -⟩, p10⟩ := (ok.2 z hz).1
  simp only [Site.fits, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem, Option.any_eq_true, bne_iff_ne] at f
  obtain ⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, sv, f7, f8, f9⟩ := f
  have q0 : idles q z.pac = true := by rwa [idles, same _ (by simp)]
  have q1 : idles q z.aut = true := by rwa [idles, same _ (by simp)]
  have q2 : does q (z.aut + 1) retM = true := by rwa [does, same _ (by simp)]
  have sP : Z.special z.pac = true ∧ Z.special z.aut = true := by
    simp only [Plan.special, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]; exact ⟨.inr ⟨z, hz, .inl rfl⟩, .inr ⟨z, hz, .inr rfl⟩⟩
  refine ⟨fun y => g ((List.range k).map (y.getD · 0)), fun β _ => (T1 β []).take (T2 β []).length, fun β x s u l pre _ => ?_⟩
  let x' := (List.range k).map (x.getD · 0) ++ [sym (.code z.back)]
  have lo : ∀ i < k, x'.getD i 0 = x.getD i 0 := fun i hi => by simp [x', List.getElem?_append_left, hi]
  have hi : x'.getD k 0 = sym (.code z.back) := by simp [x']
  have s30 : s.reg (xLoc 30) = sym (.code z.back) := pre.3 (_, .code z.back) (.tail _ (List.mem_map.2 ⟨_, f4, if_pos rfl⟩))
  obtain ⟨sb, so, rfl⟩ : ∃ sb so, sv = .ptr sb so := by cases sv <;> simp at f8 ⊢
  have sS : s.reg gS = β sb + so := by have := pre.3 _ (.head _); rwa [f7] at this
  have pl {env} e (m : e ∈ c.pre) : Place.Is env β (c.all q) x' [] s e := by
    have k' := f5 e m
    split at k'
    · rw [show e = (.reg (xLoc 30), .inp k) from Prod.ext ‹_› (eq_of_beq k')]; exact s30.trans hi.symm
    · exact place_below k' lo (pre.3 e (.tail _ (List.mem_map.2 ⟨e, m, if_neg ‹_›⟩)))
  have sp : s.reg spLoc = β sb + so := let ⟨_, _, e, _⟩ := List.lookup_eq_some_iff.1 f7; pl (env := envOf q sym) (.reg spLoc, .ptr sb so) (by simp [e])
  have rp : s.rip = sym (.code z.pac) := f1 ▸ pre.1
  obtain ⟨n1, s1, r1, po1, sf⟩ := v1 β x' s u ⟨l.1, l.2, l.3, l.4⟩ ⟨pre.1, pre.2, pl⟩ trivial
  obtain ⟨n2, s2, r2, po, -⟩ := v2 β x' { s with rip := b (.code z.pac) } u ⟨fun j d e => ⟨(l.1 j d e).1.trans (db j).symm, (l.1 j d e).2⟩, l.2, l.3, l.4⟩ ⟨by rw [f1]; rfl, pre.2, fun e m => by
    have := pl (env := envOf q b) e m; obtain ⟨_ | _, _⟩ := e <;> exact this⟩ trivial
  rw [f3] at r1 r2 sf
  have e1 : s1.rip = sym (.code z.back) := by have := po1.1; rw [f2] at this; exact this.trans hi
  have e2 : s2.rip = sym (.code z.back) := by have := po.1; rw [f2] at this; exact this.trans hi
  have oa : ∀ i < p.code.length, Z.backs i = false → sym (.code z.back) ≠ sym (.code i) := fun i hi n e => by rw [← L _ p5 _ hi e, backs_of hz] at n; cases n
  have ob' : Out p b (sym (.code z.back)) := fun i hi e => ob i hi _ p5 e.symm
  have lt {i μ} (h : does q i μ = true) : i < p.code.length := let ⟨_, _, a, _⟩ := does_of h; len ▸ (List.getElem?_eq_some_iff.1 a).1
  -- a run that has not ended takes the step at i
  have go {a : Sym → W} (La : Inj p a) {n u s t es i r} (h : run (envOf q a) n u s = some (t, es)) (d : Does q a i (u 0) s r) (ne : s.rip ≠ t.rip) : ∃ m es', n = m + 1 ∧ run (envOf q a) m (fun j => u (j + 1)) r.1 = some (t, es') := by
    obtain _ | n := n
    · cases h; exact absurd rfl ne
    obtain ⟨_, _, _, x, y, -⟩ := run_succ h
    cases x.symm.trans (d.step (env := envOf q a) (envOf_loaded (La.less len))); exact ⟨n, _, rfl, y⟩
  have hP : z.pac < p.code.length := by omega
  have hR := lt q2
  obtain ⟨_, _, rfl, r3⟩ := go L r1 (idle_does q0 rp) (by rw [rp, e1]; exact (oa _ hP p10).symm)
  obtain ⟨_, _, rfl, r4⟩ := go Lb r2 (idle_does q0 rfl) (e2 ▸ (ob' _ hP).symm)
  obtain ⟨m, es, y, k1, k2, _, _, g1, g2, g3, rfl, rfl, g4, g5⟩ := twins (T := ⟨z.aut, [], []⟩) (s := ⟨s.reg, s.mem, _⟩) (t := ⟨s.reg, s.mem, _⟩) tags S len L Lb (fun j => (db j).symm) oa ob' p6 ⟨List.contains_iff_mem.1 t, And.intro rfl rfl, rfl, fun _ _ => rfl, nofun⟩ (by exact r3) (by exact r4) e1 e2
  have hA : z.aut < p.code.length := by omega
  dsimp only at g3 g5
  obtain ⟨_, _, rfl, g6⟩ := go L g4 (idle_does q1 g3) (by rw [g3, e1]; exact (oa _ hA p9).symm)
  obtain ⟨_, _, rfl, g7⟩ := go Lb g5 (idle_does q1 rfl) (e2 ▸ (ob' _ hA).symm)
  obtain ⟨lk, d1⟩ := ret_does (sym := sym) (u := u (0 + 1 + m + 1)) (s := ⟨y.reg, y.mem, _⟩) q2 rfl
  obtain ⟨_, d2⟩ := ret_does (sym := b) (u := u (0 + 1 + m + 1)) (s := ⟨y.reg, y.mem, _⟩) q2 rfl
  obtain ⟨k1, _, rfl, g8⟩ := go L g6 d1 (e1 ▸ (oa _ hR p8).symm)
  obtain ⟨k2, _, rfl, g9⟩ := go Lb g7 d2 (e2 ▸ (ob' _ hR).symm)
  have code {a : Sym → W} {n u s t es} (h : run (envOf q a) n u s = some (t, es)) (ne : s.rip ≠ t.rip) : ∃ i < p.code.length, s.rip = a (.code i) := by
    obtain _ | n := n
    · cases h; exact absurd rfl ne
    obtain ⟨_, _, _, x, -⟩ := run_succ h
    obtain ⟨i, _, _, a, b, -⟩ := step_does x; exact ⟨i, len ▸ (List.getElem?_eq_some_iff.1 a).1, b⟩
  have y30 : y.reg (xLoc 30) = sym (.code z.back) := Classical.byContradiction fun ne =>
    let ⟨i, a, b⟩ := code g8 (e1 ▸ ne); let ⟨j, c, d⟩ := code g9 (e2 ▸ ne); ob j c i a (d.symm.trans b)
  obtain _ | k2 := k2; swap
  · obtain ⟨_, _, _, x, -⟩ := run_succ g9
    obtain ⟨i, _, _, a, b, -⟩ := step_does x; exact absurd (y30.symm.trans b) (ob' i (len ▸ (List.getElem?_eq_some_iff.1 a).1))
  cases g9
  have L0 : Loaded (envOf (Z.guarded q) sym) (Z.guarded q) := envOf_loaded (L.less (guarded_length.trans len))
  have L1 : Loaded (envOf q sym) q := envOf_loaded (L.less len)
  have at' {i} (h : i < p.code.length) := at_guarded (Z := Z) (List.getElem?_eq_getElem (len ▸ h : i < q.code.length))
  have ysp : y.reg spLoc = y.reg gS := (po.2 _ f9).trans (sS.symm.trans (po.3 gS fun v m => (f6 _ m).1.2 rfl).symm)
  have c0 := Does.step (u := u 0) L0 ⟨_, _, at' hP, rp, by rw [Plan.guard, sP.1, cond_true, p3]; rfl, guard_step.2 ⟨at_home s30 (sp.trans sS.symm), rfl, rfl⟩⟩
  have c1 := Does.step (u := u (0 + m + 1)) L0 ⟨_, _, at' hA, g3, by rw [Plan.guard, sP.2, cond_true, p4]; rfl, guard_step.2 ⟨at_home y30 ysp, rfl, rfl⟩⟩
  obtain ⟨x1, l1, a1, a2⟩ := does_of q2
  have c2 := Does.step (u := u (0 + 1 + m + 1)) (s := ⟨setAll y.reg [(gF, 1)], y.mem, _⟩) L0 ⟨_, _, at_guarded a1, rfl, by rw [Plan.guard, p7, p8]; exact a2, ret_step⟩
  have c3 := Does.step (u := u (0 + 1 + m + 1)) (s := ⟨y.reg, y.mem, _⟩) L1 ⟨_, _, a1, rfl, a2, ret_step⟩
  have two {env : Env} {u y y1 y2 e1 e2} (a : step env (u 0) y = some (y1, e1)) (b : step env (u 1) y1 = some (y2, e2)) : run env 2 u y = some (y2, [e1, e2]) := by simp only [run, a, b]
  have one {env : Env} {u y y1 e1} (a : step env (u 0) y = some (y1, e1)) : run env 1 u y = some (y1, [e1]) := by simp only [run, a]
  have w0 := run_join (one c0) (run_join g1 (two (u := fun j => u (j + m + 1)) c1 c2))
  have w1 := run_join (one ((idle_does q0 rp).step L1)) (run_join g2 (two (u := fun j => u (j + m + 1)) ((idle_does q1 g3).step L1) c3))
  have ev : _ = (T1 β []).take _ := run_take w1 r1 (by omega)
  dsimp only
  rw [show (T2 β []).length = 2 + m + 1 from (run_length r2).trans (by omega), ← ev]
  have lk : l1.map (E.eval sym (sym (.code (z.aut + 1 + 1))) (setAll y.reg [(gF, 1)]) fun _ => 0) = l1.map (E.eval sym (sym (.code (z.aut + 1 + 1))) y.reg fun _ => 0) :=
    List.map_congr_left fun e m => eval_clean ⟨fun _ _ => rfl, fun _ => rfl⟩ (fun _ => rfl) (fun l h => if_neg (by simpa using h)) e _ (does_leaks q2 a1 a2 e m)
  dsimp only [envOf] at w0 ⊢
  rw [lk] at w0
  refine ⟨_, ⟨setAll y.reg [(gF, 1)], y.mem, y.reg (xLoc 30)⟩, w0, ⟨y30, List.forall_mem_cons.2 ⟨rfl, fun e m => ?_⟩, fun l n => ?_, fun a => (po.4 a).imp_right fun ⟨r, a, b, o, c, d, v, m⟩ => ⟨r, a, b, o, c, d, v, .tail _ m⟩⟩,
    fun e m => sf e (List.mem_of_mem_take (ev ▸ m))⟩
  · have := place_below (env' := envOf (Z.guarded q) sym) (f6 e m).1.1 (fun i h => (lo i h).symm) (po.2 e m)
    dsimp only at this
    rw [show x'.take k = (List.range k).map ((x.take k).getD · 0) by simp [x']; intro a h; simp [List.getElem?_take, h]] at this
    obtain ⟨l | _, v⟩ := e
    · have n : l ≠ gF := fun z => (f6 _ m).2 (congrArg _ z)
      simpa only [Place.Is, setAll, if_neg n, envOf] using this
    · exact this
  · exact (if_neg fun z : l = gF => n (.c 1) (by rw [z]; exact .head _)).trans (po.3 l fun v m => n v (.tail _ m))

theorem Plan.guarded_sub {H : Nat → Prop} (S : Sub q p H) (len : q.code.length = p.code.length) : Sub (Z.guarded q) (Z.guarded p) fun _ => True := fun i y h => by
  obtain ⟨x, a, rfl⟩ := guarded_at h
  rcases S i x a with z | z
  · cases n : Z.special i
    · exact .inl (by simp only [Plan.guard, n, z, cond_false, Option.map, Option.getD]; cases Z.backs i <;> exact z)
    · exact .inr ⟨by rw [at_guarded (List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 a).1))]; simp only [Plan.guard, n, cond_true], trivial⟩
  · exact .inr ⟨at_guarded z.1, trivial⟩
theorem valid_up {H : Nat → Prop} (L : Inj p sym) (S : Sub q p H) (d : q.data = p.data) (h : Valid (envOf q sym) q c f P) : Valid (envOf p sym) p c f P := by
  obtain ⟨T, h⟩ := h
  have a : c.all q = c.all p := by simp only [Contract.all, d]
  refine ⟨T, fun β x s u l pre k => ?_⟩
  obtain ⟨n, t, r, po, sf⟩ := h β x s u ⟨d ▸ l.1, a ▸ l.2, l.3, a ▸ l.4⟩ ⟨pre.1, by have := pre.2; unfold DataIn at *; rwa [d], a ▸ fun e m => place_bare.1 (place_bare.2 (pre.3 e m))⟩ k
  exact ⟨n, t, (sub_run L S r).1, ⟨is_bare.1 (is_bare.2 po.1), a ▸ fun e m => place_bare.1 (place_bare.2 (po.2 e m)), po.3, po.4⟩, a ▸ sf⟩

end Compose.Arm
