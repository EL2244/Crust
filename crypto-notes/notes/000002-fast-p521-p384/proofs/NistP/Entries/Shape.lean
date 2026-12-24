import NistP.Entries.Provides
import Isa.AbiInfer
import Isa.Sym.ValidLemmas
/-!
# Routines that take words in registers, write parts of their buffers, or leave zeros on the stack
-/
namespace NistP.Entries
open Isa Isa.Core Isa.X86 Isa.Sym

structure Shape where
  args : List (Option Isa.Arg)      -- a buffer, or a word in its register
  results : List (Nat × Nat × Nat)      -- argument, first word, number of words
  stack : Nat
  low : Nat                             -- the lowest address of the stack modulo 64
  zeros : Nat × Nat := (0, 0)           -- words of the stack: below the first they are not written, from there up to the second they are zero afterwards

def Shape.inputs (s : Shape) (d : Nat) : List Place :=
  s.args.zipIdx.flatMap fun
    | (none, i) => [.reg (argReg i)]
    | (some a, i) => if a.out then [] else (List.range ((a.size + 7) / 8)).map (.cell (d + 1 + i))

def Shape.outputs (s : Shape) (d : Nat) : List Place :=
  s.results.flatMap fun r => (List.range' r.2.1 r.2.2).map (.cell (d + 1 + r.1))

/-- The call under the System V convention.  The inputs are the words of the arguments, the return address and the six registers that come back. -/
def Shape.contract (s : Shape) (p : Program) (name : String) : Contract :=
  let d := p.data.length
  let e := (p.labels.lookup name).getD 0
  let k := (s.inputs d).length
  let buffers := s.args.zipIdx.filterMap fun a => a.1.map (·, a.2)
  let back := [3, 5, 12, 13, 14, 15].zipIdx.map fun l => (Place.reg l.1, Val.inp (k + 1 + l.2))
  let same := calleeSaved ++ untouched p e
  { entry := e
    regions := ⟨d, 0, s.stack, true⟩ :: ⟨d, s.stack, s.stack + 8, false⟩ :: buffers.map fun a => ⟨d + 1 + a.2, 0, a.1.size, a.1.out⟩
    aligns := [(d, 64, s.low)]
    pre := (.reg 4, .ptr d (.ofNat 64 s.stack)) :: buffers.map (fun a => (.reg (argReg a.2), .ptr (d + 1 + a.2) 0)) ++
      (expectedMx p e).toList.map (fun v => (.reg Loc.mxcsr, .c v)) ++
      (s.inputs d ++ [Place.cell d (s.stack / 8)]).zipIdx.map (fun i => (i.1, .inp i.2)) ++ back
    post := (s.outputs d).zipIdx.map (fun o => (o.1, .out o.2)) ++ (.reg 4, .ptr d (.ofNat 64 (s.stack + 8))) :: back ++
      ((List.range Loc.count).filter fun l => !same.contains l && l != 4).map (fun l => (.reg l, .any)) ++
      (buffers.flatMap fun a => if a.1.out then (List.range ((a.1.size + 7) / 8)).map (Place.cell (d + 1 + a.2)) else []).filterMap
        (fun c => if (s.outputs d).contains c then none else some (c, .any)) ++
      (List.range' s.zeros.1 (s.stack / 8 - s.zeros.1)).map fun j => (.cell d j, if j < s.zeros.2 then .c 0 else .any)
    exit := .inp k
    pub := [] }

/-- The job `j` in the regions and with the inputs and results of the shape. -/
def Shape.job (s : Shape) (p : Program) (name : String) (j : Job) : Job :=
  let c := s.contract p name
  { j with entry := c.entry, regions := c.regions, aligns := c.aligns, pre := c.pre, nArg := (s.inputs p.data.length).length,
           pub := [], outs := s.outputs p.data.length }

def fixed : Val → Bool
  | .c _ | .ptr .. | .code _ | .inp _ => true
  | _ => false

/-- `post` follows from the postcondition of `c`; registers that hold what they held may be named or left out. -/
def restates (c : Contract) (post : List (Place × Val)) : Bool :=
  let still (e : Place × Val) := (e.1 matches .reg _) && fixed e.2 && c.pre.contains e
  post.all (fun e => e.2 == .any || c.post.contains e || still e && c.post.all (·.1 != e.1)) &&
    c.post.all fun e => post.any (·.1 == e.1) || still e

theorem fixed_is {env β x y y' v w w'} (h : fixed v = true) (a : Val.Is env β x y v w) (b : Val.Is env β x y' v w') : w = w' := by
  cases v <;> first | exact a.trans b.symm | cases h

theorem Valid.restate {env p c f P} {post : List (Place × Val)} (h : Valid env p c f P) (hc : restates c post = true) :
    Valid env p { c with post := post } f P := by
  obtain ⟨T, hT⟩ := h
  simp only [restates, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem, bne_iff_ne] at hc
  refine ⟨T, fun β x s u L pre px => ?_⟩
  obtain ⟨n, s', a1, a2, a3⟩ := hT β x s u ⟨L.data, L.nowrap, L.align, L.sep⟩ ⟨pre.rip, pre.data, pre.places⟩ px
  refine ⟨n, s', a1, ⟨a2.rip, fun e he => ?_, fun l hl => ?_, fun a => ?_⟩, a3⟩
  · obtain ⟨pl, v⟩ := e
    rcases hc.1 _ he with (h1 | h1) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · cases h1
      cases pl with
      | reg l => trivial
      | cell b k =>
        obtain ⟨w, hw⟩ := cellIs_exists β (c.all p) s'.mem b k
        exact ⟨w, trivial, hw⟩
    · exact a2.places _ h1
    · cases pl with
      | cell b k => cases h1
      | reg l =>
        have a : Val.Is env β x [] v (s.reg l) := pre.places _ h3
        show Val.Is env β x (f x) v (s'.reg l)
        rw [a2.regs l fun v' hv => h4 _ hv rfl]
        cases v <;> first | exact a | cases h2
  · by_cases m : ∃ v, (Place.reg l, v) ∈ c.post
    · obtain ⟨v, hv⟩ := m
      rcases hc.2 _ hv with ⟨⟨q, v'⟩, h1, h2⟩ | ⟨⟨-, h2⟩, h3⟩
      · cases h2; exact absurd h1 (hl v')
      · exact fixed_is h2 (a2.places _ hv) (pre.places _ h3)
    · exact a2.regs l fun v hv => m ⟨v, hv⟩
  · rcases a2.mem a with h1 | ⟨r, hr, hw, o, hh, ea, v, hv⟩
    · exact Or.inl h1
    · rcases hc.2 _ hv with ⟨⟨q, v'⟩, h1, h2⟩ | ⟨⟨h1, -⟩, -⟩
      · cases h2; exact Or.inr ⟨r, hr, hw, o, hh, ea, v', h1⟩
      · cases h1

/-- The program meets each of the contracts, for one function of the first `k` inputs with the property `Q`; no input is public. -/
def Shaped (p : Program) (cs : List Contract) (k : Nat) (Q : (List W → List W) → Prop) : Prop :=
  ∃ f, Q f ∧ ∀ env, Loaded env p → ∀ c ∈ cs, Valid env p c (fun x => f (x.take k)) fun _ => True

theorem Provides.of_shaped {p P cs k Q} {L : Reloc} {u : Use} (h : Shaped p cs k Q)
    (hc : (L.ok p P && u.nArg == k && cs.any fun c => u.c == { L.contract c with post := u.c.post } && restates (L.contract c) u.c.post) = true) :
    Provides P u Q := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
  obtain ⟨⟨ok, rfl⟩, c, m, e, r⟩ := hc
  obtain ⟨f, q, v⟩ := h
  refine ⟨f, q, fun env hl F eq => ?_⟩
  have := Valid.restate (Reloc.valid hl ok (v _ (Reloc.loaded hl ok) c m)) r
  rw [← e, ← eq] at this
  exact this.mono (fun _ _ => trivial) fun _ _ => rfl

/-- The contracts that the executor finds for the job at the four positions of the stack. -/
def Shape.found (s : Shape) (p : Program) (name : String) (j : Job) (g : Fn) : List Contract :=
  [0, 16, 32, 48].filterMap fun r => (check p ({ s with low := (r + (72 - s.stack % 16)) % 64 }.job p name j)).bind fun c =>
    if c.2 = g then some c.1 else none

theorem Shaped.of_found {p name j g Q} {s : Shape} {F : Calls} (q : Q (g.eval F)) (total : ∀ x, g.Pre F x)
    (uses : ∀ env, Loaded env p → ∀ u ∈ j.uses, u.Valid env p F) : Shaped p (s.found p name j g) g.nIn Q := by
  refine ⟨_, q, fun env hl c m => ?_⟩
  obtain ⟨r, -, e⟩ := List.mem_filterMap.1 m
  obtain ⟨⟨c', g'⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  split at e2
  · rename_i e3
    cases e2; cases e3
    refine (check_sound hl e1 (uses env hl)).mono (fun x _ => total x) fun x _ => ?_
    rw [← eval_range, ← eval_range F _ x]
    exact congrArg _ (List.map_congr_left fun i hi => by simp [List.getD, List.getElem?_take, List.mem_range.1 hi])
  · cases e2

open Lean Elab Command Meta in
/-- `provides_given T := h for prog, N.A.use` defines `T : Provides prog N.A.use Q` from `h : Shaped small .. Q`. -/
elab "provides_given " t:ident " := " h:ident " for " prog:ident ", " u:ident : command => do
  let L ← liftTermElabM do
    let ty ← inferType (← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload h))
    let some small := ty.getAppArgs[0]?.bind (·.constName?) | throwError "not a Shaped"
    ofExcept (findReloc (← evalProgram small) (← evalProgram (← realizeGlobalConstNoOverload prog)))
  let rel := (← getCurrNamespace) ++ t.getId ++ `reloc
  liftCoreM (Isa.Core.addDef rel (mkConst ``Reloc) (toExpr L))
  elabCommand (← `(command| def $t:ident := Provides.of_shaped (P := $prog) (u := $u)
    (L := $(mkIdent (`_root_ ++ rel))) $h (by cert_decide)))

end NistP.Entries
