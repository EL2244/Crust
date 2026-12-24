import NistP.Models.Link.Picks
import NistP.Models.Link.Build
import NistP.Models.Link.Odd
import NistP.Models.Link.Laws
import NistP.Models.Specs.DblUvfFrame
import NistP.Models.Specs.MaddUvfFrame
import NistP.Models.Specs.JacNJacUVF
import NistP.Models.Specs.JacNNeg
import NistP.Models.Specs.JacNJac
import NistP.Spec.P521
/-!
# P-521, IFMA on 256-bit registers: what the two cores share

The stages: one that gives the indices of all secret choices, choices by such an index, and programs.
-/
namespace NistP.Models.P521Ifma256
open NistP.Sched NistP.Link NistP.Arith.Net

/-- The numbers of the stages.  `index` lists the bits of which each index is made; `progs` the stages that run a program;
`start` those that make the state of the chain from an affine point; `chain` those that work on the state, with the
number of doublings and whether an addition follows. -/
structure Stages where
  digits : Nat
  pick : Nat
  start : List Nat
  index : List (List Sel)
  progs : List (Nat × Slp)
  chain : List (Nat × Nat × Bool)
  deriving Repr, Inhabited

/-- The relations of the stages, where `X k` is the number whose bits are read if the argument of the stage of
indices is `k`. -/
structure Stages.Meet (S : Stages) (X : Nat → Nat) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  digits : ∀ a b, R S.digits a b →
    b = S.index.map fun l => ((binary (l.map (Sel.eval (X (a.headD 0).val))) : Nat) : P521.F)
  pick : ∀ a b, R S.pick a b → PickRel a b
  progs : ∀ e ∈ S.progs, ∀ a b, R e.1 a b → e.2.eval a = b

/-- Stage 0 gives the indices, stage `i + 1` runs program `i`, whose role is told by its shape: six results from
three inputs start the chain; from five, six or eight inputs they are an addition, a doubling or both. -/
def stagesOf (pick : Nat) (index : List (List Sel)) (progs : List Slp) : Stages :=
  let l := progs.zipIdx.map fun e => (e.2 + 1, e.1)
  { digits := 0, pick := pick, index := index, progs := l
    start := (l.filter fun e => e.2.nIn == 3 && e.2.outs.length == 6).map (·.1)
    chain := l.filterMap fun e => if e.2.outs.length ≠ 6 then none else
      match e.2.nIn with
      | 5 => some (e.1, 0, true)
      | 6 => some (e.1, 1, false)
      | 8 => some (e.1, 1, true)
      | _ => none }

/-- The relations in the form in which the machine-level proof states them; a choice reads the 64 bits of its index from
bit 0 on. -/
theorem meet_of {pick : Nat} {index : List (List Sel)} {progs : List Slp} {X : Nat → Nat}
    {R : Nat → List P521.F → List P521.F → Prop} (num : Nat → List Sel → Nat) (h0 : ∀ x, num x [] = 0)
    (h1 : ∀ x s r, num x (s :: r) = (s.eval x).toNat + 2 * num x r)
    (hd : ∀ a b, R 0 a b → b = index.map fun l => (num (X (a.getD 0 0).val) l : P521.F))
    (hp : ∀ a b, R pick a b → b = [a.tail.getD (((a.headD 0).val >>> 0) % 2 ^ 64) 0])
    (hr : ∀ i < progs.length, ∀ a b, R (i + 1) a b → b = (progs.getD i default).eval a) :
    (stagesOf pick index progs).Meet X R where
  digits a b h := by
    have e : ∀ x l, num x l = binary (l.map (Sel.eval x)) := fun x l => by
      induction l with
      | nil => exact h0 x
      | cons s r ih => rw [h1, ih]; rfl
    rw [hd a b h]
    cases a <;> simp only [e] <;> rfl
  pick a b h i _ hi ha := by
    have : i < P521.p := hi.trans (by decide +kernel)
    rw [hp a b h, ha, ZMod.val_natCast_of_lt this, Nat.shiftRight_zero, Nat.mod_eq_of_lt hi]; rfl
  progs e he a b h := by
    obtain ⟨⟨p, i⟩, hm, rfl⟩ := List.mem_map.1 he
    have hi : progs[i]? = some p := List.mem_zipIdx_iff_getElem?.1 hm
    rw [hr i (List.getElem?_eq_some_iff.1 hi).1 a b h, List.getD_eq_getElem?_getD, hi]; rfl

/-- The element is the scalar. -/
def E.scalar (k : Nat) : Entry P521 := { id := 10, pred := fun _ _ a => (a.headD 0).val = k }

/-- The rule of the stage of indices; `f` names the bits of `X k` as bits of the recoded scalar. -/
def digitSpec (S : Stages) (f : Sel → Sel) : Spec where
  nArg := 1
  nOut := S.index.length
  abs := true
  pre := [{ rep := 10, args := [.var 0] }]
  post := S.index.zipIdx.map fun e => { rep := 3, bits := e.1.map f, args := [.var (1 + e.2), .const 1] }

theorem digitSpec_sound {S : Stages} {X R} (h : S.Meet X R) {f : Sel → Sel} {k x : Nat} {I : Interp P521.Point P521.F}
    (hf : ∀ l ∈ S.index, ∀ s ∈ l, (f s).eval x = s.eval (X k)) (hs : Has I (E.scalar k) := by rfl)
    (hn : Has I (E.num P521) := by rfl) : (digitSpec S f).Sound I x (R S.digits) := by
  intro a g b P y ha hg hb _ hy hR hpre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 ha
  have hk : u.val = k := hs.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  refine ⟨[], rfl, fun p hp => ?_⟩
  obtain ⟨⟨l, i⟩, he, rfl⟩ := List.mem_map.1 hp
  have hi : S.index[i]? = some l := List.mem_zipIdx_iff_getElem?.1 he
  refine hn.intro rfl rfl ?_
  show Expr.eval _ (.var (1 + i)) = ((1 : ℤ) : P521.F) * (binary ((l.map f).map (Sel.eval y)) : P521.F)
  have e : (l.map f).map (Sel.eval y) = l.map (Sel.eval (X k)) := by
    rw [List.map_map]; exact List.map_congr_left (hf l (List.mem_of_getElem? hi))
  rw [e, eval_var, h.digits _ _ hR, Nat.add_comm]
  simp [List.getD_eq_getElem?_getD, hi, hk]

/-- A rule without conclusion, by which a program with `n` results is run on values that the premises find. -/
def values (sp : Spec) (n : Nat) : Spec := { sp with nOut := n, nH := 0, forbid := [], post := [] }

theorem values_sound {I : Interp P521.Point P521.F} {x n : Nat} {sp : Spec} {R} : (values sp n).Sound I x R :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨[], rfl, fun _ h => by cases h⟩

theorem jac_of_pred {Q : P521.Point} : ∀ {l : List P521.F}, (E.jac P521).pred [] Q l →
    Rep.jac Q (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)
  | [_, _, _], h => h
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => h.elim

def lem (sp : Spec) : Rule := .virt noProg sp

def linE (l : Arith.Net.Lin) : Expr := l.terms.foldr (fun e r => .add (.smul e.2 (.var e.1)) r) (.const l.c)

def locals (l : List Nat) : List (Option Expr) := l.map fun i => some (.var i)

/-- After the program of a chain has been inlined: `n` doublings (rule `d`) and, if asked, the addition (rule `a`) of the
point that follows the state among the arguments. -/
def chainActs (d a : Nat) (f : FStep) (p : Slp) (n : Nat) (add : Bool) : List Act :=
  let k := f.args.length + f.n + p.nIn + p.lines.length
  let st := fun (i : Nat) => if i = 0 then 0 else k + 6 * (i - 1)
  (List.range n).map (fun i => .use { rule := d, vars := locals (List.range' (st i) 6) }) ++
    if add then [.use { rule := a, vars := locals (List.range' (st n) 3 ++ [f.args.length - 2, f.args.length - 1]) }]
    else []

end NistP.Models.P521Ifma256
