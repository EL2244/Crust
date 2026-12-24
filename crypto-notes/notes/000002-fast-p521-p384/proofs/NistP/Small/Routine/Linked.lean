import NistP.Small.Routine.Glue
import Mathlib.Data.Nat.ModEq
import Isa.LayerSound
import Isa.RelocFind
import NistP.Cores.Common.Scaled
/-! # From the theorem on a routine to the premise of its handler -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Shell

/-- The routine's program q lies in p, and its contract there says at least what the use u says. -/
def linked (q p : Program) (g : Sig) (at' : Reloc) (u : Sym.Use) : Bool :=
  let c := at'.contract (g.contract q.data.length false)
  at'.ok q p && g.onWords && u.nArg == (g.places q.data.length false).length && u.f == 0 && c.coarser u.c.post && { c with post := u.c.post } == u.c

/-- Where q lies in p, with the traps before its first label (a search) -/
def placing (q p : Program) : Reloc :=
  let (n, i) := (q.labels.filter (!·.1.contains ':')).foldl (fun a b => if b.2 < a.2 then b else a) ("", q.code.length)
  (findReloc { q with labels := ("", 0) :: q.labels } { p with labels := ("", (p.labels.lookup n).getD i - i) :: p.labels }).toOption.getD default

theorem linked_use {q p name g Q at' u env} (h : Layer q name g false Q) (k : linked q p g at' u) (hl : Loaded env p) : ∃ f, Q f ∧ ∀ F : Calls, F.fn 0 = f → u.Valid env p F := by
  simp only [linked, Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, z⟩, d⟩, e⟩ := k
  obtain ⟨f, hf, v⟩ := h.use (c := at'.contract (g.contract q.data.length false)) (k := u.nArg) a (by simp [b, c])
  refine ⟨f, hf, fun F t => ?_⟩
  have := (v env hl F 0 u.nOut t).weaken d
  rw [e] at this
  unfold Sym.Use.Valid; rw [z]; exact this

namespace Routine
variable {C : Curve} {L : Limbs C} {r : Routine} {q p name g Q at' env}
theorem provided (h : Layer q name g false Q) (k : linked q p g at' (r.use p)) (hl : Loaded env p) (m : ∀ f, Q f → r.Multiplies L f) : r.Provided L env p :=
  let ⟨f, a, b⟩ := linked_use h k hl; ⟨f, m f a, b⟩

theorem hom521 (s : r.w = 9 ∧ r.point = false ∧ r.form = .hom) (f) (h : P521.CoreBaseHom f) : r.Multiplies limbs521 f := fun x P a b e => by
  rw [if_neg (by simp [s.2.1])] at e; subst e
  have := h x b ((Curve.natCast_S_ne_zero_iff b).2 a)
  simp only [part, s, Bool.false_eq_true, if_false, Coords.Of]
  exact ⟨fun j hj => by interval_cases j; exacts [this.1, this.2.1, this.2.2.1], this.2.2.2⟩
theorem hom384 (s : r.w = 6 ∧ r.point = false ∧ r.form = .hom) (f) (h : P384.CoreBaseHom f) : r.Multiplies limbs384 f := fun x P a b e => by
  rw [if_neg (by simp [s.2.1])] at e; subst e
  have := h x b ((Curve.natCast_S_ne_zero_iff b).2 a)
  simp only [part, s, Bool.false_eq_true, if_false, Coords.Of]
  exact ⟨fun j hj => by interval_cases j; exacts [this.1, this.2.1, this.2.2.1], this.2.2.2⟩
theorem scaled521 (s : r.w = 9 ∧ r.point = true ∧ r.form = .jac ∧ r.pub = false) (f) (h : P521.CoreMulScaled f) : r.Multiplies limbs521 f := fun x P a b e => by
  simp only [s, if_true, Bool.false_eq_true, if_false, false_and] at e
  have := h x P b ((Curve.natCast_S_ne_zero_iff b).2 a) (e.1 1 (by simp)) (e.1 2 (by simp)) (e.1 3 (by simp)) e.2
  simp only [part, s, Bool.false_eq_true, if_false, Coords.Of]
  exact ⟨fun j hj => by interval_cases j; exacts [this.1, this.2.1, this.2.2.1], this.2.2.2⟩
theorem jac521 (s : r.w = 9 ∧ r.point = false ∧ r.form = .jac) (f) (h : P521.CoreBaseJac f) : r.Multiplies limbs521 f := fun x P a b e => by
  rw [if_neg (by simp [s.2.1])] at e; subst e
  have := h x b ((Curve.natCast_S_ne_zero_iff b).2 a)
  simp only [part, s, Bool.false_eq_true, if_false, Coords.Of]
  exact ⟨fun j hj => by interval_cases j; exacts [this.1, this.2.1, this.2.2.1], this.2.2.2⟩
theorem scaled384 (s : r.w = 6 ∧ r.point = true ∧ r.form = .jac ∧ r.pub = false) (f) (h : P384.CoreMulScaled f) : r.Multiplies limbs384 f := fun x P a b e => by
  simp only [s, if_true, Bool.false_eq_true, if_false, false_and] at e
  have := h x P b ((Curve.natCast_S_ne_zero_iff b).2 a) (e.1 1 (by simp)) (e.1 2 (by simp)) (e.1 3 (by simp)) e.2
  simp only [part, s, Bool.false_eq_true, if_false, Coords.Of]
  exact ⟨fun j hj => by interval_cases j; exacts [this.1, this.2.1, this.2.2.1], this.2.2.2⟩
theorem jac384 (s : r.w = 6 ∧ r.point = false ∧ r.form = .jac) (f) (h : P384.CoreBaseJac f) : r.Multiplies limbs384 f := fun x P a b e => by
  rw [if_neg (by simp [s.2.1])] at e; subst e
  have := h x b ((Curve.natCast_S_ne_zero_iff b).2 a)
  simp only [part, s, Bool.false_eq_true, if_false, Coords.Of]
  exact ⟨fun j hj => by interval_cases j; exacts [this.1, this.2.1, this.2.2.1], this.2.2.2⟩
theorem affine384 (s : r.w = 6 ∧ r.point = true ∧ r.form = .jac ∧ r.pub = true) (f) (h : P384.CoreMulJac f) : r.Multiplies limbs384 f := fun x P a b e => by
  simp only [s, if_true, true_and, Coords.Of, Nat.reduceEqDiff, if_false] at e
  obtain ⟨u, v, af, -, e1, e2⟩ := e.2
  rw [one_pow, mul_one] at e1 e2
  have := h x P b ((Curve.natCast_S_ne_zero_iff b).2 a) ⟨e.1 1 (by simp), e.1 2 (by simp), by rwa [← e1, ← e2] at af⟩
  simp only [part, s, Bool.false_eq_true, if_false, Coords.Of]
  exact ⟨fun j hj => by interval_cases j; exacts [this.1, this.2.1, this.2.2.1], this.2.2.2⟩
/-- From a contract on the routine's own program -/
theorem placed {c n f} {at' : Reloc} (h : ∀ env, Loaded env q → Valid env q c (fun x => f (x.take n)) fun _ => True) (hl : Loaded env p) (m : r.Multiplies L f)
    (k : at'.ok q p && (at'.contract c == (r.use p).c && n == (r.use p).nArg)) : r.Provided L env p :=
  ⟨f, m, fun F t => by
    simp only [Bool.and_eq_true, beq_iff_eq] at k
    have := Reloc.valid hl k.1 (h _ (Reloc.loaded hl k.1))
    rw [k.2.1, k.2.2, ← t] at this
    exact this.mono (fun _ _ => trivial) fun _ _ => rfl⟩
end Routine

end NistP.Small.X86
