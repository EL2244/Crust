import NistP.Cert.Field.Cores521
import NistP.Cert.Field.Cores384
/-! # Cores that take the point in Jacobian coordinates -/
namespace NistP.Cores
open Isa NistP.Arith

/-- The scalar and three canonical coordinates. -/
def scaledIn (p n : Nat) (f : Format) : Side :=
  { words := upTo f.W f.canon ++ upTo (2 * f.W) f.canon ++ upTo (3 * f.W) f.canon
    sums := [(limbs 64 0 f.W, ⟨1, n - 1⟩), (limbs f.radix f.W f.W, ⟨0, p - 1⟩), (limbs f.radix (2 * f.W) f.W, ⟨0, p - 1⟩), (limbs f.radix (3 * f.W) f.W, ⟨0, p - 1⟩)]
    elems := [limbs 64 0 f.W, limbs f.radix f.W f.W, limbs f.radix (2 * f.W) f.W, limbs f.radix (3 * f.W) f.W] }

def CoreScaled (C : Curve) (f : Format) (g : List W → List W) : Prop :=
  Meets C.p (scaledIn C.p C.n f) (looseOut 3 f) g fun a b =>
    ∀ P : C.Point, Rep.jac P (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) → Rep.jac ((a.getD 0 0).val • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0)

end NistP.Cores

namespace NistP.Shell.P521
open Isa NistP.Arith NistP.Cores

def CoreMulScaled (f : Fun) : Prop := ∀ x P, wv (sub x 0 9) < C.n → sc (sub x 0 9) ≠ 0 → Can (sub x 9 9) → Can (sub x 18 9) → Can (sub x 27 9) →
  Rep.jac P (fe (sub x 9 9)) (fe (sub x 18 9)) (fe (sub x 27 9)) → Jac (sub (f x) 0 9) (sub (f x) 9 9) (sub (f x) 18 9) (sc (sub x 0 9) • P)

theorem coreScaled {g : Fun} (h : CoreScaled C fmt521 g) : CoreMulScaled g := by
  intro x P h1 h2 hx hy hz hP
  obtain ⟨a, b⟩ := h x ⟨Side.words_of_upTo [(9, bound (2 ^ 58 - 1) (2 ^ 57 - 1)), (18, bound (2 ^ 58 - 1) (2 ^ 57 - 1)), (27, bound (2 ^ 58 - 1) (2 ^ 57 - 1))]
      (by simpa using ⟨(below_iff x 9 _).1 hx.1, (below_iff x 18 _).1 hy.1, (below_iff x 27 _).1 hz.1⟩) (by decide +kernel),
    (sum_runs [(64, 0, 9, ⟨1, C.n - 1⟩), (58, 9, 9, ⟨0, C.p - 1⟩), (58, 18, 9, ⟨0, C.p - 1⟩), (58, 27, 9, ⟨0, C.p - 1⟩)] (by decide +kernel)).2 (by
      have := pos_of_cast h2
      have := hx.2
      have := hy.2
      have := hz.2
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; unfold wv lv at *; omega),
    nothing, nothing⟩
  rw [Side.res_runs [(64, 0, 9), (58, 9, 9), (58, 18, 9), (58, 27, 9)] (by decide +kernel),
    Side.res_runs [(58, 0, 9), (58, 9, 9), (58, 18, 9)] (by decide +kernel)] at b
  refine ⟨looseOut_cls a _ (by decide +kernel), looseOut_cls a _ (by decide +kernel), looseOut_cls a _ (by decide +kernel), ?_⟩
  have := b P hP
  rwa [List.map, List.getD_cons_zero, scalar_val C h1] at this

end NistP.Shell.P521

namespace NistP.Shell.P384
open Isa NistP.Arith NistP.Cores

def CoreMulScaled (f : Fun) : Prop := ∀ x P, wv (sub x 0 6) < C.n → sc (sub x 0 6) ≠ 0 → Can (sub x 6 6) → Can (sub x 12 6) → Can (sub x 18 6) →
  Rep.jac P (fe (sub x 6 6)) (fe (sub x 12 6)) (fe (sub x 18 6)) → Jac (sub (f x) 0 6) (sub (f x) 6 6) (sub (f x) 12 6) (sc (sub x 0 6) • P)

theorem coreScaled {g : Fun} (h : CoreScaled C fmt384 g) : CoreMulScaled g := by
  intro x P h1 h2 hx hy hz hP
  obtain ⟨-, b⟩ := h x ⟨Side.words_of_upTo [] nothing (by decide +kernel),
    (sum_runs [(64, 0, 6, ⟨1, C.n - 1⟩), (64, 6, 6, ⟨0, C.p - 1⟩), (64, 12, 6, ⟨0, C.p - 1⟩), (64, 18, 6, ⟨0, C.p - 1⟩)] (by decide +kernel)).2 (by
      have := pos_of_cast h2
      have := hx.lt
      have := hy.lt
      have := hz.lt
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; unfold wv lv at *; omega),
    nothing, nothing⟩
  rw [Side.res_runs [(64, 0, 6), (64, 6, 6), (64, 12, 6), (64, 18, 6)] (by decide +kernel),
    Side.res_runs [(64, 0, 6), (64, 6, 6), (64, 12, 6)] (by decide +kernel)] at b
  refine ⟨loose _, loose _, loose _, ?_⟩
  have := b P hP
  rwa [List.map, List.getD_cons_zero, scalar_val C h1] at this

end NistP.Shell.P384
