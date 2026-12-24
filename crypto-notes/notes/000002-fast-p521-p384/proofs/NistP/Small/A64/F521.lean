import NistP.Small.A64.Links521
import NistP.Small.A64.Zeros
/-! # The field units of fastp_run_neon521 mean their lanes -/
namespace NistP.Small.A64
variable [Routines]
open Isa NistP.Arith NistP.SmallBase.Trace Neon
variable {F : Calls} {R : P521.S}

macro "steps521 " s:ident : tactic => `(tactic| (have t := @$s (ZMod params521.p) _; simp only [exists_eq_left] at t; intros; rw [t]; try simp [Expr.value]))

macro "makes " s:ident : term => `(makes_mixed (sides ($(Lean.mkIdent (s.getId ++ `refines)) F) (by decide +kernel)) (by decide +kernel) fun _ => List.length_map ..)

theorem twice521 (h : Gives F setup521.table) : Means neon521 (ideal P521 R) (F.fn (baseOf "twice")) 36 (lanes521 "twice") :=
  means_of (h _ (chained 9 field521.parts) (by decide +kernel)) <| twice_neon (G := field521) (by decide +kernel) (parts_length h (by decide +kernel))
    ⟨funext (h (baseOf "part0" + 0) g521.part0 (by decide +kernel)) ▸ makes part0, by by_steps params521.p part0.steps⟩
    ⟨funext (h (baseOf "part0" + 1) g521.part1 (by decide +kernel)) ▸ makes part1, by by_steps params521.p part1.steps⟩
    ⟨funext (h (baseOf "part0" + 2) g521.part2 (by decide +kernel)) ▸ makes part2, by by_steps params521.p part2.steps⟩
    ⟨funext (h (baseOf "part0" + 3) g521.part3 (by decide +kernel)) ▸ makes part3, by by_steps params521.p part3.steps⟩
    ⟨funext (h (baseOf "part0" + 4) g521.part4 (by decide +kernel)) ▸ makes part4, by by_steps params521.p part4.steps⟩
    ⟨funext (h (baseOf "part0" + 5) g521.part5 (by decide +kernel)) ▸ makes part5, by by_steps params521.p part5.steps⟩
    ⟨funext (h (baseOf "part0" + 6) g521.part6 (by decide +kernel)) ▸ makes part6, by by_steps params521.p part6.steps⟩
    ⟨funext (h (baseOf "part0" + 7) g521.part7 (by decide +kernel)) ▸ makes part7, by by_steps params521.p part7.steps⟩

/-- STATUS: the products, sums, SET, GET, the negation and the parts of TWICE mean their lanes, for any meaning of the functions that agrees with the code, given that reduceP reduces modulo p. -/
theorem units521 (h : Gives F setup521.table)
    (red : ∀ y, (F.fn (baseOf "reduceP") y).length = 9 ∧ (y.length = 9 → number y < 2 * params521.p → number (F.fn (baseOf "reduceP") y) = number y % params521.p)) :
    ∀ s ∈ ["mul", "mulw", "sqr", "sqrw", "plus", "minus", "neg", "set", "wide", "narrow", "twice", "get"], Means neon521 (ideal P521 R) (F.fn (baseOf s)) (if s = "twice" then 36 else 9) (lanes521 s) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨mul_means h, mulw_means h,
    means_of (h _ g521.sqr rfl) fun _ => (unary29 (sides (sqr.refines F) (by decide +kernel)) (by steps521 sqr.steps) 1 8).neon,
    means_of (h _ g521.sqrw rfl) fun _ => (unary29 (sides (sqrw.refines F) (by decide +kernel)) (by steps521 sqrw.steps) 1 8).neon,
    means_of (h _ g521.plus rfl) fun _ => (binary29 (sides (plus.refines F) (by decide +kernel)) (by steps521 plus.steps) 1 1 8).neon,
    means_of (h _ g521.minus rfl) fun _ => ⟨(binary29 (sides (minus.refines F) (by decide +kernel)) (by steps521 minus.steps) 1 1 8).neon,
      (second29 (sides (minus.refines F) (by decide +kernel)) (by steps521 minus.steps) 1 8).neon⟩,
    means_of (h _ g521.neg rfl) fun _ => (unary29 (sides (neg.refines F) (by decide +kernel)) (by steps521 neg.steps) 1 1).neon,
    means_of (h _ g521.set rfl) fun _ => ⟨(set29 (I := set.inp) (sides (identity (set.refines F) rfl (by steps521 set.steps)) (by decide +kernel)) (by decide +kernel) 8).neon, set_zero rfl (by kernel_rfl) (zero521 5 (by decide))⟩,
    means_of (h _ g521.wide rfl) fun x => (makes wide).lane (by steps521 wide.steps) (eval_first g521.wide x).symm,
    means_of (h _ g521.narrow rfl) fun x => (makes narrow).lane (by steps521 narrow.steps) (eval_first g521.narrow x).symm,
    twice521 h, means_of (fun _ => rfl) fun x => ?_⟩
  have j := h (baseOf "join") g521.join rfl
  have lj (x) : (g521.join.eval F x).length = 9 := List.length_map ..
  have e := (h (baseOf "get") (joined 9) (by decide +kernel) x).trans (twice (n := 9) (fun y => j y ▸ lj y) (fun y => (red y).1) x)
  rw [j, show (List.range 9) = List.range g521.join.nIn from rfl, eval_first] at e
  exact (get29 (O := join.out) (sides (identity (join.refines F) rfl (by steps521 join.steps)) (by decide +kernel)) (by decide +kernel) lj (e ▸ (red _).1)
    (fun b => e ▸ (red _).2 (lj x) b) 1).neon

end NistP.Small.A64
