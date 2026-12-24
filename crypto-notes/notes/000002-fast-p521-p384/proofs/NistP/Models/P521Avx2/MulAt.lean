import NistP.Models.Link.ReplaySound
import NistP.Models.P521Avx2.MulStages
import NistP.Models.Specs.OddMultiplesTwoTablesScaled
/-! # P-521 in lanes of AVX2: `[k]P` from Jacobian coordinates.  The tables are over a denominator that has Z as a factor. -/
namespace NistP.Models.P521Avx2
open NistP.Link NistP.Sched

def mulFirstAt : List Act := ActM.build 4 do
  let t ← use (rules.length + 14) [.var 1, .var 2, .var 3] 67
  let _ ← use No.store67 (.const 100 :: t.set 64 (.mul (at' t 64) (.var 3)))

def mulJobAt (code : Code) (last : List Act) : Job where
  nIn := 4
  init := { rep := Id.jac, pt := [(1, 0)], args := [.var 1, .var 2, .var 3] } :: code.init
  first := mulFirstAt
  last := last
  rep := Id.jac

def pickCodeAt (s : Nat) (steps : List Arith.Net.FStep) (res : List Arith.Net.Lin) (progs : List (Nat × Slp)) (flip even : Bool) : Code :=
  let c := pickCode s steps res progs flip even
  { c with extra := c.extra ++ [Specs.odd_multiples_two_tables_scaled.rule] }

def pickCheckAt (code : Code) (flip even : Bool) : Bool :=
  let lo := 2 ^ 519 + even.toNat
  (mulJobAt code (pickLast flip even)).passes (code.cfg [lowTable, highTable]) (code.script mulPrepared mulPrepare) code.steps code.res
    lo (2 ^ 520 - 1) [⟨lo, 2 ^ 520 - 1, 519⟩] (sgn flip * 2) (sgn flip * ((!even).toNat - 2 ^ 520)) []

theorem pickCheckAt_sound (code : Code) {k : Nat} (h0 : 1 ≤ k) (hk : k < P521.n)
    (h : pickCheckAt code (makeShort 520 P521.n k).2 ((makeShort 520 P521.n k).1 % 2 == 0) = true)
    {P : P521.Point} {more : List (Entry P521)} {R : Rel} (hc : code.Sound P more (signs k) R)
    {v : Nat → P521.F} (hv : ∀ f ∈ code.steps, f.Holds R v) (hP : Rep.jac P (v 1) (v 2) (v 3))
    (init : ∀ f ∈ code.init, f.Holds (interp (entries P ++ more)) (signs k) [P] [v 0, v 1, v 2, v 3]) :
    uncurry 3 (Rep.jac (k • P)) (code.res.map (·.eval v)) := by
  obtain ⟨a, b, c⟩ := makeShort_spec (t := 520) (n := P521.n) (by decide +kernel) hk
  have hs : signs k = (makeShort 520 P521.n k).1 / 2 + 2 ^ 519 := rfl
  generalize makeShort 520 P521.n k = K at *
  have e : (2 : ℕ) ^ 520 = 2 * 2 ^ 519 := pow_succ' 2 519
  have nz : P ≠ 0 := by obtain ⟨_, _, q, _⟩ := hP; exact q.ne_zero
  have := Job.passes_sound (sc := code.script mulPrepared mulPrepare) h (code.laws P more _) (hc.cfg _) hv (P521.addOrderOf_eq nz) nz
    (fun f hf => (List.mem_cons.1 hf).elim (fun e => by
      subst e
      show Rep.jac (Lin.eval [P] [(1, 0)]) (v 1) (v 2) (v 3)
      simpa [Lin.eval] using hP) (init f))
    (by rw [hs]; cases hb : K.1 % 2 == 0 <;> simp at hb ⊢; omega) (by omega) List.not_mem_nil
  have e2 : sgn K.2 * 2 * (signs k : ℤ) + sgn K.2 * (((!(K.1 % 2 == 0)).toNat : ℤ) - 2 ^ 520) = sgn K.2 * K.1 := by
    have : 2 * (signs k : ℤ) + (((!(K.1 % 2 == 0)).toNat : ℤ) - 2 ^ 520) = K.1 := by
      rw [hs, show (2 : ℤ) ^ 520 = 2 * ((2 ^ 519 : ℕ) : ℤ) by exact_mod_cast e]
      generalize (2 : ℕ) ^ 519 = t
      cases hb : K.1 % 2 == 0 <;> simp at hb ⊢ <;> omega
    rw [← this]; ring
  rwa [e2, (Curve.zsmul_eq_zsmul_iff nz _ k).2 (Int.modEq_iff_dvd.2 c).symm, natCast_zsmul] at this

/-- A rule needs its relation only for arguments of the right number. -/
theorem soundOn {I : Interp P521.Point P521.F} {x sp R S} (h : Link.Spec.Sound I x sp R) (i : ∀ a b, a.length = sp.nArg → S a b → R a b) : Link.Spec.Sound I x sp S :=
  fun a g b P y h1 h2 h3 h4 h5 h6 => h a g b P y h1 h2 h3 h4 h5 (i a b h1 h6)

/-- STATUS: P-521, avx2, variable base, as `mul_rel`, for a point in Jacobian coordinates. -/
theorem mulAt_rel {s steps res progs} (h : ∀ f e, pickCheckAt (pickCodeAt s steps res progs f e) f e = true) {R : Rel}
    (hp : ∀ e ∈ progs, ∀ a b, R e.1 a b → e.2.eval a = b) {k : Nat} (h0 : 1 ≤ k) (hk : k < P521.n)
    (hd : ∀ b, R 0 [(k : P521.F)] b → b = (digits k).map Nat.cast) (hs : ∀ a b, a.length = 33 → R s a b → PickRel a b)
    {P : P521.Point} {x y z : P521.F} (hP : Rep.jac P x y z) {b : List P521.F}
    (hR : Arith.Net.Rel R steps res [(k : P521.F), x, y, z] b) : ∃ X Y Z, b = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  obtain ⟨v, hv0, hv, rfl⟩ := hR
  obtain ⟨e0, e1, e2, e3⟩ : (k : P521.F) = v 0 ∧ x = v 1 ∧ y = v 2 ∧ z = v 3 := by simpa [List.range_succ] using hv0
  refine three_of_uncurry <| pickCheckAt_sound _ h0 hk (h _ _) (more := [scalar k, E.num _, E.pickAt _])
    ⟨hp, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨fun r hr => ?_, List.forall_iff_forall_mem.1
      ⟨digitsSpec_sound hd, soundOn (pickStage_sound (t := 5) (by omega) rfl rfl) hs⟩⟩,
      List.forall_mem_singleton.2 (Specs.odd_multiples_two_tables_scaled.sound P521 _ _)⟩⟩ hv (e1 ▸ e2 ▸ e3 ▸ hP) fun f hf => ?_
  · simp only [pointRules, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨t, -, c, -, d, -, rfl⟩ := hr
    exact rawPoint_sound
  · obtain rfl := List.mem_singleton.1 hf
    show [v 0] = [(k : P521.F)]
    rw [e0]

end NistP.Models.P521Avx2
