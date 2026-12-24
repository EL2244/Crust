import Quantum.Proof.IndependentServe
import Quantum.Witness.GroverTop
import Common.Prog
import Common.Oracle
/-! # Polynomials are independent on few points, and the factor 2 is needed -/
noncomputable section
namespace Quantum.Wise
open Classical Common Polynomial
open scoped ENNReal

/-- A map of groups that is onto takes the uniform law to the uniform law. -/
theorem map_unif {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f) :
    (unif A).map f = unif B := by
  have each (b : B) : (unif A).map f b = (unif A).map f 0 := by
    obtain ⟨a, rfl⟩ := hf b
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [← (Equiv.addRight a).tsum_eq]
    refine tsum_congr fun x => if_congr ?_ rfl rfl
    simp [eq_comm]
  ext b
  have one := ((unif A).map f).tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl fun x _ => each x, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm] at one
  rw [each, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left one
theorem polys : Polys := by
  intro F Z _ _ e D he T hT
  let L : (Fin D → F) →+ (T → F) := AddMonoidHom.mk' (fun k z => ∑ i, k i * e z ^ (i : ℕ)) fun k k' => by
    funext z; simp [add_mul, Finset.sum_add_distrib]
  have onto : Function.Surjective L := fun w => by
    have inj : Set.InjOn (fun z : T => e z) (Finset.univ : Finset T) := fun z _ z' _ h => Subtype.ext (he h)
    let p := Lagrange.interpolate Finset.univ (fun z : T => e z) w
    refine ⟨fun i => p.coeff i, funext fun z => ?_⟩
    have pos : 0 < D := (Finset.card_pos.2 ⟨z.1, z.2⟩).trans_le hT
    have deg : p.natDegree < D := by
      by_cases h0 : p = 0
      · simpa [h0] using pos
      · refine (natDegree_lt_iff_degree_lt h0).2 ((Lagrange.degree_interpolate_lt w inj).trans_le ?_)
        simpa using hT
    have := Lagrange.eval_interpolate_at_node w inj (Finset.mem_univ z)
    rw [← this, eval_eq_sum_range' deg, Finset.sum_range]
    rfl
  convert map_unif L onto
  rfl
theorem each_ret {Q β : Type} {R : Q → Type} (n : ℕ) (v : Fin n → β) :
    each n (fun i => (.ret (v i) : Prog Q R β)) = .ret v := by
  induction n with
  | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
  | succ n ih =>
    show (each n fun i => (.ret (v i.succ) : Prog Q R β)).bind (fun u => .ret (Fin.cons (v 0) u : Fin (n + 1) → β)) = _
    rw [ih]; exact congrArg Prog.ret (Fin.cons_self_tail v)
theorem every_ret {Q : Type} {R : Q → Type} {S : Regs} (v : S.X → S.V) : every (fun x => (.ret (v x) : Prog Q R S.V)) = .ret v := by
  rw [every, each_ret]; exact congrArg Prog.ret (funext fun x => by simp)
/-- On a fixed table the tree gives the sum of the two values. -/
theorem sum_fixed (host : (x : Empty) → Unit → PMF (Unit × Unit)) (g : Fin 2 → ZMod 2) :
    lawWith host (fixSide (V := fun _ => ZMod 2) g (sideSum.shadow (Wit.first 2))) () = .pure (g 0 + g 1, ()) := by
  rw [← shadow_fixSide]
  simp only [sideSum, Tree.fixSide, fixSide, Tree.shadow]
  rw [every_ret (S := Wit.one 2) g]
  show (born Wit.signs (shift (S := Wit.one 2) {0} g (Wit.first 2))).bind _ = _
  rw [Wit.born_signs, PMF.pure_bind]
  exact congrArg (fun b => PMF.pure (b, ())) ((by decide : ∀ b : ZMod 2,
    (if (if b = 1 then (1 : Fin 2) else 0) = 1 then (1 : ZMod 2) else 0) = b) _)
theorem leaves_all {Q β : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R β} (h : ∀ b, P b) : Leaves P p := by
  induction p with
  | ret b => exact h b
  | draw p k ih => exact ih
  | ask x k ih => exact ih
/-- The two points as elements of the field with two elements. -/
def code (z : Fin 2) : ZMod 2 := z
theorem two : ∀ b : ZMod 2, b + b = 0 := by decide
theorem needsTwo : NeedsTwo := by
  unfold NeedsTwo
  intro tab host
  have one := Wit.deutsch_holds.1
  have caps : sideSum.Caps (fun _ => false) (Law.Plain (Sum.elim (fun _ => true) fun _ => true) · 1) 1 1 0 :=
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl, (one.2 ()).2.2.2.1, fun _ => trivial⟩
  have live : sideSum.Live (fun _ => true) (Wit.first 2) 0 := leaves_all fun _ _ _ => trivial
  have still : Still (fun _ => true) host := fun x => x.elim
  refine ⟨one.1, caps, live, fun T hT => ?_, still, ?_, ?_⟩
  · let L : ZMod 2 →+ (T → ZMod 2) := AddMonoidHom.mk' (fun k _ => k) fun _ _ => rfl
    have sub : Subsingleton T := ⟨fun x y => Subtype.ext (Finset.card_le_one.1 hT _ x.2 _ y.2)⟩
    have onto : Function.Surjective L := fun w => by
      by_cases h : Nonempty T
      · exact ⟨w h.some, funext fun z => congrArg w (Subsingleton.elim _ _)⟩
      · exact ⟨0, funext fun z => (h ⟨z⟩).elim⟩
    exact (map_unif L onto).trans (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) rfl)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [serves _ _ _ _ _ _ _ _ sideSum (Wit.first 2) _ _ 1 1 1 0 _ _ host () one.1 caps (fun _ => rfl) live
      (polys (ZMod 2) (Fin 2) code 2 fun _ _ h => h) still]
    simp only [sum_fixed]
    have e (k : Fin 2 → ZMod 2) : (∑ i, k i * code 0 ^ (i : ℕ)) + ∑ i, k i * code 1 ^ (i : ℕ) = k 1 := by
      have c0 : code 0 = 0 := rfl
      have c1 : code 1 = 1 := rfl
      simp only [Fin.sum_univ_two, c0, c1]
      simp [← add_assoc, two]
    have m := map_unif (Pi.evalAddMonoidHom (fun _ : Fin 2 => ZMod 2) 1) fun b => ⟨fun _ => b, rfl⟩
    calc _ = (((unif (Fin 2 → ZMod 2)).map (Pi.evalAddMonoidHom (fun _ : Fin 2 => ZMod 2) 1)).map (·, ())) (1, ()) := by
          rw [PMF.map_comp]; exact congrArg (fun f => PMF.bind _ f (1, ())) (funext fun k => congrArg (fun b => PMF.pure (b, ())) (e k))
      _ = 1 / 2 := by
          rw [m, PMF.map_apply, tsum_eq_single (1 : ZMod 2) fun b hb => by simp [hb.symm]]
          simp [ZMod.card]
  · simp only [sum_fixed, PMF.bind_apply, PMF.pure_apply]
    refine ENNReal.tsum_eq_zero.2 fun k => ?_
    rw [if_neg fun h => (by decide : ∀ k : ZMod 2, 1 ≠ k + k) k (congrArg Prod.fst h), mul_zero]
end Quantum.Wise
namespace Quantum
theorem wise_all : WiseServes ∧ Polys ∧ NeedsTwo := ⟨Wise.serves, Wise.polys, Wise.needsTwo⟩
end Quantum
