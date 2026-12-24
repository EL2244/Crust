import LowerBounds.Copies.Rings.Statement
/-! # Proofs: silence limits packing over rings

A nonzero polynomial has at least the degree of a set of its zeros with unit differences. This gives the degree that secrecy
needs and the reader by interpolation. With the further values at zero, the engine's output on the wires `(u, v)` is the sum of
its outputs on `(u, 0)` and `(0, v)` if `u v` is zero at each live point. -/
noncomputable section
namespace LowerBounds.Copies.Rings
open Classical Finset Polynomial
variable {R M : Type} [CommRing R] [AddCommGroup M]

/-- All differences in `S` are units. -/
abbrev Units (S : Finset R) : Prop := (S : Set R).Pairwise fun x y => IsUnit (x - y)

theorem card_le_natDegree [Nontrivial R] {S : Finset R} (hS : Units S) :
    ∀ p : R[X], p ≠ 0 → (∀ x ∈ S, p.eval x = 0) → #S ≤ p.natDegree := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    intro p hp h
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 (h a (mem_insert_self _ _))
    have hq : q ≠ 0 := fun e => hp (by simp [e])
    have := ih (hS.mono (by simp)) q hq fun x hx => by
      have e := h x (mem_insert_of_mem hx)
      rw [eval_mul, eval_sub, eval_X, eval_C] at e
      have ne : x ≠ a := fun e => ha (e ▸ hx)
      exact (hS (by simp [hx]) (by simp) ne).mul_right_eq_zero.1 e
    rw [card_insert_of_notMem ha, (monic_X_sub_C a).natDegree_mul' hq, natDegree_X_sub_C]
    omega

/-- The product of `X - x` over the points of `A`. -/
def vanishing (A : Finset R) : R[X] := ∏ x ∈ A, (X - C x)

theorem vanishing_natDegree_le (A : Finset R) : (vanishing A).natDegree ≤ #A :=
  (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun x _ => natDegree_X_sub_C_le x).trans (by simp))

theorem vanishing_eval (A : Finset R) (y : R) : (vanishing A).eval y = ∏ x ∈ A, (y - x) := by
  simp [vanishing, eval_prod]

theorem vanishing_mem {A : Finset R} {y : R} (h : y ∈ A) : (vanishing A).eval y = 0 := by
  rw [vanishing_eval]; exact prod_eq_zero h (sub_self y)

theorem vanishing_unit {A : Finset R} {y : R} (h : ∀ x ∈ A, IsUnit (y - x)) : IsUnit ((vanishing A).eval y) := by
  rw [vanishing_eval]; exact prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one h

/-- The polynomial that is 1 at `x` and 0 at the other points of `S`. -/
def spike (S : Finset R) (x : R) : R[X] := C (Ring.inverse ((vanishing (S.erase x)).eval x)) * vanishing (S.erase x)

/-- Interpolation through `S`. -/
def through (S : Finset R) (w : R → R) : R[X] := ∑ x ∈ S, C (w x) * spike S x

theorem through_natDegree_le (S : Finset R) (w : R → R) : (through S w).natDegree ≤ #S - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun x hx => (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
    ((vanishing_natDegree_le _).trans (card_erase_of_mem hx).le))

theorem through_eval {S : Finset R} (hS : Units S) (w : R → R) {y : R} (hy : y ∈ S) : (through S w).eval y = w y := by
  rw [through, eval_finset_sum, sum_eq_single_of_mem y hy]
  · rw [spike, eval_mul, eval_mul, eval_C, eval_C, Ring.inverse_mul_cancel _ (vanishing_unit fun x hx =>
      hS hy (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm), mul_one]
  · intro x _ hx
    rw [spike, eval_mul, eval_mul, vanishing_mem (mem_erase.2 ⟨hx.symm, hy⟩), mul_zero, mul_zero]

theorem through_self [Nontrivial R] {S : Finset R} (hS : Units S) {p : R[X]} (hp : p.natDegree < #S) :
    through S (fun x => p.eval x) = p := by
  by_contra h
  have h1 := card_le_natDegree hS _ (sub_ne_zero.2 h) fun x hx => by rw [eval_sub, through_eval hS _ hx, sub_self]
  have h2 := natDegree_sub_le (through S fun x => p.eval x) p
  have h3 := through_natDegree_le S fun x => p.eval x
  omega

variable {live slots : Finset R} {r d f : ℕ} {V : AddSubgroup R} {out : R →+ M}

theorem Apart.units (h : Apart live slots) {S : Finset R} (hS : S ⊆ live ∪ slots) : Units S :=
  h.2.mono (by rw [← coe_union]; exact hS)

/-- Values at some live points and at the slots can be met at the degree that their number allows. -/
theorem Apart.exists_poly (h : Apart live slots) {C : Finset R} (hC : C ⊆ live) (w s : R → R) :
    ∃ q : R[X], q.natDegree ≤ #C + #slots - 1 ∧ (∀ x ∈ C, q.eval x = w x) ∧ ∀ a ∈ slots, q.eval a = s a := by
  have hu := h.units (union_subset_union_left (t := slots) hC)
  refine ⟨through (C ∪ slots) fun x => if x ∈ slots then s x else w x, ?_, fun x hx => ?_, fun a ha => ?_⟩
  · exact (through_natDegree_le _ _).trans (Nat.sub_le_sub_right (card_union_le _ _) 1)
  · rw [through_eval hu _ (mem_union_left _ hx), if_neg (disjoint_left.1 h.1 (hC hx))]
  · rw [through_eval hu _ (mem_union_right _ ha), if_pos ha]

/-- Secrecy needs the degree `f + k - 1`. -/
theorem Apart.degree_le [Nontrivial R] (h : Apart live slots) (hne : slots.Nonempty) (hV : V ≠ ⊥) {C : Finset R} (hC : C ⊆ live)
    (hp : Private V C slots d) : #C + #slots - 1 ≤ d := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨⟨v, hv⟩, h0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hV
  obtain ⟨q, hq, h1, h2⟩ := hp 0 (fun x => if x = a then v else 0) ⟨by simp, by simp⟩ fun x _ => by
    split_ifs
    exacts [hv, V.zero_mem]
  have hq0 : q ≠ 0 := fun e => h0 (Subtype.ext (by simpa [e] using (h2 a ha).symm))
  have := card_le_natDegree (h.units (union_subset_union hC (erase_subset a slots))) q hq0 fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · simpa using h1 x hx
    · rw [h2 x (mem_of_mem_erase hx), if_neg (ne_of_mem_erase hx)]
  rw [card_union_of_disjoint (h.1.mono hC (erase_subset _ _)), card_erase_of_mem ha] at this
  have := card_pos.2 ⟨a, ha⟩
  omega

theorem Engine.pair (E : Engine M live slots r) (hr : E.Reads V out d) {u v : R[X]} (hu : Wire V slots d u)
    (hv : Wire V slots d v) (h : ∀ x ∈ live, u.eval x * v.eval x = 0) : ∀ a ∈ slots, out (u.eval a * v.eval a) = 0 := by
  have w0 : Wire V slots d 0 := ⟨by simp, by simp⟩
  have huv : valuesAt live u * valuesAt live v = 0 := funext fun x => h x x.2
  have z : valuesAt live (0 : R[X]) = 0 := by funext x; simp [valuesAt]
  have e1 := hr _ 0 hu w0 0 E.zero_mem
  have e2 := hr 0 _ w0 hv 0 E.zero_mem
  have e3 := hr _ _ hu hv 0 E.zero_mem
  simp only [z, E.shift_zero, add_zero, eval_zero, mul_zero, zero_mul, map_zero] at e1 e2 e3
  set a := valuesAt live u
  set b := valuesAt live v
  let H : (live → R) → (live → R) → Fin (r + 2) → live → R := fun a b => Fin.cons a (Fin.cons b 0)
  have H0 : ∀ a b, H a b 0 = a := fun _ _ => rfl
  have H1 : ∀ a b, H a b (Fin.succ 0) = b := fun _ _ => rfl
  have H2 : ∀ a b (i : Fin r), H a b i.succ.succ = 0 := fun _ _ _ => rfl
  have hl : H a b = H a 0 + H 0 b := by
    funext j; induction j using Fin.cases with
    | zero => simp only [Pi.add_apply, H0, add_zero]
    | succ j => induction j using Fin.cases <;> simp only [Pi.add_apply, H1, H2, add_zero, zero_add]
  have hp : (fun j l => H a b j * H a b l) = (fun j l => H a 0 j * H a 0 l) + fun j l => H 0 b j * H 0 b l := by
    funext j l
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
    · simp only [Pi.add_apply, H0, mul_zero, add_zero]
    · induction l using Fin.cases <;> simp only [Pi.add_apply, H0, H1, H2, huv, mul_zero, zero_mul, add_zero]
    · induction j using Fin.cases <;>
        simp only [Pi.add_apply, H0, H1, H2, mul_comm b a, huv, mul_zero, zero_mul, add_zero]
    · induction j using Fin.cases <;> induction l using Fin.cases <;>
        simp only [Pi.add_apply, H1, H2, mul_zero, zero_mul, add_zero, zero_add]
  have e : E.lin (H a b) + E.prod (fun j l => H a b j * H a b l) = 0 := by
    rw [hp, hl, map_add, map_add, add_add_add_comm]
    exact (congrArg₂ (· + ·) e1 e2).trans (by funext; simp)
  intro y hy
  exact (congrFun e3 ⟨y, hy⟩).symm.trans (congrFun e ⟨y, hy⟩)

/-- The engine that interpolates the local products through the live points and applies `out` at each slot. -/
def reader (out : R →+ M) (live slots : Finset R) : Engine M live slots 0 where
  lin := 0
  prod :=
    { toFun := fun w a => out (∑ x : live, w 0 1 x * (spike live x).eval (a : R))
      map_zero' := by funext; simp
      map_add' := fun _ _ => by funext; simp [add_mul, sum_add_distrib] }
  others := {0}
  shift := 0
  zero_mem := rfl
  shift_zero := rfl

theorem reader_reads [Nontrivial R] (h : Apart live slots) (hd : 2 * d + 1 ≤ #live) : (reader out live slots).Reads V out d := by
  intro p q hp hq x _
  funext a
  have := congrArg (eval (a : R)) (through_self (h.units subset_union_left) (p := p * q)
    (natDegree_mul_le.trans_lt (by have := hp.1; have := hq.1; omega)))
  rw [through, eval_finset_sum, eval_mul, ← sum_coe_sort] at this
  simp only [eval_mul, eval_C] at this
  simp only [reader, Pi.add_apply, AddMonoidHom.zero_apply, Pi.zero_apply, zero_add, add_zero, ← this]
  rfl

theorem lanes_holds : Lanes := by
  intro R M _ _ _ V out live slots f h hne hf
  have hk := card_pos.2 hne
  refine ⟨fun hn => ⟨f + #slots - 1, 0, _, fun C hC hc p s _ _ => ?_, reader_reads h (by omega)⟩,
    fun hV ⟨d, _, E, hp, hr⟩ u v hu hv => ?_⟩
  · exact hc ▸ h.exists_poly hC _ s
  · obtain ⟨C, hC, hc⟩ := exists_subset_card_eq hf
    have := hc ▸ h.degree_le hne hV hC (hp C hC hc)
    exact E.pair hr ⟨hu.1.trans this, hu.2⟩ ⟨hv.1.trans this, hv.2⟩

theorem whole_holds : Whole := by
  intro R _ _ live slots N s f h hne hN hf
  have hk := card_pos.2 hne
  obtain ⟨h1, h2⟩ := lanes_holds R R ⊤ (.id R) live slots f h hne hf
  have key : Serves ⊤ (.id R) live slots f ↔ 2 * #slots + 2 * f ≤ #live + 1 := by
    refine ⟨fun hs => ?_, h1⟩
    by_contra hlt
    obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := live) (n := min (f + #slots - 1) #live) (min_le_right _ _)
    have hBA := card_sdiff_add_card_eq_card hA
    obtain ⟨y, hy⟩ := hne
    have unit : ∀ B ⊆ live, IsUnit ((vanishing B).eval y) := fun B hB => vanishing_unit fun x hx =>
      h.2 (Or.inr hy) (Or.inl (hB hx)) fun e => disjoint_left.1 h.1 (hB hx) (e ▸ hy)
    refine ((unit A hA).mul (unit (live \ A) sdiff_subset)).ne_zero (h2 top_ne_bot hs _ _
      ⟨(vanishing_natDegree_le A).trans (by omega), by simp⟩ ⟨(vanishing_natDegree_le _).trans (by omega), by simp⟩
      (fun x hx => ?_) y hy)
    by_cases hx' : x ∈ A
    · rw [vanishing_mem hx', zero_mul]
    · rw [vanishing_mem (mem_sdiff.2 ⟨hx, hx'⟩), mul_zero]
  rw [key]
  exact ⟨by omega, fun _ _ _ => by omega⟩
end LowerBounds.Copies.Rings
