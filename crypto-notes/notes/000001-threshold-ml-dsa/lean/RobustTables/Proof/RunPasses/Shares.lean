import RobustTables.Statement.Run.Forms
import SeedEngine.Proof.Rows
import Common.Tools.RingConj

/-! # The run for `u`: points share values, and the error of the first claim

With no holder named, the point of each holder is the value itself. So the code of a party with the empty set for `C⁺` computes on values. -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open SeedEngine.Points (Shares shares_fill)

section Lists
variable {H Λ : Type} [CommRing Λ] {π : Points H Λ} {a : Λ} {d : ℕ}
theorem fill_empty (π : Points H Λ) (a v : Λ) (y : H → Λ) (j : H) : π.fill a ∅ v y j = v := by simp [Points.fill, Points.phi]
theorem shares_value (h : π.Slot a) (B : Finset H) (v : Λ) (y : H → Λ) (j : H) : π.Shares a Set.univ #B (π.fill a B v y) (π.fill a ∅ v y j) :=
  (fill_empty π a v y j).symm ▸ shares_fill h _ B v y
/-- Lists of points of one length share a list of values, entry by entry. -/
def Listed (π : Points H Λ) (a : Λ) (d : ℕ) (L : H → List Λ) (L₀ : List Λ) : Prop :=
  (∀ j, (L j).length = L₀.length) ∧ ∀ k, π.Shares a Set.univ d (fun j => (L j).getD k 0) (L₀.getD k 0)
theorem Listed.append {L M : H → List Λ} {L₀ M₀} (h : Listed π a d L L₀) (h' : Listed π a d M M₀) : Listed π a d (fun j => L j ++ M j) (L₀ ++ M₀) := by
  refine ⟨fun j => by simp [h.1, h'.1], fun k => ?_⟩
  by_cases e : k < L₀.length
  · exact (h.2 k).congr (fun j _ => (List.getD_append _ _ _ _ (h.1 j ▸ e)).symm) (List.getD_append _ _ _ _ e).symm
  · exact (h'.2 (k - L₀.length)).congr (fun j _ => by rw [List.getD_append_right _ _ _ _ (by rw [h.1]; omega), h.1])
      (List.getD_append_right _ _ _ _ (by omega)).symm
theorem Listed.ofFn {n : ℕ} {y : H → Fin n → Λ} {v : Fin n → Λ} (h : ∀ i, π.Shares a Set.univ d (y · i) (v i)) :
    Listed π a d (fun j => List.ofFn (y j)) (List.ofFn v) := by
  refine ⟨fun j => by simp, fun k => ?_⟩
  by_cases e : k < n
  · simpa [List.getD_eq_getElem?_getD, e] using h ⟨k, e⟩
  · simpa [List.getD_eq_getElem?_getD, e] using Shares.zero π a Set.univ d
theorem Listed.one {y : H → Λ} {v : Λ} (h : π.Shares a Set.univ d y v) : Listed π a d (fun j => [y j]) [v] :=
  ⟨fun _ => rfl, fun | 0 => h | _ + 1 => Shares.zero ..⟩
theorem inner_lists (A B E : List Λ) {n : ℕ} (h : A.length = B.length) (hn : B.length ≤ n) :
    SeedEngine.inner n (fun k => (A ++ E).getD k 0) (fun k => B.getD k 0) = (List.zipWith (· * ·) A B).sum := by
  induction A generalizing B n with
  | nil => obtain rfl : B = [] := List.length_eq_zero_iff.1 h.symm; simp [SeedEngine.inner]
  | cons x A ih =>
    obtain _ | ⟨y, B⟩ := B
    · simp at h
    obtain _ | n := n
    · simp at hn
    rw [SeedEngine.inner, sum_range_succ', List.zipWith_cons_cons, List.sum_cons, add_comm, ← ih B (by simpa using h) (by simpa using hn)]
    rfl
theorem zip_ofFn {n : ℕ} (x y : Fin n → Λ) : (List.zipWith (· * ·) (List.ofFn x) (List.ofFn y)).sum = ∑ i, x i * y i := by
  rw [← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by simp) fun _ _ _ => by simp
theorem inner_two {m k n : ℕ} (x y : Fin m → Λ) (x' y' : Fin k → Λ) (E : List Λ) (hn : m + k ≤ n) :
    SeedEngine.inner n (fun i => (List.ofFn x ++ List.ofFn x' ++ E).getD i 0) (fun i => (List.ofFn y ++ List.ofFn y').getD i 0) = ∑ i, x i * y i + ∑ i, x' i * y' i := by
  rw [inner_lists _ _ _ (by simp) (by simpa using hn), List.zipWith_append (by simp), List.sum_append, zip_ofFn, zip_ofFn]
theorem shares_two {m k : ℕ} {x : H → Fin m → Λ} {y : H → Fin k → Λ} {x₀ y₀} (hx : ∀ i, π.Shares a Set.univ d (x · i) (x₀ i)) (hy : ∀ i, π.Shares a Set.univ d (y · i) (y₀ i))
    (i : ℕ) : π.Shares a Set.univ d (fun j => (List.ofFn (x j) ++ List.ofFn (y j)).getD i 0) ((List.ofFn x₀ ++ List.ofFn y₀).getD i 0) :=
  ((Listed.ofFn hx).append (.ofFn hy)).2 i
theorem shares_three {m k : ℕ} {x : H → Fin m → Λ} {y : H → Fin k → Λ} {z : H → Λ} {x₀ y₀ z₀} (hx : ∀ i, π.Shares a Set.univ d (x · i) (x₀ i))
    (hy : ∀ i, π.Shares a Set.univ d (y · i) (y₀ i)) (hz : π.Shares a Set.univ d z z₀) (i : ℕ) :
    π.Shares a Set.univ d (fun j => (List.ofFn (x j) ++ List.ofFn (y j) ++ [z j]).getD i 0) ((List.ofFn x₀ ++ List.ofFn y₀ ++ [z₀]).getD i 0) :=
  (((Listed.ofFn hx).append (.ofFn hy)).append (.one hz)).2 i
end Lists

/-- The factors `raised` give the coefficients of `x s*`. -/
theorem raised_cross {k : ℕ} (x s : Vec k ℤ) (c : Fin 256) : ∑ i, raised c x i * s i = cross x s c := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, cross, Finset.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [Negacyclic.mul, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun e _ => ?_
  have d : (finProdFinEquiv (l, -e)).divNat = l ∧ (finProdFinEquiv (l, -e)).modNat = -e := Prod.mk.inj (finProdFinEquiv.symm_apply_apply (l, -e))
  simp only [raised, Equiv.neg_apply, d.1, d.2, Negacyclic.conj, Negacyclic.elt, neg_add_eq_sub]
  by_cases h0 : e = 0
  · subst h0; simp
  · have : (-e).val + c.val < 256 ↔ ¬ e ≤ c := by
      rw [Fin.le_def, Fin.val_neg, if_neg h0]; omega
    by_cases h : e ≤ c <;> simp [h, this, h0]

variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C' : Finset p.Party} {G : Y.Ground} {b : Name} {u : Y.Sight}

/-! ## Points share values -/
variable (j₀ : p.Party)
theorem shares_up {d s} {y : p.Party → X.R.R₁} {v} (h : X.R.pts₁.Shares (X.R.slot₁ s) Set.univ d y v) :
    Y.pts.Shares (Y.slotsΛ.a s) Set.univ d (fun j => Y.emb (y j)) (Y.emb v) :=
  h.map_add Y.emb.toAddMonoidHom (fun _ _ => map_mul Y.emb _ _) fun _ => map_mul Y.emb _ _
theorem shares_raised {H R : Type} [CommRing R] {π : Points H R} {a d n} {y : H → Vec n R} {v : Vec n R} (h : ∀ i, π.Shares a Set.univ d (y · i) (v i)) (c i) :
    π.Shares a Set.univ d (fun j => raised c (y j) i) (raised c v i) := Shares.ite _ (h _) (h _).neg
theorem shares_key (s : X.R.Slot) : (∀ i, X.R.pts₁.Shares (X.R.slot₁ s) Set.univ #C' (fun j => (G.key C' j s).1 i) ((G.key ∅ j₀ s).1 i)) ∧
    ∀ i, X.R.pts₁.Shares (X.R.slot₁ s) Set.univ #C' (fun j => (G.key C' j s).2 i) ((G.key ∅ j₀ s).2 i) :=
  ⟨fun _ => shares_value (Y.isSlot _) .., fun _ => shares_value (Y.isSlot _) ..⟩
theorem shares_cover (a : Name) (c) : X.R.pts₁.Shares (X.R.slot₁ (Y.slotOf a)) Set.univ #C' (fun j => G.cover C' j a c) (G.cover ∅ j₀ a c) :=
  shares_value (Y.isSlot _) ..
theorem shares_mask (n m : ℕ) : Y.pts.Shares (Y.slotsΛ.a default) Set.univ #C' (fun j => G.mask C' j n m) (G.mask ∅ j₀ n m) := by
  unfold Ground.mask
  split_ifs
  exacts [shares_value (Y.slotsΛ.slot _) .., Shares.zero ..]
/-- **The error of the first claim** in a slot, on the points of any holder, is the sum of the rows `u - r - e_u` under the weights. -/
theorem start_error (s : X.R.Slot) (j : p.Party) {n : ℕ} (hn : 2816 ≤ n) :
    SeedEngine.inner n ((u.start C' G b j).X s) ((u.start C' G b j).Y s) - (u.start C' G b j).Z s =
      ∑ a ∈ (X.attempts b).toFinset with Y.slotOf a = s, ∑ c, u.weight a c * Y.emb (G.form C' j a c - X.R.up₁ (u.first.1 a c)) := by
  simp only [Sight.start]
  rw [inner_two _ _ _ _ _ hn]
  simp only [Sight.joined, sum_mul]
  rw [sum_comm, sum_comm (γ := Fin (6 * 256)), ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm, sum_comm (γ := Fin (6 * 256)), ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [Ground.form, (mem_filter.1 ha).2, comp, map_sub, map_add, map_sum, map_mul, mul_assoc, ← mul_sum]
  ring
/-- The rule on `twice` in the premises. -/
abbrev Doubles (Y : X.Course) : Prop := (∀ j y, Y.twice (X.R.pts₂.x j * y) = X.R.pts₁.x j * Y.twice y) ∧
  (∀ s y, Y.twice (X.R.slot₂ s * y) = X.R.slot₁ s * Y.twice y) ∧ ∀ n : ℤ, Y.twice n = 2 * n
/-- **On values the form is `u - r`.** -/
theorem form_value (tw : Doubles Y) (a : Name) (c) : G.form ∅ j₀ a c = X.R.up₁ ((product (G.under.x a) G.under.s c : Short) - G.under.r a c) := by
  have cast {n} (k : ℤ) (x : Vec n ℤ) (i) : raised c (fun i => (k : X.R.R₁) * x i) i = k * (raised c x i : ℤ) := by
    simp only [raised]; split_ifs <;> simp
  have e₁ := cast 1 (G.under.x a).1; have e₂ := cast 2 (G.under.x a).2
  simp only [Int.cast_one, one_mul, Int.cast_ofNat] at e₁ e₂
  simp only [Ground.form, Ground.nonce, Ground.key, Ground.cover, fill_empty, tw.2.2, e₁, e₂, map_sub, map_intCast, product, Pi.add_apply, Pi.mul_apply,
    ← raised_cross, mul_assoc, ← mul_sum]
  simp
variable {ε : ℝ} (hR : X.R.Ok ε) (tw : Doubles Y)
include hR tw
theorem shares_nonce (a : Name) : (∀ i, X.R.pts₁.Shares (X.R.slot₁ (Y.slotOf a)) Set.univ #C' (fun j => (G.nonce C' j a).1 i) ((G.nonce ∅ j₀ a).1 i)) ∧
    ∀ i, X.R.pts₁.Shares (X.R.slot₁ (Y.slotOf a)) Set.univ #C' (fun j => (G.nonce C' j a).2 i) ((G.nonce ∅ j₀ a).2 i) :=
  ⟨fun _ => shares_value (Y.isSlot _) .., fun _ => (shares_value (hR.slots _).2.2 ..).map_add Y.twice tw.1 (tw.2.1 _)⟩
/-- The forms `u - r` on points share their value with the degree `2 #C⁺`. -/
theorem shares_form (a : Name) (c) : X.R.pts₁.Shares (X.R.slot₁ (Y.slotOf a)) Set.univ (2 * #C') (fun j => G.form C' j a c) (G.form ∅ j₀ a c) :=
  ((Shares.sum _ fun i _ => (shares_raised (shares_nonce j₀ hR tw a).1 c i).mul_two ((shares_key j₀ _).1 i)).add
    (Shares.sum _ fun i _ => (shares_raised (shares_nonce j₀ hR tw a).2 c i).mul_two ((shares_key j₀ _).2 i))).sub ((shares_cover j₀ a c).mono (by omega))
theorem shared_start : Triple.Shared Y.pts Y.slotsΛ.a Set.univ #C' (fun j => u.start C' G b j) (u.start ∅ G b j₀) := fun s => by
  simp only [Sight.start]
  refine ⟨shares_three (fun i => Shares.sum _ fun a ha => Shares.sum _ fun c _ => ?_) (fun i => Shares.sum _ fun a ha => Shares.sum _ fun c _ => ?_) ?_,
    shares_two (fun i => shares_up ((shares_key j₀ s).1 i)) fun i => shares_up ((shares_key j₀ s).2 i), Shares.sum _ fun a ha => Shares.sum _ fun c _ => ?_⟩
  · obtain rfl := (mem_filter.1 ha).2
    exact (shares_up (shares_raised (shares_nonce j₀ hR tw a).1 c i)).const_mul _
  · obtain rfl := (mem_filter.1 ha).2
    exact (shares_up (shares_raised (shares_nonce j₀ hR tw a).2 c i)).const_mul _
  · exact Shares.ite _ (shares_value (Y.slotsΛ.slot _) ..) (Shares.zero ..)
  · obtain rfl := (mem_filter.1 ha).2
    exact (shares_up ((shares_cover j₀ a c).add_const _)).const_mul _
theorem shared_folded (l : List ℕ) (n : ℕ) : Triple.Shared Y.pts Y.slotsΛ.a Set.univ #C' (fun j => u.folded C' G b j l n) (u.folded ∅ G b j₀ l n) := by
  induction n with
  | zero => exact shared_start j₀ hR tw
  | succ n ih => exact SeedEngine.Proof.Rows.shared_next ih _ _ _ _ (fun m => (shares_mask j₀ n m).add_const _) _

end RobustTables.Passes
