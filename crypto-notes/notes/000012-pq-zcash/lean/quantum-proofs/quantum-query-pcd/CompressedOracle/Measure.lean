import CompressedOracle.Steps
/-! Steps (3) and (4) of the proof of Theorem 13. -/
open Finset Classical Matrix LowDegreeOracle
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι L T R : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype T] [Fintype R] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {n : ℕ} {ε η η1 η2 : ℝ} {M : Type} [Fintype M]
lemma three {V : Type} [Fintype V] [Nonempty V] {g : Option V → R} (h : Thin g η) (u : Option V → ℂ) (z : (sw V *ᵥ u) none = 0) :
    ∑ t, ‖(sw V *ᵥ cut (g · = t) u) none‖ ^ 2 ≤ 2 * η * nn (cut (· ≠ none) u) := by
  obtain ⟨Υ, d, c⟩ := h
  let p : Option V → ℂ := fun o => o.elim 0 fun _ => ((√(Fintype.card V))⁻¹ : ℝ)
  have e : ∀ u : Option V → ℂ, (sw V *ᵥ u) none = CellCommutator.ip p u univ := fun u => by
    simp [mulVec, dotProduct, Fintype.sum_option, sw, chi0, CellCommutator.ip, p]
  have := CellCommutator.cell_overlap_weight p u g (g none) (L := Υ.map .some) (α := η) (fun o ho => by
    cases o with
    | none => rfl
    | some v => exact c v (by simpa using ho)) (by simpa [CellCommutator.nn, p, div_eq_mul_inv] using d) (by rw [← e, z])
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) (this.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg zero_le_two (le_trans (by positivity) d))))
  · rw [e]; simp [CellCommutator.ip, CellCommutator.fib, cut, sum_filter]
  · rw [nn_cut, Fintype.sum_option, CellCommutator.nn, sum_map]
    simpa using sum_le_sum_of_subset_of_nonneg (f := fun v => ‖u (some v)‖ ^ 2) (subset_univ Υ) fun _ _ _ => by positivity
lemma ctl_erase (S : C → M → Finset ι) (i : ι) (v : Ix C cl Y M → ℂ) :
    ctl S *ᵥ v = ctl (fun c m => (S c m).erase i) *ᵥ (ctl (fun c m => S c m ∩ {i}) *ᵥ v) ∧
    ctl S *ᵥ v = ctl (fun c m => S c m ∩ {i}) *ᵥ (ctl (fun c m => (S c m).erase i) *ᵥ v) := by
  constructor <;> rw [ctl_ctl] <;> congr 2 <;> funext c m <;> ext j <;>
    simp only [mem_symmDiff, mem_erase, mem_inter, mem_singleton] <;> by_cases j = i <;> simp [*]
lemma cut_erase (S : C → M → Finset ι) (i : ι) (E : Option (Val cl Y i) → Prop) (v : Ix C cl Y M → ℂ) :
    cut (fun x => E (x.2.1 i)) (ctl (fun c m => (S c m).erase i) *ᵥ v) =
      ctl (fun c m => (S c m).erase i) *ᵥ cut (fun x => E (x.2.1 i)) v :=
  cut_mulVec fun x y a _ => by rw [(ctl_ne a).2.2 i (notMem_erase _ _)]
lemma missA (S : C → M → Finset ι) (i : ι) {E : Option (Val cl Y i) → Prop} (h : Thin E η) (η0 : 0 ≤ η) (v : Ix C cl Y M → ℂ)
    (hv : ∀ x, v x ≠ 0 → ¬ E (x.2.1 i)) : nn (cut (fun x => E (x.2.1 i)) (ctl S *ᵥ v)) ≤ 2 * η * nn v := by
  have := comm_ctl (T := Unit) (k := 1) (fun c m => S c m ∩ {i}) (fun _ x => E (x.2.1 i)) (Real.sqrt_nonneg (2 * η)) (fun _ => True)
    (fun x _ => ⟨(card_le_card inter_subset_right).trans (by simp), fun j hj => ⟨fun _ => trivial, by
      obtain rfl : j = i := by simpa using (mem_inter.1 hj).2
      simpa [upd] using one_prop h⟩⟩) v fun _ _ => trivial
  have z : cut (fun x => E (x.2.1 i)) v = 0 := funext fun x => by_contra fun n => hv x (cut_ne n).2 (cut_ne n).1
  rw [Fintype.sum_unique, z, mulVec_zero, sub_zero, Nat.cast_one, one_mul, Real.sq_sqrt (by positivity)] at this
  rw [(ctl_erase S i v).1, cut_erase, nn_ctl]; exact this
lemma thin_point (w : Cu) (S : Finset Y) (h : (#S : ℝ) / Fintype.card Y ≤ η) :
    Thin (fun o : Option (Val cl Y (cl w)) => ∃ v, o = some v ∧ v ⟨w, rfl⟩ ∈ S) η := by
  refine ⟨univ.filter fun v => v ⟨w, rfl⟩ ∈ S, le_trans (le_of_eq ?_) h, fun v hv => by simpa using hv⟩
  let e := Equiv.funSplitAt (⟨w, rfl⟩ : {p // cl p = cl w}) Y
  have a : #(univ.filter fun v : Val cl Y (cl w) => v ⟨w, rfl⟩ ∈ S) = #(S ×ˢ (univ : Finset ({j // j ≠ (⟨w, rfl⟩ : {p // cl p = cl w})} → Y))) :=
    card_equiv e fun v => by simp [e]
  rw [a, Fintype.card_congr e, card_product, Fintype.card_prod, card_univ]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero)
lemma missB {out : M → Finset ι} {χ : Ix C cl Y M → ℂ} (re : π.Real out χ) (i : ι) (g : M → DB cl Y → R) (η0 : 0 ≤ η)
    (th : ∀ x, χ x ≠ 0 → i ∉ out x.2.2 → Thin (fun o => g x.2.2 (Function.update x.2.1 i o)) η) :
    ∑ t, nn (cut (fun x => x.2.1 i = none) (π.comp out *ᵥ cut (fun x => g x.2.2 x.2.1 = t) χ)) ≤
      2 * η * nn (cut (fun x => x.2.1 i ≠ none) χ) := by
  have r1 : ∀ x, (ctl (fun c m => π.free cl (out m) c ∩ {i}) *ᵥ χ) x ≠ 0 → x.2.1 i ≠ none := fun x z => by
    rw [← ctl_self (fun c m => (π.free cl (out m) c).erase i) (ctl _ *ᵥ χ), ← (ctl_erase _ i χ).1] at z
    obtain ⟨y, a, b⟩ := mulVec_ne z
    rw [(ctl_ne a).2.2 i (notMem_erase _ _)]; exact re y b i
  have e : ∀ v : Ix C cl Y M → ℂ, nn (cut (fun x => x.2.1 i = none) (π.comp out *ᵥ v)) =
      nn (cut (fun x => x.2.1 i = none) (ctl (fun c m => π.free cl (out m) c ∩ {i}) *ᵥ v)) := fun v => by
    rw [Pic.comp, (ctl_erase _ i v).1, cut_erase _ i (· = none), nn_ctl]
  simp only [e]
  simp only [nn_split (C := C)]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun m _ => ?_
  simp only [nn, cut, ctl_apply]
  by_cases f : i ∈ π.free cl (out m) c
  · simp only [inter_singleton_of_mem f]
    simp only [sum_fibre (cl := cl) (Y := Y) i]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun D _ => ?_
    simp only [swS_one, Function.update_self, Fintype.sum_option, if_true, reduceCtorEq, if_false, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero]
    by_cases z : ∀ o, χ (c, Function.update D i o, m) = 0
    · simp [z, mulVec, dotProduct]
    push Not at z; obtain ⟨o, z⟩ := z
    have := three (g := fun o => g m (Function.update D i o)) (by simpa using th _ z (π.mem_free.1 f).1)
      (fun o => χ (c, Function.update D i o, m)) (by
        by_contra n
        refine r1 (c, Function.update D i none, m) ?_ (by simp)
        rwa [ctl_apply, inter_singleton_of_mem f, swS_one])
    rw [nn_cut, Fintype.sum_option] at this
    unfold cut at this
    simpa using this
  · simp only [inter_singleton_of_notMem f, swS_empty, one_mulVec]
    refine le_trans (le_of_eq (sum_eq_zero fun t _ => sum_eq_zero fun D _ => ?_)) (by positivity)
    split_ifs with a b
    · by_contra n
      exact re.fil (c, D, m) (by simpa using n) i f a
    all_goals simp
lemma un_ne {v : Ix C cl Y M → ℂ} {x} (h : π.un v x ≠ 0) : π.r x.2.1 = tab x.1 ∧ ∃ c, v (c, x.1, x.2.2) ≠ 0 := by
  unfold Pic.un at h; split_ifs at h with a
  · obtain ⟨c, -, n⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.1 h).2
    exact ⟨a, c, (mul_ne_zero_iff.1 n).2⟩
  · exact absurd rfl h
lemma un_cut (E : DB cl Y → Prop) (v : Ix C cl Y M → ℂ) : cut (fun x => E x.1) (π.un v) = π.un (cut (fun x => E x.2.1) v) := by
  funext x; simp only [cut, Pic.un]; split_ifs <;> simp
lemma nn_cmp_dg (Q : M → F → Prop) (out : M → Finset ι) (v : Ix C cl Y M → ℂ) :
    nn (π.cmp (Pic.dg Q) out out v) = nn (cut (fun x => Q x.2.2 x.2.1) (π.un (π.comp out *ᵥ v))) := by
  rw [Pic.cmp, π.nn_comp, ← π.nn_un, π.un_dg]
namespace Ana
variable {A : Ana π cl L T n ε η η2} {log : M → L} {Top : M → F → Prop} (ρ : A.Record log Top R η1) {χ : Ix C cl Y M → ℂ} {j : ℕ} {a b : ℝ}
def Record.at (r : R) (v : Ix C cl Y M → ℂ) : Ix C cl Y M → ℂ := cut (fun x => ρ.ϖ x.2.2 x.2.1 = r) v
/-- the cases, for one record -/
lemma Record.split (h : A.Inv log j a b χ) (η0 : 0 ≤ η) (r : R) (f : ρ.fail r) (u : ¬ ρ.unc r) :
    nn (ρ.at r χ) ≤ nn (π.cmp (Pic.dg fun m f => ¬ Top m f) (A.o log) (A.o log) (ρ.at r χ)) +
      ∑ x, nn (A.cW log x (ρ.at r (cut (fun y => A.Pb log x y.2.2 y.2.1) χ))) + 2 * η * nn (ρ.at r χ) +
      ∑ i, if i ≠ A.app then nn (cut (fun x => x.2.1 i = none) (π.comp (A.o log) *ᵥ ρ.at r χ)) else 0 := by
  set z := π.un (π.comp (A.o log) *ᵥ ρ.at r χ) with hz
  have n0 := nn0 (ρ.at r χ)
  have c : nn z ≤ nn (cut (fun x => ¬ Top x.2.2 x.2.1 ∨ (∃ y, y ∈ ρ.lst r ∧ A.W y.1 y.2 x.2.1) ∨
      ∃ w S, ρ.miss r = some (w, S) ∧ tab x.1 w ∈ S) z) := by
    rw [← cut_true z, cut_cut]
    refine cut_mono fun x n _ => ⟨?_, trivial⟩
    obtain ⟨e, c, n⟩ := un_ne n
    obtain ⟨y, p, q⟩ := mulVec_ne n
    obtain ⟨e1, e2, e3⟩ := ctl_ne p
    obtain ⟨q1, q2⟩ := cut_ne q
    by_cases t : Top x.2.2 x.2.1
    swap; · exact .inl t
    have := ρ.cases y.2.2 y.2.1 x.2.1 (h.sup y q2).2.2 (q1 ▸ f) (fun i hi => by
      have nf : i ∉ π.free cl (A.o log y.2.2) y.1 := fun m => (π.mem_free.1 m).1 hi
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h.real.fil y q2 i nf)
      have e4 : x.1 i = some v := (e3 i (by rwa [← e1, ← e2] at nf)).trans hv
      rw [hv, e]; congr 1; funext ⟨p, hp⟩; subst hp; simp [cellOf, tab, e4]) (e2 ▸ t)
    rw [q1, e] at this
    exact .inr (this.imp id fun k => k.resolve_right u)
  rw [hz, π.nn_un, π.nn_comp, ← hz] at c
  refine c.trans ((cut_or _ _ _).trans ?_)
  rw [nn_cmp_dg, add_assoc, add_assoc]
  refine add_le_add le_rfl ((cut_or _ _ _).trans (add_le_add ((cut_exists _).trans (sum_le_sum fun x _ => ?_)) ?_))
  · by_cases m : x ∈ ρ.lst r
    · have : ρ.at r (cut (fun y => A.Pb log x y.2.2 y.2.1) χ) = ρ.at r χ := by
        rw [Record.at, cut_cut]
        exact cut_congr fun y _ => ⟨fun k => k.1, fun k => ⟨k, ρ.lst_ok _ _ x (k ▸ m)⟩⟩
      rw [this, cW, Wm, nn_cmp_dg]; exact cut_mono fun _ _ k => k.2
    · exact le_trans (le_of_eq (by simp [m, nn_cut])) (nn0 _)
  have s0 : ∀ i ∈ (univ : Finset ι), 0 ≤ if i ≠ A.app then nn (cut (fun x => x.2.1 i = none) (π.comp (A.o log) *ᵥ ρ.at r χ)) else 0 :=
    fun i _ => by split_ifs; exacts [nn0 _, le_rfl]
  by_cases k : ∃ w S, ρ.miss r = some (w, S) ∧ ∃ x, ρ.at r χ x ≠ 0
  · obtain ⟨w, S, k, x, hx⟩ := k
    obtain ⟨k1, k2, -⟩ := ρ.miss_ok _ _ w S ((cut_ne hx).1 ▸ k)
    rw [hz, un_cut (fun D => ∃ w S, ρ.miss r = some (w, S) ∧ tab D w ∈ S), π.nn_un]
    refine le_trans (cut_mono fun y _ ⟨w', S', e, m⟩ => ?_) ((cut_or _ _ _).trans (add_le_add
      (missA _ (cl w) (thin_point w S k2) η0 _ fun y hy ⟨v, e, m⟩ => (ρ.miss_ok _ _ w S ((cut_ne hy).1 ▸ k)).2.2 v e m)
      (le_trans (le_of_eq (if_pos k1).symm) (single_le_sum s0 (mem_univ (cl w))))))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (k.symm.trans e))
    cases d : y.2.1 (cl w) with
    | none => exact .inr rfl
    | some v => exact .inl ⟨v, rfl, by simpa [tab, d] using m⟩
  · refine le_trans (le_of_eq (sum_eq_zero fun x _ => ?_)) (add_nonneg (by positivity) (sum_nonneg s0))
    by_contra n
    obtain ⟨⟨w, S, e, -⟩, n⟩ := cut_ne (fun e => n (by rw [e]; simp) : cut _ z x ≠ 0)
    obtain ⟨-, c, n⟩ := un_ne n
    obtain ⟨y, -, q⟩ := mulVec_ne n
    exact k ⟨w, S, e, y, q⟩
lemma Record.top (h : A.Inv log j a b χ) {J S} {k0 : ℕ} (pre : ∀ x, χ x ≠ 0 → π.Pre A.app (A.o log) J S n k0 x)
    (topr : ∀ m f g, g ∈ π.van (J m) → (∀ p ∈ S m, π.r g p = 0) → Top m f → Top m (f + g))
    (top : π.cmp (Pic.dg fun m f => ¬ Top m f) (A.o log) (A.o log) χ = 0) (h2 : η1 ≤ 1 / 1000) :
    ∑ r, nn (π.cmp (Pic.dg fun m f => ¬ Top m f) (A.o log) (A.o log) (ρ.at r χ)) ≤ (2 * k0 * (2.1 * √η1)) ^ 2 := by
  have one : ∀ m D i, A.app ∈ A.o log m → i ∉ A.o log m → #(insert i (dom A.app D)) ≤ n + (π.iota * A.u + 1) →
      One (fun t o => ρ.ϖ m (Function.update D i o) = t) (2.1 * √η1) := fun m D i a c d => one_fib (ρ.thin m D i a c d) h2
  have kd : ∀ {Q : M → F → Prop} f m' m, Pic.dg Q f m' m ≠ 0 → m' = m := fun _ _ _ z => Pic.dg_ne z
  have t1 := Pic.comm_cmp (π.dg_reads (Q := fun m f => ¬ Top m f) fun m f g p q t t' => t (by
      simpa using topr m _ (-g) (neg_mem p) (fun p hp => by simp [q p hp]) t')) (fun f m' m z => by rw [kd f m' m z])
    (π.nn_dg _) (fun t m D => ρ.ϖ m D = t) (fun t m D => ρ.ϖ m D = t) (fun f m' m z _ => by rw [kd f m' m z]) (by positivity)
    (fun m D i a c d => one m D i a c (by omega)) (fun m D i a c d => one m D i a c (by omega)) χ pre
  have c0 : ∀ E : Ix C cl Y M → Prop, cut E 0 = 0 := fun E => funext fun x => by simp [cut]
  simp only [top, c0, zero_sub] at t1
  replace t1 := sq_le_of_nf (t1.trans (mul_le_of_le_one_right (by positivity) h.nr1))
  simp only [nn_neg] at t1
  exact t1
lemma Record.bad (h : A.Inv log j a b χ) (hj : j ≤ n) (room : n + A.u ≤ π.n0) (h2 : η1 ≤ 1 / 1000) :
    ∑ r, ∑ x, nn (A.cW log x (ρ.at r (cut (fun y => A.Pb log x y.2.2 y.2.1) χ))) ≤
      (a + 2 * (π.iota * A.u + 1 : ℕ) * (2.1 * √η1) * √n) ^ 2 := by
  have one : ∀ m D i, A.app ∈ A.o log m → i ∉ A.o log m → #(insert i (dom A.app D)) ≤ n + (π.iota * A.u + 1) →
      One (fun t o => ρ.ϖ m (Function.update D i o) = t) (2.1 * √η1) := fun m D i a c d => one_fib (ρ.thin m D i a c d) h2
  have kd : ∀ {Q : M → F → Prop} f m' m, Pic.dg Q f m' m ≠ 0 → m' = m := fun _ _ _ z => Pic.dg_ne z
  have cnt : ∑ x : ι × T, nn (cut (fun y => A.Pb log x y.2.2 y.2.1) χ) ≤ n * nn χ :=
    cut_sum' Prod.fst (fun y => dom A.app y.2.1) fun y z => ⟨(h.sup y z).2.1.trans hj, fun x k => mem_filter.2 ⟨mem_univ _,
      fun e => k.1 (by rw [e]; exact (h.sup y z).2.2), k.2.1⟩, fun x x' k k' e => Prod.ext e (by rw [← k.2.2, ← k'.2.2, e])⟩
  have t2 : ∀ x : ι × T, ∑ r, nn (ρ.at r (A.cW log x (cut (fun y => A.Pb log x y.2.2 y.2.1) χ)) -
      A.cW log x (ρ.at r (cut (fun y => A.Pb log x y.2.2 y.2.1) χ))) ≤
      (2 * (π.iota * A.u + 1 : ℕ) * (2.1 * √η1)) ^ 2 * nn (cut (fun y => A.Pb log x y.2.2 y.2.1) χ) := fun x => by
    have := sq_le_of_nf (Pic.comm_cmp (k := π.iota * A.u + 1) (π.dg_reads (Q := fun _ f => A.W x.1 x.2 f) (J := fun _ => A.J x.1 x.2)
      (S := fun _ => univ.filter (cl · = x.1)) fun m f g p q t => by
        have : cellOf cl (π.r (f + g)) x.1 = cellOf cl (π.r f) x.1 := funext fun p => by simp [cellOf, q p.1 (by simp [p.2])]
        unfold W; rw [this]; exact A.Bad_inv _ _ _ _ _ p t) (fun f m' m z => by rw [kd f m' m z])
      (π.nn_dg _) (fun t m D => ρ.ϖ m D = t) (fun t m D => ρ.ϖ m D = t) (fun f m' m z _ => by rw [kd f m' m z]) (by positivity)
      one one (cut (fun y => A.Pb log x y.2.2 y.2.1) χ) fun y z => by
        have s := h.sup y (cut_ne z).2
        have := A.J_card x.1 x.2
        refine Pic.pre_of s.2.2 (h.real.fil y (cut_ne z).2) s.1 s.2.1 (by omega) (add_le_add (Nat.mul_le_mul_left _ this)
          ((card_le_card (t := {x.1}) fun i hi => ?_).trans (by simp))) (by omega)
        obtain ⟨p, hp, e⟩ := mem_image.1 (mem_sdiff.1 hi).1
        rw [← e, (mem_filter.1 hp).2]; simp)
    rwa [mul_pow _ (nr _), nr_sq] at this
  have t3 : nf (fun y : (ι × T) × R => A.cW log y.1 (ρ.at y.2 (cut (fun x => A.Pb log y.1 x.2.2 x.2.1) χ))) ≤
      a + 2 * (π.iota * A.u + 1 : ℕ) * (2.1 * √η1) * √n := by
    have u1 : nf (fun y : (ι × T) × R => ρ.at y.2 (A.cW log y.1 (cut (fun x => A.Pb log y.1 x.2.2 x.2.1) χ))) ≤ a := by
      refine le_trans (le_of_eq ?_) h.psi
      rw [Psi, nf, nf, Fintype.sum_prod_type]; simp only [Record.at, cut_fibres]
    have u2 : nf (fun y : (ι × T) × R => ρ.at y.2 (A.cW log y.1 (cut (fun x => A.Pb log y.1 x.2.2 x.2.1) χ)) -
        A.cW log y.1 (ρ.at y.2 (cut (fun x => A.Pb log y.1 x.2.2 x.2.1) χ))) ≤ 2 * (π.iota * A.u + 1 : ℕ) * (2.1 * √η1) * √n := by
      refine nf_le_of_sq (by positivity) ?_
      rw [Fintype.sum_prod_type, mul_pow _ √n, Real.sq_sqrt (Nat.cast_nonneg _)]
      refine (sum_le_sum fun x _ => t2 x).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (cnt.trans (mul_le_of_le_one_right (by positivity) h.norm)) (by positivity)
    refine le_trans (le_of_eq ?_) ((nf_sub _ _).trans (add_le_add u1 u2))
    simp only [sub_sub_cancel]
  replace t3 := sq_le_of_nf t3
  rwa [Fintype.sum_prod_type, sum_comm] at t3
lemma Record.bot (h : A.Inv log j a b χ) (hj : j ≤ n) (η10 : 0 ≤ η1) :
    ∑ r, ∑ i, (if i ≠ A.app then nn (cut (fun x => x.2.1 i = none) (π.comp (A.o log) *ᵥ ρ.at r χ)) else 0) ≤ 2 * η1 * n := by
  have := cut_sum' (v := χ) (b := n) (E := fun i (x : Ix C cl Y M) => i ≠ A.app ∧ x.2.1 i ≠ none) id (fun y => dom A.app y.2.1)
    fun y z => ⟨(h.sup y z).2.1.trans hj, fun i k => mem_filter.2 ⟨mem_univ _, k⟩, fun _ _ _ _ e => e⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (this.trans (mul_le_of_le_one_right (by positivity) h.norm)) (by positivity))
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases e : i = A.app
  · simp [e, nn_cut]
  · simp only [ne_eq, e, not_false_eq_true, if_true, true_and]
    exact missB h.real i ρ.ϖ η10 fun x z c => ρ.thin _ _ i (h.sup x z).2.2 c
      ((card_insert_le _ _).trans (by have := (h.sup x z).2.1; omega))
theorem Record.final (h : A.Inv log j a b χ) (hj : j ≤ n) (room : n + A.u ≤ π.n0) {J S} {k0 : ℕ}
    (pre : ∀ x, χ x ≠ 0 → π.Pre A.app (A.o log) J S n k0 x)
    (topr : ∀ m f g, g ∈ π.van (J m) → (∀ p ∈ S m, π.r g p = 0) → Top m f → Top m (f + g))
    (top : π.cmp (Pic.dg fun m f => ¬ Top m f) (A.o log) (A.o log) χ = 0) (η0 : 0 ≤ η) (h1 : η ≤ η1) (h2 : η1 ≤ 1 / 1000) :
    nn (cut (fun x => ρ.fail (ρ.ϖ x.2.2 x.2.1)) χ) ≤ (2 * k0 * (2.1 * √η1)) ^ 2 +
      (a + 2 * (π.iota * A.u + 1 : ℕ) * (2.1 * √η1) * √n) ^ 2 + 2 * η + 2 * η1 * n + b ^ 2 := by
  have t1 := ρ.top h pre topr top h2
  have t3 := ρ.bad h hj room h2
  have t5 := ρ.bot h hj (η0.trans h1)
  have t4 : ∑ r, 2 * η * nn (ρ.at r χ) ≤ 2 * η := by
    rw [← mul_sum]; simp only [Record.at, cut_fibres]; exact mul_le_of_le_one_right (by positivity) h.norm
  have t6 : nn (cut (fun x => A.Unc (log x.2.2) x.2.1) χ) ≤ b ^ 2 := by
    rw [← nr_sq]; exact pow_le_pow_left₀ (nr0 _) h.unc 2
  have per : ∀ r, nn (ρ.at r (cut (fun x => ρ.fail (ρ.ϖ x.2.2 x.2.1) ∧ ¬ ρ.unc (ρ.ϖ x.2.2 x.2.1)) χ)) ≤
      nn (π.cmp (Pic.dg fun m f => ¬ Top m f) (A.o log) (A.o log) (ρ.at r χ)) +
      ∑ x, nn (A.cW log x (ρ.at r (cut (fun y => A.Pb log x y.2.2 y.2.1) χ))) + 2 * η * nn (ρ.at r χ) +
      ∑ i, if i ≠ A.app then nn (cut (fun x => x.2.1 i = none) (π.comp (A.o log) *ᵥ ρ.at r χ)) else 0 := fun r => by
    by_cases k : ρ.fail r ∧ ¬ ρ.unc r
    · refine le_trans ?_ (ρ.split h η0 r k.1 k.2)
      rw [Record.at, cut_cut]; exact cut_mono fun _ _ e => e.1
    · have := nn0 (ρ.at r χ)
      refine le_trans (b := 0) (le_of_eq ?_) (add_nonneg (add_nonneg (add_nonneg (nn0 _) (sum_nonneg fun _ _ => nn0 _))
        (by positivity)) (sum_nonneg fun i _ => ?_))
      · rw [Record.at, cut_cut, nn_cut]; exact sum_eq_zero fun x _ => by rw [if_neg]; rintro ⟨rfl, e⟩; exact k e
      · split_ifs; exacts [nn0 _, le_rfl]
  have s1 := sum_le_sum fun r (_ : r ∈ univ) => per r
  simp only [sum_add_distrib] at s1
  rw [show ∑ r, nn (ρ.at r (cut (fun x => ρ.fail (ρ.ϖ x.2.2 x.2.1) ∧ ¬ ρ.unc (ρ.ϖ x.2.2 x.2.1)) χ)) = _ from cut_fibres _ _] at s1
  have s2 := cut_or (fun x : Ix C cl Y M => ρ.fail (ρ.ϖ x.2.2 x.2.1) ∧ ¬ ρ.unc (ρ.ϖ x.2.2 x.2.1)) (fun x => A.Unc (log x.2.2) x.2.1) χ
  have s3 := cut_mono (v := χ) (E := fun x => ρ.fail (ρ.ϖ x.2.2 x.2.1))
    (E' := fun x => (ρ.fail (ρ.ϖ x.2.2 x.2.1) ∧ ¬ ρ.unc (ρ.ϖ x.2.2 x.2.1)) ∨ A.Unc (log x.2.2) x.2.1)
    fun x _ f => by by_cases u : ρ.unc (ρ.ϖ x.2.2 x.2.1); exacts [.inr (ρ.unc_ok _ _ u), .inl ⟨f, u⟩]
  linarith
end Ana
end QueryPcd
