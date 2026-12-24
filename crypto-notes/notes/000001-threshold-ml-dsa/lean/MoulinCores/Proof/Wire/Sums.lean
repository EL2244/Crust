import MoulinCores.Proof.Wire.Plan
import SeedEngine.Proof.SharingTools

/-! # Sums of weighted points and of blinded products

The weighted points of `f + 1` or more senders sum to the values, and the blinded terms of `2f + 1` or more to key plus blind times wire. The
terms of holders in `C⁺` read the named points alone. `entry O` keeps the entries of a message whose senders are `O`. -/
noncomputable section
namespace MoulinCores.Wire.Sums
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party}

/-! ## One value -/
theorem shares_point (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) (t : Tested) (h : R.Held t) (v : R.Λ t) :
    (R.pts t).Shares (R.slot t h.1) Set.univ #C' (fun j => R.pointOf C' j t h v) v := Points.shares_fill (hs t h.1) _ _ _ _
theorem sum_point (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) {O : Finset p.Party} (hO : #C' < #O) (t : Tested) (h : R.Held t) (v : R.Λ t) :
    ∑ j ∈ O, (R.pts t).weight (R.slot t h.1) O j * R.pointOf C' j t h v = v :=
  (shares_point hs t h v).interpolate (Set.subset_univ _) hO
theorem sum_product (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) {O : Finset p.Party} (hO : 2 * #C' < #O) (t : Tested) (h : R.Held t)
    (y : p.Party → R.Λ t) (b v : R.Λ t) :
    ∑ j ∈ O, (R.pts t).weight (R.slot t h.1) O j * R.pointOf C' j t (h.1, y) b * R.pointOf C' j t h v = b * v := by
  simp only [mul_assoc]
  exact ((shares_point hs t (h.1, y) b).mul_two (shares_point hs t h v)).interpolate (Set.subset_univ _) hO
theorem point_mem (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) {j : p.Party} (hj : j ∈ C') (t : Tested) (h : R.Held t) (v : R.Λ t) :
    R.pointOf C' j t h v = h.2 j := Points.fill_mem (hs t h.1) v h.2 hj

/-! ## Families of outputs that sum entry by entry -/
/-- The outputs `o j` of the senders `O` sum to `b t` times the outputs `v`, in each ring `t`. -/
structure Adds (O : Finset p.Party) (o : p.Party → R.Values) (b : ∀ t, R.Λ t) (v : R.Values) : Prop where
  top : ∀ e, ∑ j ∈ O, (o j).top e = b _ * v.top e
  point : ∀ e, ∑ j ∈ O, (o j).point e = b _ * v.point e
  s₁ : ∀ e, ∑ j ∈ O, (o j).s₁ e = b _ * v.s₁ e
  s₂ : ∀ e, ∑ j ∈ O, (o j).s₂ e = b _ * v.s₂ e
  product : ∀ e, ∑ j ∈ O, (o j).product e = b _ * v.product e
  gamma : ∀ e, ∑ j ∈ O, (o j).gamma e = b _ * v.gamma e
  mask : ∑ j ∈ O, (o j).mask = b _ * v.mask
  cells : ∀ e, ∑ j ∈ O, (o j).cells e = b _ * v.cells e
theorem adds_zip {O : Finset p.Party} (h : R.Holds) (v : R.Values) {g : p.Party → ∀ t, R.Held t → R.Λ t → R.Λ t} {b : ∀ t, R.Λ t}
    (e : ∀ t a x, ∑ j ∈ O, g j t a x = b t * x) : Adds O (fun j => h.zip v (g j)) b v :=
  ⟨fun _ => e .., fun _ => e .., fun _ => e .., fun _ => e .., fun _ => e .., fun _ => e .., e .., fun _ => e ..⟩
theorem sum_scale {S : Type} [CommRing S] {n : ℕ} {O : Finset p.Party} {x : p.Party → Vec n S} {b : S} {v : Vec n S}
    (e : ∀ i, ∑ j ∈ O, x j i = b * v i) (c : Chal) (i : Fin (n * 256)) : ∑ j ∈ O, scale c (x j) i = b * scale c v i := by
  have : ∑ j ∈ O, x j = b • v := funext fun i => by rw [Finset.sum_apply, e]; rfl
  rw [← Finset.sum_apply, ← scale_sum, this, scale_smul]; rfl
namespace Adds
variable {O : Finset p.Party} {o one : p.Party → R.Values} {b : ∀ t, R.Λ t} {v : R.Values}
theorem low (a : Adds O o b v) (c : Chal) (i : Place) : ∑ j ∈ O, (o j).low c i = b _ * v.low c i := by
  have := sum_scale (n := 6) a.s₂ c i
  simp only [Rings.Outputs.low, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, sum_sub_distrib, ← mul_sum, a.point, this]; ring
theorem masked (a : Adds O o b v) (c : Chal) : ∑ j ∈ O, (o j).masked c = b _ * v.masked c := by
  simp only [Rings.Outputs.masked, sum_add_distrib, ← mul_sum, a.mask]
  rw [sum_comm, sum_comm (s := O)]
  simp only [← mul_sum, a.product, a.gamma, mul_add, mul_left_comm _ (b _)]
theorem passes (a : Adds O o b v) (D : Fp) : ∑ j ∈ O, (o j).passes D = b _ * v.passes D := by
  simp only [Rings.Outputs.passes]
  rw [sum_comm]
  simp only [a.cells, mul_sum]
theorem shift (a : Adds O o 1 v) (c : Chal) : ∑ j ∈ O, (o j).shift c = v.shift c := funext fun i => by
  have := sum_scale (n := 5) a.s₁ c i
  simp only [Rings.Outputs.shift, Finset.sum_apply, ← map_sum, this, Pi.one_apply, one_mul]
theorem wires (a : Adds O o b v) (a' : Adds O one b 1) (χ : R.Weights) (lead : High) (w : View) (t : Tested) :
    ∑ j ∈ O, R.wires χ lead w (o j) (one j) t = b t * R.wires χ lead w v 1 t := by
  cases t
  · simp only [Rings.wires]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [← mul_sum, sum_sub_distrib, a.top, a'.top]; ring
  · simp only [Rings.wires]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [← mul_sum, sum_sub_distrib, a.low, a'.point]; ring
  · simp only [Rings.wires, ← mul_sum, sum_sub_distrib, a.masked, a'.mask]; ring
  · simp only [Rings.wires, sum_sub_distrib, a.passes, a'.cells]; ring
end Adds

theorem adds_weighted (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) {O : Finset p.Party} (hO : #C' < #O) (h : R.Holds) (v : R.Values) :
    Adds O (fun j => R.weighted C' O j h v) 1 v := adds_zip h v fun t a x => by rw [sum_point hs hO, Pi.one_apply, one_mul]
/-- **Key plus blind times wire.** -/
theorem sum_blinded (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) {c : p.Crew} (hO : 2 * #C' < #(p.signers c)) (s : R.Secrets) (m : R.Marks)
    (χ : R.Weights) (lead : High) (w : View) (h : R.Holds) (v : R.Values) (t : Tested) (n : Fin (p.f + 1)) :
    ∑ j ∈ p.signers c, R.blinded C' c s m χ lead w h v j t n = R.keys C' c s m n t + (s t n).2 * R.wires χ lead w v 1 t := by
  simp only [Rings.blinded, sum_add_distrib]
  rw [sum_point hs (by omega)]
  congr 1
  refine Adds.wires (b := fun t => (s t n).2) (adds_zip h v fun t a x => sum_product hs hO t a _ _ x) ?_ χ lead w t
  have e (t : Tested) (a : R.Held t) : ∑ j ∈ p.signers c, (R.pts t).weight (R.slot t a.1) (p.signers c) j *
      R.pointOf C' j t (a.1, (m t n).2.2 a.1) (s t n).2 = (s t n).2 * 1 := by
    rw [mul_one]; exact sum_point (C' := C') (O := p.signers c) hs (by omega) t (a.1, (m t n).2.2 a.1) (s t n).2
  exact ⟨fun _ => e .., fun _ => e .., fun _ => e .., fun _ => e .., fun _ => e .., fun _ => e .., e .., fun _ => e ..⟩

/-! ## The terms of `C⁺` -/
theorem weighted_mem (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) {j : p.Party} (hj : j ∈ C') (O : Finset p.Party) (h : R.Holds)
    (v v' : R.Values) : R.weighted C' O j h v = R.weighted C' O j h v' := by
  simp only [Rings.weighted, Rings.Outputs.zip, point_mem hs hj]
theorem blinded_mem (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) {j : p.Party} (hj : j ∈ C') (c : p.Crew) (s s' : R.Secrets) (m : R.Marks)
    (χ : R.Weights) (lead : High) (w : View) (h : R.Holds) (v v' : R.Values) :
    R.blinded C' c s m χ lead w h v j = R.blinded C' c s' m χ lead w h v' j := by
  funext t n
  simp only [Rings.blinded, Rings.Outputs.zip, point_mem hs hj]
/-- The term of a holder in `C⁺` reads no value and no secret. -/
theorem term_mem (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) {j : p.Party} (hj : j ∈ C') (σ : Setting R) (v v' : R.Values) (y : Vec 5 Fq)
    (s s' : R.Secrets) (χ : R.Weights) (l : Label) (O : Finset p.Party) : term C' σ v y (s, χ) j l O = term C' σ v' y (s', χ) j l O := by
  cases l <;> simp only [term, weighted_mem hs hj O σ.holds v v']
  rw [blinded_mem hs hj σ.crew s s' σ.marks χ σ.lead _ σ.holds v v']

/-! ## The values of a job -/
variable (J : Job R)
theorem values_low (c : Chal) (i : Place) : J.values.low c i = R.upLow (J.low c i) := by
  simp only [Rings.Outputs.low, Job.values, Job.low, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, map_sub, map_mul, map_scale, map_ofNat, modq]
theorem values_masked (c : Chal) : J.values.masked c = R.upMask (J.masked c) := by
  simp only [Rings.Outputs.masked, Job.values, Job.masked, map_add, map_sum, map_mul, map_intCast, map_natCast, Int.cast_sum, Int.cast_mul]
theorem values_shift {ε : ℝ} (hR : R.Ok ε) (c : Chal) : J.values.shift c = scale c (modq J.fixed.key.1) := funext fun i => by
  have := map_scale R.upLow c (modq J.fixed.key.1) i
  simp only [modq] at this
  simp only [Rings.Outputs.shift, Job.values, ← this, hR.back.2.1]

/-! ## Entries by their senders -/
/-- The entries of a message whose senders are `O`. -/
def entry (c : p.Crew) (O : Finset p.Party) : (l : Label) → l.Msg R →+ l.Msg R
  | .top .. => { toFun x e := if p.openers c (p.slot e.1) = O then x e else 0
                 map_zero' := by funext e; simp
                 map_add' x y := by funext e; simp only [Pi.add_apply]; split_ifs <;> simp }
  | .stage _ s _ => { toFun x := (fun i => if p.stage (p.slot i) = s ∧ p.openers c (p.slot i) = O then x.1 i else 0,
                        if s = p.last ∧ p.signers c = O then x.2 else 0)
                      map_zero' := by ext <;> simp
                      map_add' x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp }
  | .release .. => if p.signers c = O then .id _ else 0
theorem gather_eq {c : p.Crew} {j : p.Party} (hj : j ∈ p.signers c) (l : Label) (g : Finset p.Party → l.Msg R) :
    l.gather c j g = ∑ O with j ∈ O, entry c O l (g O) := by
  cases l with
  | top a m =>
    funext e
    simp only [Label.gather, entry, Finset.sum_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_ite_eq, mem_filter, mem_univ, true_and]
  | stage a s v =>
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [Label.gather, entry, Prod.fst_sum, Finset.sum_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      by_cases h : p.stage (p.slot i) = s <;> simp [h]
    · simp only [Label.gather, entry, Prod.snd_sum, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      by_cases h : s = p.last <;> simp [h, hj]
  | release a v =>
    simp only [Label.gather, entry]
    rw [sum_eq_single_of_mem (p.signers c) (by simpa using hj) fun O _ h => by rw [if_neg h.symm]; rfl, if_pos rfl]; rfl
theorem entry_entry (c : p.Crew) (O O' : Finset p.Party) (l : Label) (x : l.Msg R) :
    entry c O l (entry c O' l x) = if O = O' then entry c O l x else 0 := by
  cases l with
  | top a m =>
    funext e
    simp only [entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_apply, Pi.zero_apply]
    split_ifs <;> simp_all
  | stage a s v =>
    refine Prod.ext (funext fun i => ?_) ?_ <;> simp only [entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs <;> simp_all
  | release a v => simp only [entry]; split_ifs <;> simp_all
theorem entry_gather {c : p.Crew} {j : p.Party} (hj : j ∈ p.signers c) {O : Finset p.Party} (hO : j ∈ O) (l : Label)
    (g : Finset p.Party → l.Msg R) : entry c O l (l.gather c j g) = entry c O l (g O) := by
  rw [gather_eq hj, map_sum]
  simp only [entry_entry]
  rw [sum_ite_eq, if_pos (by simpa using hO)]
/-- A set that sends no entry, or a set of `f + 1` or more signers. -/
theorem entry_cases (hp : p.Ok) (c : p.Crew) (O : Finset p.Party) (l : Label) :
    entry (R := R) c O l = 0 ∨ (O ⊆ p.signers c ∧ p.f + 1 ≤ #O) := by
  by_cases h : O ⊆ p.signers c ∧ p.f + 1 ≤ #O
  · exact .inr h
  have a (b) : p.openers c b ≠ O := fun e => h (e ▸ hp.openers c b)
  have b : p.signers c ≠ O := fun e => h (e ▸ ⟨subset_rfl, (hp.sizes.2.2 c).symm ▸ hp.sizes.1⟩)
  refine .inl ?_
  cases l with
  | top _ _ => ext x e; simp [entry, a]
  | stage _ _ _ => ext x <;> simp [entry, a, b]
  | release _ _ => simp [entry, b]

/-- **The terms of all senders of an entry sum to the total.** -/
theorem sum_terms {ε : ℝ} (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (hl : J.setting.lead = J.fixed.lead)
    (sχ : R.Secrets × R.Weights) (l : Label) (O : Finset p.Party) :
    entry J.setting.crew O l (∑ i ∈ O \ C, term C' J.setting J.values (J.noise i) sχ i l O + ∑ i ∈ O ∩ C, term C' J.setting 0 0 sχ i l O) =
      entry J.setting.crew O l (J.total C C' sχ l) := by
  rcases entry_cases (R := R) hp J.setting.crew O l with z | ⟨-, hO⟩
  · rw [z]; rfl
  have e : ∑ i ∈ O ∩ C, term C' J.setting 0 0 sχ i l O = ∑ i ∈ O ∩ C, term C' J.setting J.values 0 sχ i l O :=
    sum_congr rfl fun i hi => term_mem hR.slots (hC (mem_inter.1 hi).2) _ _ _ _ _ _ _ _ _
  have a := adds_weighted (C' := C') hR.slots (O := O) (by omega) J.setting.holds J.values
  have split {A : Type} [AddCommMonoid A] (g : p.Party → A) : ∑ i ∈ O \ C, g i + ∑ i ∈ O ∩ C, g i = ∑ i ∈ O, g i := by
    rw [add_comm, sum_inter_add_sum_sdiff]
  rw [e]
  cases l with
  | top _ _ =>
    refine congrArg _ (funext fun e => ?_)
    simp only [term, Pi.add_apply, Finset.sum_apply, ← map_sum, ← map_add, split, a.top, Job.total, Pi.one_apply, one_mul]
    exact hR.back.1 _
  | stage _ _ v =>
    refine congrArg _ (Prod.ext (funext fun i => ?_) ?_)
    · simp only [term, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, ← map_sum, ← map_add, split, a.low, Job.total, Pi.one_apply,
        one_mul, values_low, hR.back.2.1]
    · simp only [term, Prod.snd_add, Prod.snd_sum, ← map_sum, ← map_add, split, a.masked, Job.total, Pi.one_apply, one_mul, values_masked,
        hR.back.2.2]
  | release _ v =>
    simp only [entry]
    split_ifs with h
    · subst h
      refine congrArg _ (Prod.ext (funext fun t => funext fun n => ?_) ?_)
      · have := hp.sizes.2.2 J.setting.crew; have := hR.majority
        simp only [term, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, split, Job.total, hl]
        exact sum_blinded hR.slots (by omega) ..
      · simp only [term, Prod.snd_add, Prod.snd_sum, Job.total, sum_add_distrib, zero_add, add_assoc, split, a.shift, values_shift J hR]
    · rfl

end MoulinCores.Wire.Sums
