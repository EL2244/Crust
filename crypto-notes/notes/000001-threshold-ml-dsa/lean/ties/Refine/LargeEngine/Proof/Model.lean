import Refine.LargeEngine.Statement.Model
import Refine.LargeEngine.Proof.Pointed
import Refine.LargeEngine.Proof.Traced
/-! # The ring of points modulo N as a ring of the model -/
noncomputable section
namespace Refine.LargeEngine.Proof.Model
open Finset Classical Polynomial _root_.SeedEngine
open large_engine.base (Ring)
variable (ρ : Ring)

theorem apart {t} (v : Valid t) (a b : Fin t.slots.val ⊕ Fin t.n.val) (ne : a ≠ b) :
    IsUnit (Sum.elim (fun s : Fin _ => slotAt ρ s.val) (fun j : Fin _ => pointAt t ρ j.val) a -
      Sum.elim (fun s : Fin _ => slotAt ρ s.val) (fun j : Fin _ => pointAt t ρ j.val) b) := by
  have p := (pointed_holds ρ).2.2.2.2 t v
  rw [List.pairwise_append, List.pairwise_map, List.pairwise_map] at p
  have sym : ∀ {x y : Pt ρ}, IsUnit (x - y) → IsUnit (y - x) := fun h => by rw [← neg_sub]; exact h.neg
  have one : ∀ {n} {f : ℕ → Pt ρ}, (List.range n).Pairwise (fun a b => IsUnit (f a - f b)) → ∀ a b : Fin n, a ≠ b → IsUnit (f a - f b) := by
    intro n f h a b ne
    rw [List.pairwise_iff_getElem] at h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l | l
    · simpa using h a b (by simp) (by simp) l
    · exact sym (by simpa using h b a (by simp) (by simp) l)
  have two (s : Fin t.slots.val) (j : Fin t.n.val) := p.2.2 (slotAt ρ s) (List.mem_map.2 ⟨s, by simp, rfl⟩) (pointAt t ρ j)
    (List.mem_map.2 ⟨j, by simp, rfl⟩)
  rcases a with a | a <;> rcases b with b | b
  · exact one p.1 a b fun e => ne (e ▸ rfl)
  · exact two a b
  · exact sym (two b a)
  · exact one p.2.1 a b fun e => ne (e ▸ rfl)

theorem weights {n : ℕ} {R : Type} [CommRing R] (π : Points (Fin n) R) (S : List (Fin n)) (d : S.Nodup) (z : R) (i : Fin S.length) :
    π.weight z S.toFinset S[i] = weightAt (S.map π.x) z i := by
  have : π.weight z S.toFinset S[i] = ∏ l ∈ S.toFinset.erase S[i], (z - π.x l) * Ring.inverse (π.x S[i] - π.x l) := by
    unfold Points.weight; congr!
  rw [this]
  generalize π.x = x
  have get : ∀ k (h : k < S.length), (S.map x).getD k 0 = x S[k] := fun k h => by simp [List.getD, h]
  rw [weightAt, List.length_map, get i i.2]
  symm
  refine prod_bij (fun k hk => S[k]'(mem_range.1 (mem_of_mem_erase hk))) ?_ ?_ ?_ ?_
  · intro k hk
    have lt := mem_range.1 (mem_of_mem_erase hk)
    refine mem_erase.2 ⟨fun e => ne_of_mem_erase hk ((List.Nodup.getElem_inj_iff d).1 e), by simp⟩
  · intro a ha b hb e
    exact (List.Nodup.getElem_inj_iff d).1 e
  · intro l hl
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 (mem_of_mem_erase hl))
    exact ⟨k, mem_erase.2 ⟨fun e => ne_of_mem_erase hl (by subst e; rfl), mem_range.2 lt⟩, rfl⟩
  · intro k hk
    rw [get k (mem_range.1 (mem_of_mem_erase hk))]; rfl

theorem map_weightAt {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (l : List R)
    (u : ∀ i < l.length, ∀ k < l.length, i ≠ k → IsUnit (l.getD i 0 - l.getD k 0)) (z : R) (i : ℕ) (hi : i < l.length) :
    φ (weightAt l z i) = weightAt (l.map φ) (φ z) i := by
  have get : ∀ k, (l.map φ).getD k 0 = φ (l.getD k 0) := fun k => by
    rw [← map_zero φ, List.getD_map]
  rw [weightAt, weightAt, map_prod, List.length_map]
  refine prod_congr rfl fun k hk => ?_
  obtain ⟨w, e⟩ := u i hi k (mem_range.1 (mem_of_mem_erase hk)) (ne_of_mem_erase hk).symm
  rw [map_mul, map_sub, get, get, ← map_sub φ (l.getD i 0), ← e, Ring.inverse_unit]
  exact congrArg _ (Ring.inverse_unit (Units.map φ.toMonoidHom w)).symm

variable (N : ℕ) [above : Fact (1 < N)] [dvd : Fact (N ∣ pub ρ)]

/-- The points modulo N. -/
abbrev Low := AdjoinRoot (modulus ρ X : (ZMod N)[X])

omit above dvd in
theorem monic : (modulus ρ X : (ZMod N)[X]).Monic := by
  by_cases h : ρ = .Q
  · subst h; exact monic_X
  · rw [modulus_eq h]; monicity!
omit dvd in
theorem degree : (modulus ρ X : (ZMod N)[X]).natDegree = coords ρ := by
  by_cases h : ρ = .Q
  · subst h; exact natDegree_X
  · rw [modulus_eq h, coords_eq h]; compute_degree!

def cut : Pt ρ →+* Low ρ N := AdjoinRoot.lift ((AdjoinRoot.of _).comp (ZMod.castHom dvd.out (ZMod N))) (AdjoinRoot.root _) (by
  rw [← coe_eval₂RingHom, modulus_map, coe_eval₂RingHom, eval₂_X, ← AdjoinRoot.mk_X, ← modulus_map, AdjoinRoot.mk_self])

def powers : Module.Basis (Fin (coords ρ)) (ZMod N) (Low ρ N) :=
  (AdjoinRoot.powerBasis' (monic ρ N)).basis.reindex (finCongr (degree ρ N))

theorem powers_eq (c : Fin (coords ρ)) : powers ρ N c = cut ρ N (zed ρ ^ c.val) := by
  simp [powers, zed, cut]; rfl

theorem cut_eq (y : Pt ρ) : cut ρ N y = ∑ d : Fin (coords ρ), (coord ρ y d : ZMod N) • powers ρ N d := by
  conv_lhs => rw [← elem_coord y, elem, sum_range, map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [powers_eq, Algebra.smul_def, map_intCast, map_mul, map_intCast]

theorem repr_eq (y : Pt ρ) (c : Fin (coords ρ)) : (powers ρ N).repr (cut ρ N y) c = (coord ρ y c : ZMod N) := by
  rw [cut_eq]
  simp [Finsupp.single_apply]

theorem onto : Function.Surjective (cut ρ N) := fun x => by
  have : NeZero N := ⟨by have := above.out; omega⟩
  refine ⟨∑ d : Fin (coords ρ), (((powers ρ N).repr x d).val : Pt ρ) * zed ρ ^ d.val, ?_⟩
  conv_rhs => rw [← (powers ρ N).sum_repr x]
  rw [map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [map_mul, map_natCast, ← powers_eq, Algebra.smul_def, ← map_natCast (algebraMap (ZMod N) (Low ρ N)), ZMod.natCast_zmod_val]

def trace : Low ρ N →ₗ[ZMod N] ZMod N := ∑ c, (powers ρ N).coord c ∘ₗ LinearMap.mulLeft _ (powers ρ N c)

theorem trace_eq (y : Pt ρ) : trace ρ N (cut ρ N y) = traceAt ρ 0 y := by
  simp only [trace, traceAt, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, powers_eq, ← map_mul,
    Module.Basis.coord_apply, repr_eq, sum_range, zero_add, Int.cast_sum]

def gram : Matrix (Fin (coords ρ)) (Fin (coords ρ)) (ZMod N) := fun r c => trace ρ N (powers ρ N r * powers ρ N c)

theorem gram_unit : IsUnit (gram ρ N).det := by
  have e : ∀ r c, gram ρ N r c = traceAt ρ (r + c) 1 := fun r c => by
    simp only [gram, powers_eq, ← map_mul, trace_eq, traceAt, mul_one, zero_add, ← pow_add]
    congr 1
    exact sum_congr rfl fun d _ => by congr 2; omega
  by_cases h : ρ = .Q
  · subst h
    have : gram .Q N = 1 := by
      ext r c
      obtain rfl : r = c := Subsingleton.elim (α := Fin 1) r c
      have hr : r.val = 0 := by have := r.2; simp only [coords] at this; omega
      simp [e, traceAt, coords, hr, coord_one_mod]
    simp [this]
  · have u := (traced_holds.1 ρ h).2
    rw [Matrix.isUnit_iff_isUnit_det] at u
    have w := coords_eq h
    have : (gram ρ N).det = ZMod.castHom dvd.out (ZMod N) (Mat.modulo ⟨8, 8, fun r c => traceAt ρ (r + c) 1⟩ (pub ρ)).det := by
      rw [← Matrix.det_reindex_self (finCongr w), RingHom.map_det]
      congr 1
      ext r c
      simp [e, Mat.modulo, -ZMod.castHom_apply]
    rw [this]
    convert u.map (ZMod.castHom dvd.out (ZMod N))

def dual : Module.Basis (Fin (coords ρ)) (ZMod N) (Low ρ N) :=
  (powers ρ N).map (Matrix.toLinearEquiv (powers ρ N) (gram ρ N)⁻¹ (Matrix.isUnit_nonsing_inv_det _ (gram_unit ρ N)))

theorem pairs (r c : Fin (coords ρ)) : trace ρ N (powers ρ N r * dual ρ N c) = if r = c then 1 else 0 := by
  have : dual ρ N c = ∑ d, (gram ρ N)⁻¹ d c • powers ρ N d := by simp [dual, Matrix.toLin_self]
  rw [this, mul_sum, map_sum, ← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ (gram_unit ρ N), Matrix.mul_apply]
  exact sum_congr rfl fun d _ => by rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]; rfl

def inn : (Fin (lanes ρ) → ZMod N) →ₗ[ZMod N] Low ρ N :=
  ∑ b : Fin (lanes ρ), (LinearMap.proj b : _ →ₗ[ZMod N] ZMod N).smulRight (cut ρ N (laneIn ρ b))
def out : Low ρ N →ₗ[ZMod N] Fin (lanes ρ) → ZMod N :=
  LinearMap.pi fun b => ∑ c, (laneOut ρ b c.val : ZMod N) • (powers ρ N).coord c

omit above in
theorem inn_eq (x) : inn ρ N x = ∑ b, x b • cut ρ N (laneIn ρ b) := by simp [inn]
theorem out_eq (y) (b) : out ρ N (cut ρ N y) b = outAt ρ b y := by simp [out, outAt, repr_eq, sum_range]

theorem out_mul (h : ρ ≠ .Huge) (x y) : out ρ N (inn ρ N x * inn ρ N y) = x * y := by
  ext c
  have one (a b : Fin (lanes ρ)) : (outAt ρ c (laneIn ρ a * laneIn ρ b) : ZMod N) = if a = b ∧ b = c then 1 else 0 := by
    have := congrArg (ZMod.castHom dvd.out (ZMod N)) ((laned_holds ρ h).2.1 _ a.is_lt _ b.is_lt _ c.is_lt)
    rw [map_intCast] at this
    simp only [this, Fin.val_inj]
    split <;> simp [-ZMod.castHom_apply]
  simp only [inn_eq, sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  simp only [← map_mul, out_eq, one, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single c (fun a _ ha => sum_eq_zero fun b _ => if_neg (by rintro ⟨rfl, rfl⟩; exact ha rfl)) (by simp),
    sum_eq_single c (fun b _ hb => if_neg fun e => hb e.2) (by simp), if_pos ⟨rfl, rfl⟩]

omit above in
theorem inn_one (h : ρ ≠ .Huge) : inn ρ N 1 = 1 := by
  rw [inn_eq, ← map_one (cut ρ N), ← (laned_holds ρ h).1, sum_range, map_sum]; simp

def ring (h : ρ ≠ .Huge) {t} (v : Valid t) : LargeTables.Ring (Fin t.n.val) (Fin t.slots.val) :=
  have : NeZero N := ⟨by have := above.out; omega⟩
  have : Finite (Low ρ N) := Finite.of_equiv _ (powers ρ N).equivFun.toEquiv.symm
  have far := fun a b ne => (apart ρ v a b ne).map (cut ρ N)
  { N := N, P := Low ρ N, fin := Fintype.ofFinite _
    pts := ⟨fun j => cut ρ N (pointAt t ρ j), fun j l ne => by simpa using far (.inr j) (.inr l) (by simpa)⟩
    slots := ⟨fun s => cut ρ N (slotAt ρ s), fun s j => by simpa using far (.inl s) (.inr j) (by simp),
      fun a b ne => by simpa using far (.inl a) (.inl b) (by simpa)⟩
    w := coords ρ, basis := powers ρ N, dual := dual ρ N, tr := trace ρ N, pairs := pairs ρ N
    Lane := Fin (lanes ρ), inn := inn ρ N, out := out ρ N, out_mul := out_mul ρ N h, inn_one := inn_one ρ N h }

end Refine.LargeEngine.Proof.Model
namespace Refine.LargeEngine.Proof
open Model
theorem modelled_holds : Modelled := fun ρ h N a d t v =>
  have := Fact.mk a
  have := Fact.mk d
  ⟨ring ρ N h v, cut ρ N, .refl _, rfl, rfl, repr_eq ρ N, onto ρ N, fun _ => rfl, fun _ => rfl, trace_eq ρ N, out_eq ρ N, inn_eq ρ N,
    fun S n z i => by
      refine (weights (ring ρ N h v).pts S n _ i).trans (Eq.symm ((map_weightAt (cut ρ N) _ ?_ z i (by simp)).trans ?_))
      · intro a ha b hb ne
        rw [List.length_map] at ha hb
        simpa [List.getD, ha, hb] using apart ρ v (.inr S[a]) (.inr S[b]) (by simpa [n.getElem_inj_iff] using ne)
      · rw [List.map_map]; rfl⟩
end Refine.LargeEngine.Proof
