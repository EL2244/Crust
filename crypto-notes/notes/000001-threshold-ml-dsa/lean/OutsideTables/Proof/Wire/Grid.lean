import OutsideTables.Statement.Wire.Translator
import SeedEngine.Proof.SharingTools

/-! # Sharings of vectors: filling, packing and weighing -/
noncomputable section
namespace OutsideTables.Wire
open Common SeedEngine Finset Function Classical Polynomial
open MoulinTables (Position)

namespace Grid
variable {H σ F V V' V'' : Type} [CommRing F] [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V'] [AddCommGroup V''] [Module F V'']
  {G : Grid H σ F} {s : σ} {d d' : ℕ} {y y' : H → V} {v v' : V}

/-- The points `y` lie on a polynomial of degree at most `d`, with coefficients in `V` and the value `v` at the slot `s`. -/
def Fits (G : Grid H σ F) (s : σ) (d : ℕ) (y : H → V) (v : V) : Prop :=
  ∃ (ι : Type) (t : Finset ι) (g : ι → F[X]) (c : ι → V), (∀ i ∈ t, (g i).natDegree ≤ d) ∧
    (∀ a, y a = ∑ i ∈ t, (g i).eval (G.pts.x a) • c i) ∧ v = ∑ i ∈ t, (g i).eval (G.slots.x s) • c i

namespace Fits
theorem congr (h : G.Fits s d y v) (hy : ∀ a, y a = y' a) (hv : v = v') : G.Fits s d y' v' := by
  obtain rfl : y = y' := funext hy
  exact hv ▸ h
theorem mono (h : G.Fits s d y v) (hd : d ≤ d') : G.Fits s d' y v := by
  obtain ⟨ι, t, g, c, a, b⟩ := h
  exact ⟨ι, t, g, c, fun i hi => (a i hi).trans hd, b⟩
theorem zero (G : Grid H σ F) (s : σ) (d : ℕ) : G.Fits s d (fun _ => (0 : V)) 0 := ⟨Empty, ∅, fun _ => 0, fun _ => 0, by simp, by simp, by simp⟩
theorem add (h : G.Fits s d y v) (h' : G.Fits s d y' v') : G.Fits s d (fun a => y a + y' a) (v + v') := by
  obtain ⟨ι, t, g, c, a₁, a₂, a₃⟩ := h
  obtain ⟨ι', t', g', c', b₁, b₂, b₃⟩ := h'
  refine ⟨ι ⊕ ι', t.disjSum t', Sum.elim g g', Sum.elim c c', ?_, fun a => by simp [sum_disjSum, a₂, b₂], by simp [sum_disjSum, a₃, b₃]⟩
  rintro (i | i) hi
  exacts [a₁ i (by simpa using hi), b₁ i (by simpa using hi)]
theorem map (f : V →ₗ[F] V') (h : G.Fits s d y v) : G.Fits s d (fun a => f (y a)) (f v) := by
  obtain ⟨ι, t, g, c, a₁, a₂, a₃⟩ := h
  exact ⟨ι, t, g, fun i => f (c i), a₁, fun a => by simp [a₂], by simp [a₃]⟩
/-- A bilinear map adds the degrees. -/
theorem bilin (f : V →ₗ[F] V' →ₗ[F] V'') {z : H → V'} {w : V'} (h : G.Fits s d y v) (h' : G.Fits s d' z w) :
    G.Fits s (d + d') (fun a => f (y a) (z a)) (f v w) := by
  obtain ⟨ι, t, g, c, a₁, a₂, a₃⟩ := h
  obtain ⟨ι', t', g', c', b₁, b₂, b₃⟩ := h'
  have e (x : F) : f (∑ i ∈ t, (g i).eval x • c i) (∑ i ∈ t', (g' i).eval x • c' i) =
      ∑ i ∈ t ×ˢ t', (g i.1 * g' i.2).eval x • f (c i.1) (c' i.2) := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, sum_product, eval_mul, smul_sum, smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]
  refine ⟨ι × ι', t ×ˢ t', fun i => g i.1 * g' i.2, fun i => f (c i.1) (c' i.2), fun i hi => ?_, fun a => by beta_reduce; rw [a₂, b₂, e], by rw [a₃, b₃, e]⟩
  exact natDegree_mul_le.trans (add_le_add (a₁ _ (mem_product.1 hi).1) (b₁ _ (mem_product.1 hi).2))
theorem sum {ι : Type} (t : Finset ι) {y : ι → H → V} {v : ι → V} (h : ∀ i ∈ t, G.Fits s d (y i) (v i)) :
    G.Fits s d (fun a => ∑ i ∈ t, y i a) (∑ i ∈ t, v i) := by
  induction t using Finset.induction_on with
  | empty => simpa using zero G s d
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
theorem prod {z : H → V'} {w : V'} (h : G.Fits s d y v) (h' : G.Fits s d z w) : G.Fits s d (fun a => (y a, z a)) (v, w) :=
  ((h.map (LinearMap.inl F V V')).add (h'.map (LinearMap.inr F V V'))).congr (by simp) (by simp)
theorem pi {ι : Type} [Fintype ι] {y : H → ι → V} {v : ι → V} (h : ∀ i, G.Fits s d (y · i) (v i)) : G.Fits s d y v :=
  (sum univ fun i _ => (h i).map (LinearMap.single F (fun _ => V) i)).congr
    (fun a => by simpa using univ_sum_single (y a)) (by simpa using univ_sum_single v)
theorem ite (c : Prop) [Decidable c] (h : G.Fits s d y v) (h' : G.Fits s d y' v') :
    G.Fits s d (fun a => if c then y a else y' a) (if c then v else v') := by split_ifs <;> assumption
theorem fst {y : H → V × V'} {v} (h : G.Fits s d y v) : G.Fits s d (fun a => (y a).1) v.1 := h.map (LinearMap.fst F V V')
theorem snd {y : H → V × V'} {v} (h : G.Fits s d y v) : G.Fits s d (fun a => (y a).2) v.2 := h.map (LinearMap.snd F V V')
theorem apply {ι : Type} {y : H → ι → V} {v} (h : G.Fits s d y v) (i : ι) : G.Fits s d (y · i) (v i) := h.map (LinearMap.proj i)
theorem smul {c : H → F} {e : F} (h : G.Fits s d c e) (h' : G.Fits s d' y v) : G.Fits s (d + d') (fun a => c a • y a) (e • v) :=
  h.bilin (LinearMap.lsmul F V) h'
theorem poly (G : Grid H σ F) (s : σ) {g : F[X]} (hg : g.natDegree ≤ d) : G.Fits s d (fun a => g.eval (G.pts.x a)) (g.eval (G.slots.x s)) :=
  ⟨Unit, univ, fun _ => g, fun _ => 1, fun _ _ => hg, by simp, by simp⟩
/-- A sharing in the ring of scalars. -/
theorem of_shares {c : H → F} {e : F} (h : G.pts.Shares (G.slots.x s) Set.univ d c e) : G.Fits s d c e := by
  obtain ⟨g, a, b, c⟩ := h
  exact (poly G s a).congr (fun j => c j trivial) b
theorem const (G : Grid H σ F) (s : σ) (v : V) : G.Fits s 0 (fun _ => v) v := ⟨Unit, univ, fun _ => 1, fun _ => v, by simp, by simp, by simp⟩
/-- The same points have some value at each slot. -/
theorem moved (h : G.Fits s d y v) (t : σ) : ∃ w, G.Fits t d y w := by
  obtain ⟨ι, u, g, c, a₁, a₂, -⟩ := h
  exact ⟨_, ι, u, g, c, a₁, a₂, rfl⟩
/-- **Interpolation** over more senders than the degree. -/
theorem weigh {O : Finset H} (h : G.Fits s d y v) (hd : d < #O) : G.weigh O ∅ y s = v := by
  obtain ⟨ι, t, g, c, a₁, a₂, a₃⟩ := h
  simp only [Grid.weigh, sdiff_empty, a₂, a₃, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_smul, (Points.Shares.of_poly G.pts (G.slots.x s) Set.univ (a₁ i hi)).interpolate (Set.subset_univ _) hd]
/-- **Packing.** -/
theorem pack {U : Finset σ} {y : σ → H → V} {v : σ → V} (h : ∀ t ∈ U, G.Fits t d (y t) (v t)) (hs : s ∈ U) :
    G.Fits s (#U - 1 + d) (fun a => G.pack U a (y · a)) (v s) := by
  have e (t) (ht : t ∈ U) : G.Fits s (#U - 1 + d) (fun a => G.slots.weight (G.pts.x a) U t • y t a) (if t = s then v s else 0) := by
    have w : G.Fits s (#U - 1) (fun a => G.slots.weight (G.pts.x a) U t) (if t = s then 1 else 0) :=
      (poly G s ((Interp.natDegree_zeros G.slots.x (G.slots.x t) (U.erase t)).trans (card_erase_of_mem ht).le)).congr
        (fun a => Interp.eval_zeros ..) ((Interp.eval_zeros ..).trans (G.slots.weight_point ht hs))
    by_cases q : t = s
    · subst q; simpa using w.smul (h t ht)
    · obtain ⟨u, hu⟩ := (h t ht).moved s
      simpa [q] using w.smul hu
  exact (sum U e).congr (fun _ => rfl) (by simp [hs])
end Fits

theorem fits_fill (h : G.Apart) (s : σ) (B : Finset H) (v : V) (y : H → V) : G.Fits s #B (G.fill s B v y) v := by
  have f (e c) : G.Fits s #B (G.pts.fill (G.slots.x s) B e c) e := .of_shares (Points.shares_fill (h s) _ B e c)
  exact (((f 1 0).smul (.const G s v)).add (.sum B fun l _ => (f 0 (Pi.single l 1)).smul (.const G s (y l)))).congr (fun _ => rfl) (by simp)
/-- At a member of `B` the point is the named one. -/
theorem fill_mem (h : G.Apart) (s : σ) {B : Finset H} (v : V) (y : H → V) {a : H} (ha : a ∈ B) : G.fill s B v y a = y a := by
  simp only [fill, Points.fill_mem (h s) _ _ ha, Pi.zero_apply, zero_smul, zero_add]
  rw [sum_eq_single_of_mem a ha fun l _ e => by rw [Pi.single_eq_of_ne' e, zero_smul]]
  simp
theorem fill_congr (s : σ) {B : Finset H} (v : V) (hy : ∀ l ∈ B, y l = y' l) : G.fill s B v y = G.fill s B v y' :=
  funext fun _ => congrArg _ (sum_congr rfl fun l hl => by rw [hy l hl])
/-- A linear map commutes with filling. -/
theorem map_fill (f : V →ₗ[F] V') (s : σ) (B : Finset H) (v : V) (y : H → V) (a : H) :
    f (G.fill s B v y a) = G.fill s B (f v) (fun l => f (y l)) a := by simp [fill]
/-- In the ring of scalars this is the filling of points. -/
theorem fill_ring (s : σ) (B : Finset H) (v : F) (y : H → F) (a : H) : G.fill s B v y a = G.pts.fill (G.slots.x s) B v y a := by
  simp only [fill, Points.fill, one_mul, zero_mul, zero_add, Pi.zero_apply, sum_const_zero, add_zero, smul_eq_mul]
  rw [mul_comm]
  refine congrArg _ (sum_congr rfl fun l hl => ?_)
  rw [sum_eq_single_of_mem l hl fun m _ e => by rw [Pi.single_eq_of_ne e, zero_mul]]
  simp [mul_comm]
/-- The weighed rows of all senders give the value of each slot. -/
theorem weigh_pack {U : Finset σ} {O : Finset H} {y : σ → H → V} {v : σ → V} (h : ∀ t ∈ U, G.Fits t d (y t) (v t)) (hs : s ∈ U)
    (hd : d + #U ≤ #O) : G.weigh O ∅ (fun a => G.pack U a (y · a)) s = v s :=
  (Fits.pack h hs).weigh (by have := card_pos.2 ⟨s, hs⟩; omega)
theorem weigh_add (O E : Finset H) (r r' : H → V) (s : σ) : G.weigh O E (fun a => r a + r' a) s = G.weigh O E r s + G.weigh O E r' s := by
  simp [weigh, sum_add_distrib]
theorem weigh_sub (O E : Finset H) (r r' : H → V) (s : σ) : G.weigh O E (fun a => r a - r' a) s = G.weigh O E r s - G.weigh O E r' s := by
  simp [weigh, smul_sub]
theorem weigh_sum {ι : Type} (O E : Finset H) (t : Finset ι) (r : ι → H → V) (s : σ) :
    G.weigh O E (fun a => ∑ i ∈ t, r i a) s = ∑ i ∈ t, G.weigh O E (r i) s := by
  simp only [weigh, smul_sum]; exact sum_comm
theorem weigh_congr {O E : Finset H} {r r' : H → V} (h : ∀ a ∈ O, a ∉ E → r a = r' a) (s : σ) : G.weigh O E r s = G.weigh O E r' s :=
  sum_congr rfl fun a ha => by rw [h a (mem_sdiff.1 ha).1 (mem_sdiff.1 ha).2]
/-- Leaving senders out is setting their values to zero. -/
theorem weigh_off (O E : Finset H) (r : H → V) (s : σ) : G.weigh O E r s = G.weigh O ∅ (fun a => if a ∈ E then 0 else r a) s := by
  simp only [weigh, sdiff_empty, smul_ite, smul_zero]
  rw [sum_ite, sum_const_zero, zero_add, filter_not, filter_mem_eq_inter, sdiff_inter_self_left]
end Grid

variable {p : Profile} {R : Rings p} {ε ε' : ℝ}
theorem slotOf_add (t : ℕ) (s : Slot R) : slotOf (R := R) (R.κ * t + s) = s := by
  ext; simp [slotOf, Nat.mod_eq_of_lt s.2]
theorem div_add_slotOf (i : ℕ) : R.κ * (i / R.κ) + (slotOf (R := R) i).val = i := by simp [slotOf, Nat.div_add_mod]
theorem Rings.Ok.grid (h : R.Ok ε ε') (k : Kind) : (k.grid R).Apart := by
  cases k <;> first | exact h.apart.1 | exact h.apart.2.1 | exact h.apart.2.2.1

namespace Mine
variable (h : R.Ok ε ε') (m : Mine R) (C' : Finset p.Helper) (slot : ℕ → Slot R) (y : p.Helper → Mine R)
include h
/-- At a member of `C⁺` the points are the named ones. -/
theorem fill_mem {a : p.Helper} (ha : a ∈ C') : m.fill C' slot y a = y a := by
  obtain ⟨q, P, K, g₁, g₂⟩ := h.apart
  simp only [fill, Grid.fill_mem q _ _ _ ha, Grid.fill_mem P _ _ _ ha, Grid.fill_mem K _ _ _ ha, Grid.fill_mem g₁ _ _ _ ha, Grid.fill_mem g₂ _ _ _ ha]
/-- Wires have degree `#C⁺`, and products twice this degree. -/
theorem fits_vectors (kits : ℕ) (z : Home p) (k : Kind) {s : Slot R} (hs : s ∈ k.slots R) :
    (k.grid R).Fits s (k.degree * #C') (fun a => (m.fill C' slot y a).vectors kits z k s) (m.vectors kits z k s) := by
  obtain ⟨q, P, K, -⟩ := h.apart
  have lockP := Grid.fits_fill P s C' (m.lock s).1 fun l => ((y l).lock s).1
  have lock2 := Grid.fits_fill K s C' (m.lock s).2 fun l => ((y l).lock s).2
  have two : 2 * #C' = #C' + #C' := two_mul _
  have one : #C' ≤ 1 * #C' := (one_mul _).ge
  have u (t : Fin 256) : R.gridP.Fits s #C' (fun a => (m.fill C' slot y a).vectors kits z .second s t) (m.vectors kits z .second s t) := by
    cases z <;> simp only [vectors] <;> try exact .zero ..
    split_ifs with lt
    · simpa only [fill, slotOf_add] using Grid.fits_fill P s C' _ _
    · exact .zero ..
  have wP : R.gridP.Fits s #C' (fun a => (m.fill C' slot y a).vectors kits z .wiresP s) (m.vectors kits z .wiresP s) := by
    cases z <;> simp only [vectors] <;> try exact .zero ..
    split_ifs with lt
    · simpa only [fill, Nat.unpair_pair, slotOf_add] using Grid.fits_fill P s C' _ _
    · exact .zero ..
  have w2 : R.gridK.Fits s #C' (fun a => (m.fill C' slot y a).vectors kits z .wires2 s) (m.vectors kits z .wires2 s) := by
    cases z <;> simp only [vectors] <;> try exact .zero ..
    split_ifs with lt
    · simpa only [fill, Nat.unpair_pair, slotOf_add] using Grid.fits_fill K s C' _ _
    · exact .zero ..
  cases k
  case key => obtain rfl : s = 0 := by simpa [Kind.slots, Kind.group] using hs
              exact (Grid.fits_fill q 0 C' _ _).mono one
  case keyP => obtain rfl : s = 0 := by simpa [Kind.slots, Kind.group] using hs
               exact ((Grid.fits_fill P 0 C' m.gram _).prod lockP).mono one
  case key2 => exact lock2.mono one
  case keyProd => obtain rfl : s = 0 := by simpa [Kind.slots, Kind.group] using hs
                  exact .pi fun i => two ▸ ((Grid.fits_fill P 0 C' m.gram _).apply i).smul lockP
  case second => exact (Grid.Fits.pi u).mono one
  case secondProd => exact .pi fun t => two ▸ (u t).smul lockP
  case wiresP => exact wP.mono one
  case wires2 => exact w2.mono one
  case prodP => exact two ▸ (wP.fst.smul lockP).prod (.pi fun i => (wP.snd.snd.apply i).bilin R.circ wP.snd.fst)
  case prod2 =>
    refine two ▸ Grid.Fits.prod (.pi fun j => ?_) (.pi fun i => .pi fun b => ((w2.snd.apply i).apply b).smul (w2.fst.add (.ite _ (.zero ..) lock2)))
    refine lock2.smul ?_
    cases z <;> try exact .zero ..
    dsimp only
    split_ifs with lt
    · simpa only [fill, Nat.unpair_pair, slotOf_add] using (Grid.fits_fill K s C' _ _).apply j
    · exact .zero ..
/-- **The first sums of the rows of all senders weigh to the values.** -/
theorem weigh_packed (hC : #C' = p.h) (kits : ℕ) (z z' : Home p) (k : Kind) {s : Slot R} (hs : s ∈ k.slots R) :
    (k.grid R).weigh (R.senders z' k) ∅ (fun a => (m.fill C' slot y a).packed kits z a k) s = m.vectors kits z k s :=
  Grid.weigh_pack (fun _ ht => fits_vectors h m C' slot y kits z k ht) hs (hC ▸ h.senders z' k)
end Mine

/-! ## Terms -/
theorem along_add {V : Type} [AddCommGroup V] (c) (u u' : Slot R → Fin 256 → V) (g g' r r') :
    along c (u + u') (g + g') (r + r') = along c u g r + along c u' g' r' := by
  simp only [along, Pi.add_apply, smul_add, sum_add_distrib]; abel
theorem term_add (σ σ' : Held R) (π π' : p.Place → Parts R) (e e' : Seeds p) (l : Label R) :
    term (σ + σ') (π + π') (e + e') l = term σ π e l + term σ' π' e' l := by
  cases l
  case list => rfl
  case mask => exact along_add ..
  case «open» =>
    refine Prod.ext ?_ ?_
    · have := along_add (R := R) ‹Pick›.chal (σ .secondProd) (σ' .secondProd) (σ .keyProd 0) (σ' .keyProd 0)
      simp only [term, Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add, this]; abel
    · simp only [term, Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
  case answer =>
    funext t
    refine Prod.ext ?_ (funext fun b => ?_)
    · simp only [term, Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel
    · simp only [term, Pi.add_apply, Prod.fst_add, Prod.snd_add, sum_add_distrib]; ring
  case respond => simp only [term, Pi.add_apply, Prod.fst_add, scale_add, sum_add_distrib]; abel
theorem term_zero (l : Label R) : term (0 : Held R) 0 0 l = 0 := by
  have := term_add (0 : Held R) 0 0 0 0 0 l
  simp only [add_zero] at this
  exact left_eq_add.1 this
/-- The term under a label, as an additive map. -/
def termHom (l : Label R) : Held R × (p.Place → Parts R) × Seeds p →+ l.Msg where
  toFun x := term x.1 x.2.1 x.2.2 l
  map_zero' := term_zero l
  map_add' x y := term_add _ _ _ _ _ _ l
theorem term_sum {ι : Type} (t : Finset ι) (σ : ι → Held R) (π : ι → p.Place → Parts R) (e : ι → Seeds p) (l : Label R) :
    ∑ i ∈ t, term (σ i) (π i) (e i) l = term (∑ i ∈ t, σ i) (∑ i ∈ t, π i) (∑ i ∈ t, e i) l := by
  have := map_sum (termHom l) (fun i => (σ i, π i, e i)) t
  simp only [termHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_sum, Prod.snd_sum] at this
  exact this.symm
theorem term_sub (σ σ' : Held R) (π π' : p.Place → Parts R) (e e' : Seeds p) (l : Label R) :
    term (σ - σ') (π - π') (e - e') l = term σ π e l - term σ' π' e' l := map_sub (termHom l) (σ, π, e) (σ', π', e')
/-- The slots that a term reads: the first one at enrolment, all for `û`, and that of the kit. -/
def Reads (x : Position) (k : Kind) (s : Slot R) : Prop := k.group = 0 ∧ s = 0 ∨ k.group = 1 ∨ k.group = 2 ∧ s = slotOf x.kit.unpair.2
theorem Reads.slots {x : Position} {k : Kind} {s : Slot R} (h : Reads x k s) : s ∈ k.slots R := by
  unfold Kind.slots; split_ifs with g
  · rcases h with h | h | h <;> simp_all
  · exact mem_univ _
theorem term_congr {σ σ' : Held R} {l : Label R} (h : ∀ k s, Reads l.position k s → σ k s = σ' k s) (π e) : term σ π e l = term σ' π e l := by
  have a (k) (g : k.group = 0) := h k 0 (.inl ⟨g, rfl⟩)
  have b (k) (g : k.group = 1) : σ k = σ' k := funext fun s => h k s (.inr (.inl g))
  have c (k) (g : k.group = 2) := h k _ (.inr (.inr ⟨g, rfl⟩))
  cases l <;> simp only [term, a .key rfl, a .keyP rfl, a .key2 rfl, a .keyProd rfl, b .second rfl, b .secondProd rfl, c .wiresP rfl,
    c .wires2 rfl, c .prodP rfl, c .prod2 rfl]
/-- The message of List reads no share. -/
theorem term_list (σ σ' : Held R) (π π' e) (l : Listing p) : term σ π e (.list l) = term σ' π' e (.list l) := rfl

end OutsideTables.Wire
