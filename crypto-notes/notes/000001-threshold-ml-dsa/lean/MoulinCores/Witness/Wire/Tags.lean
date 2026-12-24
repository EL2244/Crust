import MoulinCores.Witness.Wire.Rings
import MoulinCores.Statement.Wire.First
import Common.Tools.RingSlots

/-! # Short weights and tag keys, and the rings of the first kind

A weight may serve a group of entries that lie along a basis. Bits of the top then form 24 elements, and values modulo 16 form six. Residues
form groups of eleven, or one element for each root of `X^256 + 1`. These keys meet the premises of both kinds. -/
noncomputable section
namespace MoulinCores.Wire.Witness
open Common Finset Function Classical Module SeedEngine SeedEngine.Witness
open scoped ENNReal
attribute [-instance] Slots.primeQ
variable {p : Profile}

/-- The same rings with one weight for each of `m` and `n` groups. Entry `e` enters group `g` with the factor `a g e`. -/
@[reducible] def regroup (R : Rings p) {m n : ℕ} (a : Fin m → Place × Fin R.digits → R.Λ .top) (b : Fin n → Place → R.Λ .low) : Rings p :=
  { R with
    Weights := (Fin m → R.Λ .top) × (Fin n → R.Λ .low)
    weights := inferInstance
    some := inferInstance
    weighTop χ e := ∑ g, χ.1 g * a g e
    weighLow χ i := ∑ g, χ.2 g * b g i }
/-- A nonzero difference leaves some group nonzero. -/
def Parts (R : Rings p) {m n : ℕ} (a : Fin m → Place × Fin R.digits → R.Λ .top) (b : Fin n → Place → R.Λ .low) : Prop :=
  (∀ d d' : Place × Fin R.digits → R.Digit, d ≠ d' → ∃ g, ∑ e, a g e * (R.upTop (d e) - R.upTop (d' e)) ≠ 0) ∧
  ∀ δ : Vec 6 Fq, δ ≠ 0 → ∃ g, ∑ i, b g i * R.upLow (δ i) ≠ 0
theorem sum_groups {Λ ι : Type} [CommRing Λ] [Fintype ι] {m : ℕ} (χ : Fin m → Λ) (a : Fin m → ι → Λ) (δ : ι → Λ) :
    ∑ e, (∑ g, χ g * a g e) * δ e = ∑ g, χ g * ∑ e, a g e * δ e := by
  simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
/-- The bounds on tags. -/
def Tags (R : Rings p) (ε : ℝ) : Prop :=
  (∀ d d' : Place × Fin R.digits → R.Digit, d ≠ d' → ∀ y,
    mean (unif R.Weights) (fun χ => ind (∑ e, R.weighTop χ e * (R.upTop (d e) - R.upTop (d' e)) = y)) ≤ .ofReal ε) ∧
  ∀ δ : Vec 6 Fq, δ ≠ 0 → ∀ y, mean (unif R.Weights) (fun χ => ind (∑ i, R.weighLow χ i * R.upLow (δ i) = y)) ≤ .ofReal ε
theorem regroup_tags {R : Rings p} {ε : ℝ} (l₁ : Large (R.Λ .top) (.ofReal ε)) (l₂ : Large (R.Λ .low) (.ofReal ε)) {m n : ℕ}
    {a : Fin m → Place × Fin R.digits → R.Λ .top} {b : Fin n → Place → R.Λ .low} (h : Parts R a b) : Tags (regroup R a b) ε := by
  refine ⟨fun d d' ne y => ?_, fun δ ne y => ?_⟩
  · obtain ⟨g, hg⟩ := h.1 d d' ne
    refine le_of_eq_of_le (mean_congr _ fun χ _ => ind_congr ?_) (l₁.beside (B := Fin n → R.Λ .low)
      (δ := fun g => ∑ e, a g e * (R.upTop (d e) - R.upTop (d' e))) hg y)
    rw [← sum_groups]
  · obtain ⟨g, hg⟩ := h.2 δ ne
    refine (mean_unif_prod _).trans_le (mean_le _ fun _ _ => le_of_eq_of_le (mean_congr _ fun χ _ => ind_congr ?_)
      (l₂.weights (δ := fun g => ∑ i, b g i * R.upLow (δ i)) hg y))
    rw [← sum_groups]

/-- Entries along a basis: entry `e` lies in the group `grp e` at the element `pos e`. -/
def along {K ι : Type} [Zero K] {m n : ℕ} (v : Fin n → K) (grp : ι → Fin m) (pos : ι → Fin n) (g : Fin m) (e : ι) : K :=
  if grp e = g then v (pos e) else 0
theorem along_parts {k K ι : Type} [CommRing k] [CommRing K] [Algebra k K] [Fintype ι] {m n : ℕ} {v : Fin n → K} (hv : LinearIndependent k v)
    {grp : ι → Fin m} {pos : ι → Fin n} (inj : ∀ e e', grp e = grp e' → pos e = pos e' → e = e') {δ : ι → k} (ne : δ ≠ 0) :
    ∃ g, ∑ e, along v grp pos g e * algebraMap k K (δ e) ≠ 0 := by
  obtain ⟨e, he⟩ := ne_iff.1 ne
  refine ⟨grp e, fun z => he ?_⟩
  have li := hv.comp (fun x : {x // grp x = grp e} => pos x) fun x y h => Subtype.ext (inj _ _ (x.2.trans y.2.symm) h)
  refine Fintype.linearIndependent_iff.1 li (fun x => δ x) ?_ ⟨e, rfl⟩
  simp only [comp_apply]
  rw [← z, ← sum_subtype (p := fun x => grp x = grp e) {x | grp x = grp e} (by simp) fun x => δ x • v (pos x), sum_filter]
  exact sum_congr rfl fun x _ => by rw [along]; split_ifs <;> simp [Algebra.smul_def, mul_comm]

/-- The first `n` elements of a basis of the field with `r^l` elements. -/
def start (r l n : ℕ) [Fact r.Prime] [NeZero l] (h : n ≤ l) : Fin n → GaloisField r l :=
  finBasisOfFinrankEq (ZMod r) _ (GaloisField.finrank r (NeZero.ne l)) ∘ Fin.castLE h
theorem start_free (r l n : ℕ) [Fact r.Prime] [NeZero l] (h : n ≤ l) : LinearIndependent (ZMod r) (start r l n h) :=
  (Basis.linearIndependent _).comp _ (Fin.castLE_injective h)
/-- The 6,144 bits of the top in 24 groups of 256. -/
def bitGroups (l : ℕ) [NeZero l] (h : 256 ≤ l) : Fin 24 → Place × Fin 4 → GaloisField 2 l :=
  along (start 2 l 256 h) (fun e => ⟨e.1.val / 256 * 4 + e.2.val, by have := e.1.2; have := e.2.2; omega⟩) fun e => e.1.modNat
/-- The 1,536 values modulo 16 in six groups of 256. -/
def wordGroups {l : ℕ} [NeZero l] (G : Galois l) (h : 256 ≤ l) : Fin 6 → Place × Fin 1 → G.R :=
  along (G.basis ∘ Fin.castLE h) (fun e => e.1.divNat) fun e => e.1.modNat
/-- The 1,536 residues in 140 groups of at most eleven. -/
def elevens : Fin 140 → Place → GaloisField q 11 :=
  along (start q 11 11 le_rfl) (fun i => ⟨i.val / 11, by have := i.2; omega⟩) fun i => ⟨i.val % 11, Nat.mod_lt _ (by norm_num)⟩
/-- At each root, the values of the six polynomials form one element. -/
def atRoots (g : Fin 256) (i : Place) : GaloisField q 11 := start q 11 6 (by norm_num) i.divNat * algebraMap Fq _ (Slots.rt g ^ i.modNat.val)

theorem bitGroups_parts (l : ℕ) [NeZero l] (h : 256 ≤ l) (d d' : Place × Fin 4 → ZMod 2) (ne : d ≠ d') :
    ∃ g, ∑ e, bitGroups l h g e * (algebraMap _ _ (d e) - algebraMap _ _ (d' e)) ≠ 0 := by
  simp only [← map_sub]
  refine along_parts (start_free 2 l 256 h) (fun e e' a b => ?_) (sub_ne_zero.2 ne)
  have a := congrArg Fin.val a; have b := congrArg Fin.val b; have := e.2.2; have := e'.2.2
  simp only [Fin.coe_modNat] at a b
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem wordGroups_parts {l : ℕ} [NeZero l] (G : Galois l) (h : 256 ≤ l) (d d' : Place × Fin 1 → ZMod 16) (ne : d ≠ d') :
    ∃ g, ∑ e, wordGroups G h g e * (algebraMap _ _ (d e) - algebraMap _ _ (d' e)) ≠ 0 := by
  simp only [← map_sub]
  refine along_parts (G.basis.linearIndependent.comp _ (Fin.castLE_injective h)) (fun e e' a b => ?_) (sub_ne_zero.2 ne)
  have a := congrArg Fin.val a; have b := congrArg Fin.val b
  simp only [Fin.coe_modNat, Fin.coe_divNat] at a b
  exact Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _)
theorem elevens_parts (δ : Vec 6 Fq) (ne : δ ≠ 0) : ∃ g, ∑ i, elevens g i * algebraMap _ _ (δ i) ≠ 0 := by
  refine along_parts (start_free q 11 11 le_rfl) (fun e e' a b => ?_) ne
  have a := congrArg Fin.val a; have b := congrArg Fin.val b
  exact Fin.ext (by simp only at a b; omega)
theorem atRoots_parts (δ : Vec 6 Fq) (ne : δ ≠ 0) : ∃ g, ∑ i, atRoots g i * algebraMap _ _ (δ i) ≠ 0 := by
  by_contra z
  push Not at z
  refine ne (Slots.ext_ev fun r g => ?_)
  have := Fintype.linearIndependent_iff.1 (start_free q 11 6 (by norm_num)) (fun r => Slots.ev (Slots.rt g) (Slots.elt δ r)) (by
    rw [← z g, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    simp only [Slots.ev, Slots.elt, sum_smul, atRoots]
    refine sum_congr rfl fun k _ => ?_
    rw [show (finProdFinEquiv (r, k)).divNat = r from congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, k)),
      show (finProdFinEquiv (r, k)).modNat = k from congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r, k)), Algebra.smul_def, map_mul]
    ring) r
  rw [this]; simp [Slots.ev, Slots.elt]

/-! ## Both kinds -/
theorem regroup_ok {R : Rings p} {ε : ℝ} (h : R.Ok ε) {m n : ℕ} {a : Fin m → Place × Fin R.digits → R.Λ .top} {b : Fin n → Place → R.Λ .low}
    (hP : Parts R a b) : (regroup R a b).Ok ε :=
  let t := regroup_tags (h.large .top) (h.large .low) hP
  ⟨h.majority, h.keepers, h.slots, h.split, h.back, h.large, h.one, fun d d' ne => t.1 d d' ne 0, fun δ ne => t.2 δ ne 0⟩

theorem one_div_le {n : ℕ} (h : 2 ^ 252 ≤ n) : 1 / (n : ℝ) ≤ bits 252 := by
  rw [bits, Real.rpow_neg (by norm_num), show (252 : ℝ) = (252 : ℕ) by norm_num, Real.rpow_natCast, one_div]
  exact inv_anti₀ (by positivity) (by exact_mod_cast h)
theorem card_field (r n : ℕ) [Fact r.Prime] [NeZero n] : Fintype.card (GaloisField r n) = r ^ n := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card r n (NeZero.ne n)]

/-- The rings of proofs/serac.md and proofs/cores.md meet the premises of the first kind, under one weight for each entry and under each grouping. -/
theorem first_ok (hp : p.Ok) (panel : p.Crew → Finset p.Party) (hP : ∀ c, p.signers c ⊆ panel c ∧ 2 * p.f + 1 ≤ #(panel c)) {κ l : ℕ} [NeZero l]
    (hl : 252 ≤ l) (hN : p.N + (κ + 1) ≤ q) (F : Form p.Party (Fin (κ + 1))) (s : Spots p.Party (Fin (κ + 1)) (GaloisField 2 l))
    (split : Injective F.split) (back : ∀ d, F.pr (F.up d) = d) (large : Large F.Top (.ofReal (bits 252))) (size : 2 ^ 252 ≤ Fintype.card F.Top) :
    First.Ok (rings hp hN F s) panel (bits 252) ∧ ∀ (m n : ℕ) a b, Parts (rings hp hN F s) (m := m) (n := n) a b →
      First.Ok (regroup (rings hp hN F s) a b) panel (bits 252) := by
  have base : First.Ok (rings hp hN F s) panel (bits 252) :=
    { panels := hP
      slots := fun
        | .top, a => F.spots.slots.slot a
        | .low, a => (Spots.slots _).slot a
        | .mask, a => (Spots.slots _).slot a
        | .pass, a => s.slots.slot a
      split := split
      back := ⟨back, first_up q 11, first_up prime 6⟩
      fields := ⟨Field.toIsField (GaloisField prime 6), Field.toIsField (GaloisField 2 l)⟩
      large := fun
        | .top => one_div_le size
        | .low => one_div_le (le_of_le_of_eq (by norm_num) (card_field q 11).symm)
        | .mask => one_div_le (le_of_le_of_eq (by norm_num) (card_field prime 6).symm)
        | .pass => one_div_le ((Nat.pow_le_pow_right two_pos hl).trans_eq (card_field 2 l).symm)
      top := fun d d' ne y => by
        obtain ⟨e, he⟩ := ne_iff.1 ne
        exact large.beside (δ := fun e => F.up (d e) - F.up (d' e)) (e := e)
          (sub_ne_zero.2 fun x => he (by simpa only [back] using congrArg F.pr x)) y
      low := fun δ ne y => by
        obtain ⟨i, hi⟩ := ne_iff.1 ne
        refine (mean_unif_prod _).trans_le ?_
        exact mean_le _ fun _ _ => (large_field q 11 (by norm_num)).weights (δ := fun i => algebraMap _ _ (δ i)) (e := i)
          ((map_ne_zero _).2 hi) y }
  refine ⟨base, fun m n a b h => ?_⟩
  have t := regroup_tags (R := rings hp hN F s) large (large_field q 11 (by norm_num)) h
  exact ⟨hP, base.slots, split, base.back, base.fields, base.large, t.1, t.2⟩

/-- A value of `Weights` is `m` and `n` ring elements, and each weight is a sum of these with fixed factors. -/
def Keys (R : Rings p) (m n : ℕ) : Prop := ∃ (e : R.Weights ≃ (Fin m → R.Λ .top) × (Fin n → R.Λ .low))
  (a : Fin m → Place × Fin R.digits → R.Λ .top) (b : Fin n → Place → R.Λ .low),
  ∀ χ, (∀ x, R.weighTop χ x = ∑ g, (e χ).1 g * a g x) ∧ ∀ i, R.weighLow χ i = ∑ g, (e χ).2 g * b g i
/-- The top in bits of the field of degree `l`, or modulo 16 in a Galois ring of degree `l`. -/
def InBits (R : Rings p) (l : ℕ) : Prop := R.digits = 4 ∧ Nat.card R.Digit = 2 ∧ Nonempty (R.Λ .top ≃+* GaloisField 2 l)
def InWords (R : Rings p) (l : ℕ) [NeZero l] : Prop := R.digits = 1 ∧ Nat.card R.Digit = 16 ∧ ∃ G : Galois l, Nonempty (R.Λ .top ≃+* G.R)

open MoulinCores.Witness in
/-- **The row 13 of 25 beside 12, with all 25 holders as the panel, meets the premises of the first kind** at `2^-252`, with tag keys of the sizes in section 2
of proofs/cores.md: 256 elements for the low part, and 24 for bits of the top or six for values modulo 16. The proof takes one element at each root. -/
theorem alone_rings : alone.Ok ∧ (∃ R : Rings alone, First.Ok R (fun _ => univ) (bits 252) ∧ AsInText R 1 5 260 ∧ InBits R 260 ∧ Keys R 24 256) ∧
    ∃ R : Rings alone, First.Ok R (fun _ => univ) (bits 252) ∧ AsInText R 1 5 260 ∧ InWords R 260 ∧ Keys R 6 256 := by
  have hq : alone.N + (0 + 1) ≤ q := by norm_num
  obtain ⟨s, hs⟩ := exists_spots (H := alone.Party) (GaloisField 2 5) (by rw [GaloisField.card 2 5 (by norm_num)]; simp) (0 : Fin (0 + 1))
  obtain ⟨ι⟩ := exists_embedding 2 5 260 (by norm_num)
  obtain ⟨G⟩ := exists_galois 260
  have z : (s.map ι).x (.inr 0) = 0 := (congrArg ι hs).trans (map_zero ι)
  have hP : ∀ c, alone.signers c ⊆ univ ∧ 2 * alone.f + 1 ≤ #(univ : Finset alone.Party) := fun _ => ⟨subset_univ _, by simp⟩
  have a₁ := rings_asInText alone_ok hq (binary (s.map ι)) s ι hs z
  have a₂ := rings_asInText alone_ok hq (cyclic G ((s.map ι).lift G)) s ι hs ((congrArg G.lift z).trans (sub_self _))
  refine ⟨alone_ok, ⟨_, (first_ok alone_ok _ hP (by norm_num) hq (binary (s.map ι)) (s.map ι)
      (by decide : Injective fun (v : ZMod 16) (i : Fin 4) => ((v.val / 2 ^ i.val : ℕ) : ZMod 2)) (first_up 2 260)
      (large_field 2 260 (Nat.pow_le_pow_right two_pos (by norm_num)))
      ((Nat.pow_le_pow_right two_pos (by norm_num)).trans_eq (card_field 2 260).symm)).2 _ _ _ _ ⟨bitGroups_parts 260 (by norm_num), atRoots_parts⟩,
      ⟨a₁.slots, a₁.fields, a₁.points, a₁.keepers⟩, ⟨rfl, by simp, ⟨.refl _⟩⟩, .refl _, _, _, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩,
    _, (first_ok alone_ok _ hP (by norm_num) hq (cyclic G ((s.map ι).lift G)) (s.map ι) (fun _ _ e => congrFun e 0) (repr_algebraMap _ G.first)
      (large_galois G (by norm_num)) (le_of_le_of_eq (by decide +kernel) G.card_eq.symm)).2 _ _ _ _ ⟨wordGroups_parts G (by norm_num), atRoots_parts⟩,
      ⟨a₂.slots, a₂.fields, a₂.points, a₂.keepers⟩, ⟨rfl, by simp, G, ⟨.refl _⟩⟩, .refl _, _, _, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

open MoulinCores.Witness in
/-- **On the row 17 of 25 beside 8 the weights may serve groups:** 24 for the bits of the top and 140 for the low part, on nine slots. The groups of bits ignore
the slots, while the specification forms them slot by slot, 26 or 27 on this row. -/
theorem inRuns_groups : ∃ R : Rings inRuns, R.Ok (bits 252) ∧ AsInText R 9 8 256 ∧ InBits R 256 ∧ Keys R 24 140 := by
  have hq : inRuns.N + (8 + 1) ≤ q := by norm_num
  obtain ⟨s, hs⟩ := exists_spots (H := inRuns.Party) (GaloisField 2 8) (by rw [GaloisField.card 2 8 (by norm_num)]; simp) (0 : Fin (8 + 1))
  obtain ⟨ι⟩ := exists_embedding 2 8 256 (by norm_num)
  have a := rings_asInText inRuns_ok hq (binary (s.map ι)) s ι hs ((congrArg ι hs).trans (map_zero ι))
  exact ⟨_, regroup_ok (rings_ok inRuns_ok (by norm_num) (by norm_num) hq (binary (s.map ι)) (s.map ι)
      (by decide : Injective fun (v : ZMod 16) (i : Fin 4) => ((v.val / 2 ^ i.val : ℕ) : ZMod 2)) (first_up 2 256) (large_field 2 256 (Nat.pow_le_pow_right two_pos (by norm_num))))
      ⟨bitGroups_parts 256 le_rfl, elevens_parts⟩, ⟨a.slots, a.fields, a.points, a.keepers⟩, ⟨rfl, by simp, ⟨.refl _⟩⟩, .refl _, _, _, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

end MoulinCores.Wire.Witness
