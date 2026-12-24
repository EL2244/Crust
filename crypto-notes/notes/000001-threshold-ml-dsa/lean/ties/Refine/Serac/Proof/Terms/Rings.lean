import Refine.Serac.Proof.Terms.Lanes
import Refine.Serac.Proof.View.Window
import MoulinCores.Witness.Wire.Tags
/-! # The rings of the code meet the premises of the model -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open serac.profile (Profile)
open Refine.NunatakCores (block deg slotE slotOf atCore byPlace)
open Refine.SeedEngine.Batch (listed)
open Refine.SeedEngine.Proof Refine.SeedEngine.Proof.Rings Refine.Serac.Proof
open Common (Vec mean unif ind mean_congr ind_congr mean_unif_prod mean_le)
open Fips204 (Rq ntt)
open _root_.SeedEngine (Points)
open _root_.MoulinCores (Place bits deviation)
open _root_.MoulinCores.Wire.Witness (Large large_of_red inv_le_bits one_div_le along_parts Tags)
open _root_.MoulinCores.Circuits (bitAt)
variable {p : Profile} {π : Model} {S : ℕ}

theorem even_holds : Even := fun sh sh' layer layer' S d g k => by
  refine ⟨?_, fun label => ⟨fun i => ?_, ?_⟩⟩
  · simp only [common, own, List.filter_filter, g, Bool.and_comm]
  · simp only [padsOf, NunatakCores.Pads.tape, g, k, min_comm, max_comm]
  · simp only [pairTape, g, k, min_comm, max_comm]

theorem place_byPlace {α : Type} [Inhabited α] (f : ℕ → α) (i : Place) : NunatakCores.place (byPlace 6 f) i.val = f i.val := by
  have := i.2
  rw [NunatakCores.place, getElem!_pos _ (i.val / 256) (by omega), getElem!_pos _ (i.val % 256) (by omega)]
  simp [byPlace, Nat.div_add_mod]
theorem digits_holds : Digits := fun p k top i e => by
  simp only [afterTop, place_byPlace, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_add, add_sub_cancel_left, sum_range_succ, sum_range_zero]
  have : ∀ (b : Fin 4 → Bool) (e : Fin 4), bitAt ((((0 : ℕ) : ZMod 16) + (2 ^ 0 * (b 0).toNat : ℕ) + (2 ^ 1 * (b 1).toNat : ℕ) + (2 ^ 2 * (b 2).toNat : ℕ) +
      (2 ^ 3 * (b 3).toNat : ℕ)).val) e.val = (b e).toNat := by decide
  exact this (fun e => top.testBit (1536 * e.val + i.val)) e

/-! ## A profile -/
theorem card_among {n U : ℕ} (hn : n ≤ 32) (hU : U < 2 ^ n) : #(SeedEngine.among n U) = #(members U) := by rw [members_eq hn hU, card_map]
theorem many_places (hp : Row p) (j : ℕ) :
    stages p * opened (blocks p S) j ≤ #{i : Place | (blockAt p S i.val).2.2.testBit j} := by
  obtain ⟨e, -, lo, -⟩ := hp.cores.block_eq
  let A := ((blocks p S).filter (·.2.2.testBit j)).flatMap fun x => List.range' x.1 x.2.1
  have sub : A.Sublist (List.range (block p.cores)) := blocks_tile (S := S) hp ▸ List.filter_sublist.flatMap _
  have nd : A.Nodup := List.nodup_range.sublist sub
  have len : A.length = opened (blocks p S) j := by simp [A, opened, List.length_flatMap]
  rw [← len, ← List.toFinset_card_of_nodup nd, ← card_range (stages p), ← card_product, ← card_map Fin.valEmbedding]
  refine card_le_card_of_injOn (fun x => x.1 * block p.cores + x.2) (fun x hx => ?_) fun x hx y hy h => ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 hx
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 h2)
    obtain ⟨hb, ho⟩ := List.mem_filter.1 hb
    obtain ⟨h3, h4⟩ := List.mem_range'_1.1 h
    have w := blocks_within hp b hb
    have : (x.1 + 1) * block p.cores ≤ stages p * block p.cores := Nat.mul_le_mul_right _ (mem_range.1 h1)
    rw [e, Nat.add_mul] at this
    refine mem_map.2 ⟨⟨x.1 * block p.cores + x.2, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    have k := blockAt_eq hp hb x.1 (k := x.2 - b.1) (by omega)
    rw [show x.1 * block p.cores + b.1 + (x.2 - b.1) = x.1 * block p.cores + x.2 by omega] at k
    rw [k]; exact ho
  · have hx := List.mem_range.1 (sub.subset (List.mem_toFinset.1 (mem_product.1 hx).2))
    have hy := List.mem_range.1 (sub.subset (List.mem_toFinset.1 (mem_product.1 hy).2))
    have a := congrArg (· / block p.cores) h
    simp only [Nat.mul_comm _ (block p.cores), Nat.mul_add_div (by omega : block p.cores > 0), Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy] at a
    exact Prod.ext a (by simp only [add_zero] at a h; rw [a] at h; omega)
/-- Each place is a slot of its own. -/
@[reducible] def model (p : Profile) : Model where
  N := N p
  f := f p
  T := T p
  k := p.scale.val
  r := p.cores.cell_bits.val
  r₂ := kept p
  slots := 6 * 256
  last := stages p - 1
  dev := deviation p.scale.val (max 1 (T p - f p))
  Crew := {S // Chosen p S}
  Named := Unit
  Coins := Unit
  signers c := SeedEngine.among (N p) c.1
  slot i := i
  stage b := b.val / block p.cores
  openers c b := SeedEngine.among (N p) (blockAt p c.1 b.val).2.2
  below i := (atCore p.cores i.val).block.1.toNat
  above i := (atCore p.cores i.val).block.2.toNat
  coins _ _ := pure ()
  lift _ _ J ξ _ i := (ξ i + 16 * ((q - 1) / 2 ^ p.cores.cell_bits.val * J i : ℕ)).val
theorem models_model (hp : Row p) : Models p (model p) := by
  have z := hp.sizes
  obtain ⟨e, -, lo, -⟩ := hp.cores.block_eq
  have small (j : Fin (N p)) : j.val < 32 := by omega
  have crew (c : {S // Chosen p S}) : Crew p (π := model p) c c.1 := ⟨c.2, fun j => by simp [SeedEngine.among], fun i j => by simp [SeedEngine.among]⟩
  refine ⟨⟨?_, ⟨z.2.2.1, ?_, fun c => ?_⟩, ⟨le_rfl, le_rfl⟩, fun b => ?_, fun c b => ?_, fun c j hj => ?_, fun _ _ J ξ _ i _ => ?_⟩,
    ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩, fun i => ⟨rfl, ?_⟩, fun c => ⟨_, crew c⟩, fun S h => ⟨⟨S, h⟩, crew _⟩⟩
  · show p.scale.val = 320 ∨ p.scale.val = 384 ∨ p.scale.val = 480
    omega
  · show T p ≤ 256
    omega
  · exact (card_among (by omega) c.2.2).trans c.2.1
  · have : b.val / block p.cores < stages p := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, e]; exact b.2)
    show b.val / block p.cores ≤ stages p - 1
    omega
  · obtain ⟨a, lt, many⟩ := (inBounds_holds p c.1 hp c.2).2.2.2.1 _ (blockAt_mem hp c.1 b.val).1
    refine ⟨fun j hj => mem_filter.2 ⟨mem_univ _, (mem_members.1 (a (mem_members.2 ⟨small j, (mem_filter.1 hj).2⟩))).2⟩, ?_⟩
    exact many.trans_eq (card_among (by omega) lt).symm
  · refine ((inBounds_holds p c.1 hp c.2).2.2.2.2.1 j (mem_members.2 ⟨small j, (mem_filter.1 hj).2⟩)).trans ((many_places hp j).trans_eq ?_)
    exact congrArg card (filter_congr fun i _ => by simp only [SeedEngine.among, mem_filter, mem_univ, true_and])
  · have := ZMod.val_lt (ξ i + 16 * (((q - 1) / 2 ^ p.cores.cell_bits.val * J i : ℕ) : Fq))
    exact ⟨by simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl, by simp only; omega, by simp only; omega⟩
  · have := hp.stages
    show stages p - 1 + 1 = stages p
    omega
  · have := (windows_holds p hp).1 i.val
    exact Prod.ext (Int.toNat_of_nonneg this.1) (Int.toNat_of_nonneg this.2)

/-! ## Tools -/
theorem exists_back {k R : Type} [Field k] [CommRing R] [Algebra k R] (h : IsField R) : ∃ g : R →+ k, ∀ v, g (algebraMap k R v) = v := by
  have := h.nontrivial
  obtain ⟨g, hg⟩ := (Algebra.linearMap k R).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap k R).injective)
  exact ⟨g.toAddMonoidHom, fun v => LinearMap.congr_fun hg v⟩
theorem exists_prK {m : ℕ} (h : Degree m) : ∃ g : K →+ ZMod 2, ∀ a < 2 ^ m, g (inE m a) = a := by
  let φ : (Fin m → ZMod 2) →ₗ[ZMod 2] K := Fintype.linearCombination (ZMod 2) fun c : Fin m => zeta m ^ c.val
  have e : ∀ a < 2 ^ m, inE m a = φ fun c => (a.testBit c).toNat := fun a ha => by
    rw [inE, digits_eq _ ha, sum_range, Fintype.linearCombination_apply]
    exact sum_congr rfl fun c _ => by rw [Algebra.smul_def, map_natCast]
  have two : ∀ v : ZMod 2, (((decide (v = 1)).toNat : ℕ) : ZMod 2) = v := by decide
  obtain ⟨g, hg⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v hv => by
    have lt := Nat.ofBits_lt_two_pow fun c : Fin m => decide (v c = 1)
    have back : (fun c : Fin m => (((Nat.ofBits fun c : Fin m => decide (v c = 1)).testBit c).toNat : ZMod 2)) = v :=
      funext fun c => by rw [Nat.testBit_ofBits_lt _ _ c.2, two]
    have z := inE_inj h lt (Nat.two_pow_pos m) (by rw [e _ lt, back, hv, inE, digits_zero])
    rw [← back, z]
    simp [Pi.zero_def])
  have m0 : 0 < m := by have := h.bounds; omega
  refine ⟨(LinearMap.proj ⟨0, m0⟩ ∘ₗ g).toAddMonoidHom, fun a ha => ?_⟩
  have := congrFun (LinearMap.congr_fun hg fun c => (a.testBit c).toNat) ⟨0, m0⟩
  rw [e a ha]
  refine this.trans ?_
  rw [← ZMod.natCast_mod a 2]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
theorem crew_unique {c : π.Crew} {S' : ℕ} (h : Models p π) (a : Crew p c S) (b : Crew p c S') : S = S' := Nat.eq_of_testBit_eq fun j => by
  by_cases lt : j < π.N
  · exact Bool.eq_iff_iff.2 ((a.2.1 ⟨j, lt⟩).symm.trans (b.2.1 ⟨j, lt⟩))
  · have le : 2 ^ N p ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by have := h.sizes.1; omega)
    rw [Nat.testBit_lt_two_pow (a.1.2.trans_le le), Nat.testBit_lt_two_pow (b.1.2.trans_le le)]
theorem keeper_lt (h : Models p π) (hS : Chosen p S) (n : Fin (π.f + 1)) : n.val < (listed S).length := by
  have := h.ok.sizes.1; have := h.sizes; have := hS.length; have := n.2
  omega
theorem tools (hp : Row p) (h : Models p π) : Nonempty (Tools p π) := by
  have z := hp.sizes
  have n := h.sizes.1
  obtain ⟨hE, ⟨Q, hQ⟩, -⟩ := joined_holds π.N (by omega)
  obtain ⟨E, hE⟩ := hE _ hp.cores.degree.1 (by have := hp.cores.degree.2; have := hp.cores.slots_le.1; simp only [N] at n; omega)
  obtain ⟨P, hP⟩ := primeFields_holds.2.2.2.2.2.2.2.1 π.N (by omega)
  obtain ⟨prK, hK⟩ := exists_prK hp.cores.degree.1
  obtain ⟨prF, hF⟩ := exists_back (k := Fq) isField_F
  have := Fact.mk wideP_prime
  obtain ⟨prS, hS⟩ := exists_back (k := Fp) isField_Six
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [card_K]; positivity)
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [card_F]; positivity)
  have : Finite Six := Nat.finite_of_card_ne_zero (by rw [card_Six]; exact pow_ne_zero _ wideP_pos.ne')
  choose set crew using h.crews.1
  exact ⟨{
    finK := Fintype.ofFinite K, finF := Fintype.ofFinite F, finSix := Fintype.ofFinite Six, ptsK := E, prK, prF, prSix := prS
    ptsF := ⟨fun j => inF (Q.x j), fun j l ne => by rw [inF, inF, ← map_sub]; exact (Q.apart j l ne).map _⟩
    ptsSix := ⟨fun j => inSix (P.x j), fun j l ne => by rw [inSix, inSix, ← map_sub]; exact (P.apart j l ne).map _⟩
    keeper c := ⟨fun a => ⟨(listed (set c))[a.val]!, n ▸ (crew c).1.lt (listed_get (keeper_lt h (crew c).1 a))⟩, fun a b e =>
      Fin.ext (listed_inj (keeper_lt h (crew c).1 a) (keeper_lt h (crew c).1 b) (congrArg Fin.val e))⟩
    points j := ⟨hE j, congrArg inF (hQ j), congrArg inSix (hP j)⟩
    back := ⟨hK, hF, hS⟩
    keepers c S hc a := by rw [← crew_unique h (crew c) hc]; rfl }⟩

/-! ## The premises -/
theorem large_isField {Λ : Type} [CommRing Λ] [Fintype Λ] (h : IsField Λ) (big : 2 ^ 252 ≤ Nat.card Λ) : Large Λ (.ofReal (bits 252)) := by
  have := h.nontrivial
  let k : Field Λ := Field.ofIsUnitOrEqZero fun a => (eq_or_ne a 0).symm.imp_left fun ne => by
    obtain ⟨b, hb⟩ := h.mul_inv_cancel ne
    exact IsUnit.of_mul_eq_one _ hb
  exact (large_of_red (K := Λ) (.id _) Function.surjective_id fun _ hb => IsUnit.mk0 _ hb).mono
    (inv_le_bits (by rwa [← Nat.card_eq_fintype_card]))
theorem big_K : 2 ^ 252 ≤ Nat.card K := by rw [card_K]; exact Nat.pow_le_pow_right two_pos (by norm_num)
theorem big_F : 2 ^ 252 ≤ Nat.card F := by rw [card_F]; norm_num
theorem big_Six : 2 ^ 252 ≤ Nat.card Six := by rw [card_Six, wideP_eq]; norm_num
theorem regroup {Λ ι G : Type} [CommRing Λ] [Fintype ι] [Fintype G] (χ : G → Λ) (a : G → ι → Λ) (δ : ι → Λ) :
    ∑ e, (∑ g, χ g * a g e) * δ e = ∑ g, χ g * ∑ e, a g e * δ e := by
  simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
theorem val_K (d : ZMod 2) : (d.val : K) = AdjoinRoot.of _ d := by rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_zmod_val]

theorem left_weights {Λ ι B X : Type} [CommRing Λ] [Fintype Λ] [Fintype ι] [Fintype X] [Fintype B] [Nonempty B] {ε} (h : Large Λ ε)
    (i₁ : Fintype ((ι → Λ) × B)) (i₂ : Nonempty ((ι → Λ) × B)) (a : ι → X → Λ) (δ : X → Λ) (ne : ∃ g, ∑ e, a g e * δ e ≠ 0) (y : Λ) :
    mean (@unif _ i₁ i₂) (fun χ => ind (∑ e, (∑ g, χ.1 g * a g e) * δ e = y)) ≤ ε := by
  obtain ⟨g, hg⟩ := ne
  simp only [regroup]
  convert h.beside (B := B) (δ := fun g => ∑ e, a g e * δ e) hg y
theorem right_weights {Λ ι B X : Type} [CommRing Λ] [Fintype Λ] [Fintype ι] [Fintype X] [Fintype B] [Nonempty B] {ε} (h : Large Λ ε)
    (i₁ : Fintype (B × (ι → Λ))) (i₂ : Nonempty (B × (ι → Λ))) (a : ι → X → Λ) (δ : X → Λ) (ne : ∃ g, ∑ e, a g e * δ e ≠ 0) (y : Λ) :
    mean (@unif _ i₁ i₂) (fun χ => ind (∑ e, (∑ g, χ.2 g * a g e) * δ e = y)) ≤ ε := by
  obtain ⟨g, hg⟩ := ne
  simp only [regroup]
  convert (mean_unif_prod (α := B) fun χ : B × (ι → Λ) => ind (∑ g, χ.2 g * ∑ e, a g e * δ e = y)).trans_le
    (mean_le _ fun _ _ => h.weights (δ := fun g => ∑ e, a g e * δ e) hg y)

/-- A false top leaves some group of some slot nonzero. -/
theorem top_parts (hp : Row p) (d d' : Place × Fin 4 → ZMod 2) (ne : d ≠ d') :
    ∃ g : Fin (slots p - 1 + 1) × Fin 24, ∑ e, alongBits p g.1.val g.2.val e * (((d e).val : K) - (d' e).val) ≠ 0 := by
  obtain ⟨e, he⟩ := Function.ne_iff.1 ne
  let s := slotOf p.cores (block p.cores) (e.1.val % block p.cores)
  have hs : s < slots p := hp.cores.slotOf_lt (.inr rfl) _
  have mem : 1536 * e.2.val + e.1.val ∈ lanes p s := (mem_lanes hp).2 ⟨num_lt e, by rw [num_mod hp]⟩
  have lt := List.idxOf_lt_length_iff.2 mem
  have len := lanes_length (s := s) hp
  generalize hi : (lanes p s).idxOf (1536 * e.2.val + e.1.val) = i at lt
  let δ (n : ℕ) : ZMod 2 := entry₂ (d - d') (n % 1536) (n / 1536)
  have at' (x : Place × Fin 4) : δ (1536 * x.2.val + x.1.val) = d x - d' x := by
    have := x.1.2
    simp only [δ, show (1536 * x.2.val + x.1.val) % 1536 = x.1.val by omega, show (1536 * x.2.val + x.1.val) / 1536 = x.2.val by omega]
    exact entry₂_of_lt _ x.1.2 x.2.2
  refine ⟨(⟨s, by omega⟩, ⟨i / 256, by omega⟩), fun z => he (sub_eq_zero.1 ?_)⟩
  have all := sum_along (s := s) hp (fun n => AdjoinRoot.of _ (δ n)) fun g => if g = i / 256 then 1 else 0
  have one (x : Place × Fin 4) (y : K) : ∑ g : Fin 24, (if g.val = i / 256 then 1 else 0) * alongBits p s g.val x * y = alongBits p s (i / 256) x * y := by
    rw [sum_eq_single (⟨i / 256, by omega⟩ : Fin 24) (fun g _ h => by rw [if_neg fun y => h (Fin.ext y), zero_mul, zero_mul]) (by simp), if_pos rfl, one_mul]
  rw [NunatakCores.bar, dot_range, sum_eq_single (i / 256) (fun g _ h => by rw [if_neg h, mul_zero]) (fun h => absurd (mem_range.2 (by omega)) h),
    if_pos rfl, mul_one] at all
  simp only [one, at', map_sub] at all
  simp only [val_K] at z
  have c := coeffs_zero monic_K degree_K (fun a => (lanes p s)[256 * (i / 256) + a]?.elim 0 δ) (by
    rw [← z, all]
    exact sum_congr rfl fun a _ => by cases (lanes p s)[256 * (i / 256) + a]? <;> simp [gen]) (i % 256) (by omega)
  rw [Nat.div_add_mod, List.getElem?_eq_getElem lt, Option.elim_some] at c
  subst hi
  rwa [List.getElem_idxOf, at'] at c
theorem genF_free : LinearIndependent Fq fun a : Fin 11 => genF ^ a.val := Fintype.linearIndependent_iff.2 fun c z a => by
  have := coeffs_zero monic_F degree_F (entry c) (by
    rw [← z, sum_range]; exact sum_congr rfl fun a _ => by rw [entry_val, Algebra.smul_def]; rfl) a a.2
  rwa [entry_val] at this
theorem elevens_parts (δ : Vec 6 Fq) (ne : δ ≠ 0) : ∃ g, ∑ i, elevens g i * inF (δ i) ≠ 0 := by
  obtain ⟨g, hg⟩ := along_parts genF_free (grp := fun i : Place => (⟨i.val / 11, by have := i.2; omega⟩ : Fin 140))
    (pos := fun i => ⟨i.val % 11, Nat.mod_lt _ (by norm_num)⟩) (fun e e' a b => by
      have a := congrArg Fin.val a; have b := congrArg Fin.val b
      exact Fin.ext (by simp only at a b; omega)) ne
  exact ⟨g, fun z => hg (z ▸ sum_congr rfl fun i _ => by simp only [MoulinCores.Wire.Witness.along, elevens, Fin.ext_iff]; rfl)⟩
/-- The factors at a root give the values of the six transforms there. -/
theorem sum_roots (g : Fin 256) (δ : ℕ → Fq) : ∑ i : Place, atRoots g i * inF (δ i.val) =
    ∑ r ∈ range 6, inF (ntt (Vector.ofFn fun k : Fin 256 => δ (256 * r + k.val)))[g] * genF ^ (5 + r) := by
  rw [show (∑ i : Place, atRoots g i * inF (δ i.val)) = ∑ i ∈ range (256 * 6), inF (ntt (power (i % 256)))[g] * genF ^ (5 + i / 256) * inF (δ i) from
    (sum_range (n := 6 * 256) fun i => inF (ntt (power (i % 256)))[g] * genF ^ (5 + i / 256) * inF (δ i)).symm, sum_blocks]
  refine sum_congr rfl fun r _ => ?_
  rw [Fips204.ntt_eval, inF, map_sum, sum_mul, sum_range]
  refine sum_congr rfl fun k _ => ?_
  have := k.2
  rw [show (256 * r + k.val) % 256 = k.val by omega, show (256 * r + k.val) / 256 = r by omega, Fips204.ntt_eval,
    sum_eq_single k (fun l _ h => by simp [power, Fin.val_inj, h]) (by simp)]
  simp only [power, Fin.getElem_fin, Vector.getElem_ofFn, if_true, one_mul, inF, map_mul]
  ring
theorem atRoots_parts (δ : Vec 6 Fq) (ne : δ ≠ 0) : ∃ g, ∑ i, atRoots g i * inF (δ i) ≠ 0 := by
  by_contra z
  push Not at z
  refine ne (funext fun i => ?_)
  have lt := i.2
  let w : Rq := Vector.ofFn fun k : Fin 256 => entry δ (256 * (i.val / 256) + k.val)
  have zero : Fips204.Ntt.ntt w.get = Fips204.Ntt.ntt 0 := funext fun g => by
    have e := sum_roots g (entry δ)
    simp only [entry_val, z g] at e
    have c := coeffs_zero monic_F degree_F
      (fun a => if a < 5 then 0 else (ntt (Vector.ofFn fun k : Fin 256 => entry δ (256 * (a - 5) + k.val)))[g]) (by
        rw [show 11 = 5 + 6 from rfl, sum_range_add, sum_eq_zero fun a ha => by rw [if_pos (mem_range.1 ha), map_zero, zero_mul], zero_add, e]
        exact sum_congr rfl fun a _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]; rfl) (5 + i.val / 256) (by omega)
    rw [if_neg (by omega), Nat.add_sub_cancel_left] at c
    rw [← Fips204.ntt_get]
    exact c.trans (by simp [Fips204.Ntt.ntt])
  have := congrFun (Fips204.Ntt.ntt_injective zero) ⟨i.val % 256, by omega⟩
  simpa [w, Vector.get_eq_getElem, Nat.div_add_mod] using this

def Slots (R : MoulinCores.Wire.Rings π) : Prop := ∀ t s, (R.pts t).Slot (R.slot t s)
variable (hp : Row p) (h : Models p π) (M : Tools p π) {n : ℕ} (b : Fin n → Place → F)
include hp h
theorem slots_ok : Slots (rings M b) := by
  have z := hp.sizes
  have d := hp.cores.degree
  have e := h.sizes.1
  have inK (s : Fin (slots p - 1 + 1)) : M.ptsK.Slot (slotE p.cores s.val) := fun j => by
    have := s.2; have := j.2
    simp only [N, slots] at *
    rw [(M.points j).1, pointE, NunatakCores.slotE]
    split_ifs
    · rw [zero_sub]; exact (isUnit_inE d.1 (by omega) (by omega)).neg
    · exact isUnit_K (sub_ne_zero.2 fun x => by have := inE_inj d.1 (by omega) (by omega) x; omega)
  intro t s
  have := s.2
  match t with
  | .top | .pass => exact inK s
  | .low =>
    intro j
    have := j.2
    have hq : 100 < q := by norm_num
    show IsUnit (inF _ - M.ptsF.x j)
    rw [(M.points j).2.1, inF, inF, ← map_sub, pointQ, show (-(s.val : Fq) - (j.val + 1 : ℕ)) = ((0 : ℕ) : Fq) - (s.val + (j.val + 1) : ℕ) by push_cast; ring]
    exact (isUnit_sub_q (by omega) (by omega) (by omega)).map _
  | .mask =>
    intro j
    have := j.2
    have hq := wideP_eq
    show IsUnit (inSix _ - M.ptsSix.x j)
    rw [(M.points j).2.2, inSix, inSix, ← map_sub, pointP, show (-(s.val : Fp) - (j.val + 1 : ℕ)) = ((0 : ℕ) : Fp) - (s.val + (j.val + 1) : ℕ) by push_cast; ring]
    exact (isUnit_sub_P (by omega) (by omega) (by omega)).map _
omit h in
theorem back_ok (d : ZMod 2) : M.prK (d.val : K) = d := by
  have m := hp.cores.degree.1.bounds
  have := M.back.1 d.val (d.val_lt.trans_le (Nat.le_self_pow (by omega) 2))
  rw [ZMod.natCast_zmod_val] at this
  refine (congrArg _ ?_).trans this
  rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) d with rfl | rfl <;> simp [inE, ZMod.val_one]
omit h in
theorem tags_ok (hb : ∀ δ : Vec 6 Fq, δ ≠ 0 → ∃ g, ∑ i, b g i * inF (δ i) ≠ 0) : Tags (rings M b) (bits 252) := by
  let _ := M.finK; let _ := M.finF
  exact ⟨fun d d' ne y => left_weights (large_isField isField_K big_K) (rings M b).weights (rings M b).some
      (fun (g : Fin (slots p - 1 + 1) × Fin 24) (e : Place × Fin 4) => alongBits p g.1.val g.2.val e) _ (top_parts hp d d' ne) y,
    fun δ ne y => right_weights (large_isField isField_F big_F) (rings M b).weights (rings M b).some b _ (hb δ ne) y⟩
omit hp h in
theorem split_ok : Function.Injective fun (v : ZMod 16) (i : Fin 4) => bitAt v.val i.val := by decide

omit hp h in
theorem meets_holds : Meets := fun p hp => ⟨⟨_, models_model hp⟩, fun π h => ⟨tools hp h, fun M => by
  let _ := M.finK; let _ := M.finF; let _ := M.finSix
  have z := h.sizes
  refine ⟨fun k => ⟨by have := hp.second k; omega, fun c a => ?_, slots_ok hp h M _, split_ok, ⟨back_ok hp M, M.back.2⟩, ?_, ?_,
    fun d d' ne => (tags_ok hp M _ elevens_parts).1 d d' ne 0, fun δ ne => (tags_ok hp M _ elevens_parts).2 δ ne 0⟩,
    fun k => ⟨fun c => ⟨subset_univ _, by have := hp.sizes; rw [card_univ, Fintype.card_fin]; omega⟩, slots_ok hp h M _, split_ok,
      ⟨back_ok hp M, M.back.2⟩, ⟨isField_Six, isField_K⟩, ?_, (tags_ok hp M _ atRoots_parts).1, (tags_ok hp M _ atRoots_parts).2⟩⟩
  · obtain ⟨S, hS⟩ := h.crews.1 c
    refine (hS.2.1 _).2 ?_
    show S.testBit (M.keeper c a).val
    rw [M.keepers c S hS a]
    exact (mem_members.1 (listed_get (keeper_lt h hS.1 a))).2
  · exact fun
      | .top | .pass => large_isField isField_K big_K
      | .low => large_isField isField_F big_F
      | .mask => large_isField isField_Six big_Six
  · exact fun
      | .top | .pass => @one_ne_zero K _ _ (@NeZero.one _ _ isField_K.nontrivial)
      | .low => @one_ne_zero F _ _ (@NeZero.one _ _ isField_F.nontrivial)
      | .mask => @one_ne_zero Six _ _ (@NeZero.one _ _ isField_Six.nontrivial)
  · exact fun
      | .top | .pass => one_div_le (big_K.trans_eq Nat.card_eq_fintype_card)
      | .low => one_div_le (big_F.trans_eq Nat.card_eq_fintype_card)
      | .mask => one_div_le (big_Six.trans_eq Nat.card_eq_fintype_card)⟩⟩

end Refine.Serac.Terms.Proof
