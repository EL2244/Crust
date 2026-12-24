import Refine.Serac.Statement.Terms
import Refine.Serac.Proof.Profile.Facts
import Refine.Serac.Proof.Cells
import Refine.SeedEngine.Proof.Fields
import Refine.SeedEngine.Proof.Prime.Field
import Refine.SeedEngine.Proof.Terms.Pieces
import Fips204.Proof.Transform
import Fips204.Proof.Rounding
/-! # Weights, sums over signers and linear forms -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open serac.profile (Profile)
open Refine.NunatakCores (block deg slotE slotOf)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes Vec scale)
open Common.Negacyclic (mul conj)
open Fips204 (Rq ntt intt multiplyNTT)
open Refine.Mldsa (rq)
open Refine.Serac.Proof Refine.SeedEngine.Proof
open _root_.SeedEngine (signed)
open _root_.MoulinCores (Place Chal Scale firstCell gain)
variable {π : Model} {p : Profile} {U : ℕ} {O : Finset π.Party}

@[simp] theorem entry_val {n : ℕ} {β : Type} [Zero β] (v : Fin n → β) (i : Fin n) : entry v i.val = v i := by simp [entry]
theorem entry_of_lt {n : ℕ} {β : Type} [Zero β] (v : Fin n → β) {i : ℕ} (h : i < n) : entry v i = v ⟨i, h⟩ := by simp [entry, h]
theorem entry₂_of_lt {m n : ℕ} {β : Type} [Zero β] (v : Fin m × Fin n → β) {i k : ℕ} (h : i < m) (h' : k < n) :
    entry₂ v i k = v (⟨i, h⟩, ⟨k, h'⟩) := by simp [entry₂, entry, h, h']
theorem neg_K (x : K) : -x = x := CharTwo.neg_eq x
theorem sub_K (x y : K) : x - y = x + y := CharTwo.sub_eq_add x y

/-- O is the set U of holders. -/
def Is (O : Finset π.Party) (U : ℕ) : Prop := π.N ≤ 32 ∧ U < 2 ^ π.N ∧ ∀ l, l ∈ O ↔ U.testBit l.val
theorem is_signers {c : π.Crew} {S : ℕ} (hp : Row p) (h : Models p π) (hc : Crew p c S) : Is (π.signers c) S := by
  have := hp.sizes
  exact ⟨by rw [h.sizes.1]; omega, by rw [h.sizes.1]; exact hc.1.2, hc.2.1⟩
theorem blocks_end (hp : Row p) (S b : ℕ) (hb : b < (blocks p S).length) :
    (blocks p S)[b].1 + (blocks p S)[b].2.1 = (((blocks p S).take (b + 1)).map (·.2.1)).sum := by
  rw [List.take_add_one, List.getElem?_eq_getElem hb, List.map_append, List.sum_append, ← blocks_first hp b hb]
  simp
theorem blocks_mono (hp : Row p) (S : ℕ) {a b : ℕ} (hb : b < (blocks p S).length) (h : a < b) :
    (blocks p S)[a].1 + (blocks p S)[a].2.1 ≤ (blocks p S)[b].1 := by
  rw [blocks_end hp S a, blocks_first hp b hb]
  exact ((List.take_sublist_take_left (by omega)).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem blockAt_mem (hp : Row p) (S l : ℕ) : blockAt p S l ∈ blocks p S ∧ (blockAt p S l).1 ≤ l % block p.cores ∧
    l % block p.cores < (blockAt p S l).1 + (blockAt p S l).2.1 := by
  have pos : 0 < block p.cores := by have := hp.cores.block_eq; omega
  have lt := Nat.mod_lt l pos
  generalize hr : l % block p.cores = r at lt
  have key : ∀ b (hb : b < (blocks p S).length), (∀ a (ha : a < b), ¬ r < (blocks p S)[a].1 + (blocks p S)[a].2.1) → (blocks p S)[b].1 ≤ r := by
    intro b hb all
    rcases b with _ | b
    · rw [blocks_first hp]; simp
    · have := all b (by omega)
      rw [blocks_first hp _ hb, ← blocks_end hp S b (by omega)]
      omega
  have mem : r ∈ (blocks p S).flatMap fun x => List.range' x.1 x.2.1 := by rw [blocks_tile hp]; simpa
  obtain ⟨x, hx, hr'⟩ := List.mem_flatMap.1 mem
  have some : ∃ y, (blocks p S).find? (fun x => r < x.1 + x.2.1) = some y :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, by simp at hr'; simp; omega⟩)
  obtain ⟨y, hy⟩ := some
  rw [blockAt, hr, hy, Option.getD_some]
  obtain ⟨h1, b, hb, rfl, h2⟩ := List.find?_eq_some_iff_getElem.1 hy
  exact ⟨List.getElem_mem _, key b hb fun a ha => by simpa using h2 a ha, by simpa using h1⟩
theorem is_openers {c : π.Crew} {S : ℕ} (hp : Row p) (h : Models p π) (hc : Crew p c S) (i : Place) :
    Is (π.openers c (π.slot i)) (blockAt p S i.val).2.2 := by
  have := hp.sizes
  exact ⟨by rw [h.sizes.1]; omega, by rw [h.sizes.1]; exact ((inBounds_holds p S hp hc.1).2.2.2.1 _ (blockAt_mem hp S _).1).2.1, hc.2.2 i⟩
theorem is_univ (hp : Row p) (h : Models p π) : Is (univ : Finset π.Party) (everyone p) := by
  have := hp.sizes
  refine ⟨by rw [h.sizes.1]; omega, by rw [h.sizes.1, everyone]; exact Nat.sub_lt (Nat.two_pow_pos _) one_pos, fun l => ?_⟩
  have := l.2
  simp [everyone, Nat.testBit_two_pow_sub_one, ← h.sizes.1]
theorem Is.eq (h : Is O U) : O = SeedEngine.among π.N U := by ext l; simp [SeedEngine.among, h.2.2]
theorem weight_pts {Λ : Type} [CommRing Λ] (pts : SeedEngine.Points π.Party Λ) (x : ℕ → Λ) (hx : ∀ l, pts.x l = x l.val) (h : Is O U)
    (a : Λ) (j : π.Party) : pts.weight a O j = weight x a U j.val := by
  rw [h.eq]; exact (((joined_holds π.N h.1).2.2 Λ pts x hx a U h.2.1 j).2).symm
theorem map_weight {A B : Type} [CommRing A] [CommRing B] (hA : IsField A) (hB : IsField B) (φ : A →+* B) (x : ℕ → A) (a : A) (U j : ℕ) :
    weight (fun l => φ (x l)) (φ a) U j = φ (weight x a U j) := by
  letI := hA.toField; letI := hB.toField
  simp only [weight, map_prod, map_mul, ← map_sub, Ring.inverse_eq_inv', map_inv₀]
theorem isField_Fq : IsField Fq := haveI : Fact (Nat.Prime q) := ⟨by norm_num⟩; Field.toIsField _
theorem isField_Fp : IsField Fp := haveI : Fact (Nat.Prime wideP) := ⟨wideP_prime⟩; Field.toIsField _
theorem weightK (M : Tools p π) (h : Is O U) (a : K) (j : π.Party) : M.ptsK.weight a O j = weight (pointE (deg p.cores)) a U j.val := by
  exact weight_pts _ _ (fun l => (M.points l).1) h a j
theorem weightF (M : Tools p π) (h : Is O U) (j : π.Party) : M.ptsF.weight (inF (-((0 : ℕ) : Fq))) O j = inF (weight pointQ 0 U j.val) := by
  rw [weight_pts _ (fun l => inF (pointQ l)) (fun l => (M.points l).2.1) h, Nat.cast_zero, neg_zero]
  exact map_weight isField_Fq isField_F (AdjoinRoot.of _) pointQ 0 U j
theorem weightSix (M : Tools p π) (h : Is O U) (j : π.Party) :
    M.ptsSix.weight (inSix (-((0 : ℕ) : Fp))) O j = inSix (weight pointP 0 U j.val) := by
  rw [weight_pts _ (fun l => inSix (pointP l)) (fun l => (M.points l).2.2) h, Nat.cast_zero, neg_zero]
  exact map_weight isField_Fp isField_Six (AdjoinRoot.of _) pointP 0 U j
/-- A sum over a set of holders, as a sum over the rising list. -/
theorem sum_listed {β : Type} [AddCommMonoid β] (h : Is O U) (g : π.Party → β) : ∑ l ∈ O, g l = ((listed U).map (entry g)).sum := by
  rw [← List.sum_toFinset _ (listed_nodup U), show (listed U).toFinset = members U by ext; simp [NunatakCores.Proof.mem_listed],
    Rings.members_eq h.1 h.2.1, sum_map, h.eq]
  simp
theorem sum_others {β : Type} [AddCommMonoid β] (h : Is O U) (j : π.Party) (g : π.Party → β) :
    ∑ l ∈ O.erase j, g l = (((listed U).filter (· ≠ j.val)).map (entry g)).sum := by
  rw [← List.sum_toFinset _ ((listed_nodup U).filter _), show ((listed U).filter (· ≠ j.val)).toFinset = (members U).erase j.val by
    ext; simp [NunatakCores.Proof.mem_listed, and_comm], Rings.members_eq h.1 h.2.1, ← Fin.valEmbedding_apply, ← map_erase, sum_map, h.eq]
  simp
theorem lt_of_listed (h : Is O U) {l : ℕ} (hl : l ∈ listed U) : ∃ hl' : l < π.N, (⟨l, hl'⟩ : π.Party) ∈ O := by
  have m : l ∈ members U := NunatakCores.Proof.mem_listed.1 hl
  rw [Rings.members_eq h.1 h.2.1, mem_map] at m
  obtain ⟨i, hi, rfl⟩ := m
  exact ⟨i.2, by rw [h.eq]; exact hi⟩
theorem signed_eq {β : Type} [AddCommGroup β] (j l : π.Party) (x : β) : signed j l x = (if j.val < l.val then (1 : ℤ) else -1) • x := by
  have : j < l ↔ j.val < l.val := Iff.rfl
  unfold signed; simp only [this]; split_ifs <;> simp
/-- A place of a block lies in this block. -/
theorem blockAt_eq {S : ℕ} (hp : Row p) {x : Part} (hx : x ∈ blocks p S) (s : ℕ) {k : ℕ} (hk : k < x.2.1) :
    blockAt p S (s * block p.cores + x.1 + k) = x := by
  have w := blocks_within hp x hx
  obtain ⟨m, h1, h2⟩ := blockAt_mem hp S (s * block p.cores + x.1 + k)
  rw [show (s * block p.cores + x.1 + k) % block p.cores = x.1 + k by
    rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]] at h1 h2
  generalize blockAt p S _ = y at *
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem m
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hx
  rcases lt_trichotomy a b with h | rfl | h
  · have := blocks_mono hp S hb h; omega
  · rfl
  · have := blocks_mono hp S ha h; omega

/-- A fold that adds a term for each item adds their sum. -/
theorem foldlM_add {ι β : Type} [AddCommMonoid β] (l : List ι) (step : β → ι → Option β) (g : ι → β)
    (h : ∀ i ∈ l, ∀ x, step x i = some (x + g i)) (x : β) : l.foldlM step x = some (x + (l.map g).sum) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp [List.foldlM_cons, h a (by simp), ih (fun i hi => h i (by simp [hi])), add_assoc]
/-- A draw on x adds σ times the draw on zeros. -/
theorem padQ_eq (t : Tape) (σ : ℤ) (x : List Fq) (i : ℕ) : padQ t σ x i =
    (padQ t 1 (.replicate x.length 0) i).map fun a => (List.zipWith (fun v y => v + σ • y) x a.1, a.2) := by
  simp only [padQ, List.length_replicate, Option.map_map]
  congr 1
  funext a
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  refine List.ext_getElem (by simp) fun n h1 h2 => by simp

/-- The cells of the window sum to the products that the verdict names. -/
theorem passes_cells {k : ℕ} (hk : Scale k) (D : MoulinCores.Fp) (g : ℕ → K) :
    g 0 - ∑ c : Fin 64 with (c.val - firstCell k D) % 64 ≤ 32, cells g c = ∑ a ∈ range 64 with (verdict D.val ^^^ 1).testBit a, g a := by
  have cell := (verdicts_holds.2 k D hk).1
  have lt := cellOf_lt D.val
  have two : ∀ n : ℕ, ∀ x : K, n • x = if Odd n then x else 0 := fun n x => by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [if_neg (by simp), mul_nsmul, two_nsmul, CharTwo.add_self_eq_zero, smul_zero]
    · rw [if_pos (by simp), add_nsmul, mul_nsmul, two_nsmul, CharTwo.add_self_eq_zero, smul_zero, one_nsmul, zero_add]
  have window : ∑ c : Fin 64 with (c.val - firstCell k D) % 64 ≤ 32, cells g c = ∑ a ∈ range 64 with (verdict D.val).testBit a, g a := by
    simp only [cells]
    rw [sum_comm' (t' := range 64) (s' := fun a => univ.filter fun c : Fin 64 => (c.val - firstCell k D) % 64 ≤ 32 ∧ a &&& c.val = c.val)
      (by simp only [mem_filter, mem_univ, mem_range]; tauto), sum_filter]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_const, two, verdict, normal_bit _ (mem_range.1 ha), if_pos (show a < 2 ^ 6 from mem_range.1 ha), Sums]
    simp only [decide_eq_true_eq]
    congr 2
    refine card_bij (fun c _ => c.val) (fun c hc => ?_) (fun _ _ _ _ => Fin.ext) fun b hb => ?_
    · have := c.2
      simp only [mem_filter, mem_univ, true_and, mem_range] at hc ⊢
      refine ⟨by omega, ?_, by rw [Nat.and_comm, hc.2]⟩
      rw [Nat.testBit_ofBits, dif_pos c.2, decide_eq_true_iff]
      dsimp only
      omega
    · simp only [mem_filter, mem_range] at hb
      have b64 : b < 64 := hb.1
      rw [Nat.testBit_ofBits, dif_pos b64, decide_eq_true_iff] at hb
      refine ⟨⟨b, b64⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      exact ⟨by omega, by rw [Nat.and_comm, hb.2.2]⟩
  rw [window, sub_K, sum_filter, sum_filter, sum_range_succ' _ 63, sum_range_succ' _ 63, add_left_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun a _ => by rw [Nat.testBit_xor, show Nat.testBit 1 (a + 1) = false by simp [Nat.testBit_succ], Bool.xor_false]
  · rw [Nat.testBit_xor]
    cases (verdict D.val).testBit 0 <;> simp [CharTwo.add_self_eq_zero]
theorem dot_ofFn {Λ : Type} [CommRing Λ] {n : ℕ} (a b : Fin n → Λ) : dot (List.ofFn a) (List.ofFn b) = ∑ i, a i * b i := by
  rw [dot, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem inSix_int (x : ℤ) : inSix (x : Fp) = x := map_intCast (AdjoinRoot.of _) x
theorem sum_spread (a : Fin 256 → ℤ) (ha : conj a = a) (g : ℕ → Six) :
    ∑ i, (a i : Six) * spread g i = ∑ i : Fin 128, (if i.val = 0 then 1 else 2) * (a (i.castLE (by omega)) : Six) * g i := by
  have neg (k : ℕ) (h0 : 0 < k) (h : k < 256) : entry a (256 - k) = -entry a k := by
    have := congrFun ha ⟨k, h⟩
    rw [conj, if_neg (by simp [Fin.ext_iff]; omega), show (-⟨k, h⟩ : Fin 256) = ⟨256 - k, by omega⟩ from
      Fin.ext (by rw [Fin.val_neg, if_neg (by simp [Fin.ext_iff]; omega)])] at this
    rw [entry_of_lt _ h, entry_of_lt _ (by omega), ← this, neg_neg]
  let F (i : ℕ) : Six := (entry a i : ℤ) * if i < 128 then g i else if i = 128 then 0 else -g (256 - i)
  let G (i : ℕ) : Six := (if i = 0 then 1 else 2) * (entry a i : ℤ) * g i
  have l : ∑ i, (a i : Six) * spread g i = ∑ i ∈ range 256, F i := by
    rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun i _ => by simp only [F, spread, entry_val]
  have r : ∑ i : Fin 128, (if i.val = 0 then 1 else 2) * (a (i.castLE (by omega)) : Six) * g i = ∑ i ∈ range 128, G i := by
    rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun i _ => by simp only [G]; rw [entry_of_lt _ (by omega)]; rfl
  rw [l, r, show 256 = (127 + 1) + (127 + 1) from rfl, sum_range_add, sum_range_succ' F, sum_range_succ' fun x => F (127 + 1 + x), sum_range_succ' G,
    ← sum_range_reflect (fun k => F (127 + 1 + (k + 1)))]
  have mid : F (127 + 1 + 0) = 0 := by simp [F]
  have zero : F 0 = G 0 := by simp [F, G]
  rw [mid, zero, add_zero, add_right_comm, ← sum_add_distrib]
  refine congrArg (· + G 0) (sum_congr rfl fun k hk => ?_)
  have hk := mem_range.1 hk
  simp only [F, G]
  rw [show 127 + 1 + (127 - 1 - k + 1) = 256 - (k + 1) by omega, neg _ (by omega) (by omega), if_pos (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), show 256 - (256 - (k + 1)) = k + 1 by omega]
  push_cast
  ring
/-- T(c) on 256 places with the symmetry of Γ is T(c) on 128. -/
theorem masked_spread (k : ℕ) (c : Chal) (z : Fin 256 → Six) (g : ℕ → Six) :
    ∑ i, (c i : Six) * z i + gain k * ∑ i, ((mul c (conj c) i : ℤ) : Six) * spread g i =
      dot (List.ofFn z) ((onU c).map inSix) + dot (List.ofFn fun i : Fin 128 => g i) ((onGamma k c).map inSix) := by
  rw [onU, onGamma, List.map_ofFn, List.map_ofFn, dot_ofFn, dot_ofFn, sum_spread _ (Common.Negacyclic.conj_mul_conj c), mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  · simp only [Function.comp_apply, inSix_int, mul_comm]
  · simp only [Function.comp_apply, inSix_int]
    push_cast
    split_ifs <;> ring
/-- A common factor leaves the product with c. -/
theorem scale_mul {n : ℕ} (c : Chal) (L : F) (v : Vec n F) (i : Fin (n * 256)) : scale c (fun l => L * v l) i = L * scale c v i := by
  simp only [scale, Common.ringMul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
theorem cast_chal (w : Rq) (k : Fin 256) : ((chal w k : ℤ) : Fq) = w[k] := by
  simp only [chal, Mldsa.centre1, Fin.getElem_fin, Vector.getElem_map]
  exact Fips204.cast_modpm _
theorem inF_mul (x y : Fq) : inF (x * y) = inF x * inF y := map_mul (AdjoinRoot.of _) x y
theorem inF_add (x y : Fq) : inF (x + y) = inF x + inF y := map_add (AdjoinRoot.of _) x y
theorem inF_sub (x y : Fq) : inF (x - y) = inF x - inF y := map_sub (AdjoinRoot.of _) x y
theorem inF_int (x : ℤ) : inF (x : Fq) = x := map_intCast (AdjoinRoot.of _) x
/-- The product with c, from transforms. -/
theorem scale_plain {n : ℕ} (w : Rq) (s : List Mldsa.Poly) (i : Fin (n * 256)) :
    scale (chal w) (fun l : Fin (n * 256) => inF (plain s l.val)) i = inF ((intt (multiplyNTT (ntt w) (rq s[i.val / 256]!)))[i.val % 256]!) := by
  have hc : ∀ k : Fin 256, ((chal w k : ℤ) : F) = inF w[k] := fun k => by rw [← cast_chal, inF_int]
  have lt : i.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [← Fips204.ntt_intt (rq s[i.val / 256]!), Fips204.intt_multiply, getElem!_pos (Fips204.ringProduct _ _) (i.val % 256) lt]
  simp only [scale, Common.ringMul, Fips204.ringProduct, Vector.getElem_ofFn, hc, inF, map_sum, map_mul]
  refine sum_congr rfl fun e _ => ?_
  have e0 : (finProdFinEquiv (i.divNat, e)).val = e.val + 256 * (i.val / 256) := rfl
  rw [plain, e0, show (e.val + 256 * (i.val / 256)) / 256 = i.val / 256 by omega, show (e.val + 256 * (i.val / 256)) % 256 = e.val by omega,
    getElem!_pos (intt _) e.val e.2]
  congr 1
  rw [show i.modNat = ⟨i.val % 256, lt⟩ from rfl]
  split_ifs
  exacts [rfl, (map_neg _ _).symm]
/-- The response is the noise plus the weighted c s₁. -/
theorem response_eq (sh : key.Share) (S : ℕ) (c : Rq) (a : attempts.Attempt) (ha : a.y.val.length = 1280) (pr : F →+ Fq) (h : ∀ v, pr (inF v) = v) :
    response sh S c a = List.ofFn fun i : Fin (5 * 256) => (resQ a.y.val)[i.val]! +
      pr (scale (chal c) (fun l : Fin (5 * 256) => inF (weight pointQ 0 S sh.me.val) * inF (plain sh.s1.val l.val)) i) := by
  refine List.ext_getElem (by rw [List.length_ofFn, response, NunatakCores.shifted, List.length_mapIdx, ha]) fun n h1 h2 => ?_
  have hn : n < a.y.val.length := by rw [List.length_ofFn] at h2; omega
  rw [List.getElem_ofFn, scale_mul, scale_plain, ← inF_mul, h]
  simp only [response, NunatakCores.shifted, List.getElem_mapIdx, one_mul, resQ]
  rw [getElem!_pos (List.map res _) n (by simpa), List.getElem_map]
/-- Bytes under a stream are the elements plus those of the stream. -/
theorem xor_kBytes (l : List K) (t : Tape) : xorBytes (l.flatMap kBytes) (Refine.Mldsa.read t 0 (l.flatMap kBytes).length) =
    (List.zipWith (· + ·) l ((List.range l.length).map fun n => kOf (Refine.Mldsa.read t (32 * n) 32))).flatMap kBytes := by
  suffices ∀ a, xorBytes (l.flatMap kBytes) (Refine.Mldsa.read t a (32 * l.length)) =
      (List.zipWith (· + ·) l ((List.range l.length).map fun n => kOf (Refine.Mldsa.read t (a + 32 * n) 32))).flatMap kBytes by
    have := this 0
    simp only [zero_add] at this
    rw [← this, List.length_flatMap]
    simp [Batch.Proof.Terms.kBytes_length, mul_comm]
  induction l with
  | nil => simp [xorBytes]
  | cons y l ih =>
    intro a
    have split : Refine.Mldsa.read t a (32 * (l.length + 1)) = Refine.Mldsa.read t a 32 ++ Refine.Mldsa.read t (a + 32) (32 * l.length) := by
      rw [show 32 * (l.length + 1) = 32 + 32 * l.length by ring, Refine.Mldsa.read, List.ofFn_add]
      simp [Refine.Mldsa.read, add_assoc]
    have len : (kBytes y).length = (Refine.Mldsa.read t a 32).length := by simp [Batch.Proof.Terms.kBytes_length, Refine.Mldsa.read]
    have one : xorBytes (kBytes y) (Refine.Mldsa.read t a 32) = kBytes (y + kOf (Refine.Mldsa.read t a 32)) := by
      rw [← Batch.Proof.Terms.kBytes_kOf (b := xorBytes _ _) (by simp [xorBytes, Batch.Proof.Terms.kBytes_length, Refine.Mldsa.read]), Batch.Proof.Terms.kOf_xor len, Batch.Proof.Terms.kOf_kBytes]
    rw [List.flatMap_cons, List.length_cons, split, xorBytes, List.zipWith_append len, ← xorBytes, ← xorBytes, one, ih, List.range_succ_eq_map]
    simp [Function.comp_def, mul_add, add_assoc, add_comm 32]

end Refine.Serac.Terms.Proof
