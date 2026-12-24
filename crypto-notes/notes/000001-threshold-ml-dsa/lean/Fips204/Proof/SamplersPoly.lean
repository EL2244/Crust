import Fips204.Proof.SamplersCount
import Fips204.Proof.Sample
/-! # RejNTTPoly, RejBoundedPoly and one polynomial of ExpandMask on uniform bytes -/
noncomputable section
namespace Fips204.Count
open Finset Common Classical Pack
open scoped ENNReal
variable {S C α : Type} [Fintype S] [Fintype C] [Inhabited C]

theorem first256_none {α : Type} [Inhabited α] (a : List α) : first256 a = none ↔ a.length < 256 := by
  unfold first256; split_ifs <;> simp <;> omega
theorem take_eq_ofFn {α : Type} [Inhabited α] {N : ℕ} (a : List α) (v : Fin N → α) (h : N ≤ a.length) :
    a.take N = List.ofFn v ↔ ∀ j : Fin N, v j = a.getD j default := by
  refine ⟨fun e j => ?_, fun e => List.ext_getElem (by simp [h]) fun i h1 h2 => ?_⟩
  · have := congrArg (·.getD j default) e
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, eq_comm] using this
  · have : i < N := by simpa using h2
    simp [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < a.length by omega)]
theorem first256_get {α : Type} [Inhabited α] (a : List α) (v : Fin 256 → α) :
    (first256 a).map Vector.get = some v ↔ 256 ≤ a.length ∧ a.take 256 = List.ofFn v := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, e, rfl⟩
    obtain ⟨h, e⟩ := (first256_eq_some a w).1 e
    exact ⟨h, (take_eq_ofFn a _ h).2 e⟩
  · rintro ⟨h, e⟩
    have g : (Vector.ofFn v).get = v := funext fun i => Vector.getElem_ofFn ..
    exact ⟨.ofFn v, (first256_eq_some a _).2 ⟨h, fun j => (congrFun g j).trans ((take_eq_ofFn a _ h).1 e j)⟩, g⟩
omit [Fintype C] [Inhabited C] in
theorem valid_true (k : ℕ) (u : List C) : Valid (fun _ _ => True) k u := by
  induction u generalizing k with
  | nil => trivial
  | cons c u ih => exact ⟨trivial, ih _⟩
/-- A sampler that keeps the first 256 accepted values, each of which w symbols give. -/
theorem keep_counts (f : S → Option C) {w r : ℕ} (hr : #{s | f s = none} = r) (hw : ∀ c, #{s | f s = some c} = w) (m : ℕ) :
    num m (fun l => (first256 (l.filterMap f)).map Vector.get = none) = misses (Fintype.card S) (fun _ => r) m 0 256 ∧
    ∀ v : Fin 256 → C, num m (fun l => (first256 (l.filterMap f)).map Vector.get = some v) =
      ways (Fintype.card S) (fun _ => w) (fun _ => r) m 0 256 := by
  refine ⟨?_, fun v => ?_⟩
  · rw [← tot_misses (acc := fun _ => f) 256 (fun _ _ => hr) m 0 256 le_rfl, ← num_eq]
    exact num_congr fun l _ => by rw [collect_const, Option.map_eq_none_iff, first256_none]
  · have := tot_collect (acc := fun _ => f) (ok := fun _ _ => True) (w := fun _ => w) 256 (fun _ _ => hr)
      (fun _ _ c => by simp [hw]) m 0 256 le_rfl fun u => if u = List.ofFn v then 1 else 0
    have one := tot_single (List.ofFn v)
    rw [List.length_ofFn] at one
    simp only [valid_true, if_true, one, mul_one, collect_const] at this
    simp only [← ite_and] at this
    rw [← this, ← num_eq]
    exact num_congr fun l _ => first256_get _ v

/-! ## RejNTTPoly -/
abbrev Triple := Fin 256 × Fin 256 × Fin 256
def triples : Bytes → List Triple
  | a :: b :: c :: l => (a, b, c) :: triples l
  | _ => []
theorem tot_triples (T : ℕ) (f : List Triple → ℕ) : tot (3 * T) (fun l => f (triples l)) = tot T f := by
  induction T generalizing f with
  | zero => simp [tot_zero, triples]
  | succ T ih =>
    rw [Nat.mul_succ, tot_succ, tot_succ T f, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [tot_succ, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [tot_succ]
    exact sum_congr rfl fun c _ => ih fun l => f ((a, b, c) :: l)
theorem range_triples (T : ℕ) (l : Bytes) (h : 3 * T ≤ l.length) : (List.range T).map
    (fun t => (l.getD (3 * t) 0, l.getD (3 * t + 1) 0, l.getD (3 * t + 2) 0)) = triples (l.take (3 * T)) := by
  induction T generalizing l with
  | zero => simp [triples]
  | succ T ih =>
    match l, h with
    | a :: b :: c :: l, h =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_succ, List.take_succ_cons, List.take_succ_cons,
        List.take_succ_cons, triples, ← ih l (by simp at h; omega)]
      rfl
    | [], h | [_], h | [_, _], h => simp only [List.length_cons, List.length_nil] at h; omega
def fromTriple (s : Triple) : Option Fq := coeffFromThreeBytes s.1 s.2.1 s.2.2
theorem fromTriple_eq (s : Triple) : fromTriple s = let z := s.1.val + 2 ^ 8 * s.2.1.val + 2 ^ 16 * (s.2.2.val % 128)
    if z < q then some (z : Fq) else none := by
  simpa [candidate, fromTriple] using coeffFromThreeBytes_eq (fun i => if i = 0 then s.1 else if i = 1 then s.2.1 else s.2.2) 0
theorem triple_fibre (c : Fq) : #{s | fromTriple s = some c} = 2 := by
  have hc : c.val < 8380417 := c.val_lt
  let x (h : ℕ) : Triple := (.ofNat 256 c.val, .ofNat 256 (c.val / 256), .ofNat 256 (c.val / 65536 + h))
  refine card_eq_two.2 ⟨x 0, x 128, fun e => ?_, ext fun ⟨a, b, d⟩ => ?_⟩
  · have := congrArg (·.2.2.val) e
    simp only [x, Fin.val_ofNat] at this; omega
  · have := a.isLt; have := b.isLt; have := d.isLt
    simp only [mem_filter, mem_univ, true_and, fromTriple_eq, mem_insert, mem_singleton, x, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat]
    constructor
    · intro h
      split_ifs at h with z
      have := congrArg ZMod.val (Option.some.inj h)
      rw [ZMod.val_natCast_of_lt z] at this
      omega
    · intro h
      have e : a.val + 2 ^ 8 * b.val + 2 ^ 16 * (d.val % 128) = c.val := by omega
      rw [e, if_pos c.val_lt, ZMod.natCast_zmod_val]
omit [Inhabited C] in
theorem reject_count (f : S → Option C) {w : ℕ} (hw : ∀ c, #{s | f s = some c} = w) :
    #{s | f s = none} = Fintype.card S - Fintype.card C * w := by
  have := sum_acc (acc := fun _ => f) 0 fun _ => 1
  simp only [mul_one, sum_const, card_univ, smul_eq_mul, hw] at this
  omega
theorem nttExact : NttExact := by
  intro b n rho h
  have card : Fintype.card Triple = 2 ^ 24 := by simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
  have hr := reject_count fromTriple (w := 2) fun c => by convert triple_fibre c
  have cq : Fintype.card Fq = q := ZMod.card q
  rw [card, cq, Nat.mul_comm q] at hr
  obtain ⟨k0, k1⟩ := keep_counts fromTriple (w := 2) hr (fun c => by convert triple_fibre c) b.ntt
  have pw : (256 : ℝ≥0∞) ^ (3 * b.ntt) = ((2 ^ 24 : ℕ) : ℝ≥0∞) ^ b.ntt := by rw [pow_mul]; norm_num
  have e (a) : nttOn b n rho a = num b.ntt (fun l => (first256 (l.filterMap fromTriple)).map Vector.get = a) /
      ((2 ^ 24 : ℕ) : ℝ≥0∞) ^ b.ntt := by
    rw [nttOn, onBytes_take h _ (fun l => (first256 ((triples l).filterMap fromTriple)).map Vector.get)
      fun l hl => by rw [← range_triples _ l (by omega), List.filterMap_map]; rfl, pw, num, num, ← tot_triples]
  exact ⟨by rw [e, k0, card, missRate], fair_of _ (fun v _ => by rw [e, k1]) (by simp)⟩

/-! ## RejBoundedPoly -/
def halves (z : Fin 256) : List (Fin 16) := [.ofNat 16 z, .ofNat 16 (z / 16)]
theorem sum_halves (f : List (Fin 16) → ℕ) : ∑ z, f (halves z) = tot 2 f := by
  rw [tot_succ, sum_congr rfl fun _ _ => tot_succ 0 _, sum_comm, ← Fintype.sum_prod_type', ← (finProdFinEquiv (m := 16) (n := 16)).sum_comp]
  refine sum_congr rfl fun ⟨a, b⟩ _ => ?_
  have := a.isLt; have := b.isLt
  rw [tot_zero, halves]
  congr 3 <;> (ext; simp [finProdFinEquiv]; try omega)
/-- The value of a half byte, as a place in [-eta, eta]. -/
def fromHalf (p : Params) (x : Fin 16) : Option (Fin (2 * p.eta + 1)) :=
  (coeffFromHalfByte p x).map fun v : ℤ => .ofNat _ (v + p.eta).toNat
def signed (p : Params) (c : Fin (2 * p.eta + 1)) : ℤ := c.val - p.eta
theorem half_facts {p : Params} (h : Stock p) : (∀ x : Fin 16, (fromHalf p x).map (signed p) = coeffFromHalfByte p x) ∧
    (∀ c, #{x | fromHalf p x = some c} = if p.eta = 2 then 3 else 1) ∧ #{x | fromHalf p x = none} = if p.eta = 2 then 1 else 7 := by
  unfold fromHalf; rewrite [coeffFromHalfByte_fun]
  rcases h with rfl | rfl | rfl <;> decide
theorem first256_map {β γ : Type} [Inhabited β] [Inhabited γ] (g : β → γ) (a : List β) :
    (first256 (a.map g)).map Vector.get = ((first256 a).map Vector.get).map (g ∘ ·) := by
  unfold first256
  rw [List.length_map]
  split_ifs with h
  · refine congrArg some (funext fun i => ?_)
    simp [Vector.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < a.length by omega)]
  · rfl
theorem boundedExact : BoundedExact := by
  intro p hp b n rho h
  obtain ⟨f1, f2, f3⟩ := half_facts hp
  obtain ⟨k0, k1⟩ := keep_counts (fromHalf p) (r := if p.eta = 2 then 1 else 7) (w := if p.eta = 2 then 3 else 1)
    (by convert f3) (fun c => by convert f2 c) (2 * b.bounded)
  have pw : (256 : ℝ≥0∞) ^ b.bounded = ((16 : ℕ) : ℝ≥0∞) ^ (2 * b.bounded) := by rw [pow_mul]; norm_num
  have e (a) : boundedOn p b n rho a = num (2 * b.bounded)
      (fun l => ((first256 (l.filterMap (fromHalf p))).map Vector.get).map (signed p ∘ ·) = a) / ((16 : ℕ) : ℝ≥0∞) ^ (2 * b.bounded) := by
    rw [boundedOn, onBytes_take h _
      (fun l => ((first256 ((l.flatMap halves).filterMap (fromHalf p))).map Vector.get).map (signed p ∘ ·)) fun l hl => ?_,
      pw, num, num, ← tot_flatMap 2 halves sum_halves]
    rw [rejBoundedPoly, ofList_h _ _ (by omega), ← first256_map, List.map_filterMap, List.filterMap_flatMap]
    simp only [f1]
    congr 3; funext z
    simp only [halves, List.filterMap_cons, List.filterMap_nil, Fin.val_ofNat, Nat.mod_eq_of_lt (show z.val / 16 < 16 by omega)]
  have inj : Function.Injective fun u : Fin 256 → Fin (2 * p.eta + 1) => signed p ∘ u := fun u v e =>
    funext fun i => Fin.ext (by have := congrFun e i; simp only [Function.comp, signed] at this; omega)
  rw [Fintype.card_fin] at k0 k1
  refine ⟨?_, fair_of (ways 16 (fun _ => if p.eta = 2 then 3 else 1) (fun _ => if p.eta = 2 then 1 else 7) (2 * b.bounded) 0 256 /
    ((16 : ℕ) : ℝ≥0∞) ^ (2 * b.bounded)) (fun v hv => ?_) fun v hv => ?_⟩
  · rw [e, missRate, ← k0, num_congr fun l _ => Option.map_eq_none_iff]
  · obtain ⟨u, rfl⟩ : ∃ u, signed p ∘ u = v := ⟨fun i => .ofNat _ (v i + p.eta).toNat, funext fun i => by
      have := mem_Icc.1 (Fintype.mem_piFinset.1 hv i)
      simp only [Function.comp, signed, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
    rw [e, ← k1 u]
    exact congrArg (fun x : ℕ => (x : ℝ≥0∞) / _) (num_congr fun l _ => (Option.map_injective inj).eq_iff' (b := some u) rfl)
  · rw [e, num_zero fun l _ x => hv ?_, Nat.cast_zero, ENNReal.zero_div]
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 x
    exact Fintype.mem_piFinset.2 fun i => by have := (u i).isLt; simp only [Function.comp, signed, mem_Icc]; omega

/-! ## ExpandMask -/
theorem maskExact : MaskExact := by
  intro p hp n rho h
  obtain ⟨c, hc, c1, c2⟩ : ∃ c, 32 * c ≤ 640 ∧ 1 + bitlen (p.gamma1 - 1) = c ∧ bitlen (p.gamma1 - 1 + p.gamma1) = c ∧ 2 ^ c = 2 * p.gamma1 := by
    obtain ⟨-, -, b3, b4, b5, b6, -⟩ := bitlens
    rcases hp with rfl | rfl | rfl
    exacts [⟨18, by omega, congrArg (1 + ·) b3, b5, by decide⟩, ⟨20, by omega, congrArg (1 + ·) b4, b6, by decide⟩, ⟨20, by omega, congrArg (1 + ·) b4, b6, by decide⟩]
  have e (a) := onBytes_take (m := 32 * c) (n := n) (by omega)
    (fun X => some (bitUnpack (X.h rho (32 * (1 + bitlen (p.gamma1 - 1)))) (p.gamma1 - 1) p.gamma1).get)
    (fun l => some (bitUnpack l (p.gamma1 - 1) p.gamma1).get) (fun l hl => by rw [c1, ofList_h _ _ (by omega)]) a
  have m : some <$> maskOn p n rho = onBytes n fun X =>
      some (bitUnpack (X.h rho (32 * (1 + bitlen (p.gamma1 - 1)))) (p.gamma1 - 1) p.gamma1).get := by
    rw [maskOn, onBytes, onBytes, Functor.map_map]
  rw [m]
  refine fair_of (1 / 256 ^ (32 * c)) (fun v hv => ?_) fun v hv => ?_
  · have r (i) := mem_Icc.1 (Fintype.mem_piFinset.1 hv i)
    let u := bitPack (Vector.ofFn v) (p.gamma1 - 1) p.gamma1
    have hu : u.length = 32 * c := by rw [bitPack_length, c2.1]
    have back : (bitUnpack u (p.gamma1 - 1) p.gamma1).get = v := by
      rw [bitUnpack_pack _ _ _ fun i => by have := r i; rw [c2.1, c2.2]; simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]; omega]
      funext i; simp [Vector.get_eq_getElem]
    rw [e, num_one u hu fun l hl => ⟨fun x => ?_, fun x => by rw [x, back]⟩, Nat.cast_one]
    refine eq_of_number (hl.trans hu.symm) ?_
    have lt (y : Bytes) (hy : y.length = 32 * c) : number y % 2 ^ (c * 256) = number y :=
      Nat.mod_eq_of_lt (by have := number_lt y; rwa [hy, pow256, show 8 * (32 * c) = c * 256 by ring] at this)
    rw [← lt l hl, ← lt u hu, ← joined_digits, ← joined_digits]
    refine joined_congr fun i hi => ?_
    have := congrFun ((Option.some.inj x).trans back.symm) ⟨i, hi⟩
    simp only [Vector.get_eq_getElem] at this
    have a := bitUnpack_get l (p.gamma1 - 1) p.gamma1 ⟨i, hi⟩
    have b := bitUnpack_get u (p.gamma1 - 1) p.gamma1 ⟨i, hi⟩
    simp only [Fin.getElem_fin, c2.1] at a b this
    omega
  · rw [e, num_zero fun l _ x => hv ?_, Nat.cast_zero, ENNReal.zero_div]
    obtain rfl := Option.some.inj x
    refine Fintype.mem_piFinset.2 fun i => ?_
    have a := bitUnpack_get l (p.gamma1 - 1) p.gamma1 i
    have := Nat.mod_lt (number l / 2 ^ (c * i)) (show 0 < 2 ^ c by positivity)
    rw [c2.1] at a
    rw [Vector.get_eq_getElem, ← Fin.getElem_fin, a, mem_Icc]; omega
end Fips204.Count
