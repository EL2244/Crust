import Refine.Yedoma.Statement.Give
import Refine.SeedEngine.Proof.Digits
/-! # The points that a party gives are the forms of the model -/
namespace Refine.Yedoma.Proof.Give
open Aeneas Aeneas.Std Rust yedoma Refine.Yedoma.Sign Classical
open Refine.SeedEngine (bit)
open Refine.SeedEngine.Proof (bit_eq)
open _root_.ExactSeeds Shares
open _root_.ExactSeeds.Shares.Engine (tableRow mixed pick)
open Common (Vec Fq q scale ringMul Mat)

/-! ## Planes -/
theorem sum_bits (f : ℕ → Bool) (n : ℕ) : (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ i) < 2 ^ n ∧
    ∀ j, (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ i).testBit j = (decide (j < n) && f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine ⟨by have := ih.1; cases f n <;> simp [pow_succ] <;> omega, fun j => ?_⟩
    rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ ih.1, ih.2]
    rcases lt_trichotomy j n with h | rfl | h
    · simp [h, h.le]
    · cases f j <;> simp
    · have : ¬ j < n + 1 := by omega
      have e : j - n = (j - n - 1) + 1 := by omega
      rw [if_neg (by omega), e]
      cases f n <;> simp [this, Nat.testBit_succ]
theorem packed_bit {n w : ℕ} (f : ℕ → Bool) (h : w < n) {j : ℕ} (hj : j < 64) : ((packed n f)[w]!).val.testBit j = f (64 * w + j) := by
  have := sum_bits (fun i => f (64 * w + i)) 64
  rw [getElem!_pos _ _ (by simpa [packed] using h)]
  simp only [packed, List.getElem_map, List.getElem_range]
  show (BitVec.ofNat 64 _).toNat.testBit j = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this.1, this.2]; simp [hj]
theorem flat_get {α : Type} [Inhabited α] (g : ℕ → List α) {w : ℕ} (hg : ∀ c, (g c).length = w) {m c r : ℕ} (hc : c < m) (hr : r < w) :
    ((List.range m).flatMap g)[c * w + r]! = (g c)[r]! := by
  induction m with
  | zero => omega
  | succ m ih =>
    have len : ((List.range m).flatMap g).length = m * w := by simp [List.length_flatMap, hg]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [List.getElem!_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
    · have : (c + 1) * w ≤ m * w := Nat.mul_le_mul_right _ h
      rw [List.getElem?_append_left (by rw [len]; nlinarith)]
      simpa only [List.getElem!_eq_getElem?_getD] using ih h
    · rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
theorem plane_planes {m n c i : ℕ} (f : ℕ → ℕ → Bool) (hc : c < m) (hi : i < n) : plane m (planes m n f) c i = f c i := by
  have len : (planes m n f).length / m = upTo n 64 := by
    have : (planes m n f).length = m * upTo n 64 := by simp [planes, packed, List.length_flatMap]
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hw : i / 64 < upTo n 64 := by unfold upTo; omega
  have a : (64 * (c * upTo n 64) + i) / 64 = c * upTo n 64 + i / 64 := by omega
  have b : (64 * (c * upTo n 64) + i) % 64 = i % 64 := by omega
  rw [plane, len, bit_eq, a, b, planes, flat_get _ (by simp [packed]) hc hw, packed_bit _ hw (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]

section Points
variable {R : Type} [CommRing R] (two : (1 : R) + 1 = 0) (z : ℕ → R) (m : ℕ)
include two
theorem cast_xor (a b : Bool) : ((xor a b).toNat : R) = a.toNat + b.toNat := by cases a <;> cases b <;> simp [two]
theorem sum_summed (l : List U64) (lanes : List ℕ) :
    ∑ c ∈ Finset.range m, ((summed m l c lanes).toNat : R) * z c = (lanes.map (point z m l)).sum := by
  induction lanes with
  | nil => simp [summed]
  | cons i lanes ih =>
    simp only [summed, List.foldr_cons, cast_xor two, add_mul, Finset.sum_add_distrib, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; rfl
omit two in
theorem point_planes {n i : ℕ} (f : ℕ → ℕ → Bool) (hi : i < n) :
    point z m (planes m n f) i = ∑ c ∈ Finset.range m, ((f c i).toNat : R) * z c :=
  Finset.sum_congr rfl fun c hc => by rw [plane_planes f (Finset.mem_range.1 hc) hi]
end Points
theorem sum_filter_range {M : Type} [AddCommMonoid M] (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (g : ℕ → M) :
    (((List.range n).filter (p ·)).map g).sum = ∑ i ∈ Finset.range n with p i, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]

theorem marks_sums {R : Type} [CommRing R] (two : (1 : R) + 1 = 0) {z : ℕ → R} {m : ℕ} {y : Near} {v : List ℕ} {j : ℕ} (hj : j < v.length)
    {rows columns : ℕ → R} {mark : R} (held : HoldsTables z m y v.length j rows columns mark) :
    (∀ i : Fin 3, ((mixed (v[j]! : ℕ))[i.val]?.map fun h => (rows h, ∑ l ∈ tableRow (v[j]! : ℕ) h, columns l)).getD 0 =
      (point z m (markSide m y v 0) (v.length * i + j), point z m (markSide m y v 1) (v.length * i + j))) ∧
      mark + ∑ h ∈ Finset.range 34 with tableRow (v[j]! : ℕ) h = Finset.range 32, rows h = point z m (markSide m y v 2) j := by
  obtain ⟨high, low, lam⟩ := held
  refine ⟨fun i => ?_, ?_⟩
  · have hi : v.length * i + j < 3 * v.length := by have := i.2; nlinarith
    have a : (v.length * i + j) % v.length = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have b : (v.length * i + j) / v.length = i := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
    simp only [markSide, point_planes z m _ hi, sum_summed two, if_pos hi, a, b]
    cases e : (mixed ((v[j]! : ℕ) : Fp))[i.val]? with
    | none => simp [entries]; rfl
    | some h =>
      have lt : h < 34 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? e)).1
      simp only [Option.map_some, Option.getD_some, Option.toList_some, entries, List.flatMap_singleton, List.map_map]
      rw [sum_filter_range]
      have : {l ∈ Finset.range 32 | l ∈ tableRow ((v[j]! : ℕ) : Fp) h} = tableRow ((v[j]! : ℕ) : Fp) h := by
        ext l; simp only [Finset.mem_filter, tableRow]; tauto
      rw [this, high h lt, Finset.sum_congr (s₁ := tableRow _ h) rfl fun l hl => low l (Finset.mem_range.1 (Finset.mem_filter.1 hl).1)]; simp
  · simp only [markSide, point_planes z m _ hj, cast_xor two, add_mul, Finset.sum_add_distrib, hj, decide_true, Bool.true_and,
      sum_summed two, lam, entries, List.map_map]
    rw [sum_filter_range, Finset.sum_congr rfl fun h hh => high h (Finset.mem_range.1 (Finset.mem_filter.1 hh).1)]; rfl
theorem two_bits {R : Type} [CommRing R] (bit : ZMod 2 →+* R) : (1 : R) + 1 = 0 := by
  have : bit (1 + 1) = 0 := by rw [show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
  simpa using this
theorem marks_forms {Γ : ExactSeeds.Profile} {G : Shares.Engine Γ} (x : G.Seen) (u : G.Hand) (z : ℕ → G.E) (m : ℕ) (y : Near)
    (v : List ℕ) (e : Seat Γ.σ) (hj : e.2.val < v.length) (got : x.got (.plain .short (.shift e)) = (v[e.2.val]! : ℕ))
    (held : HoldsTables z m y v.length e.2 (fun a => u.wire .two (.rows (x.owner e.1) e.1 e.2 a))
      (fun b => u.wire .two (.columns (x.owner e.1) e.1 e.2 b)) (u.wire .two (.lam (x.owner e.1) e.1 e.2))) :
    (∀ i : Fin 3, x.markPair u e i = (point z m (markSide m y v 0) (v.length * i + e.2), point z m (markSide m y v 1) (v.length * i + e.2))) ∧
      ∀ A, x.line A u .two (.mark e) = point z m (markSide m y v 2) e.2 := by
  have h := marks_sums (two_bits G.bit) hj held
  simp only [Engine.Seen.markPair, Engine.Seen.line, got]
  exact ⟨h.1, fun _ => h.2⟩

/-! ## Residues -/
theorem one_slot {M : Type} [AddCommMonoid M] (x : Facts) {a : ℕ} (ha : a = 0 ∨ a = x.long.1 ∨ a = x.long.2) (v : M) :
    (x.slots.map fun r => if a = r then v else 0).sum = v := by
  rw [Facts.slots, sum_filter_range, Finset.sum_ite_eq, if_pos]
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, ha⟩
theorem app_sum (A : Mat) (l : List ℕ) (f : ℕ → Vec 5 Fq) (k) : (l.map fun r => A.app (f r) k).sum = A.app (fun i => (l.map (f · i)).sum) k := by
  induction l with
  | nil => simp [Mat.app, ringMul]
  | cons r l ih => simp only [List.map_cons, List.sum_cons, ih]; simp only [Mat.app, ringMul, mul_add, Finset.sum_add_distrib]
theorem nonce_sum {Γ : ExactSeeds.Profile} {G : Shares.Engine Γ} (x : G.Seen) (u : G.Hand) (t : Try) (h : Held)
    (len : h.kept.y.length = 768) (kept : ∀ i, u.wire .long (.kept x.kept i) = vector q 3 h.kept.y i)
    (fresh : ∀ i, u.wire .long (.fresh x.fresh i) = vector q 2 h.fresh.y i) (i : Fin (5 * 256)) :
    (t.facts.slots.map (nonce t h · i)).sum = x.nonce u i := by
  unfold Engine.Seen.nonce
  split
  · next hi =>
    rw [kept, ← one_slot t.facts (.inr (.inl rfl)) (vector q 3 h.kept.y ⟨i, hi⟩)]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [Sign.nonce, vector]
    split
    · rw [List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact hi), List.getD_replicate _ hi, Nat.cast_zero]
  · next hi =>
    rw [fresh, ← one_slot t.facts (.inr (.inr rfl)) (vector q 2 h.fresh.y ⟨i - 768, by have := i.2; omega⟩)]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [Sign.nonce, vector]
    have e : (if t.facts.long.1 = r then h.kept.y else List.replicate 768 0).length = 768 := by
      split
      · exact len
      · exact List.length_replicate
    rw [List.getD_append_right _ _ _ _ (by omega), e]
    split
    · rfl
    · rw [List.getD_replicate _ (by have := i.2; omega), Nat.cast_zero]
theorem scale_drop {m n n' : ℕ} (c : Chal) (l : List ℕ) (d : ℕ) (i : Fin (n * 256)) (j : Fin (n' * 256)) (e : j.val = 256 * d + i) :
    scale c (vector m n (l.drop (256 * d))) i = scale c (vector m n' l) j := by
  have a : j.modNat = i.modNat := Fin.ext (by simp only [Fin.coe_modNat]; omega)
  simp only [scale, ringMul, a, vector]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [finProdFinEquiv_apply_val, Fin.coe_divNat, List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 4; omega
theorem values_get {m n : ℕ} [NeZero m] (v : Vec n (ZMod m)) {k : ℕ} (h : k < n * 256) : (((values v)[k]! : ℕ) : ZMod m) = v ⟨k, h⟩ := by
  rw [getElem!_pos _ _ (by simpa [values] using h)]; simp [values]

theorem regroup {R : Type} [CommRing R] (s c y a g K w : R) (h : c * s = 1) : -y + (a + g + (K - w) * s) = (K - c * y - w) * s + a + g := by
  linear_combination y * h
theorem sixteen : (16 : Fq) * 16⁻¹ = 1 := by
  have := ZMod.coe_mul_inv_eq_one (n := q) 16 (by norm_num)
  rwa [Nat.cast_ofNat] at this
theorem first_slot {M : Type} [AddCommMonoid M] (x : Facts) (v : M) : (x.slots.map fun r => if r = 0 then v else 0).sum = v := by
  simp only [eq_comm (b := 0), one_slot x (.inl rfl)]
theorem low_sum {R : Type} [CommRing R] (x : Facts) (f : ℕ → R) {y a g K w s c : R} (hy : (x.slots.map f).sum = y) (h : c * s = 1) :
    (x.slots.map fun r => -f r + if r = 0 then a + g + (K - w) * s else 0).sum = (K - c * y - w) * s + a + g := by
  rw [List.sum_map_add, first_slot, ← regroup _ _ _ _ _ _ _ h, ← hy, List.sum_neg, List.map_map, Function.comp_def]
theorem lowPart_apply (k : Share) (t : Try) (h : Held) (gate : List ℕ) (r : ℕ) (i) : lowPart k t h gate r i =
    -(Fips204.toMat k.group.A).app (nonce t h r) i + if r = 0 then
      scale (chal t.c) (vector q 6 (k.long.drop 1280)) i + vector q 6 gate i + (4190208 - vector q 6 t.w1 i) * 16⁻¹ else 0 := by
  rw [lowPart]
theorem line_low {Γ : ExactSeeds.Profile} {G : Shares.Engine Γ} (x : G.Seen) (u : G.Hand) (A : Mat) (i) :
    @Eq Fq (x.line A u .long (.low i)) ((4190208 - 16 * A.app (x.nonce u) i - (x.tops i).val) * 16⁻¹ +
      scale (S := Fq) x.c (fun i => u.wire .long (.key₂ i)) i + u.wire .long (.gate x.gate i)) := by
  rw [Engine.Seen.line]
section Lines
variable {Γ : ExactSeeds.Profile} {G : Shares.Engine Γ} {x : G.Seen} {u : G.Hand} {k : Share} {t : Try} {h : Held} (hc : x.c = chal t.c)
include hc
theorem release_form (y : ∀ i, (t.facts.slots.map (nonce t h · i)).sum = x.nonce u i) (key : ∀ i, u.wire .long (.key₁ i) = vector q 5 k.long i)
    (A) (i) : (t.facts.slots.map (releasePart k t h · i)).sum = x.line A u .long (.release i) := by
  show _ = x.nonce u i + scale x.c (fun i => u.wire .long (.key₁ i)) i
  rw [funext key, hc, ← y, ← first_slot t.facts (scale (chal t.c) (vector q 5 k.long) i), ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [releasePart, Pi.add_apply, ite_apply, Pi.zero_apply]
theorem low_form (y : ∀ i, (t.facts.slots.map (nonce t h · i)).sum = x.nonce u i) (gate : List ℕ)
    (key : ∀ i, u.wire .long (.key₂ i) = vector q 6 (k.long.drop 1280) i) (hg : ∀ i, u.wire .long (.gate x.gate i) = vector q 6 gate i)
    (top : ∀ i, ((x.tops i).val : Fq) = vector q 6 t.w1 i) (i) :
    (t.facts.slots.map (lowPart k t h gate · i)).sum = x.line (Fips204.toMat k.group.A) u .long (.low i) := by
  rw [line_low, funext key, hc, hg, top, List.map_congr_left fun r _ => lowPart_apply k t h gate r i]
  have e := (app_sum (Fips204.toMat k.group.A) t.facts.slots (nonce t h) i).trans (congrArg ((Fips204.toMat k.group.A).app · i) (funext y))
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Fq, ∀ r, (Fips204.toMat k.group.A).app (nonce t h r) i = f r := ⟨_, fun _ => rfl⟩
  have inv := sixteen
  simp only [hf] at e ⊢
  generalize (Fips204.toMat k.group.A).app (x.nonce u) i = z at e ⊢
  generalize scale (chal t.c) (vector q 6 (k.long.drop 1280)) i = a
  generalize vector q 6 gate i = g
  generalize vector q 6 t.w1 i = w
  generalize (16 : Fq)⁻¹ = s at inv ⊢
  exact low_sum t.facts f e inv
theorem shift_form (r : ℕ) (key₁ : ∀ i, u.wire .short (.key₁ i) = vector 1021 5 k.short[r]! i)
    (key₂ : ∀ i, u.wire .short (.key₂ i) = vector 1021 6 (k.short[r]!.drop 1280) i) (P : ExactSeeds.Part) (a b : ℕ)
    (lt : P.width * a + b < (partShape (Script.number P)).places) :
    ((shiftPart k t r (Script.number P))[P.width * a + b]! : ℕ) = x.shifts u P a b := by
  cases P
  · have lt : 64 * a + b < 6 * 256 := lt
    refine (values_get _ lt).trans ?_
    rw [Engine.Seen.shifts, funext key₂, hc, pick, dif_pos lt]
  · have lt : 32 * a + b < 3 * 256 := lt
    refine (values_get _ lt).trans ?_
    rw [Engine.Seen.shifts, funext key₁, hc, pick, dif_pos lt]
    exact scale_drop _ _ 0 _ _ (Nat.zero_add _).symm
  · have lt : 32 * a + b < 2 * 256 := lt
    refine (values_get _ lt).trans ?_
    rw [Engine.Seen.shifts, funext key₁, hc, pick, dif_pos lt]
    exact scale_drop _ _ 3 _ _ rfl
end Lines

theorem givesForms : GivesForms := fun _ _ x u _ t h hc len =>
  ⟨fun kept fresh => ⟨fun key => release_form hc (nonce_sum x u t h len kept fresh) key _, low_form hc (nonce_sum x u t h len kept fresh)⟩,
    shift_form hc, marks_forms x u⟩

end Refine.Yedoma.Proof.Give
