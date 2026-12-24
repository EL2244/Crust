import Refine.OgiveGame.Proof.Bytes.Sets
/-! # Halves, sums and told values as bytes -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function
open Common hiding part
open Rust (le number fix)
open Fips204 (part)
open Refine.Mldsa (read)
open _root_.Ogive (Bits Hash Key Salt Word Counts Bodies Seats below Resp pack20)
variable {f : Shape} {Y : Setup f}

/-! ## Rows -/
@[simp] theorem model_m (ρ : Row) : (model ρ).m = ρ.m := rfl
@[simp] theorem model_G (ρ : Row) : (model ρ).G = ρ.G := rfl
@[simp] theorem model_lo (ρ : Row) : (model ρ).lo = ρ.lo := rfl
theorem row_bits {ρ : Row} (h : ρ ∈ rows) : ρ.bits ≤ 7 := by revert ρ; decide
theorem row_even {ρ : Row} (h : ρ ∈ rows) (n : ρ.n ≠ 0) : ρ.Even := by unfold Row.Even; revert ρ; decide
theorem circle_lt (x : Y.Γ.ρ.Circle) : x.val < Y.ρ.G := ZMod.val_lt (n := 2 ^ Y.ρ.bits) x
theorem circle_cast (x : ℕ) : ((x : Y.Γ.ρ.Circle)).val = x % Y.ρ.G := ZMod.val_natCast (2 ^ Y.ρ.bits) x

/-! ## Packed values -/
theorem pack_holds (w : ℕ) (v : List ℕ) : HoldsBits (pack w v) (v.length * w) := by
  refine ⟨by rw [pack_length, Nat.mul_comm], fun e he => ?_⟩
  rw [pack, bitAt_bitString, List.getD_eq_default]
  rw [← Blocks.self_upTo v, upTo, List.flatMap_map, even_len, Nat.mul_comm]; simpa using he
/-- A string that holds s values of w bits is the packing of its fields. -/
theorem pack_fields {b : Bytes} {s w : ℕ} (h : HoldsBits b (s * w)) : pack w (upTo s fun p => field b (w * p) w) = b := by
  refine bits_ext (by rw [pack_length, h.1]; simp [upTo, Nat.mul_comm]) fun e => ?_
  rw [pack, bitAt_bitString, upTo, List.flatMap_map]
  by_cases c : e < w * s
  · have w0 : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at c
    have := even_get w (fun p => field b (w * p) w) (n := s) (k := e / w) (j := e % w) (Nat.div_lt_of_lt_mul c) (Nat.mod_lt _ w0)
    rw [Nat.div_add_mod] at this
    rw [this, field_testBit, Nat.div_add_mod]; simp [Nat.mod_lt _ w0]
  · rw [List.getD_eq_default _ _ (by rw [even_len]; omega), h.2 e (by rw [Nat.mul_comm]; omega)]

/-! ## Halves -/
theorem dec_enc {ρ : Row} (h : ρ ∈ rows) {v : List ℕ} (l : v.length = 768) (b : ∀ y ∈ v, y < ρ.m) : ρ.dec (ρ.enc v) = some v := decodes ρ h v l b
theorem ofDigits_digits {L : ℕ} (hL : 0 < L) : ∀ k x, x < L ^ k → Nat.ofDigits L (upTo k fun j => x / L ^ j % L) = x
  | 0, x, h => by simp at h; simp [upTo, h]
  | k + 1, x, h => by
    have := ofDigits_digits hL k (x / L) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at h))
    rw [upTo, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits_cons]
    simp only [upTo, Nat.div_div_eq_div_mul, ← pow_succ'] at this
    simp only [Function.comp_def, Nat.succ_eq_add_one, this, pow_zero, Nat.div_one]
    exact Nat.mod_add_div x L
theorem enc_dec {ρ : Row} (h : ρ ∈ rows) {b : Bytes} {v : List ℕ} (e : ρ.dec b = some v) : ρ.enc v = b := by
  simp only [Row.dec] at e
  split_ifs at e with h1 he h3 <;> obtain rfl := Option.some.inj e <;> rw [not_not] at h1
  · obtain ⟨a, -⟩ := Row.even_sizes he
    rw [Row.enc, if_pos he]
    exact pack_fields ⟨by omega, fun _ k => bitAt_high _ (by omega)⟩
  obtain ⟨g1, g2, g3, -, g5, g6, g7, -, g9⟩ := Row.group_facts (Row.odd h he)
  have gb := group_bits (Row.odd h he)
  generalize hD : (fun n => field (b.drop 384) (ρ.span ρ.full * n) (ρ.span (ρ.digits n))) = D at h3
  have eD (n) : field (b.drop 384) (ρ.span ρ.full * n) (ρ.span (ρ.digits n)) = D n := by rw [← hD]
  simp only [eD] at h3 ⊢
  have low (p) : D (p / ρ.full) / ρ.L ^ (p % ρ.full) % ρ.L < ρ.L := Nat.mod_lt _ (by omega)
  rw [Row.enc, if_neg he, upTo, List.map_map, List.map_map]
  refine Eq.trans (congrArg₂ (· ++ ·) ?_ ?_) (List.take_append_drop 384 b)
  · refine Eq.trans ?_ (pack_fields (b := b.take 384) (s := 768) (w := 4) ⟨by simp; omega, fun _ k => bitAt_high _ (by simp; omega)⟩)
    refine congrArg _ (List.map_congr_left fun p hp => ?_)
    have hp : p < 768 := by simpa using hp
    rw [Function.comp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (low p), Nat.add_zero, ← field_left (b.take 384) (b.drop 384) (by simp; omega),
      List.take_append_drop]
  have dig (n) (hn : n < ρ.groups) : Nat.ofDigits ρ.L (part ((List.range 768).map ((· % ρ.L) ∘ fun p =>
      ρ.L * field b (4 * p) 4 + D (p / ρ.full) / ρ.L ^ (p % ρ.full) % ρ.L)) (ρ.full * n) ρ.full) = D n := by
    rw [← ofDigits_digits (by omega) _ _ (h3.2 n hn)]
    refine congrArg _ (List.ext_getElem (by simp [part, upTo, Row.digits]) fun j a c => ?_)
    have j1 : j < ρ.full := by simp [upTo, Row.digits] at c; omega
    simp only [part, upTo, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range, Function.comp, Nat.mul_add_mod, Nat.mod_mod,
      Nat.mul_add_div g3, Nat.div_eq_of_lt j1, Nat.mod_eq_of_lt j1, Nat.add_zero, ofDigits_digits (by omega : 0 < ρ.L) _ _ (h3.2 n hn)]
  rw [List.flatMap_congr fun n hn => congrArg _ (dig n (List.mem_range.1 hn))]
  have len := flat_len (fun n => lowBits (ρ.span (ρ.digits n)) (D n)) (fun n => ρ.span (ρ.digits n)) (fun _ => lowBits_length ..) ρ.groups
  rw [← sum_list_map_range_eq ρ.groups, gb] at len
  refine bits_ext (by rw [bitString_length, len, h3.1.1]) fun e => ?_
  rw [bitAt_bitString]
  by_cases c : e < ρ.digitBits
  · have s0 : 0 < ρ.span ρ.full := by
      rcases Row.odd h he with k | k
      · obtain ⟨a, -, c, -⟩ := Row.sizes_22 k; rw [a, c]; decide
      · obtain ⟨a, -, c, -⟩ := Row.sizes_24 k; rw [a, c]; decide
    have m := Nat.div_add_mod e (ρ.span ρ.full)
    have ml := Nat.mod_lt e s0
    have n1 : e / ρ.span ρ.full < ρ.groups ∧ e % ρ.span ρ.full < ρ.span (ρ.digits (e / ρ.span ρ.full)) := by
      rcases Row.odd h he with k | k
      · obtain ⟨a, b, c', d, f, -⟩ := Row.sizes_22 k
        rw [a, c'] at ml ⊢
        refine ⟨by omega, ?_⟩
        by_cases z : e / 58 < 59
        · rw [Row.digits, a, min_eq_left (by omega), c']; omega
        · rw [Row.digits, a, show min 13 (768 - 13 * (e / 58)) = 1 by omega, d]; omega
      · obtain ⟨a, b, c', d, f, -⟩ := Row.sizes_24 k
        rw [a, c'] at ml ⊢
        refine ⟨by omega, ?_⟩
        by_cases z : e / 23 < 153
        · rw [Row.digits, a, min_eq_left (by omega), c']; omega
        · rw [Row.digits, a, show min 5 (768 - 5 * (e / 23)) = 3 by omega, d]; omega
    have := flat_get (fun n => lowBits (ρ.span (ρ.digits n)) (D n)) (fun n => ρ.span (ρ.digits n)) (fun _ => lowBits_length ..) n1.1 n1.2
    rw [← sum_list_map_range_eq, (g9 _ n1.1).2.2.1, m] at this
    rw [this, ← eD]
    simp [lowBits, List.getD_eq_getElem?_getD, n1.2, field_testBit, m]
  · rw [List.getD_eq_default _ _ (by omega), h3.1.2 e (by omega)]
theorem enc_vals_length (h : Y.Fit) (x : Y.Γ.ρ.Half) : (Y.ρ.enc (vals x)).length = Y.ρ.h := enc_length h.row (vals_length x)
theorem dec_vals (h : Y.Fit) (x : Y.Γ.ρ.Half) : Y.ρ.dec (Y.ρ.enc (vals x)) = some (vals x) := dec_enc h.row (vals_length x) (vals_lt x)
theorem dec_half (h : Y.Fit) {b : Bytes} {v : List ℕ} (e : Y.ρ.dec b = some v) : ∃ x : Y.Γ.ρ.Half, v = vals x ∧ b = Y.ρ.enc (vals x) := by
  obtain ⟨-, l, k⟩ := dec_shape h.row e
  obtain ⟨x, rfl⟩ := vals_surj (m := Y.Γ.ρ.m) l k
  exact ⟨x, rfl, (enc_dec h.row e).symm⟩
theorem enc_vals_inj (h : Y.Fit) {x y : Y.Γ.ρ.Half} (e : Y.ρ.enc (vals x) = Y.ρ.enc (vals y)) : x = y :=
  vals_injective (Option.some.inj (by rw [← dec_vals h, e, dec_vals h]))

/-! ## Sums -/
variable {K : ℕ} {x y : Fin 64 → Y.Γ.ρ.Wrap} {α : Type}
/-- Half number n of the sums. -/
def halfAt (x : Fin 64 → Y.Γ.ρ.Wrap) (n : ℕ) : Y.Γ.ρ.Half :=
  if h : n / 2 < 64 then (if n % 2 = 0 then (x ⟨n / 2, h⟩).1 else (x ⟨n / 2, h⟩).2) else 0
theorem halfAt_even (x : Fin 64 → Y.Γ.ρ.Wrap) (j : Fin 64) : halfAt x (2 * j) = (x j).1 := by simp [halfAt]
theorem halfAt_odd (x : Fin 64 → Y.Γ.ρ.Wrap) (j : Fin 64) : halfAt x (2 * j + 1) = (x j).2 := by
  simp [halfAt, show (2 * j.val + 1) / 2 = j by omega]
theorem sums_eq (hK : K ≤ 64) (E : Y.Γ.ρ.Half → List α) (x : Fin 64 → Y.Γ.ρ.Wrap) :
    (first K x).flatMap (fun y => E y.1 ++ E y.2) = (upTo K fun j => E (halfAt x (2 * j)) ++ E (halfAt x (2 * j + 1))).flatten := by
  rw [List.flatMap_def, first_map, upTo_eq_first hK fun k _ => by rw [halfAt_even, halfAt_odd]]
theorem flat_length {n k : ℕ} {F : ℕ → List α} (h : ∀ i < n, (F i).length = k) : (upTo n F).flatten.length = k * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [upTo_succ, List.flatten_append, List.length_append, ih fun i c => h i (by omega)]; simp [h, Nat.mul_succ]
theorem sumVals_length (hK : K ≤ 64) (x : Fin 64 → Y.Γ.ρ.Wrap) : (sumVals K x).length = 1536 * K := by
  rw [sumVals, sums_eq hK vals, flat_length (k := 1536) fun _ _ => by rw [List.length_append, vals_length, vals_length]]
theorem sumBytes_eq (hK : K ≤ 64) (x : Fin 64 → Y.Γ.ρ.Wrap) : sumBytes K x = (upTo (2 * K) fun n => Y.ρ.enc (vals (halfAt x n))).flatten := by
  rw [sumBytes, sums_eq hK fun z => Y.ρ.enc (vals z), upTo_pairs fun n => Y.ρ.enc (vals (halfAt x n))]
theorem sumVals_eq (hK : K ≤ 64) (x : Fin 64 → Y.Γ.ρ.Wrap) : sumVals K x = (upTo (2 * K) fun n => vals (halfAt x n)).flatten := by
  rw [sumVals, sums_eq hK vals, upTo_pairs fun n => vals (halfAt x n)]
theorem sumBytes_length (h : Y.Fit) (hK : K ≤ 64) (x : Fin 64 → Y.Γ.ρ.Wrap) : (sumBytes K x).length = 2 * K * Y.ρ.h := by
  rw [sumBytes_eq hK, flat_length fun _ _ => enc_vals_length h _, Nat.mul_comm]
theorem part_sumVals (hK : K ≤ 64) (x : Fin 64 → Y.Γ.ρ.Wrap) (j : Fin 64) (hj : j.val < K) :
    part (sumVals K x) (1536 * j) 1536 = vals (x j).1 ++ vals (x j).2 := by
  rw [sumVals, sums_eq hK vals, part_upTo (fun _ _ => by rw [List.length_append, vals_length, vals_length]) hj, halfAt_even, halfAt_odd]
theorem sumVals_inj (hK : K ≤ 64) (hx : x = below K x) (hy : y = below K y) (e : sumVals K x = sumVals K y) : x = y :=
  eq_of_first hx hy fun k hk => by
    have := (part_sumVals hK x k hk).symm.trans (e ▸ part_sumVals hK y k hk)
    obtain ⟨a, b⟩ := List.append_inj this (by rw [vals_length, vals_length])
    exact Prod.ext (vals_injective a) (vals_injective b)
theorem readSums_sumBytes (h : Y.Fit) (hK : K ≤ 64) {G : Group} (hG : G.τ = Y.τ) (x : Fin 64 → Y.Γ.ρ.Wrap) :
    readSums G (sumBytes K x) K = .ok (sumVals K x) := by
  have r : G.τ.row = Y.ρ := by rw [hG]; rfl
  unfold readSums
  rw [r, need_pos (sumBytes_length h hK x), step_ok, somes_upTo (g := fun n => vals (halfAt x n)) _ fun n hn => ?_, sumVals_eq hK]
  · rfl
  · rw [sumBytes_eq hK, part_upTo (fun _ _ => enc_vals_length h _) hn, dec_vals h]
theorem sumBytes_inj (h : Y.Fit) (hK : K ≤ 64) (hx : x = below K x) (hy : y = below K y) (e : sumBytes K x = sumBytes K y) : x = y :=
  sumVals_inj hK hx hy (Except.ok.inj ((readSums_sumBytes h hK (G := Y.group 0 0) rfl x).symm.trans
    (e ▸ readSums_sumBytes h hK (G := Y.group 0 0) rfl y)))
theorem readSums_ok (h : Y.Fit) (hK : K ≤ 64) {G : Group} (hG : G.τ = Y.τ) {b : Bytes} {v : List ℕ} (e : readSums G b K = .ok v) :
    ∃ x : Fin 64 → Y.Γ.ρ.Wrap, x = below K x ∧ b = sumBytes K x ∧ v = sumVals K x := by
  have r : G.τ.row = Y.ρ := by rw [hG]; rfl
  suffices ∃ x : Fin 64 → Y.Γ.ρ.Wrap, x = below K x ∧ b = sumBytes K x by
    obtain ⟨x, a, rfl⟩ := this
    exact ⟨x, a, rfl, Except.ok.inj (e.symm.trans (readSums_sumBytes h hK hG x))⟩
  unfold readSums at e
  rw [r] at e
  have bind_ok {α β : Type} {x : Step α} {k : α → Step β} {y : β} (e : x >>= k = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
    cases x <;> first | exact ⟨_, rfl, e⟩ | cases e
  obtain ⟨_, e1, e⟩ := bind_ok e
  obtain ⟨l, e2, -⟩ := bind_ok e
  have len : b.length = 2 * K * Y.ρ.h := by_contra fun c => by rw [need_neg c] at e1; cases e1
  have all : (List.range (2 * K)).mapM (fun m => Y.ρ.dec (part b (Y.ρ.h * m) Y.ρ.h)) = some l := by
    generalize (List.range (2 * K)).mapM (fun m => Y.ρ.dec (part b (Y.ρ.h * m) Y.ρ.h)) = o at e2
    cases o <;> cases e2; rfl
  have each (n) : ∃ z : Y.Γ.ρ.Half, n < 2 * K → part b (Y.ρ.h * n) Y.ρ.h = Y.ρ.enc (vals z) := by
    by_cases c : n < 2 * K
    · cases d : Y.ρ.dec (part b (Y.ρ.h * n) Y.ρ.h) with
      | none =>
        have := (mapM_some all).get (i := n) (by simpa using c) (by rw [← (mapM_some all).length_eq]; simpa using c)
        simp [d] at this
      | some u => obtain ⟨z, -, k⟩ := dec_half h d; exact ⟨z, fun _ => k⟩
    · exact ⟨0, fun k => absurd k c⟩
  choose z hz using each
  refine ⟨below K fun j => (z (2 * j), z (2 * j + 1)), (below_below _).symm, ?_⟩
  rw [sumBytes_eq hK, ← parts_flatten (k := Y.ρ.h) (m := 2 * K) b (by rw [len, Nat.mul_comm])]
  refine congrArg _ (List.ext_getElem (by simp [upTo]) fun n a _ => ?_)
  have c : n < 2 * K := by simpa using a
  have d : n / 2 < K := by omega
  simp only [List.getElem_ofFn, upTo, List.getElem_map, List.getElem_range, hz n c, halfAt, dif_pos (show n / 2 < 64 by omega), below, if_pos d]
  split
  · rw [show 2 * (n / 2) = n by omega]
  · rw [show 2 * (n / 2) + 1 = n by omega]
/-- Opened, on the values of both halves. -/
theorem opened_vals (z : Y.Γ.ρ.Wrap) : Y.ρ.opened (vals z.1 ++ vals z.2) = Y.Γ.ρ.opened z := funext fun p => by
  have e : (vals z.1 ++ vals z.2)[p.val]! = (Ogive.join z (m := 6 * 256) (by decide) p).val := by
    have := p.2
    rw [getElem!_pos _ _ (by rw [List.length_append, vals_length, vals_length]; omega), List.getElem_append, Ogive.join]
    simp only [vals_length]
    split <;> exact List.getElem_ofFn ..
  simp only [Row.opened, _root_.Ogive.Row.opened, e]
  split_ifs with a b b <;> first | rfl | exact absurd a b | exact absurd b a
/-- Add, on the halves of all places. -/
theorem addHalves_vals (p : Fin f.places → Y.Γ.ρ.Half) {X : ℕ → List ℕ} (e : ∀ l : Fin f.places, X l = vals (p l)) :
    addHalves (formOf f) Y.ρ.m X = (vals (f.add p).1, vals (f.add p).2) := by
  have s (a b : Y.Γ.ρ.Half) : plus Y.ρ.m (vals a) (vals b) = vals (a + b) := plus_vals a b
  rcases f with _ | c
  · rw [addHalves, if_pos (by rfl), show X 0 = _ from e 0, show X 1 = _ from e 1, show X 2 = _ from e 2, s, s]; rfl
  · rw [addHalves, if_neg (by cases c <;> simp [formOf]), show X 0 = _ from e 0, show X 1 = _ from e 1, show X 2 = _ from e 2,
      show X 3 = _ from e 3, s, s]; rfl

/-! ## Told values -/
variable {s : ℕ}
theorem toldBytes_holds (hs : s ≤ 64) (t : Counts Y.Γ) : HoldsBits (toldBytes s t) (s * Y.ρ.bits) := by
  have := pack_holds Y.ρ.bits (first s fun k => (t k).val)
  rwa [first_length _ hs] at this
theorem field_toldBytes (hs : s ≤ 64) (t : Counts Y.Γ) (k : Fin 64) (hk : k.val < s) :
    field (toldBytes s t) (Y.ρ.bits * k) Y.ρ.bits = (t k).val := by
  rw [toldBytes, field_pack _ _ (by rwa [first_length _ hs]) (by rw [first_get _ k hk]; exact circle_lt _), first_get _ k hk]
theorem told_of_holds (hs : s ≤ 64) {b : Bytes} (h : HoldsBits b (s * Y.ρ.bits)) : ∃ t : Counts Y.Γ, t = below s t ∧ b = toldBytes s t := by
  refine ⟨below s fun k => (field b (Y.ρ.bits * k) Y.ρ.bits : ℕ), (below_below _).symm, ?_⟩
  rw [toldBytes, ← upTo_eq_first (F := fun p => field b (Y.ρ.bits * p) Y.ρ.bits) hs fun k hk => ?_, pack_fields h]
  rw [below_of_lt _ hk, circle_cast]
  exact (Nat.mod_eq_of_lt (field_lt ..)).symm
theorem toldBytes_inj (hs : s ≤ 64) {t u : Counts Y.Γ} (ht : t = below s t) (hu : u = below s u) (e : toldBytes s t = toldBytes s u) : t = u :=
  eq_of_first ht hu fun k hk => ZMod.val_injective (2 ^ Y.ρ.bits)
    ((field_toldBytes hs t k hk).symm.trans (e ▸ field_toldBytes hs u k hk))
theorem toldBytes_length (h : Y.Fit) (hs : s ≤ 64) (t : Counts Y.Γ) : (toldBytes s t).length ≤ 56 := by
  have := Nat.mul_le_mul hs (row_bits h.row)
  rw [(toldBytes_holds hs t).1]; omega
end Refine.Ogive.Play
