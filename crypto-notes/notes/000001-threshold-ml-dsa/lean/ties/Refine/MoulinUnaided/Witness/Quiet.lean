import Refine.MoulinUnaided.Proof.Engine.Path
/-! # Streams from which each draw of the engine is 0 -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Finset Common _root_.Moulin.Engine
open Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream Landed ascii word)
open _root_.Moulin (Fp)
variable {G : Setup} {α β : Type}

/-- The bytes p, again and again, and zeros from place 140 · 2^40 on. -/
def tiled (p : List (Fin 256)) : Stream := fun n => if n < 140 * 2 ^ 40 then p.getD (n % p.length) 0 else 0
theorem c_lt {s : ℝ} {K k : ℕ} (hK : K < 2 ^ 100) (hk : 1 ≤ k) : Moulin.Sampler.c s K 16 k < 2 ^ 127 := by
  have r1 (j : ℕ) : 0 ≤ Moulin.Sampler.r s j ∧ Moulin.Sampler.r s j ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by positivity))⟩
  have S0 : 0 ≤ ∑ j ∈ Icc 1 K, Moulin.Sampler.r s j := sum_nonneg fun j _ => (r1 j).1
  have Z0 : 0 < Moulin.Sampler.Z s K := by unfold Moulin.Sampler.Z; linarith
  have : (Moulin.Sampler.c s K 16 k : ℝ) ≤ 256 ^ 16 * (∑ j ∈ Icc 1 K, Moulin.Sampler.r s j) / Moulin.Sampler.Z s K := by
    rw [Moulin.Sampler.c, Nat.cast_sum, mul_sum, sum_div]
    refine (sum_le_sum fun j _ => Nat.floor_le (div_nonneg (mul_nonneg (by positivity) (r1 j).1) Z0.le)).trans
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left hk) fun j _ _ => div_nonneg (mul_nonneg (by positivity) (r1 j).1) Z0.le)
  have lt : (256 : ℝ) ^ 16 * (∑ j ∈ Icc 1 K, Moulin.Sampler.r s j) / Moulin.Sampler.Z s K < 2 ^ 127 := by
    rw [div_lt_iff₀ Z0, Moulin.Sampler.Z]; norm_num; nlinarith
  exact_mod_cast this.trans_lt lt
theorem gauss_full {s : ℝ} {K t : ℕ} (hK : K < 2 ^ 100) (ht : t < 2 ^ 40) : gauss s K (tiled [255]) t = 0 := by
  have x : ∑ i : Fin 16, (tiled [255] (16 * t + i)).val * 256 ^ i.val = 2 ^ 128 - 1 := by
    rw [sum_congr rfl fun i _ => show _ = 255 * 256 ^ i.val by
      rw [tiled, if_pos (by have := i.isLt; omega), List.length_singleton, Nat.mod_one]; rfl]
    decide +kernel
  simp only [gauss, x]
  rw [filter_eq_empty_iff.2 fun k hk => not_lt.2 (by have := c_lt (s := s) hK (mem_Icc.1 hk).1; omega)]
  simp
theorem word_tiled {p : List (Fin 256)} {b : ℕ} (hw : (b + 7) / 8 = p.length) (hp : p.length ∣ 140) (i : ℕ) :
    word b (tiled p) i = if p.length * i < 140 * 2 ^ 40 then Nat.ofDigits 256 (p.map Fin.val) % 2 ^ b else 0 := by
  obtain ⟨q, hq⟩ := hp
  have pos : 0 < p.length := Nat.pos_of_ne_zero fun h => by simp [h] at hq
  unfold word
  generalize (b + 7) / 8 = w at hw
  subst hw
  dsimp only
  split_ifs with c
  · congr 2
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    have hk : k < p.length := by simpa using h1
    have : i < q * 2 ^ 40 := Nat.lt_of_mul_lt_mul_left (a := p.length) (by rw [← mul_assoc, ← hq]; exact c)
    have : p.length * (i + 1) ≤ p.length * (q * 2 ^ 40) := Nat.mul_le_mul_left _ this
    rw [List.getElem_ofFn, tiled, if_pos (by rw [← mul_assoc, ← hq] at this; simp only [mul_add_one] at this; omega),
      Nat.mul_add_mod, Nat.mod_eq_of_lt hk, List.getElem_map, List.getD_eq_getElem _ _ hk]
  · rw [show (List.ofFn fun k : Fin p.length => (tiled p (p.length * i + k)).val) = List.replicate p.length 0 from
      List.ext_getElem (by simp) fun k h1 h2 => by rw [List.getElem_ofFn, tiled, if_neg (by omega), List.getElem_replicate]; rfl]
    simp [Nat.ofDigits_replicate_zero]
theorem kept_all {b m : ℕ} {f : Stream} {z} (h : ∀ i, word b f i < m) (i : ℕ) : kept b m f i z = word b f i := by
  have zero (n) : lastTry b m (past f ((b + 7) / 8 * n)) = 0 := lastTry_eq (Nat.zero_le _) (.inl (by rw [word_past]; exact h _))
  have aft (n) : after b m f n = past f ((b + 7) / 8 * n) := by
    induction n with
    | zero => rw [Nat.mul_zero, past_zero]; rfl
    | succ n ih => rw [after, ih, zero, past_past, ← Nat.mul_add]
  simp only [kept, aft, zero, word_past, Nat.add_zero, if_pos (h i)]
theorem after_zero (b m) : ∀ n, after b m (fun _ => 0) n = fun _ => 0
  | 0 => rfl
  | n + 1 => by rw [after, after_zero b m n]; rfl
theorem word_zero (b i : ℕ) : word b (fun _ => 0) i = 0 := by
  simp only [word]
  rw [show (List.ofFn fun _ : Fin ((b + 7) / 8) => ((0 : Fin 256)).val) = List.replicate ((b + 7) / 8) 0 from List.ofFn_const ..]
  simp [Nat.ofDigits_replicate_zero]
theorem kept_zero (b m i : ℕ) : kept b m (fun _ => 0) i = 0 := by
  simp only [kept, after_zero, word_zero, Nat.cast_zero, ite_self]
theorem joined_zero (m) : joined m (fun _ => 0) = 0 := by
  obtain ⟨⟨lo, hi⟩, h⟩ := joined_spec m (r := fun _ => 0) fun g _ => ⟨le_rfl, prime_pos _⟩
  have : joined m (fun _ => 0) ≡ 0 [ZMOD value m] := crt m fun g hg => (h g hg).trans (Int.zero_emod _).symm
  rwa [Int.ModEq, Int.emod_eq_of_lt lo hi, Int.zero_emod] at this
/-- G gives zeros for tosses and uniform values, the middle of each interval, and bytes 255 for Gaussian draws. -/
def quiet : Calls := ⟨fun _ _ => default, fun _ ps => match ps with
  | [_, t, n] => if t = ascii "gm" ∨ t = ascii "hm" then fun _ => 0
    else if t = ascii "lane-interval" then tiled (List.replicate 19 0 ++ [9])
    else if (t = ascii "lk" ∨ t = ascii "fk") ∧ n = Wire.le 2 4 then tiled [0, 0, 0, 0, 0, 128, 1] else tiled [255]
  | _ => fun _ => 0, fun _ _ _ _ => 0⟩
variable (dk : Bytes)
theorem full {v : String} {n : ℕ} (h : ascii v ≠ ascii "gm" ∧ ascii v ≠ ascii "hm" ∧ ascii v ≠ ascii "lane-interval")
    (h' : (ascii v = ascii "lk" ∨ ascii v = ascii "fk") → Wire.le 2 n ≠ Wire.le 2 4) : stream quiet dk v n = tiled [255] := by
  simp only [stream, quiet]
  rw [if_neg (not_or.2 ⟨h.1, h.2.1⟩), if_neg h.2.2, if_neg fun c => h' c.1 c.2]
def Plain (v : String) : Prop := ascii v ≠ ascii "gm" ∧ ascii v ≠ ascii "hm" ∧ ascii v ≠ ascii "lane-interval"
instance (v) : Decidable (Plain v) := inferInstanceAs (Decidable (_ ∧ _))
theorem apart4 {k i : ℕ} (hk : k = 0 ∨ k = 2) : Wire.le 2 (4 * k + i % 4) ≠ Wire.le 2 4 := fun h => by
  have := Wire.le_inj (by omega) (by norm_num) h; omega
theorem small_zero {v} (h : Plain v) {i : ℕ} (hi : i < 2 ^ 30) : small quiet dk v 0 i = 0 := by
  rw [small, full dk h fun _ => apart4 (.inl rfl), gauss_full (by norm_num) (by omega)]
theorem chain_zero {n last v k} (hn : n ≤ 60) (h : Plain v) (h' : (ascii v = ascii "lk" ∨ ascii v = ascii "fk") → k = 0 ∨ k = 2) {i : ℕ}
    (hi : i < 2 ^ 30) : chain quiet dk n last v k i = 0 := by
  have len : (Moulin.Sampler.weights n last).length ≤ 61 := by unfold Moulin.Sampler.weights; split_ifs <;> simp <;> omega
  refine sum_eq_zero fun t _ => ?_
  have := t.isLt
  have := Nat.mul_le_mul len (show i / 4 ≤ 2 ^ 28 by omega)
  rw [full dk h fun c => apart4 (h' c), gauss_full (by norm_num) (by omega), mul_zero]
theorem lane_zero {i : ℕ} (hi : i < 2 ^ 30) : Engine.interval quiet dk (9 * 2 ^ 152) "lane-interval" 0 i = 0 := by
  have s : Nat.size (2 * (9 * 2 ^ 152)) = 157 := Ring.size_eq (k := 156) (by norm_num) (by norm_num)
  have e : stream quiet dk "lane-interval" (4 * 0) = tiled (List.replicate 19 0 ++ [9]) := by
    simp only [stream, quiet]; rw [if_neg (by decide), if_pos trivial]
  have w (i) := word_tiled (p := List.replicate 19 0 ++ [9]) (b := 157) rfl (by decide) i
  have v : Nat.ofDigits 256 ((List.replicate 19 (0 : Fin 256) ++ [9]).map Fin.val) % 2 ^ 157 = 9 * 2 ^ 152 := by decide +kernel
  rw [Engine.interval, s, e, kept_all fun i => by rw [w, v]; split_ifs <;> norm_num, w, v, if_pos (by simp; omega)]; simp
theorem key_zero {v} (h : v = "lk" ∨ v = "fk") {i : ℕ} (hi : i < 2 ^ 30) : Engine.interval quiet dk (3 * 2 ^ 47) v 1 i = 0 := by
  have s : Nat.size (2 * (3 * 2 ^ 47)) = 50 := Ring.size_eq (k := 49) (by norm_num) (by norm_num)
  have e : stream quiet dk v (4 * 1) = tiled [0, 0, 0, 0, 0, 128, 1] := by
    simp only [stream, quiet]
    rcases h with rfl | rfl <;> rw [if_neg (by decide), if_neg (by decide), if_pos ⟨by decide, trivial⟩]
  have w (i) := word_tiled (p := [0, 0, 0, 0, 0, 128, 1]) (b := 50) rfl (by decide) i
  have v : Nat.ofDigits 256 (([0, 0, 0, 0, 0, 128, 1] : List (Fin 256)).map Fin.val) % 2 ^ 50 = 3 * 2 ^ 47 := by decide +kernel
  rw [Engine.interval, s, e, kept_all fun i => by rw [w, v]; split_ifs <;> norm_num, w, v, if_pos (by simp; omega)]; simp
theorem blank {v} (h : v = "gm" ∨ v = "hm") (n) : stream quiet dk v n = fun _ => 0 := by
  simp only [stream, quiet]; rcases h with rfl | rfl <;> rw [if_pos (by simp)]
theorem elem_zero {d k : ℕ} {x : ℕ → ℤ} (hk : k < 2 ^ 10) (h : ∀ i < 2 ^ 30, x i = 0) : elem d x k = 0 := by
  rw [elem, poly]
  exact sum_eq_zero fun i hi => by
    have := mem_range.1 hi; have := Nat.div_le_self 16384 d
    have := Nat.mul_le_mul this hk.le
    rw [h _ (by omega), zero_smul]
theorem turn_zero (m n i) : inTurn m n (fun _ => 0) i = 0 := by
  have r : ∀ g, rest m n (fun _ => 0) g = fun _ => 0 := fun g => by
    induction g with
    | zero => rfl
    | succ g ih => rw [rest, ih, after_zero]
  simp only [inTurn, r, kept_zero]; exact joined_zero m
set_option maxRecDepth 8000
attribute [local irreducible] elem chain small Engine.interval inTurn stream
theorem secrets_zero (j : Party G) {v : String → ℕ → ℤ} (h : ∀ s ∈ ["sk", "uk", "ck", "rk", "cn", "e2", "e3", "e4", "e5"], ∀ i < 2 ^ 30, v s i = 0) :
    secretsOf j v = (0, 0) := by
  have z (s) (hs : s ∈ ["sk", "uk", "ck", "rk", "cn", "e2", "e3", "e4", "e5"]) (d k) (hk : k < 2 ^ 10) : elem d (v s) k = 0 := elem_zero hk (h s hs)
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · rcases y with _ | _ | _ | ⟨i, e⟩ | g | r
    exacts [z _ (by simp) _ _ (by omega), z _ (by simp) _ _ (by omega), z _ (by simp) _ _ (by omega),
      (if_congr Iff.rfl (z "rk" (by simp) 16 e (by omega)) rfl).trans (ite_self _), z _ (by simp) _ _ (by omega), rfl]
  · rcases y with ⟨i, e⟩ | g | _ | g | r | c
    exacts [(if_congr Iff.rfl (z "e2" (by simp) 16 e (by omega)) rfl).trans (ite_self _), z _ (by simp) _ _ (by omega),
      z _ (by simp) _ _ (by omega), z _ (by simp) _ _ (by omega), rfl, rfl]
theorem plain_names : ∀ s ∈ ["sk", "uk", "ck", "rk", "cn", "e2", "e3", "e4", "e5", "nz", "e0", "e1", "ym", "pm", "lane"],
    Plain s ∧ ¬ (ascii s = ascii "lk" ∨ ascii s = ascii "fk") := by decide +kernel
theorem named_zero {n last s k} (hn : n ≤ 60) (hs : s ∈ ["sk", "uk", "ck", "rk", "cn", "e2", "e3", "e4", "e5", "nz", "e0", "e1", "ym", "pm", "lane"])
    {i : ℕ} (hi : i < 2 ^ 30) : chain quiet dk n last s k i = 0 :=
  chain_zero dk hn (plain_names s hs).1 (fun c => absurd c (plain_names s hs).2) hi
theorem draws_ext {x : FirstDraws G} (h : x.w = 0 ∧ x.e = 0 ∧ x.nz = 0 ∧ x.e0 = 0 ∧ x.e1 = 0 ∧ x.ym = 0 ∧ x.cu = 0 ∧ x.gm = 0 ∧ x.loose = 0) :
    x = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  cases x; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
theorem drawn_zero (j : Party G) : drawnOf quiet dk j 0 = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have s := secrets_zero j (v := fun title => small quiet dk title 0) fun s hs i hi =>
    small_zero dk (plain_names s (List.mem_append_left ["nz", "e0", "e1", "ym", "pm", "lane"] hs)).1 hi
  have cu (l : Fin 3) (d : Fin 8) : Engine.interval quiet dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + d) = 0 := lane_zero dk (by omega)
  have ga (l : Fin 3) (d : Fin 8) : chain quiet dk 51 0 "lane" 0 (8 * l + d) = 0 := named_zero dk (by omega) (by simp) (by omega)
  have mv (l : Fin 3) : moved ((fun d : Fin 8 => Engine.interval quiet dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + d)) +
      fun d : Fin 8 => chain quiet dk 51 0 "lane" 0 (8 * l + d)) 0 = 0 := by
    rw [funext (cu l), funext (ga l)]; funext d; simp [moved]
  have u (c : Fin 36) : elem 128 (inTurn .Q1 4608 (stream quiet dk "gm" 0)) c = 0 :=
    elem_zero (by omega) fun i _ => by rw [blank dk (.inl rfl), turn_zero]
  have n (a b : ℕ) : nth (nth (fun _ : Fin 3 => (0 : Fin 8 → ℤ)) a) b = 0 := by unfold nth; split_ifs <;> rfl
  refine draws_ext ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> dsimp only [drawnOf]
  · exact congrArg Prod.fst s
  · exact congrArg Prod.snd s
  · exact funext fun k => elem_zero (by omega) fun i hi => named_zero dk (by omega) (by simp) hi
  · exact funext fun _ => elem_zero (by omega) fun i hi => small_zero dk (plain_names _ (by simp)).1 hi
  · exact funext fun _ => elem_zero (by omega) fun i hi => small_zero dk (plain_names _ (by simp)).1 hi
  · funext i r
    have z (a b k) (h : a ≤ 60) : chain quiet dk a b "ym" k r = 0 := named_zero dk h (by simp) (r.isLt.trans (by norm_num))
    have all (f : Fin 3 → String → ℕ → ℕ → ℤ) (h : ∀ i k, f i "ym" k r = 0) : f i "ym" i r = 0 := h i i
    refine all _ fun i k => ?_
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (·.elim0))) i
    · rw [Matrix.cons_val_zero]; exact z 21 _ k (by norm_num)
    · rw [Matrix.cons_val_succ, Matrix.cons_val_zero]; exact z 5 _ k (by norm_num)
    · rw [Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero]; exact z 6 _ k (by norm_num)
  · exact funext₂ cu
  · funext c
    rw [u, funext mv, n, ite_self, co_zero, sub_zero, Int.cast_zero, add_zero]; rfl
end Refine.MoulinUnaided.Engine
