import Refine.Graupel.Statement.KmacGame
import Graupel.Turns.Whole.Streams
import Fips204.Proof.Number
/-! # The specified sampler on uniform bytes -/
set_option exponentiation.threshold 500
noncomputable section
namespace Refine.Graupel.Kmac
open Classical Finset Common Common.Threshold _root_.Graupel _root_.Graupel.Turns.Whole
open Refine.Graupel.Hash (Stream start draw draws prfAnswer)
open Refine.Mldsa (read)
def mean (L : ℕ) (g : Stream → ℝ) : ℝ := (∑ v : Fin L → Fin 256, g (ext v)) / 256 ^ L
theorem block {L i w : ℕ} (hL : i + w ≤ L) (h : Bytes → Stream → ℝ) (later : ∀ u f g, (∀ j, i + w ≤ j → f j = g j) → h u f = h u g) :
    ∑ u : Fin w → Fin 256, ∑ v : Fin L → Fin 256, h (List.ofFn u) (ext v) = 256 ^ w * ∑ v : Fin L → Fin 256, h (read (ext v) i w) (ext v) := by
  let σ (y : (Fin w → Fin 256) × (Fin L → Fin 256)) : (Fin w → Fin 256) × (Fin L → Fin 256) :=
    (fun j => ext y.2 (i + j), fun p => if hp : i ≤ p ∧ p < i + w then y.1 ⟨p - i, by omega⟩ else y.2 p)
  have inv : Function.Involutive σ := fun y => by
    refine Prod.ext (funext fun j => ?_) (funext fun p => ?_)
    · have := j.2
      simp only [σ, ext, dif_pos (show i + j < L by omega), dif_pos (show i ≤ i + j ∧ i + j < i + w by omega), Nat.add_sub_cancel_left]
    · simp only [σ]
      split
      · next hp => simp only [ext, show i + (p - i) = p by omega, dif_pos p.2]
      · rfl
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp inv.toPerm, Fintype.sum_prod_type]
  have (u : Fin w → Fin 256) (v : Fin L → Fin 256) : h (List.ofFn (σ (u, v)).1) (ext (σ (u, v)).2) = h (read (ext v) i w) (ext v) :=
    later _ _ _ fun j hj => by
      simp only [ext, σ]
      split
      · exact dif_neg (by omega)
      · rfl
  simp only [Function.Involutive.coe_toPerm, this, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast; rfl
theorem draw_later (w keep) (f g : Stream) : ∀ k i, (∀ j, i ≤ j → f j = g j) →
    draw w keep f k i = draw w keep g k i ∧ i ≤ (draw w keep f k i).2
  | 0, _, _ => ⟨rfl, le_rfl⟩
  | k + 1, i, h => by
    have e : read f i w = read g i w := congrArg List.ofFn (funext fun j => h _ (by omega))
    have ih := draw_later w keep f g k (i + w) fun j u => h j (by omega)
    simp only [draw, e]
    generalize keep _ = o
    cases o
    · exact ⟨ih.1, le_trans (by omega) ih.2⟩
    · exact ⟨rfl, by show i ≤ i + w; omega⟩
theorem draws_later (w keep) (f g : Stream) : ∀ n i, (∀ j, i ≤ j → f j = g j) → draws w keep f n i = draws w keep g n i
  | 0, _, _ => rfl
  | n + 1, i, h => by
    obtain ⟨a, b⟩ := draw_later w keep f g 256 i h
    simp only [draws]
    rw [← a, draws_later w keep f g n _ fun j u => h j (b.trans u)]
def U (m : ℕ) : ℕ → (List ℕ → ℝ) → ℝ
  | 0, φ => φ []
  | n + 1, φ => (∑ a ∈ range m, U m n fun l => φ (a :: l)) / m
theorem U_unit {m : ℕ} (pos : 0 < m) : ∀ n (φ : List ℕ → ℝ), (∀ l, 0 ≤ φ l ∧ φ l ≤ 1) → 0 ≤ U m n φ ∧ U m n φ ≤ 1
  | 0, _, h => h _
  | n + 1, φ, h => by
    have m0 : (0 : ℝ) < m := by exact_mod_cast pos
    have ih (a) := U_unit pos n (fun l => φ (a :: l)) fun _ => h _
    exact ⟨div_nonneg (sum_nonneg fun a _ => (ih a).1) m0.le,
      (div_le_one m0).2 ((sum_le_card_nsmul _ _ 1 fun a _ => (ih a).2).trans_eq (by simp))⟩
theorem mean_unit (L) (g : Stream → ℝ) (h : ∀ l, 0 ≤ g l ∧ g l ≤ 1) : 0 ≤ mean L g ∧ mean L g ≤ 1 :=
  ⟨div_nonneg (sum_nonneg fun _ _ => (h _).1) (by positivity),
    (div_le_one (by positivity)).2 ((sum_le_card_nsmul _ _ 1 fun _ _ => (h _).2).trans_eq (by simp))⟩
def Fair (w m : ℕ) (p : ℝ) (keep : ℕ → Option ℕ) : Prop := ∀ ψ : Option ℕ → ℝ,
  ∑ u : Fin w → Fin 256, ψ (keep (Rust.number (List.ofFn u))) = 256 ^ w * (p * ψ none + (1 - p) * ((∑ a ∈ range m, ψ (some a)) / m))
theorem one_try {L i w m : ℕ} {p keep} (fair : Fair w m p keep) (hL : i + w ≤ L) (h : Option ℕ → Stream → ℝ)
    (later : ∀ u f g, (∀ j, i + w ≤ j → f j = g j) → h u f = h u g) :
    mean L (fun f => h (keep (Rust.number (read f i w))) f) = p * mean L (h none) + (1 - p) * ((∑ a ∈ range m, mean L (h (some a))) / m) := by
  have b := block hL (fun u => h (keep (Rust.number u))) fun _ => later _
  rw [fair fun o => ∑ v : Fin L → Fin 256, h o (ext v)] at b
  unfold mean
  rw [← mul_left_cancel₀ (by positivity) b, ← sum_div]
  ring
theorem law {L w m : ℕ} {p : ℝ} {keep} (fair : Fair w m p keep) (pos : 0 < m) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    ∀ n i (φ : List ℕ → ℝ), (∀ l, 0 ≤ φ l ∧ φ l ≤ 1) → i + w * 256 * n ≤ L →
      |mean L (fun f => φ (draws w keep f n i)) - U m n φ| ≤ n * p ^ 256
  | 0, i, φ, _, _ => by
    have : (256 : ℝ) ^ L ≠ 0 := by positivity
    simp [mean, draws, U, this]
  | n + 1, i, φ, unit, room => by
    have m0 : (0 : ℝ) < m := by exact_mod_cast pos
    have inner : ∀ k i, i + w * k + w * 256 * n ≤ L →
        |mean L (fun f => φ ((draw w keep f k i).1 :: draws w keep f n (draw w keep f k i).2)) - U m (n + 1) φ| ≤ p ^ k + n * p ^ 256 := by
      intro k
      induction k with
      | zero =>
        intro i _
        have a := mean_unit L (fun f => φ ((draw w keep f 0 i).1 :: draws w keep f n (draw w keep f 0 i).2)) fun _ => unit _
        have b := U_unit pos (n + 1) φ unit
        have : 0 ≤ n * p ^ 256 := by positivity
        rw [pow_zero]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      | succ k ih =>
        intro i room
        rw [Nat.mul_succ] at room
        let h (o : Option ℕ) (f : Stream) : ℝ := let r := o.elim (draw w keep f k (i + w)) (·, i + w); φ (r.1 :: draws w keep f n r.2)
        have e := one_try fair (L := L) (i := i) (by omega) h fun o f g u => by
          cases o
          · obtain ⟨a, b⟩ := draw_later w keep f g k (i + w) u
            simp only [h, Option.elim]
            rw [← a, draws_later w keep f g n _ fun j v => u j (b.trans v)]
          · simp only [h, Option.elim]
            rw [draws_later w keep f g n _ u]
        have a := ih (i + w) (by omega)
        have b (x : ℕ) := law fair pos p0 p1 (L := L) n (i + w) (fun l => φ (x :: l)) (fun _ => unit _) (by omega)
        have c : |(∑ a ∈ range m, mean L (h (some a))) / m - U m (n + 1) φ| ≤ n * p ^ 256 := by
          rw [U, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos m0, div_le_iff₀ m0]
          exact (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun x _ => b x).trans_eq (by simp [mul_comm]))
        refine (congrArg (fun x => |x - U m (n + 1) φ|) e).trans_le ?_
        change |mean L (h none) - _| ≤ _ at a
        generalize mean L (h none) = X at *
        generalize (∑ a ∈ range m, mean L (h (some a))) / m = Y at *
        generalize U m (n + 1) φ = u at *
        rw [show p * X + (1 - p) * Y - u = p * (X - u) + (1 - p) * (Y - u) by ring]
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg (sub_nonneg.2 p1), pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left a p0, mul_le_mul_of_nonneg_left c (sub_nonneg.2 p1)]
    exact (inner 256 i (by rw [Nat.mul_succ] at room; omega)).trans_eq (by push_cast; ring)

theorem sum_mod (M : ℕ) (h : ℕ → ℝ) : ∀ k, ∑ x ∈ range (M * k), h (x % M) = k * ∑ y ∈ range M, h y
  | 0 => by simp
  | k + 1 => by
    rw [Nat.mul_succ, sum_range_add, sum_mod M h k, sum_congr (f := fun x => h ((M * k + x) % M)) (g := h) rfl fun y u => by
      show h ((M * k + y) % M) = h y
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 u)]]
    push_cast; ring
theorem sum_number (w : ℕ) (g : ℕ → ℝ) : ∑ u : Fin w → Fin 256, g (Rust.number (List.ofFn u)) = ∑ x ∈ range (256 ^ w), g x := by
  have same (x) : Rust.number x = Fips204.Pack.number x := rfl
  let e (u : Fin w → Fin 256) : Fin (256 ^ w) := ⟨Fips204.Pack.number (List.ofFn u), by simpa using Fips204.Pack.number_lt (List.ofFn u)⟩
  have bij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨fun u v h => funext fun j => Fin.ext (by
    have a := Fips204.Pack.number_byte (List.ofFn u) j (by simp)
    have b := Fips204.Pack.number_byte (List.ofFn v) j (by simp)
    rw [show Fips204.Pack.number (List.ofFn u) = Fips204.Pack.number (List.ofFn v) from congrArg Fin.val h, b] at a
    simpa using a.symm), by simp⟩
  rw [← Fin.sum_univ_eq_sum_range, ← bij.sum_comp]
  simp only [same, e]
theorem fair {m b w : ℕ} (pos : 0 < m) (le : m ≤ 2 ^ b) (hw : b ≤ 8 * w) :
    Fair w m (((2 ^ b - m : ℕ) : ℝ) / 2 ^ b) fun x => if x % 2 ^ b < m then some (x % 2 ^ b) else none := fun ψ => by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hw
  have e : 256 ^ w = 2 ^ b * 2 ^ s := by rw [← pow_add, ← hs, pow_mul]; rfl
  rw [sum_number w fun x => ψ (if x % 2 ^ b < m then some (x % 2 ^ b) else none), e,
    sum_mod (2 ^ b) fun y => ψ (if y < m then some y else none), show 2 ^ b - m = r by omega]
  have e' : (256 : ℝ) ^ w = 2 ^ b * (2 ^ s : ℕ) := by exact_mod_cast e
  have hr' : (2 : ℝ) ^ b = m + r := by exact_mod_cast hr
  rw [e', hr', hr, sum_range_add, sum_congr rfl fun y u => by rw [if_pos (mem_range.1 u)],
    sum_congr (s₁ := range r) rfl fun y u => by rw [if_neg (by omega)]]
  have m0 : (0 : ℝ) < m := by exact_mod_cast pos
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring
theorem U_eq {m : ℕ} [NeZero m] : ∀ n (χ : (Fin n → ZMod m) → ℝ),
    U m n (fun l => χ fun i => (l.getD i 0 : ℕ)) = (∑ y, χ y) / m ^ n
  | 0, χ => by simp only [U, pow_zero, div_one, Fintype.sum_unique]; exact congrArg χ (Subsingleton.elim ..)
  | n + 1, χ => by
    have step (a : ℕ) : U m n (fun l => χ fun i : Fin (n + 1) => ((a :: l).getD i 0 : ℕ)) = (∑ y, χ (Fin.cons (a : ZMod m) y)) / m ^ n := by
      rw [← U_eq n fun y => χ (Fin.cons (a : ZMod m) y)]
      exact congrArg (U m n) (funext fun l => congrArg χ (funext fun i => by cases i using Fin.cases <;> rfl))
    rw [U, sum_congr rfl fun a _ => step a, ← Equiv.sum_comp (Fin.consEquiv fun _ => ZMod m), Fintype.sum_prod_type, ← sum_div, div_div, pow_succ]
    refine congrArg (· / _) (sum_nbij' (fun a => (a : ZMod m)) ZMod.val (by simp) (fun a _ => by simpa using ZMod.val_lt a)
      (fun a u => ZMod.val_cast_of_lt (by simpa using u)) (fun a _ => ZMod.natCast_zmod_val a) fun _ _ => rfl)
theorem below_close {L : ℕ} (m n b : ℕ) [NeZero m] {_ : Fintype (Fin n → ZMod m)} [Nonempty (Fin n → ZMod m)] (hb : (m - 1).size = b)
    (room : (b + 7) / 8 * 256 * n ≤ L) (small : n * (2 ^ b - m) ^ 256 * 2 ^ 373 ≤ (2 ^ b) ^ 256) :
    Close ((unif (Fin L → Fin 256)).map fun v => Refine.Graupel.Hash.below m n (ext v)) (unif (Fin n → ZMod m)) (1 / 2 ^ 373) := fun f => by
  have pos : 0 < m := NeZero.pos m
  have le : m ≤ 2 ^ b := by have := Nat.size_le.1 hb.le; omega
  have one (y) : 0 ≤ (f y true).toReal ∧ (f y true).toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)⟩
  have h := law (L := L) (fair pos le (show b ≤ 8 * ((b + 7) / 8) by omega)) pos (by positivity)
    ((div_le_one (by positivity)).2 (by exact_mod_cast Nat.sub_le ..)) n 0 (fun l => (f (fun i => (l.getD i 0 : ℕ)) true).toReal)
    (fun _ => one _) (by omega)
  rw [U_eq n fun y => (f y true).toReal] at h
  rw [PMF.bind_map, OnStreams.bind_unif, OnStreams.bind_unif, ← Nat.card_eq_fintype_card (α := Fin n → ZMod m), Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fun]
  simp only [Fintype.card_fin, Function.comp_apply, Refine.Graupel.Hash.below, hb]
  push_cast
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · unfold mean; congr; exact Subsingleton.elim ..
  · rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast small

theorem size_eq {x b : ℕ} (lo : 2 ^ b ≤ x) (hi : x < 2 ^ (b + 1)) : x.size = b + 1 := le_antisymm (Nat.size_le.2 hi) (Nat.lt_size.2 lo)
theorem close_of_eq {α : Type} {p p' : PMF α} (e : p = p') : Close p p' (1 / 2 ^ 373) := fun f => by rw [e, sub_self, abs_zero]; positivity
theorem ext_add {L : ℕ} (u v : Fin L → Fin 256) (i) : ext (u + v) i = ext u i + ext v i := by unfold ext; split <;> simp
theorem ext_zero {L : ℕ} (i) : ext (0 : Fin L → Fin 256) i = 0 := by unfold ext; split <;> simp
theorem start_law {L : ℕ} (n : ℕ) (le : n ≤ L) {_ : Fintype (Fin n → Fin 256)} [Nonempty (Fin n → Fin 256)] :
    (unif (Fin L → Fin 256)).map (fun v => start (ext v) n) = unif (Fin n → Fin 256) := by
  convert Graupel.map_unif_onto (A := Fin L → Fin 256) (B := Fin n → Fin 256)
    ⟨⟨fun v => start (ext v) n, funext fun _ => ext_zero _⟩, fun u v => funext fun _ => ext_add ..⟩ fun y =>
      ⟨fun p => ext y p, funext fun i => by simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, start, ext, dif_pos (i.2.trans_le le), dif_pos i.2]⟩
theorem noise_law {L : ℕ} (n : ℕ) (le : 320 * n ≤ L) {_ : Fintype (Fin n → NoiseBytes)} [Nonempty (Fin n → NoiseBytes)] :
    (unif (Fin L → Fin 256)).map (fun v (i : Fin n) (j : Fin 20) (b : Fin 16) => ext v (320 * i + 16 * j + b)) = unif (Fin n → NoiseBytes) := by
  convert Graupel.map_unif_onto (A := Fin L → Fin 256) (B := Fin n → NoiseBytes)
    ⟨⟨fun v (i : Fin n) (j : Fin 20) (b : Fin 16) => ext v (320 * i + 16 * j + b), funext fun _ => funext fun _ => funext fun _ => ext_zero _⟩,
      fun u v => funext fun _ => funext fun _ => funext fun _ => ext_add ..⟩ fun y =>
      ⟨fun p => if h : p / 320 < n then y ⟨p / 320, h⟩ ⟨p % 320 / 16, by omega⟩ ⟨p % 16, by omega⟩ else 0,
        funext fun i => funext fun j => funext fun b => by
          have := i.2; have := j.2; have := b.2
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, ext, dif_pos (show 320 * i.val + 16 * j.val + b.val < L by omega),
            show (320 * i.val + 16 * j.val + b.val) / 320 = i.val by omega, show (320 * i.val + 16 * j.val + b.val) % 320 / 16 = j.val by omega,
            show (320 * i.val + 16 * j.val + b.val) % 16 = b.val by omega, dif_pos i.2]⟩
set_option maxRecDepth 100000 in
/-- On 2 ^ 23 or more uniform bytes, each answer of the specified sampler lies within 2 ^ (-373) of the uniform law. -/
theorem sampler_close {L : ℕ} (hL : 8388608 ≤ L) (x : PrfInput) :
    Close ((unif (Fin L → Fin 256)).map fun v => prfAnswer x (ext v)) x.dist (1 / 2 ^ 373) := by
  rcases x with ⟨_, _, _ | _ | _ | _, _⟩ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩
  · exact below_close q (6 * 256) 23 (size_eq (by decide) (by decide)) (by omega) (by decide +kernel)
  · intro f
    have h := @below_close L (2 ^ 8 * P4) 1 47 _ inferInstance _ (size_eq (by decide) (by decide)) (by omega) (by decide +kernel) (fun y => f (y 0))
    have e : (unif (Fin 1 → ValueShare)).map (fun y => y 0) = unif ValueShare :=
      Graupel.map_unif_onto (Pi.evalAddMonoidHom (fun _ : Fin 1 => ValueShare) 0) fun y => ⟨fun _ => y, rfl⟩
    have e' : (unif (Fin 1 → ValueShare)).bind (fun y => f (y 0)) = (unif ValueShare).bind f :=
      (PMF.bind_map (unif (Fin 1 → ValueShare)) (fun y => y 0) f).symm.trans (congrArg (PMF.bind · f) e)
    rw [PMF.bind_map] at h ⊢
    exact (congrArg (fun p : PMF Bool => |_ - (p true).toReal|) e').symm.trans_le h
  · exact below_close (2 ^ 11) (64 * 256) 11 (size_eq (by decide) (by decide)) (by omega) (by decide +kernel)
  · exact below_close (2 ^ 8 * q) (5 * 256) 31 (size_eq (by decide) (by decide)) (by omega) (by decide +kernel)
  · exact close_of_eq (start_law 32 (by omega))
  · exact close_of_eq (start_law 48 (by omega))
  · exact close_of_eq (noise_law (5 * 256) (by omega))
  · exact close_of_eq (noise_law (6 * 256) (by omega))
  · exact close_of_eq (start_law 48 (by omega))
  · exact close_of_eq (noise_law 1 (by omega))
  · exact close_of_eq (start_law 32 (by omega))
  · exact close_of_eq (noise_law (64 * 256) (by omega))
  · exact close_of_eq (noise_law (5 * 256) (by omega))
theorem draw_congr (w keep) (f g : Stream) : ∀ k i, (∀ j < i + w * k, f j = g j) →
    draw w keep f k i = draw w keep g k i ∧ (draw w keep f k i).2 ≤ i + w * k
  | 0, _, _ => ⟨rfl, Nat.le_add_right ..⟩
  | k + 1, i, h => by
    have e : read f i w = read g i w :=
      congrArg List.ofFn (funext fun j => h _ (by have := j.2; rw [Nat.mul_succ]; omega))
    have ih := draw_congr w keep f g k (i + w) fun j u => h j (by rw [Nat.mul_succ]; omega)
    simp only [draw, e]
    generalize keep _ = o
    cases o
    · exact ⟨ih.1, ih.2.trans (by rw [Nat.mul_succ]; omega)⟩
    · exact ⟨rfl, by show i + w ≤ _; rw [Nat.mul_succ]; omega⟩
theorem draws_congr (w keep) (f g : Stream) : ∀ n i, (∀ j < i + w * 256 * n, f j = g j) → draws w keep f n i = draws w keep g n i
  | 0, _, _ => rfl
  | n + 1, i, h => by
    obtain ⟨a, b⟩ := draw_congr w keep f g 256 i fun j u => h j (by rw [Nat.mul_succ]; omega)
    simp only [draws]
    rw [← a, draws_congr w keep f g n _ fun j u => h j (by rw [Nat.mul_succ]; omega)]
theorem below_congr (m n w : ℕ) {L : ℕ} {f g : Stream} (h : ∀ j < L, f j = g j) (hm : m - 1 < 2 ^ (8 * w)) (u : w * 256 * n ≤ L) :
    Refine.Graupel.Hash.below m n f = Refine.Graupel.Hash.below m n g := by
  have s : ((m - 1).size + 7) / 8 ≤ w := by have := Nat.size_le.2 hm; omega
  unfold Refine.Graupel.Hash.below
  dsimp only
  rw [draws_congr _ _ f g n 0 fun j v => h j (v.trans_le (by
    rw [Nat.zero_add]; exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s)).trans u))]
theorem start_congr (n : ℕ) {L : ℕ} {f g : Stream} (h : ∀ j < L, f j = g j) (u : n ≤ L) : start f n = start g n :=
  funext fun i => h _ (i.2.trans_le u)
theorem noise_congr (n : ℕ) {L : ℕ} {f g : Stream} (h : ∀ j < L, f j = g j) (u : 320 * n ≤ L) :
    (fun (i : Fin n) (j : Fin 20) (b : Fin 16) => f (320 * i + 16 * j + b)) = fun (i : Fin n) (j : Fin 20) (b : Fin 16) => g (320 * i + 16 * j + b) :=
  funext fun i => funext fun j => funext fun b => h _ (by have := i.2; have := j.2; have := b.2; omega)
/-- The specified sampler reads no byte past place 2 ^ 23. -/
theorem reads {L : ℕ} (hL : 8388608 ≤ L) (x) {f g : Stream} (h : ∀ j < L, f j = g j) : prfAnswer x f = prfAnswer x g := by
  rcases x with ⟨_, _, _ | _ | _ | _, _⟩ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩
  · exact below_congr q (6 * 256) 3 h (by decide) (by omega)
  · exact congrFun (below_congr (2 ^ 8 * P4) 1 6 h (by decide) (by omega)) 0
  · exact below_congr (2 ^ 11) (64 * 256) 2 h (by decide) (by omega)
  · exact below_congr (2 ^ 8 * q) (5 * 256) 4 h (by decide) (by omega)
  · exact start_congr 32 h (by omega)
  · exact start_congr 48 h (by omega)
  · exact noise_congr (5 * 256) h (by omega)
  · exact noise_congr (6 * 256) h (by omega)
  · exact start_congr 48 h (by omega)
  · exact noise_congr 1 h (by omega)
  · exact start_congr 32 h (by omega)
  · exact noise_congr (64 * 256) h (by omega)
  · exact noise_congr (5 * 256) h (by omega)
end Refine.Graupel.Kmac
