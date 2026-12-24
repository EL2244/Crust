import Selection.Proof.Sdith.Correct
import Selection.Proof.Sdith.Mean
/-! The test of the grinding bits passes with the expected probability, given the earlier counters. -/
namespace Selection.Sdith.Share
open Faest Faest.Enum Seeds Ratio
open Faest.Prog hiding pure bind
variable {P : Params} (y : BitVec 512)

def ones (P : Params) : Hashes P := fun _ _ => 1

def passes (P : Params) (c₀ c₁ : Block) : Bool := (c₀ ^^^ c₁).extractLsb' 0 (P.wPow - 1) = 0

theorem logged_enc {H : Hashes P} {E : Cipher 128 128} (k x) :
    withFns ((cipherIn H).fns E) ((cipherIn H).logged (enc k x)) = .pure (E.enc k x, [⟨k, x, E.enc k x⟩]) := rfl

def k₀ : Block := y.extractLsb' 257 127 ++ 0#1
def k₁ : Block := y.extractLsb' 385 127 ++ 1#1
def x₀ (n : Nat) : Block := 1#1 ++ y.extractLsb' 32 95 ++ BitVec.ofNat 32 n
def x₁ (n : Nat) : Block := 1#1 ++ y.extractLsb' 160 95 ++ BitVec.ofNat 32 n

theorem keys_ne : k₁ y ≠ k₀ y := fun e => by
  have := congrArg (fun x : Block => x.extractLsb' 0 1) e
  simp only [k₀, k₁, BitVec.extractLsb'_append_eq_right] at this
  exact absurd this (by decide)

theorem ofNat_inj {n n' : Nat} (h : n < 2 ^ 32) (h' : n' < 2 ^ 32) (e : BitVec.ofNat 32 n = .ofNat 32 n') : n = n' := by
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] using congrArg BitVec.toNat e

theorem x₁_inj {n n' : Nat} (h : n < 2 ^ 32) (h' : n' < 2 ^ 32) (e : x₁ y n = x₁ y n') : n = n' := by
  have := congrArg (fun x : Block => x.extractLsb' 0 32) e
  simp only [x₁, BitVec.extractLsb'_append_eq_right] at this
  exact ofNat_inj h h' this

def passAt (P : Params) (E : Cipher 128 128) (n : Nat) : Bool := passes P (E.enc (k₀ y) (x₀ y n)) (E.enc (k₁ y) (x₁ y n))

/-- The probability, over the indices, that the first `n` counters are rejected. -/
noncomputable def weight (P : Params) (E : Cipher 128 128) : Nat → Rat
  | 0 => 1
  | n + 1 => weight P E n * (1 - share P * ind (passAt y P E n = true))

noncomputable def probe : Nat → Prog (O P) Rat
  | 0 => .pure 1
  | n + 1 => (probe n).bind fun b => (enc (k₀ y) (x₀ y n)).bind fun c₀ => (enc (k₁ y) (x₁ y n)).bind fun c₁ =>
      .pure (b * (1 - share P * ind (passes P c₀ c₁ = true)))

def log (E : Cipher 128 128) : Nat → List (Selection.Call 128 128)
  | 0 => []
  | n + 1 => ⟨k₁ y, x₁ y n, E.enc (k₁ y) (x₁ y n)⟩ :: ⟨k₀ y, x₀ y n, E.enc (k₀ y) (x₀ y n)⟩ :: log E n

variable {H : Hashes P} {E : Cipher 128 128}

theorem logged_probe (n) : withFns ((cipherIn H).fns E) ((cipherIn H).logged (probe y n)) =
    .pure (weight y P E n, log y E n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [probe, logged_bind, withFns_bind, ih, logged_enc, pure_bind', logged_pure, withFns_pure]; rfl

theorem withFns_probe (n) : withFns ((cipherIn H).fns E) (probe y n) = .pure (weight y P E n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [probe, withFns_bind, ih, pure_bind']; rfl

theorem mem_log {n c} (h : c ∈ log y E n) (hk : c.key = k₁ y) :
    ∃ j < n, c.inp = x₁ y j ∧ c.out = E.enc (k₁ y) (x₁ y j) := by
  induction n with
  | zero => cases h
  | succ n ih =>
    simp only [log, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨n, by omega, rfl, rfl⟩
    · exact absurd hk.symm (keys_ne y)
    · obtain ⟨j, hj, e⟩ := ih h; exact ⟨j, by omega, e⟩

theorem share_eq (P : Params) : share P = avg fun x => ind ((admissible (P := P) x).isSome = true) := by
  simp only [share, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits, expect_pure]

theorem share_le_one (P : Params) : share P ≤ 1 := by rw [share_eq]; exact avg_le fun _ => ind_le_one _

theorem avg_passes (c : Block) : avg (fun u => ind (passes P c u = true)) = 1 / 2 ^ (P.wPow - 1) := by
  have h : 0 + (P.wPow - 1) ≤ 128 := by cases P <;> decide
  have := ((Reg.extract 0 _ h).comp (Reg.xor_left c)).ind_eq 0
  simpa only [passes, decide_eq_true_eq, card_bitVec, Rat.natCast_pow, Rat.natCast_ofNat] using this

theorem fresh_outputs {n} (hn : n < 2 ^ 32) (c : Block) {r : Rat} (hr : 0 ≤ r) :
    (1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96) * r ≤ avg fun u =>
      if clashes [⟨k₁ y, x₁ y n, u⟩] (⟨k₀ y, x₀ y n, c⟩ :: log y E n) then 0 else r * ind (passes P c u = true) := by
  let outs := (List.range n).map fun j => E.enc (k₁ y) (x₁ y j)
  have hbad : avg (fun u => ind (u ∈ outs)) ≤ 1 / 2 ^ 96 := by
    refine Rat.le_trans (avg_ind_le_length outs fun _ h => h) ?_
    have : (outs.length : Rat) ≤ 2 ^ 32 := by simp only [outs, List.length_map, List.length_range]; exact_mod_cast (by omega)
    rw [card_bitVec]
    exact Rat.le_trans (div_le_div_right' (by decide +kernel) this) (by decide +kernel)
  refine Rat.le_trans ?_ (avg_mono (f := fun u => r * ind (passes P c u = true) + -r * ind (u ∈ outs)) fun u => ?_)
  · rw [avg_add, avg_mul_left, avg_mul_left, avg_passes]
    have := Rat.mul_le_mul_of_nonneg_left hbad hr
    generalize avg (α := Block) _ = x at *
    generalize (1 : Rat) / 2 ^ (P.wPow - 1) = a at *
    generalize (1 : Rat) / 2 ^ 96 = b at *
    grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left (ind_le_one (passes P c u = true)) hr
    have h2 := Rat.mul_nonneg hr (ind_nonneg (u ∈ outs))
    split
    · rename_i hc
      rw [ind_true (p := u ∈ outs)]; · grind
      simp only [clashes, List.nil_append, Bool.or_false, List.any_eq_true, List.mem_cons, clash_iff] at hc
      obtain ⟨e, rfl | he, hk, hc⟩ := hc
      · exact absurd hk (keys_ne y)
      · obtain ⟨j, hj, e₁, e₂⟩ := mem_log y he hk.symm
        refine List.mem_map.2 ⟨j, List.mem_range.2 hj, e₂.symm.trans (hc.resolve_left fun h => ?_).symm⟩
        have := x₁_inj y hn (by omega) (h.trans e₁); omega
    · grind

open Classical in
theorem one_output (k x : Block) (g : Block → Rat) :
    (avg fun u => if E.Holds [⟨k, x, u⟩] then 2 ^ (128 * 1) * g u else 0) = g (E.enc k x) := by
  have (u : Block) : (if E.Holds [⟨k, x, u⟩] then 2 ^ (128 * 1) * g u else 0) =
      2 ^ 128 * g (E.enc k x) * ind (u = E.enc k x) := by
    split
    · rename_i h; rw [show E.enc k x = u from (holds_cons.1 h).1, ind_true rfl, Rat.mul_one]
    · rename_i h; rw [ind_false fun e => h (holds_cons.2 ⟨e.symm, nofun⟩), Rat.mul_zero]
  simp only [this, avg_mul_left, avg_ind_eq, card_bitVec]
  have : (2 : Rat) ^ 128 * (1 / ((2 ^ 128 : Nat) : Rat)) = 1 := by decide +kernel
  generalize (1 : Rat) / _ = a at *
  generalize (2 : Rat) ^ 128 = b at *
  grind

theorem weight_nonneg (n) : 0 ≤ weight y P E n := by
  induction n with
  | zero => exact (by decide : (0 : Rat) ≤ 1)
  | succ n ih =>
    refine Rat.mul_nonneg ih ?_
    have := share_le_one P
    unfold ind; split <;> grind

noncomputable def nonneg (x : Rat) : Rat := if 0 ≤ x then x else 0

theorem pass_step {n} (hn : n < 2 ^ 32) : (1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96) * icm (weight y P · n) ≤
    icm fun E => weight y P E n * ind (passAt y P E n = true) := by
  have h := freshCalls _ _ _ (cipherIn (ones P)) _ ((probe y n).bind fun b => (enc (k₀ y) (x₀ y n)).bind fun c =>
    (bits 128).bind fun u => .pure (b, c, u)) (fun a => [⟨k₁ y, x₁ y n, a.2.2⟩])
    (fun a => nonneg a.1 * ind (passes P a.2.1 a.2.2 = true))
    fun a => Rat.mul_nonneg (by unfold nonneg; split; assumption; exact Rat.le_refl) (ind_nonneg _)
  have hb : (cipherIn (ones P)).logged (bits 128) = (bits 128).bind fun a => .pure (a, []) := rfl
  have he (E : Cipher 128 128) (k x) : withFns ((cipherIn (ones P)).fns E) (enc k x) = .pure (E.enc k x) := rfl
  have hw (E) : nonneg (weight y P E n) = weight y P E n := ite_eq_left (weight_nonneg y n)
  simp only [logged_bind, withFns_bind, logged_probe, logged_enc, withFns_probe, he, hb, pure_bind', logged_pure,
    withFns_pure, withFns_bits, bind_assoc', expect_bind, expect_bits, expect_pure, List.nil_append,
    List.cons_append, List.length_singleton, hw, one_output] at h
  refine Rat.le_trans ?_ h
  rw [icm, ← expect_mul_left]
  exact expect_mono _ fun E => fresh_outputs y hn _ (weight_nonneg y n)

end Selection.Sdith.Share
