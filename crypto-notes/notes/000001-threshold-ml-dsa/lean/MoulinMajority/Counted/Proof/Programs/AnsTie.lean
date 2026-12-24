import MoulinMajority.Counted.Proof.Programs.AnsBits
import MoulinMajority.Counted.Proof.Programs.LawFlat
open Common Cost Moulin
noncomputable section
set_option exponentiation.threshold 1200
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Ans
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Byte (le_length)
variable {p x n : ℕ}

def Lanes (p : ℕ) : ℕ → ℕ → Prop | 0, x => x = 0 | n + 1, x => cut x 44 < p ∧ Lanes p n (past x 44)
theorem lanes_add : ∀ (m : ℕ) (x : ℕ), Lanes p (n + m) x ↔ Lanes p m (cut x (44 * m)) ∧ Lanes p n (past x (44 * m))
  | 0, x => by simp [Lanes, cut, past, Nat.mod_one]
  | m + 1, x => by
    have e : 2 ^ (44 * (m + 1)) = 2 ^ 44 * 2 ^ (44 * m) := by rw [← pow_add]; congr 1; omega
    rw [← Nat.add_assoc, Lanes, Lanes, lanes_add m, and_assoc]
    simp only [cut, past, e, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
theorem lanes_one (h : p ≤ 2 ^ 44) : Lanes p 1 x ↔ x < p := by simp only [Lanes, cut, past]; omega
theorem lanes_sum (h : p ≤ 2 ^ 44) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i, f i < p) → Lanes p n (∑ i ∈ range n, f i * 2 ^ (44 * i))
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    have e : ∑ i ∈ range (n + 1), f i * 2 ^ (44 * i) = f 0 + (∑ i ∈ range n, f (i + 1) * 2 ^ (44 * i)) * 2 ^ 44 := by
      rw [sum_range_succ', sum_mul, add_comm]; simp only [mul_zero, pow_zero, mul_one, mul_add, pow_add, mul_assoc]
    have := hf 0
    have ih := lanes_sum h n (fun i => f (i + 1)) fun i => hf _
    rw [e]; generalize ∑ i ∈ range n, f (i + 1) * 2 ^ (44 * i) = s at *
    exact ⟨by unfold cut; omega, by rwa [show past _ 44 = s by unfold past; omega]⟩
theorem lanes_parts : ∀ (n x : ℕ), Lanes p n x → ∃ f : ℕ → ℕ, (∀ i < n, f i < p) ∧ x = ∑ i ∈ range n, f i * 2 ^ (44 * i)
  | 0, _, h => ⟨0, nofun, h⟩
  | n + 1, x, h => by
    obtain ⟨f, h1, h2⟩ := lanes_parts n _ h.2
    refine ⟨fun i => i.casesOn (cut x 44) f, fun i hi => by cases i; exacts [h.1, h1 _ (by omega)], ?_⟩
    rw [sum_range_succ']
    simp only [mul_zero, pow_zero, mul_one, mul_add, pow_add, ← mul_assoc, ← sum_mul, ← h2, Nat.rec_zero, cut, past]
    omega
theorem lanes_lt : ∀ (n x : ℕ), Lanes p n x → x < 2 ^ (44 * n)
  | 0, _, h => by rw [show _ = 0 from h]; decide
  | n + 1, x, h => by
    have := lanes_lt n _ h.2
    rw [mul_add, pow_add, mul_comm]; exact (Nat.div_lt_iff_lt_mul (by positivity)).1 this |>.trans_eq (mul_comm _ _)

def two (x p : ℕ) : Prop := cut x 44 < p ∧ past x 44 < p ∧ True
def three (x p : ℕ) : Prop := cut x 44 < p ∧ two (past x 44) p
def six (x p : ℕ) : Prop := three (cut x 132) p ∧ three (past x 132) p
def front (x p : ℕ) : Prop := cut x 24 = 1049090 ∧ six (past x 24) p
def last (x : ℕ) : Prop := past x 16 < 21 ∧ cut x 16 = 4097
def back (x p : ℕ) : Prop := last (past x 264) ∧ six (cut x 264) p
def tail (x p : ℕ) : Prop := front (cut x 288) p ∧ back (past x 288) p
theorem three_iff (h : p ≤ 2 ^ 44) : three x p ↔ Lanes p 3 x := by
  rw [three, two, ← lanes_one (x := past _ 44) h, and_true]; rfl
theorem six_iff (h : p ≤ 2 ^ 44) : six x p ↔ Lanes p 6 x := by rw [six, three_iff h, three_iff h]; exact (lanes_add (n := 3) 3 x).symm
def sumOf (ω : Omega) : ℕ := ∑ i ∈ range 12, (nth ω i).val * 2 ^ (44 * i)
theorem encode_at {y hd : Bytes} {l : List Bytes} (h : y.length = n)
    (e : Fin.ofNat 256 ((8 * n).log2 / 8 + 1) :: (le ((8 * n).log2 / 8 + 1) (8 * n)).reverse = hd) :
    encode (y :: l) = hd ++ (y ++ encode l) := by
  subst h e; simp only [encode_form, List.flatMap_cons, List.append_assoc]
theorem tie_eq (rid : Dig) (ω : Omega) (l : Fin 21) : tieBytes rid ω l =
    [2, 2, 0] ++ (List.ofFn rid ++ ([2, 2, 16] ++ (le 66 (sumOf ω) ++ ([1, 16] ++ (le 2 l ++ []))))) := by
  have e : pack [(false, 12)] (ofP (nth ω)) = le 66 (sumOf ω) := by
    rw [pack, pack, List.append_nil, show Form.size [(false, 12)] = 66 from rfl]
    exact congrArg _ (sum_congr rfl fun i _ => by simp [ofP, width])
  rw [tieBytes, e, encode_at (hd := [2, 2, 0]) List.length_ofFn (by decide +kernel),
    encode_at (hd := [2, 2, 16]) (le_length ..) (by decide +kernel), encode_at (hd := [1, 16]) (le_length ..) (by decide +kernel),
    Byte.encode_nil]
theorem lanes_omega (ω : Omega) : Lanes Moulin.P 12 (sumOf ω) := lanes_sum (by decide) 12 (fun i => (nth ω i).val) fun _ => ZMod.val_lt _
theorem pack_tie (rid : Dig) (ω : Omega) (l : Fin 21) : Cost.pack (tieBytes rid ω l) = 514 + (Cost.body (List.ofFn rid) +
    (1049090 + (sumOf ω + (4097 + (l + 1 * 2 ^ 16) * 2 ^ 16) * 2 ^ 528) * 2 ^ 24) * 2 ^ 512) * 2 ^ 24 := by
  have := l.isLt
  simp only [tie_eq, pack_append, List.length_ofFn, le_length, body_le (n := 66) (lanes_lt 12 _ (lanes_omega ω)),
    body_le (n := 2) (x := l) (by omega), List.length_cons, List.length_nil, show Cost.body [2, 2, 0] = 514 from rfl,
    show Cost.body [2, 2, 16] = 1049090 from rfl, show Cost.body [1, 16] = 4097 from rfl, show Cost.pack [] = 1 from rfl]
def Tied (x : ℕ) : Prop := bitsOf x = 1121 ∧ cut x 24 = 514 ∧ tail (cut (past x 536) 584) Moulin.P
theorem tied_iff (y : Bytes) : (∃ x : Dig × Omega × Fin 21, y = tieBytes x.1 x.2.1 x.2.2) ↔ Tied (Cost.pack y) := by
  have P : Moulin.P ≤ 2 ^ 44 := by decide
  unfold Tied tail front back last
  rw [six_iff P, six_iff P]
  constructor
  · rintro ⟨⟨rid, ω, l⟩, rfl⟩
    have h := (lanes_add (n := 6) 6 _).1 (lanes_omega ω)
    have h1 := lanes_lt 12 _ (lanes_omega ω); have h2 := body_lt (List.ofFn rid); have h3 := l.isLt
    rw [List.length_ofFn] at h2
    refine ⟨(size_pack _).trans (by simp [tie_eq, le_length]), ?_⟩
    rw [pack_tie]
    generalize sumOf ω = X at *; generalize Cost.body _ = R at *; generalize l.val = L at *
    unfold cut past at *
    refine ⟨by omega, ⟨by omega, ?_⟩, ⟨by omega, by omega⟩, ?_⟩
    · convert h.1 using 1; omega
    · convert h.2 using 1; omega
  · rintro ⟨h0, h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
    have b1 : 2 ^ 1120 ≤ Cost.pack y := Nat.lt_size.1 (by unfold bitsOf at h0; omega)
    have b2 : Cost.pack y < 2 ^ 1121 := Nat.size_le.1 (by unfold bitsOf at h0; omega)
    have inj : ∀ z : Bytes, Cost.pack y = Cost.pack z → y = z := fun z e => Inj.out (congrArg num e)
    generalize Cost.pack y = N at *
    obtain ⟨f, f1, f2⟩ := lanes_parts 12 (N / 2 ^ 560 % 2 ^ 528) ((lanes_add (n := 6) 6 _).2
      ⟨by convert h3 using 1; unfold cut past; omega, by convert h6 using 1; unfold cut past; omega⟩)
    unfold cut past at *
    refine ⟨⟨fun i => .ofNat 256 (N / 2 ^ 24 % 2 ^ 512 / 256 ^ i.val), fun i => f i, ⟨N / 2 ^ 1104 % 2 ^ 16, by omega⟩⟩, inj _ ?_⟩
    have e : sumOf (fun i => f i) = N / 2 ^ 560 % 2 ^ 528 := f2 ▸ sum_congr rfl fun i hi => by
      rw [nth, dif_pos (mem_range.1 hi), ZMod.val_cast_of_lt (f1 i (mem_range.1 hi))]
    rw [pack_tie, ofFn_le, body_le (n := 64) (by omega), e]
    dsimp only; omega
end MoulinMajority.Counted.Programs.Ans
