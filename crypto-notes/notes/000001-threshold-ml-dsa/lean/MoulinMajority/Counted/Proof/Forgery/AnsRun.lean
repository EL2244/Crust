import Moulin.Counted.BoxLaw
import MoulinMajority.Counted.Proof.Forgery.AnsCode
import MoulinMajority.Counted.Proof.Forgery.AnsDefs
open Cost Cost.Circuit MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 10300
namespace MoulinMajority.Counted.Forgery.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Ans (ofFn_le)
variable {n m : ℕ}

theorem digits_eq : ∀ {n : ℕ} (u : Fin n → Fin 256), digits u = Cost.body (List.ofFn u)
  | 0, _ => rfl
  | n + 1, u => by
    have := digits_eq fun i : Fin n => u i.succ
    unfold digits Cost.body at *
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.map_cons, Nat.ofDigits_cons, ← this, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
theorem digits_lt (u : Fin n → Fin 256) : digits u < 2 ^ (8 * n) := by
  have := body_lt (List.ofFn u); rwa [List.length_ofFn, ← digits_eq] at this
theorem digits_size (u : Fin n → Fin 256) : (digits u).size ≤ 8 * n := Nat.size_le.2 (digits_lt u)
theorem digits_of {i : ℕ} (h : i < 2 ^ (8 * n)) : digits (bytesOf (n := n) (num i)) = i := by
  rw [digits_eq]; exact (congrArg Cost.body (ofFn_le n i)).trans (Ans.body_le h)
theorem code_digits (u : Fin n → Fin 256) : code u = num (digits u + 2 ^ (8 * n)) := by
  show num (Cost.pack _) = _
  rw [pack_eq, List.length_ofFn, digits_eq]
theorem digits_split {N k : ℕ} (e : N = m + k) (u : Fin N → Fin 256) : digits u =
    digits (fun i : Fin m => u ⟨i, by omega⟩) + digits (fun i : Fin k => u ⟨i + m, by omega⟩) * 2 ^ (8 * m) := by
  subst e
  unfold digits
  rw [Fin.sum_univ_add, Finset.sum_mul, ← pow8]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [Fin.val_natAdd, pow_add, show Fin.natAdd m i = ⟨i + m, by omega⟩ from Fin.ext (Nat.add_comm ..)]; ring
theorem digits_parts (u : Stream) : digits u = digits (partIn u .low) + digits (partIn u .high) * 2 ^ 10240 :=
  digits_split (m := 1280) (k := 2 ^ 25 - 1280) (by norm_num) u
theorem digits_low (u : Stream) : digits (partIn u .low) = digits u % 2 ^ 10240 := by
  have h : digits (partIn u .low) < 2 ^ 10240 := digits_lt (n := 1280) _
  rw [digits_parts u, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
theorem digits_high (u : Stream) : digits (partIn u .high) = digits u / 2 ^ 10240 := by
  have h : digits (partIn u .low) < 2 ^ 10240 := digits_lt (n := 1280) _
  rw [digits_parts u, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, Nat.zero_add]

variable {α Q Q' Z : Type} {R : Q → Type} {V : Z → Type} [Data Q'] {R' : Q' → Type} [∀ x, Data (R' x)] {E : Library} {π : Prices}
  {e : Z → ℕ × Val} {f : (z : Z) → Val → V z} {u v : Val} {J : Port Q R} {c c' : Code} {k k' : ℕ}
theorem keeps_of [H : Throws E] [T : Tolls E π.g] (z : Z) {r : Cost.Rep (V z)} (he : e z = (1, pair u (num n))) (hr : ∀ i < 2 ^ n, r (f z (num i)) (num i)) :
    Keeps R' E π e f (call (R := Two R' V) (.inr z)) r (pair u (num n)) n := fun ℓ hℓ => by
  refine ⟨.ask (congrArg _ he.symm) fun a w hw => .ret ?_⟩
  obtain ⟨rfl, h⟩ := hw
  rw [he, (H.bits _).1] at h
  obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  refine ⟨hr _ i.isLt, ?_⟩
  have h3 : (Port.low E R' (2 ^ 14) e f).fee (.inr z) ≤ (n / 1088 + 2) * π.g + byLength π.g ℓ := by
    change E.toll (.inr (e z)) ≤ _
    rw [he, byLength, mul_comm, ← mul_add]
    exact (T.bits _).trans (Nat.mul_le_mul_left _ (show _ + n / 1088 + 1 ≤ _ by omega))
  simp only [Val.snd, Val.nat, (H.bits _).2]
  omega
theorem dig_of (n : ℕ) : ∀ i < 2 ^ (8 * n), dig (bytesOf (n := n) (num i)) (num i) := fun i h => congrArg num (digits_of h).symm
theorem part_of : ∀ (p : Part), ∀ i < 2 ^ p.bits, part p (partOf p (num i)) (num i)
  | .hash => dig_of 64 | .low => dig_of 1280
  | .high => (show 8 * (2 ^ 25 - 1280) = Part.bits .high by decide) ▸ dig_of (2 ^ 25 - 1280)
theorem keeps_part [Throws E] [Tolls E π.g] (z : Z) (p : Part) {i : ℕ} {a w y : Val} {r : Cost.Rep (V z)} (he : e z = spot i a w y p.bits)
    (hr : ∀ i < 2 ^ p.bits, r (f z (num i)) (num i)) :
    Keeps R' E π e f (call (R := Two R' V) (.inr z)) r (e z).2 p.bits := by rw [he]; exact keeps_of z he hr
theorem keeps_matrix [H : Throws E] [T : Tolls E π.g] (z : Z) {_ : Data (V z)} (he : e z = (2, u)) (hu : u.size < 1088)
    (hr : ∀ A : Mat, sized (2 ^ 29) (f z (code A)) (code A)) :
    Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) u (call (R := Two R' V) (.inr z)) (sized (2 ^ 29)) (.keep 2) (192000 + 2 * u.size + 300 * π.g) := by
  refine ⟨.ask (congrArg _ he.symm) fun a w hw => .ret ?_⟩
  obtain ⟨rfl, h⟩ := hw
  rw [he, (H.mat _).1] at h
  obtain ⟨A, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have h3 : (Port.low E R' (2 ^ 14) e f).fee (.inr z) ≤ 300 * π.g := by
    change E.toll (.inr (e z)) ≤ _
    rw [he, mul_comm]
    exact (T.mat _).trans (Nat.mul_le_mul_left _ (by omega))
  exact ⟨hr A, by simp only [(H.mat _).2]; omega⟩
theorem matrix_ok (A : Mat) : sized (2 ^ 29) (decode (α := Mat) (code A)) (code A) :=
  ⟨(congrArg code (decode_code A)).symm, (Core.size_mat A).trans (by norm_num)⟩

theorem ex_top {p : Prog Q R (Fin n → Fin 256)} (h : Cost.Ex E 0 J v p dig c k) (hm : m = 8 * n := by decide) (hn : n ≤ 256 := by decide) :
    Cost.Ex E 0 J v p (sized (2 ^ 29)) (topped c m) (k + 3 * m + 6) := by
  subst hm
  have s : (2 ^ (8 * n)).size = 8 * n + 1 := Nat.size_pow
  refine ⟨?_⟩
  simp only [run]
  refine (h.out.right' _).right _ ?_
  rintro a _ g ⟨⟨w, j⟩, ⟨rfl, h2⟩, rfl⟩
  have := digits_size a; have := Ans.size_fn a
  refine ⟨⟨(code_digits a).symm, ?_⟩, ?_⟩
  · change (num (digits a + 2 ^ (8 * n))).size ≤ _
    rw [← code_digits]; omega
  · change j + ((2 ^ (8 * n)).size + 1) + 1 + ((digits a).size + (2 ^ (8 * n)).size + 1) + 1 + g ≤ _
    dsimp only at h2; omega
theorem size_join {x y i j : ℕ} (hx : x.size ≤ i) (hy : y.size ≤ j) : (y * 2 ^ i).size ≤ j + i ∧ (x + y * 2 ^ i).size ≤ j + i + 1 := by
  have a := shl_size' (e := i) hy le_rfl
  exact ⟨a, (sum_size' hx a).trans (by omega)⟩
theorem ex_join {p : Prog Q R Low} {q : Prog Q R High} (h : Cost.Ex E 0 J v p dig c k) (h' : Cost.Ex E 0 J v q dig c' k') :
    Cost.Ex E 0 J v (joined <$> p <*> q) (sized (2 ^ 29)) (joinC c c') (k + k' + 2 ^ 30) := by
  have e : joined <$> p <*> q = p.bind fun x => q.bind fun y => .ret (joined x y) := bind_bind ..
  rw [e]
  refine ⟨?_⟩
  simp only [run]
  refine Sim.right (P := fun a (y : Val × ℕ) g => ∃ x z j, y = (pair (num x) (num z), j) ∧ a = x + z ∧ x.size ≤ 10240 ∧ z.size ≤ 2 ^ 28 ∧
    (x + z).size ≤ 2 ^ 28 + 1 ∧ j + g ≤ k + k' + 2 ^ 29) ?_ _ ?_
  · refine h.out.bind ?_
    rintro x ⟨_, i⟩ g ⟨rfl, h1⟩
    refine Sim.map (m := (_ : Cost.Run (Val × ℕ))) ((h'.out.right' _).right' _) (joined x) _ ?_
    rintro y _ g' ⟨_, ⟨⟨_, j⟩, ⟨rfl, h2⟩, rfl⟩, rfl⟩
    have a : (digits x).size ≤ 10240 := digits_size x
    have b : (digits y).size ≤ 2 ^ 28 - 10240 := (digits_size y).trans (by norm_num)
    have s := size_join a b
    refine ⟨digits x, digits y * 2 ^ 10240, _, rfl, rfl, a, s.1.trans (by norm_num), s.2.trans (by norm_num), ?_⟩
    change i + (j + (Nat.size 10240 + 1) + 1 + ((digits y).size + Nat.size 10240 + 1 + 10240) + 1) + 1 + (g + g') ≤ _
    have : Nat.size 10240 = 14 := by decide +kernel
    dsimp only at h1 h2; omega
  · rintro a _ g ⟨x, z, j, rfl, rfl, h1, h2, h3, h4⟩
    exact ⟨⟨rfl, by change (x + z).size + 1 ≤ _; omega⟩, by change j + (x.size + z.size + 1) + 1 + g ≤ _; omega⟩
end MoulinMajority.Counted.Forgery.Ans
