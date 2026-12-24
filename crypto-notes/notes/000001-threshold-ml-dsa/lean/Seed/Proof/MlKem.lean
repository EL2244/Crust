import Mathlib
import Standards.Fips203.Lemmas
/-! The transform, its inverse, the product and the sampler of FIPS 203 in note 000014, in closed form. -/
namespace Seed.MlKem
open Finset Standards.Fips203

abbrev Zq := ZMod 3329
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Entry x of an array, and the root with index i, in the field. -/
def ent (g : Tq) (x : ℕ) : Zq := entry g x
def zet (i : ℕ) : Zq := zeta i
def gam (i : Fin 128) : Zq := gamma i

theorem ent_eq (g : Tq) (x : ℕ) (h : x < 256) : ent g x = g[x] := entry_eq g x h
theorem ext_ent {f g : Tq} (h : ∀ x < 256, ent f x = ent g x) : f = g :=
  Vector.ext fun x hx => ((ent_eq f x hx).symm.trans (h x hx)).trans (ent_eq g x hx)
theorem ent_forward (g : Tq) (h x : ℕ) (hx : x < 256) : ent (forward g h) x =
    if x % (2 * h) < h then ent g x + zet (128 / h + x / (2 * h)) * ent g (x + h)
    else ent g (x - h) - zet (128 / h + x / (2 * h)) * ent g x := by
  rw [ent_eq _ _ hx, forward, layer, Vector.getElem_ofFn]; split <;> rfl
theorem ent_backward (g : Tq) (h x : ℕ) (hx : x < 256) : ent (backward g h) x =
    if x % (2 * h) < h then ent g x + ent g (x + h) else zet (256 / h - 1 - x / (2 * h)) * (ent g x - ent g (x - h)) := by
  rw [ent_eq _ _ hx, backward, layer, Vector.getElem_ofFn]; split <;> rfl

theorem places {h x : ℕ} (hh : h ∈ [128, 64, 32, 16, 8, 4, 2]) (hx : x < 256) : x / (2 * h) < 128 / h ∧
    (x % (2 * h) < h → x + h < 256 ∧ x / h = 2 * (x / (2 * h)) ∧ x % (2 * h) = x % h ∧ (x + h) % (2 * h) = x % h + h ∧
      (x + h) / (2 * h) = x / (2 * h) ∧ x + h - h = x) ∧
    (¬ x % (2 * h) < h → x / h = 2 * (x / (2 * h)) + 1 ∧ x % (2 * h) = x % h + h ∧ (x - h) % (2 * h) = x % h ∧
      (x - h) / (2 * h) = x / (2 * h) ∧ x - h + h = x ∧ x % h < h) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem sum_pairs {M : Type} [AddCommMonoid M] (t : ℕ → M) (n : ℕ) :
    ∑ j ∈ range (2 * n), t j = ∑ j ∈ range n, (t (2 * j) + t (2 * j + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- Block b of g, of length len, is F modulo X^len - ρ b. -/
def Form (F : ℕ → Zq) (len n : ℕ) (ρ : ℕ → Zq) (g : Tq) : Prop :=
  ∀ x < 256, ent g x = ∑ j ∈ range n, F (x % len + len * j) * ρ (x / len) ^ j
def root (h c : ℕ) : Zq := (-1) ^ c * zet (128 / h + c / 2)

theorem Form.step {F h n ρ g} (hh : h ∈ [128, 64, 32, 16, 8, 4, 2]) (hρ : ∀ b < 128 / h, ρ b = zet (128 / h + b) ^ 2)
    (H : Form F (2 * h) n ρ g) : Form F h (2 * n) (root h) (forward g h) := fun x hx => by
  obtain ⟨b, lo, hi⟩ := places hh hx
  rw [ent_forward _ _ _ hx, sum_pairs, root]
  split_ifs with c
  · obtain ⟨a₀, a₁, a₂, a₃, a₄, -⟩ := lo c
    rw [H _ hx, H _ a₀, a₁, a₂, a₃, a₄, hρ _ b, Nat.mul_div_cancel_left _ two_pos, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show x % h + h * (2 * j) = x % h + 2 * h * j by ring, show x % h + h * (2 * j + 1) = x % h + h + 2 * h * j by ring,
      pow_mul (-1 : Zq), neg_one_sq, one_pow]
    ring
  · obtain ⟨a₁, a₂, a₃, a₄, -⟩ := hi c
    rw [H _ hx, H (x - h) (by omega), a₁, a₂, a₃, a₄, hρ _ b, show (2 * (x / (2 * h)) + 1) / 2 = x / (2 * h) by omega, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show x % h + h * (2 * j) = x % h + 2 * h * j by ring, show x % h + h * (2 * j + 1) = x % h + h + 2 * h * j by ring,
      pow_succ (-1 : Zq), pow_mul (-1 : Zq), neg_one_sq, one_pow, one_mul, neg_one_mul, pow_succ (-_), (even_two_mul j).neg_pow]
    ring

theorem roots : ∀ h ∈ [64, 32, 16, 8, 4, 2], ∀ b < 128 / h, root (2 * h) b = zet (128 / h + b) ^ 2 := by decide +kernel
theorem root_two : ∀ c : Fin 128, root 2 c = gam c ∧ gam c ^ 128 = -1 := by decide +kernel
theorem inverses : ∀ h ∈ [128, 64, 32, 16, 8, 4, 2], ∀ b < 128 / h, zet (256 / h - 1 - b) * zet (128 / h + b) = -1 := by
  decide +kernel

/-- Entries 2i and 2i + 1 of the transform are the even and the odd half of f at γ_i. -/
theorem ent_NTT (f : Tq) (i : Fin 128) (e : Fin 2) :
    ent (NTT f) (2 * i + e) = ∑ j ∈ range 128, ent f (2 * j + e) * gam i ^ j := by
  have h₀ : Form (ent f) (2 * 128) 1 (fun b => zet (128 / 128 + b) ^ 2) f := fun x hx => by simp [Nat.mod_eq_of_lt hx]
  have h₁ := h₀.step (by decide) fun _ _ => rfl
  have s {h n g} (hh : h ∈ [64, 32, 16, 8, 4, 2]) (H : Form (ent f) (2 * h) n (root (2 * h)) g) :=
    H.step (.tail _ hh) (roots h hh)
  have := s (h := 2) (by decide) (s (h := 4) (by decide) (s (h := 8) (by decide) (s (h := 16) (by decide)
    (s (h := 32) (by decide) (s (h := 64) (by decide) h₁))))) (2 * i + e) (by omega)
  rw [show (2 * i.val + e) % 2 = e by omega, show (2 * i.val + e) / 2 = i by omega, (root_two i).1] at this
  rw [NTT_eq]
  exact this.trans (sum_congr rfl fun j _ => by rw [add_comm])

theorem undo {c : Zq} {h : ℕ} {g g' : Tq} (hh : h ∈ [128, 64, 32, 16, 8, 4, 2]) (H : ∀ x < 256, ent g' x = c * ent (forward g h) x) :
    ∀ x < 256, ent (backward g' h) x = 2 * c * ent g x := fun x hx => by
  obtain ⟨b, lo, hi⟩ := places hh hx
  rw [ent_backward _ _ _ hx]
  split_ifs with t
  · obtain ⟨a₀, -, -, a₃, a₄, a₅⟩ := lo t
    rw [H _ hx, H _ a₀, ent_forward _ _ _ hx, ent_forward _ _ _ a₀, ite_eq_left t, ite_eq_right (by omega), a₄, a₅]; ring
  · obtain ⟨-, -, a₃, a₄, a₅, a₆⟩ := hi t
    rw [H _ hx, H (x - h) (by omega), ent_forward _ _ _ hx, ent_forward _ _ (x - h) (by omega), ite_eq_right t, ite_eq_left (by omega), a₄, a₅]
    linear_combination (-2 * c * ent g x) * inverses h hh _ b

theorem NTTinv_NTT (f : Tq) : NTTinv (NTT f) = f := ext_ent fun x hx => by
  have := undo (h := 128) (g := f) (by decide) (undo (h := 64) (by decide) (undo (h := 32) (by decide) (undo (h := 16) (by decide)
    (undo (h := 8) (by decide) (undo (h := 4) (by decide) (undo (h := 2) (c := 1) (by decide) fun x _ => (one_mul _).symm)))))) x hx
  rw [NTTinv_eq, NTT_eq, ent_eq _ _ hx, Vector.getElem_smul, ← entry_eq]
  refine (congrArg ((3303 : Zq) * ·) this).trans ?_
  rw [← mul_assoc, show (3303 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 1))))))) : Zq) = 1 by decide, one_mul]

/-- The seven low bits of i in the opposite order. -/
def bitRev7 (i : ℕ) : ℕ := ∑ b ∈ Finset.range 7, (i / 2 ^ b % 2) * 2 ^ (6 - b)
theorem gam_eq : ∀ i : Fin 128, gam i = 17 ^ (2 * bitRev7 i + 1) := by decide +kernel
theorem ent_ofFn (f : Fin 256 → Zq) (x : ℕ) (h : x < 256) : ent (.ofFn f) x = f ⟨x, h⟩ := by
  rw [ent_eq _ _ h]; exact Vector.getElem_ofFn ..

theorem NTT_form (g : Fin 256 → Zq) (c : Fin 256) : @Eq Zq (NTT (.ofFn g))[c] <|
    ∑ j : Fin 128, g ⟨2 * j.val + c.val % 2, by omega⟩ * 17 ^ ((2 * bitRev7 (c.val / 2) + 1) * j.val) := by
  have := ent_NTT (.ofFn g) ⟨c / 2, by omega⟩ ⟨c % 2, by omega⟩
  rw [gam_eq, sum_range] at this
  refine ((ent_eq _ _ c.isLt).symm.trans (congrArg (ent _) (Nat.div_add_mod c 2).symm)).trans (this.trans ?_)
  exact sum_congr rfl fun j _ => by rw [ent_ofFn, ← pow_mul]

theorem brv_lt : ∀ i < 128, bitRev7 i < 128 := by decide +kernel
theorem brv_brv : ∀ i < 128, bitRev7 (bitRev7 i) = i := by decide +kernel
theorem order17 : orderOf (17 : Zq) = 256 :=
  orderOf_eq_prime_pow (p := 2) (n := 7) (by decide +kernel) (by decide +kernel)
theorem orth {i k : ℕ} (hi : i < 128) (hk : k < 128) :
    ∑ j : Fin 128, (17 : Zq) ^ ((255 - 2 * bitRev7 i) * j.val) * 17 ^ ((2 * bitRev7 k + 1) * j.val) =
      if i = k then 128 else 0 := by
  have bi := brv_lt i hi
  have bk := brv_lt k hk
  obtain ⟨e, he⟩ : ∃ e, 255 - 2 * bitRev7 i + (2 * bitRev7 k + 1) = 2 * e := ⟨128 - bitRev7 i + bitRev7 k, by omega⟩
  have one : ∀ n, (17 : Zq) ^ n = 1 ↔ 256 ∣ n := fun n => by rw [← order17, orderOf_dvd_iff_pow_eq_one]
  simp only [← pow_add, ← add_mul, he, pow_mul (17 : Zq) (2 * e)]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((17 : Zq) ^ (2 * e)) ^ j)]
  split
  · rename_i c
    rw [(one _).2 ⟨1, by subst c; omega⟩]
    simp
  · rename_i c
    rw [geom_sum_eq fun z => c ?_, ← pow_mul, (one _).2 ⟨e, by ring⟩, sub_self, zero_div]
    obtain ⟨d, hd⟩ := (one _).1 z
    rw [← brv_brv i hi, ← brv_brv k hk, show bitRev7 i = bitRev7 k by omega]

theorem NTTinv_form (g : Fin 256 → Zq) (c : Fin 256) : @Eq Zq (NTTinv (.ofFn g))[c] <|
    3303 * ∑ i : Fin 128, g ⟨2 * i.val + c.val % 2, by omega⟩ * 17 ^ ((255 - 2 * bitRev7 i.val) * (c.val / 2)) := by
  let f (c : Fin 256) : Zq :=
    3303 * ∑ i : Fin 128, g ⟨2 * i.val + c.val % 2, by omega⟩ * 17 ^ ((255 - 2 * bitRev7 i.val) * (c.val / 2))
  suffices h : NTT (.ofFn f) = .ofFn g by rw [← h, NTTinv_NTT]; exact Vector.getElem_ofFn ..
  refine Vector.ext fun m hm => (NTT_form f ⟨m, hm⟩).trans (.trans ?_ (Vector.getElem_ofFn ..).symm)
  have e : ∀ j : Fin 128, f ⟨2 * j.val + m % 2, by omega⟩ = 3303 *
      ∑ i : Fin 128, g ⟨2 * i.val + m % 2, by omega⟩ * 17 ^ ((255 - 2 * bitRev7 i.val) * j.val) := fun j => by
    simp only [f, show (2 * j.val + m % 2) % 2 = m % 2 by omega, show (2 * j.val + m % 2) / 2 = j.val by omega]
  simp only [e, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  simp only [← mul_sum, orth (Fin.isLt _) (show m / 2 < 128 by omega)]
  rw [sum_eq_single ⟨m / 2, by omega⟩ (fun i _ c => by rw [if_neg fun z => c (Fin.ext z), mul_zero]) (by simp),
    if_pos rfl, mul_left_comm, show (3303 : Zq) * 128 = 1 by decide +kernel, mul_one]
  exact congrArg g (Fin.ext (by dsimp only; omega))

theorem MultiplyNTTs_form (a b : Fin 256 → Zq) (c : Fin 256) : @Eq Zq (MultiplyNTTs (.ofFn a) (.ofFn b))[c] <|
    let i := c.val / 2; let a0 := a ⟨2 * i, by omega⟩; let a1 := a ⟨2 * i + 1, by omega⟩
    let b0 := b ⟨2 * i, by omega⟩; let b1 := b ⟨2 * i + 1, by omega⟩
    if c.val % 2 = 0 then a0 * b0 + a1 * b1 * 17 ^ (2 * bitRev7 i + 1) else a0 * b1 + a1 * b0 := by
  have m := getElem_MultiplyNTTs (.ofFn a) (.ofFn b) ⟨c / 2, by omega⟩
  simp only [BaseCaseMultiply, Prod.mk.injEq, ← entry_eq] at m
  dsimp only
  rw [← gam_eq ⟨c / 2, by omega⟩, ← ent_ofFn a, ← ent_ofFn a, ← ent_ofFn b, ← ent_ofFn b]
  refine (ent_eq _ _ c.isLt).symm.trans ?_
  split
  · exact (congrArg (ent _) (by omega)).trans m.1
  · exact (congrArg (ent _) (by omega)).trans m.2

theorem SamplePolyCBD_form (b : Vector Bool (8 * 128)) (k : Fin 256) :
    @Eq Zq (SamplePolyCBD 2 (BitsToBytes b))[k] <|
      (b[4 * k.val].toNat : Zq) + b[4 * k.val + 1].toNat - b[4 * k.val + 2].toNat - b[4 * k.val + 3].toNat := by
  have e (a b c d : Bool) : @Eq Zq (Standards.mod ((a.toNat + (b.toNat + 0) : ℕ) - (c.toNat + (d.toNat + 0) : ℕ)) 3329) <|
      (a.toNat : Zq) + b.toNat - c.toNat - d.toNat := by
    cases a <;> cases b <;> cases c <;> cases d <;> exact Fin.ext (by decide +kernel)
  have h (B : 𝔹 (64 * 2)) (v : Vector Bool (8 * (64 * 2))) (hv : BytesToBits B = v) : (SamplePolyCBD 2 B)[k] =
      Standards.mod ((v[4 * k.val].toNat + (v[4 * k.val + 1].toNat + 0) : ℕ) -
        (v[4 * k.val + 2].toNat + (v[4 * k.val + 3].toNat + 0) : ℕ)) 3329 := by
    simp only [SamplePolyCBD, Fin.getElem_fin, Vector.getElem_ofFn, hv, Standards.sum, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, show ∀ k, 2 * k * 2 = 4 * k by omega]
    rfl
  exact (h _ b (BytesToBits_BitsToBytes (ℓ := 128) b)).trans (e ..)

end Seed.MlKem
