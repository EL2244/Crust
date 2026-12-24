import MoulinMajority.Counted.Library
import MoulinMajority.Proof.ManyKeys.All
open MoulinMajority.IdealSigner MoulinMajority.ManyKeys MoulinMajority.Reduction
noncomputable section
set_option exponentiation.threshold 6000
namespace MoulinMajority.Counted
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Gains Nothing Sends)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

theorem under_id (v : Gains) : v.under id 0 = v := by cases v; simp [Gains.under]

def lifted (v : Gains) : Gains := { v with freshX := fun k n m μ => max 0 (v.freshX k n m μ) }
theorem lifted_bounds {I Q : Type} {R : Q → Type} {o : Q → Bool} {A : I → Prog Q R α} {v : Gains} (h : v.Bounds o A) :
    (lifted v).Bounds o A := fun k n => ⟨fun μ p => ⟨((h k n).1 μ p).1, ((h k n).1 μ p).2.1, ((h k n).1 μ p).2.2.1,
      fun m X S Y _ _ W f s => (((h k n).1 μ p).2.2.2 m X S Y W f s).imp
        (·.trans (add_le_add le_rfl (le_max_right ..))) (·.trans (add_le_add le_rfl (le_max_right ..)))⟩, (h k n).2⟩
open MoulinMajority.Reduction in
def heldAt (G : Setup) (B : Caller) (κ : ℕ) : ℝ := let D := (keyFree G.caps).run ((oneKey G.caps κ).run B)
  Chain.mlwe ((toMLWE G.caps).run D) + Shared.Gauss.selfTarget ((toSelfTarget G.caps).run D)
theorem chain_held (a : ℝ) (v : Gains) (M : ℕ) (B : Caller) :
    bound G.caps Chain.law21 a (lifted v) M B = latticeBound G a v M (heldAt G B) := by
  simp only [bound, coreBound, latticeBound, heldAt, lifted, Setup.caps, ← mul_assoc]
  simp
theorem chain_mono {a : ℝ} (h : 1 < a) (v : Gains) (M : ℕ) {Y Y' : ℕ → ℝ} (l : ∀ κ < G.maxKeys, Y κ ≤ Y' κ) :
    latticeBound G a v M Y ≤ latticeBound G a v M Y' := by
  have d := Chain.dithered_nonneg
  have s := Chain.swapped_nonneg
  have e : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have p : 0 ≤ Chain.psibar a ^ (1 / a) := Real.rpow_nonneg (Chain.psibar_nonneg _) _
  refine sum_le_sum fun κ hκ => ?_
  have := l κ (mem_range.1 hκ)
  simp only [Chain.eMatrix, Chain.law21]
  gcongr

section
open MoulinMajority.ManyKeys hiding price_small calls_le u_collide_mixed bound_mixed bound_counted uc_counted
open MoulinMajority.ManyKeys (price_small calls_le u_collide_mixed bound_mixed bound_counted uc_counted)
open MoulinMajority.Byte (near_final pair_small)
theorem figure_mixed {k : Kit G} {M n d h : ℕ} (hk : k.Ok) {A : ByteAdversary G Win} (hA : (Mix.mixed n d h).Bounds ByteMove.isOra A)
    (hn : n ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (hh : h ≤ 2 ^ 180) : ConcreteAt' k A M (1 / 2 ^ 19) := by
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have num : (1 : ℝ) / 2 ^ 89 + 1 / 2 ^ 100 + 1 / 2 ^ 72 ≤ 1 / 2 ^ 70 := by norm_num
  have two : (2 : ℝ) * 2 ^ 180 + 2 ^ 121 ≤ 2 ^ 182 := by norm_num
  intro hnb hR hB hN hS hM b Y Z hZ hY
  have C := (ManyKeys.security.2.1 G k 4096 hk (by norm_num) (by norm_num)).1 A (Mix.mixed n d h) M hA hS
  simp only at C
  have bq := bound_mixed (k := k) (d := d) A hn hh hnb hR hB hN hM hY
  have hc := calls_le hM
  have hh' : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
  have es := e_small (c := calls M + 2 * h) (by linarith) c0 hc (price_small (Q := n) (D := d) (H := h) (N := calls M)
    (Nat.cast_nonneg _) (by exact_mod_cast hn) (Nat.cast_nonneg _) (by exact_mod_cast hd) (Nat.cast_nonneg _) hh' c0 (hc.trans (by norm_num)))
  have hx := x_small (q := n) (d := d) (Nat.cast_nonneg _) (by exact_mod_cast hn) (by exact_mod_cast hd) c0 hc
  obtain ⟨C1, C2⟩ := C
  unfold Close' at C1 C2
  have es' : max 0 ((Mix.mixed n d h).hideE 2 (calls M) (2 / 2 ^ 256)) +
      3 * max 0 ((Mix.mixed n d h).hideE 2 (calls M) ((calls M : ℝ) / 2 ^ 512)) +
      max 0 ((Mix.mixed n d h).collide 2 (calls M) (1 / 2 ^ 512)) + 3 * (calls M : ℝ) / 2 ^ 256 +
      3 * (calls M : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 72 := by
    simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]; exact es
  have hx' : max 0 ((Mix.mixed n d h).hideX 2 (calls M) (2 / 2 ^ 256)) +
      3 * max 0 ((Mix.mixed n d h).hideX 2 (calls M) ((calls M : ℝ) / 2 ^ 512)) ≤ 1 / 2 ^ 19 := by
    simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat]; exact hx
  cases b
  · refine near_final C2 (Byte.chance_nonneg _ _) hx' ?_ hZ
    refine (add_le_add (add_le_add bq (u_collide_mixed hn hd hh hM)) es').trans ?_
    linarith
  · refine near_final C1 (Byte.chance_nonneg _ _) hx' ?_ hZ
    refine (add_le_add bq es').trans ?_
    linarith [show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity]
theorem figure_counted {k : Kit G} {M : ℕ} (hk : k.Ok) {A : ByteAdversary G Win} (hA : (Gains.counted (2 ^ 180)).Bounds ByteMove.isOra A) :
    ConcreteAt' k A M 0 := by
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have num : (1 : ℝ) / 2 ^ 89 + 1 / 2 ^ 100 + 1 / 2 ^ 72 ≤ 1 / 2 ^ 70 := by norm_num
  have two : (2 : ℝ) * 2 ^ 180 + 2 ^ 121 ≤ 2 ^ 182 := by norm_num
  intro hnb hR hB hN hS hM b Y Z hZ hY
  have C := (ManyKeys.security.2.1 G k 4096 hk (by norm_num) (by norm_num)).1 A (Gains.counted (2 ^ 180)) M hA hS
  simp only at C
  have bc := bound_counted (k := k) A (n := 2 ^ 180) le_rfl hnb hR hB hN hM hY
  have hc := calls_le hM
  have hx : (2 : ℝ) * 2 ^ 180 + calls M ≤ 2 ^ 182 := by linarith
  have small : (1 : ℝ) / 2 ^ 140 ≤ 1 / 2 ^ 100 := by norm_num
  have es := e_small hx c0 hc ((pair_small (by positivity) hx).trans small)
  obtain ⟨C1, C2⟩ := C
  unfold Close' at C1 C2
  have es' : max 0 ((Gains.counted (2 ^ 180)).hideE 2 (calls M) (2 / 2 ^ 256)) +
      3 * max 0 ((Gains.counted (2 ^ 180)).hideE 2 (calls M) ((calls M : ℝ) / 2 ^ 512)) +
      max 0 ((Gains.counted (2 ^ 180)).collide 2 (calls M) (1 / 2 ^ 512)) + 3 * (calls M : ℝ) / 2 ^ 256 +
      3 * (calls M : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 72 := by
    simp only [Gains.counted, Nat.cast_ofNat, Nat.cast_pow]; exact es
  have hx' : max 0 ((Gains.counted (2 ^ 180)).hideX 2 (calls M) (2 / 2 ^ 256)) +
      3 * max 0 ((Gains.counted (2 ^ 180)).hideX 2 (calls M) ((calls M : ℝ) / 2 ^ 512)) ≤ 0 := by
    simp only [Gains.counted, max_self, mul_zero, add_zero, le_refl]
  cases b
  · refine near_final C2 (Byte.chance_nonneg _ _) hx' ?_ hZ
    refine (add_le_add (add_le_add bc ((uc_counted hM).trans small)) es').trans ?_
    linarith
  · refine near_final C1 (Byte.chance_nonneg _ _) hx' ?_ hZ
    refine (add_le_add bc es').trans ?_
    linarith [show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity]
end

end MoulinMajority.Counted
