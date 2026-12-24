import Refine.OutsideTables.Proof.Values.Base
import Refine.OutsideTables.Statement.Fitting
import Refine.Frazil.Proof.Profile
import Common.Tools.Ring
/-! # The forms are linear, and their values on true products -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open Finset
open Refine.Frazil (firstCell)
open _root_.MoulinTables.Two (weigh)

theorem tested_add (c u u' g g' w i) : tested c (u + u') (g + g') w i = tested c u g w i + tested c u' g' w i := by
  simp only [tested, weigh, Pi.add_apply, mul_add, sum_add_distrib]; ring
theorem times4_add (a a' b c) : times4 (a + a') b c = times4 a b c + times4 a' b c := by
  simp only [times4, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  split_ifs <;> ring
theorem times4_add' (a b b' c) : times4 a (b + b') c = times4 a b c + times4 a b' c := by
  simp only [times4, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  split_ifs <;> ring
theorem times4_congr {a a' b b' : ℕ → Fp} (h : ∀ i < 4, a i = a' i) (h' : ∀ i < 4, b i = b' i) (c) : times4 a b c = times4 a' b' c :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [h i (mem_range.1 hi), h' j (mem_range.1 hj)]
theorem circ_congr {f f' y y' : ℕ → Fp} (h : ∀ i < 8, f i = f' i) (h' : ∀ i < 4, y i = y' i) (c) : circ f y c = circ f' y' c := by
  unfold circ
  rw [times4_congr (fun i hi => h i (by omega)) h', times4_congr (a := fun i => f (4 + i)) (fun i hi => h (4 + i) (by omega)) h']
theorem circ_add (f f' y c) : circ (f + f') y c = circ f y c + circ f' y c := by
  unfold circ; split
  exacts [times4_add .., times4_add (fun i => f (4 + i)) (fun i => f' (4 + i)) ..]
theorem circ_add' (f y y' c) : circ f (y + y') c = circ f y c + circ f y' c := by unfold circ; split <;> exact times4_add' ..
theorem tested_lock (c) {u lu g lg : ℕ → Fp} {l : ℕ → Fp} (hu : ∀ i < 1024, lu i = u (i / 4) * l (i % 4)) (hg : ∀ i < 512, lg i = g (i / 4) * l (i % 4))
    {i : ℕ} (hi : i < 4) : tested c lu lg 4 i = l i * tested c u g 1 0 := by
  simp only [tested, weigh, mul_add, mul_sum, one_mul, add_zero]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) (sum_congr rfl fun k _ => ?_)
  · rw [hu _ (by omega), show (4 * k.val + i) / 4 = k by omega, show (4 * k.val + i) % 4 = i by omega]; ring
  · rw [hg _ (by omega), show (4 * k.val + i) / 4 = k by omega, show (4 * k.val + i) % 4 = i by omega]; ring
theorem formsFit_all : FormsFit := by
  intro p c D
  refine ⟨fun k k' u u' w w' y y' e => ⟨?_, ?_, ?_, ?_⟩, fun k u lu lock w bit => ?_⟩
  · simp only [maskForm, Keyed.plus, Prod.fst_add, tested_add, Pi.add_apply]; ring
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [openForm, Keyed.plus, Prod.fst_add, Prod.snd_add, tested_add, Pi.add_apply] <;> ring
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [answerForm, Prod.fst_add, Pi.add_apply]
      rw [show (fun k => w.1 (5 + 8 * (i / 6) + k) + w'.1 (5 + 8 * (i / 6) + k)) = (fun k => w.1 (5 + 8 * (i / 6) + k)) + fun k => w'.1 (5 + 8 * (i / 6) + k) from rfl,
        circ_add]
      ring
    · simp only [answerForm, Prod.snd_add, Pi.add_apply]; ring
  · funext i
    simp only [scaledBy, Keyed.plus, Pi.add_apply]
    split
    · exact congrFun (Common.scale_add c (fun j : Fin (5 * 256) => k.s₁ j) fun j => k'.s₁ j) _
    · simp
  intro n y gap b e h1 h2 h3 h4
  have e1 : ∀ i < 4, e.1 i = lock.1 i * gap - w.1 (1 + i) := fun i hi => by
    simp only [e, openForm, y, kitProducts, if_pos hi, gap, maskForm, tested_lock c h4 h3 hi, h1 i hi]; ring
  have e2 : e.2 0 = lock.2 0 * (1 + b) + w.2 0 := by
    simp only [e, openForm, y, kitProducts, n, if_neg (show ¬ 2 * keepers p + firstCell p.inner D < 2 * keepers p by omega), Nat.add_sub_cancel_left, h2, b]
    ring
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  refine ⟨e1, e2, fun t ht => ⟨fun i hi => ?_, ?_, ?_⟩⟩
  · simp only [answerForm, y, kitProducts, if_neg (show ¬ 4 + (6 * t + i) < 4 by omega), Nat.add_sub_cancel_left,
      show (6 * t + i) / 6 = t by omega, show (6 * t + i) % 6 = i by omega]
    rw [← circ_add']
    exact circ_congr (fun _ _ => rfl) (fun j hj => by rw [Pi.add_apply, e1 j hj]; ring) _
  · simp only [answerForm, y, kitProducts, if_pos (show 2 * t < 2 * n by omega), Nat.mul_mod_right, if_true, e2]
    linear_combination w.2 (1 + 2 * t) * (lock.2 0 + w.2 0) * two
  · simp only [answerForm, y, kitProducts, if_pos (show 2 * t + 1 < 2 * n by omega), show ¬ (2 * t + 1) % 2 = 0 by omega, if_false, e2,
      show 1 + (2 * t + 1) = 2 + 2 * t by omega]
    linear_combination w.2 (2 + 2 * t) * w.2 0 * two

end Refine.OutsideTables.Proof
