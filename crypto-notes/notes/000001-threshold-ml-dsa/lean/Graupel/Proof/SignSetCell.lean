import Graupel.Proof.Gauss.Core.Dom
import Graupel.Proof.SignSetStop
import Graupel.Proof.Signer.WCDitherPoints
import Graupel.Proof.Signer.WCSetCell
open Graupel.Proof.Signer Moulin
noncomputable section
namespace Graupel.Proof.Sign.SetAt
open Classical Function Graupel.Proof.Games Common
open Graupel (chance)
open Graupel.Proof.Signer (pack unpack points)
open Graupel.Proof.Signer.W.Chain.Cell (even odd pairs pairs_injective unpack_even unpack_odd pre mem_pre card_pre moved_add moved_counts
  chance_boxes ofReal_half_pow)
open Graupel.Proof.Signer.W.Chain.Dither (writes_off writes_at points_injective point_ne_take)
open scoped ENNReal
attribute [local irreducible] least offsetPoint firstGood pre

theorem unpack_pack (v : Rounded) : unpack (pack v) = v := by
  refine pairs_injective (funext fun i => ?_)
  have a : (v (even i)).val < 16384 := ZMod.val_lt _
  have b : (v (odd i)).val < 16384 := ZMod.val_lt _
  have sum : (pack v i).val = (v (even i)).val + 2097152 * (v (odd i)).val := by
    have e : pack v i = (((v (even i)).val + 2097152 * (v (odd i)).val : ℕ) : Fp) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (2097152 : Fp) = 2 ^ 21 by norm_num]; rfl
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by show _ < 16476570255361; omega)]
  refine Prod.ext ((unpack_even ..).trans ?_) ((unpack_odd ..).trans ?_)
  · rw [sum]; refine ZMod.val_injective _ ?_
    rw [ZMod.val_natCast]; show _ % 16384 = (v (even i)).val; omega
  · rw [sum]; refine ZMod.val_injective _ ?_
    rw [ZMod.val_natCast]; show _ / 2097152 % 16384 = (v (odd i)).val; omega
namespace Coarse
/-- A value on fewer bits, moved by s, scaled by D and moved by c, is known from its window and its place in it. -/
theorem window_arith (M D r r' s c : ℕ) (hM : M = 16384 ∧ D = 1 ∨ M = 8192 ∧ D = 2 ∨ M = 4096 ∧ D = 4 ∨ M = 2048 ∧ D = 8 ∨
    M = 1024 ∧ D = 16 ∨ M = 512 ∧ D = 32) (l : r < M) (l' : r' < M)
    (h : (D * (r + s) + c) % 16384 / 1024 = (D * (r' + s) + c) % 16384 / 1024)
    (h' : (D * (r + s) + c) % 16384 % 1024 / D = (D * (r' + s) + c) % 16384 % 1024 / D) : r = r' := by
  rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
theorem spot_arith (M t t' : ℕ) (hM : M = 16384 ∨ M = 8192 ∨ M = 4096 ∨ M = 2048 ∨ M = 1024 ∨ M = 512)
    (ht : t < 8380417) (ht' : t' < 8380417)
    (h : (2 * M * t + 8380417) / 16760834 % M = (2 * M * t' + 8380417) / 16760834 % M)
    (h2 : (2 * M * t + 8380417) % 16760834 / (2 * M) = (2 * M * t' + 8380417) % 16760834 / (2 * M)) : t = t' := by
  have k := Nat.div_add_mod (2 * M * t + 8380417) 16760834
  have k' := Nat.div_add_mod (2 * M * t' + 8380417) 16760834
  have l := Nat.mod_lt (2 * M * t + 8380417) (by norm_num : 16760834 > 0)
  have l' := Nat.mod_lt (2 * M * t' + 8380417) (by norm_num : 16760834 > 0)
  generalize (2 * M * t + 8380417) / 16760834 = n at *
  generalize (2 * M * t' + 8380417) / 16760834 = n' at *
  generalize (2 * M * t + 8380417) % 16760834 = r at *
  generalize (2 * M * t' + 8380417) % 16760834 = r' at *
  have pos : 2 * M > 0 := by omega
  have j := Nat.div_add_mod r (2 * M)
  have j' := Nat.div_add_mod r' (2 * M)
  have m := Nat.mod_lt r pos
  have m' := Nat.mod_lt r' pos
  generalize r / (2 * M) = a at *
  generalize r' / (2 * M) = a' at *
  generalize r % (2 * M) = b at *
  generalize r' % (2 * M) = b' at *
  subst h2
  have hn : n ≤ M := by rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hn' : n' ≤ M := by rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have : n = n' ∨ (n = 0 ∧ n' = M) ∨ (n = M ∧ n' = 0) := by rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases this with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
theorem sizes (d : Fin 6) : let M := 2 ^ (14 - d.val); let D := 2 ^ d.val
    M = 16384 ∧ D = 1 ∨ M = 8192 ∧ D = 2 ∨ M = 4096 ∧ D = 4 ∨ M = 2048 ∧ D = 8 ∨ M = 1024 ∧ D = 16 ∨ M = 512 ∧ D = 32 := by
  revert d; decide
/-- One coefficient on 14 - d bits. -/
def low (d : Fin 6) (t : Fq) : ℕ := (2 * 2 ^ (14 - d.val) * t.val + 8380417) / 16760834 % 2 ^ (14 - d.val)
/-- The number whose top four bits are the high bits. -/
def full (d : Fin 6) (s c : ZMod (2 ^ 14)) (t : Fq) : ℕ := (2 ^ d.val * (low d t + s.val) + (c + 512).val) % 16384
def fits (d : Fin 6) (s c : ZMod (2 ^ 14)) (b : ZMod 16) : Finset Fq := pre (fun t => full d s c t / 1024) {b.val}
theorem card_fits (d s c b) : (fits d s c b).card ≤ 2 ^ 19 := by
  have hM := sizes d
  refine (card_pre _ (Finset.range (1024 / 2 ^ d.val) ×ˢ Finset.range (512 * 2 ^ d.val)) (fun t => (full d s c t % 1024 / 2 ^ d.val,
    (2 * 2 ^ (14 - d.val) * t.val + 8380417) % 16760834 / (2 * 2 ^ (14 - d.val)))) (fun t => ?_) (fun t t' e e' => ?_) _).trans_eq ?_
  · have := Nat.mod_lt (2 * 2 ^ (14 - d.val) * t.val + 8380417) (by norm_num : 16760834 > 0)
    simp only [Finset.mem_product, Finset.mem_range]
    generalize (2 * 2 ^ (14 - d.val) * t.val + 8380417) % 16760834 = r at *
    generalize full d s c t = f
    rcases hM with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> omega
  · have pos : 2 ^ (14 - d.val) > 0 := by positivity
    have one : low d t = low d t' := window_arith _ _ _ _ s.val (c + 512).val hM (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) e (congrArg Prod.fst e')
    exact ZMod.val_injective _ (spot_arith _ _ _ (by omega) (ZMod.val_lt t) (ZMod.val_lt t') one (congrArg Prod.snd e'))
  · rw [Finset.card_singleton, Finset.card_product, Finset.card_range, Finset.card_range]
    revert d; decide
theorem coarse_val (d : Fin 6) (w : Vec 6 Fq) (i) : roundCoarse d w i = (low d (w i) : ℕ) := by
  simp only [roundCoarse, roundTo, ZMod.val_natCast, low, pow_succ']; rfl
theorem mem_fits (A : Mat) (d : Fin 6) (w sh k i) {b} (h : roundedHigh (offsetPoint A (widen d (roundCoarse d w + sh)) k) = b) :
    w i ∈ fits d (sh i) (offsetPoint A 0 k i) (b i) := by
  subst h
  have e : offsetPoint A (widen d (roundCoarse d w + sh)) k i + 512 = (full d (sh i) (offsetPoint A 0 k i) (w i) : ℕ) := by
    rw [← add_zero (widen d (roundCoarse d w + sh)), moved_add, full, show (16384 : ℕ) = 2 ^ 14 from rfl, ZMod.natCast_mod]
    simp only [widen, Pi.add_apply, Pi.smul_apply, coarse_val]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_assoc]
  have l : full d (sh i) (offsetPoint A 0 k i) (w i) < 16384 := Nat.mod_lt _ (by norm_num)
  refine mem_pre.2 (Finset.mem_singleton.2 ?_)
  rw [roundedHigh, e, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show _ < 2 ^ 14 from l), Nat.mod_eq_of_lt (by omega)]
theorem numbers : 8192 * (2 ^ 19) ^ (6 * 256) * 2 ^ 5360 ≤ 8380417 ^ (6 * 256) := by decide +kernel
theorem numbers' : Fintype.card (Fin 8192) * (2 ^ 19) ^ Fintype.card (Fin (6 * 256)) * 2 ^ 5360 ≤ Fintype.card (Vec 6 Fq) :=
  (moved_counts (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _) (ZMod.card _) numbers).trans_eq
    Fintype.card_fun.symm
end Coarse
theorem rounded_eq (x : Open) (w) : x.rounded w = widen x.drop (roundCoarse x.drop (w + x.uo) + x.sh) := by
  unfold Open.rounded
  split
  · next h e =>
    rw [e]
    funext i
    simp only [widen, roundCoarse, pow_zero, one_smul, Pi.add_apply, Nat.sub_zero, ZMod.natCast_zmod_val]
  · rfl
open Coarse in
theorem cells_unif (x : Open) (A mu y) :
    chance (unif (Vec 6 Fq)) (fun w => ∃ j, x.cells A mu w j = y) ≤ .ofReal (1 / 2 ^ 5360) := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ b', mu ++ w1Encode b' = y → b' = b := by
    by_cases h : ∃ b, mu ++ w1Encode b = y
    · obtain ⟨b, rfl⟩ := h
      exact ⟨b, fun b' e => w1Encode_injective (List.append_cancel_left e)⟩
    · exact ⟨0, fun b' e => (h ⟨b', e⟩).elim⟩
  rw [ofReal_half_pow]
  refine chance_boxes (κ := Fin 8192) (fun w => w + x.uo) (add_left_injective _) _
    (fun k i => fits x.drop (x.sh i) (offsetPoint A 0 k i) (b i)) _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero))
    (fun _ _ => card_fits ..) (fun w hw => ?_) numbers'
  obtain ⟨j, hj⟩ := hw
  exact ⟨_, fun i => mem_fits A x.drop (w + x.uo) x.sh _ i (rounded_eq x w ▸ hb _ hj)⟩
theorem twice : ENNReal.ofReal phi * .ofReal (1 / 2 ^ 5360) ≤ .ofReal eCell := by
  have half (n : ℕ) : (2 : ℝ) * (1 / 2 ^ (n + 1)) = 1 / 2 ^ n := by rw [pow_succ]; field_simp
  rw [← ENNReal.ofReal_mul phi_nonneg]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right phi_le_two (by positivity)).trans_eq (half 5359))
theorem chance_le_of_le {β : Type} {p p' : PMF β} {c : ℝ≥0∞} (h : ∀ b, p b ≤ c * p' b) (P : β → Prop) :
    chance p P ≤ c * chance p' P := by rw [chance_avg, chance_avg]; exact Hops.Core.avg_le_of_le h _
def listOf (x : Open) (A : Mat) (mu : Bytes) (w : Vec 6 Fq) : List Bytes := (List.finRange 16).map (x.cells A mu w)
def listed (E : Engine) (x : Open) (b : E.Block) (A : Mat) (mu : Bytes) : PMF (List Bytes × Pair) :=
  (dither E x b).map fun y => (listOf x A mu (image A y), y)
theorem room (E : Engine) (x : Open) (b : E.Block) {A : Mat} (G : Smooth A) (mu y) :
    ((listed E x b A mu).map fun z => y ∈ z.1) True ≤ .ofReal eCell := by
  have near := chance_le_of_le (image_le G x.wide (scaledNonce (E.nonce b x.k) - x.u)) fun w => ∃ j, x.cells A mu w j = y
  refine le_trans (le_of_eq ?_) (near.trans ((mul_le_mul_right (cells_unif x A mu y) _).trans twice))
  rw [listed, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, chance,
    PMF.toOuterMeasure_map_apply]
  refine congrArg _ (Set.ext fun w => ?_)
  simp only [listOf, Set.mem_preimage, comp, Set.mem_singleton_iff, eq_iff_iff, iff_true, List.mem_map, List.mem_finRange,
    true_and, Set.mem_ofPred_eq]
theorem room_nil (p : PMF Pair) (y : Bytes) (e : ℝ≥0∞) : ((p.map (([] : List Bytes), ·)).map fun z => y ∈ z.1) True ≤ e := by
  rw [PMF.map_comp, PMF.map_apply]
  simp

variable {A : Mat} (g : (z : Inner) → z.Ans) (T : Cover) (x : Open) (mu w) (o : Fin 16 → Out)
theorem seen_put (h : Apart A) : (fun j => seen g (T.put (x.cells A mu w) o) (x.cells A mu w j)) = o := funext fun j => by
  rw [seen, Cover.put, writes_at (y := x.cells A mu w) o (points_injective h row mu _) _ (List.mem_finRange j)]; rfl
theorem balls_put (v) : ballsOf (seen g (T.put (x.cells A mu w) o)) v = ballsOf (seen g T) v := funext fun j => by
  rw [ballsOf, seen, Cover.put, writes_off (y := x.cells A mu w) o _ fun i _ => point_ne_take row A mu _ i (v j)]; rfl
theorem arm_put (E b k s γ v) : armOf E (seen g (T.put (x.cells A mu w) o)) b k s γ v = armOf E (seen g T) b k s γ v := by
  simp only [armOf, balls_put]
theorem keep_put (s y v a) : keepOf (seen g (T.put (x.cells A mu w) o)) s y v a = keepOf (seen g T) s y v a := by
  simp only [keepOf, balls_put]
end Graupel.Proof.Sign.SetAt
