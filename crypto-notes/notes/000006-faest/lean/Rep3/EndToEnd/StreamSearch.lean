import Rep3.Spec.IdealStreams
import Rep3.EndToEnd.Streams
/-! Key search against counter mode over an ideal cipher. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open Ideal Batching Blocks

theorem streamShape : StreamShape := fun _ _ => rfl

namespace Search
variable (counter : Nat → BitVec 128)

abbrev Calling := Streams.cipher 128 128

def block (σ : BitVec (128 * 3)) (j : Nat) : Block := σ.extractLsb' (128 * j) 128

/-- The three decryptions point to one offset. -/
def agree (x y z : Block) : Bool := x ^^^ counter 0 == y ^^^ counter 1 && x ^^^ counter 0 == z ^^^ counter 2

def fits (E : Cipher 128 128) (σ : BitVec (128 * 3)) (k : BitVec 128) : Bool :=
  agree counter (E.dec k (block σ 0)) (E.dec k (block σ 1)) (E.dec k (block σ 2))

def tryKey (σ : BitVec (128 * 3)) (k : BitVec 128) : Prog Calling Bool :=
  .query (.inr ⟨false, k, block σ 0⟩) fun x => .query (.inr ⟨false, k, block σ 1⟩) fun y =>
    .query (.inr ⟨false, k, block σ 2⟩) fun z => .pure (agree counter x y z)

def adv (l : List (BitVec 128)) : CipherDistinguisher :=
  .query (.inl (128 * 3)) fun σ => (mapList (tryKey counter σ) l).bind fun r => .pure (r.any id)

theorem tries_given (σ l E) : (mapList (tryKey counter σ) l).given E = .pure (l.map (fits counter E σ)) := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [mapList, given_bind, ih]; rfl

theorem adv_given (l E) : (adv counter l).given E = .query (128 * 3) fun σ => .pure (l.any (fits counter E σ)) := by
  refine congrArg (Prog.query (S := Streams) (128 * 3)) (funext fun σ => ?_)
  refine (given_bind (mapList (tryKey counter σ) l) (fun r => .pure (r.any id)) E).trans ?_
  rw [tries_given, pure_bind', List.any_map]; rfl

theorem prob_adv (l E) (O : (n : Nat) → Prog Sig.empty (BitVec n)) : (((adv counter l).given E).lift (S := Streams) O).prob =
    (O (128 * 3)).expect fun σ => ind (∃ k ∈ l, fits counter E σ k = true) := by
  simp only [adv_given, prob_eq, lift_query, lift_pure, expect_bind, expect_pure, List.any_eq_true]

theorem avg_mem {l : List (BitVec 128)} (hl : l.Nodup) : avg (fun k => ind (k ∈ l)) = (l.length : Rat) / 2 ^ 128 := by
  have a := avg_outside hl
  have b : avg (fun k => ind (k ∈ l) + ind (k ∉ l)) = 1 := (avg_congr fun k => by
    by_cases h : k ∈ l <;> simp [ind, h] <;> grind).trans (avg_const 1)
  rw [avg_add, a] at b; grind

theorem real_ge {E} (hE : Valid E) {l : List (BitVec 128)} (hl : l.Nodup) : (l.length : Rat) / 2 ^ 128 ≤
    (cipherStreams E.enc counter (128 * 3)).expect fun σ => ind (∃ k ∈ l, fits counter E σ k = true) := by
  rw [cipherStreams, expect_bind, expect_bits, ← avg_mem hl, ← Reg.extract (m := 256) 0 128 (by decide)]
  refine avg_mono fun seed => ind_mono fun h => ⟨seed.extractLsb' 0 128, h, ?_⟩
  generalize seed.extractLsb' 0 128 = k
  generalize seed.extractLsb' 128 128 = s
  have e (j) (hj : j < 3) : block (bvOfFn (128 * 3) fun i => (E.enc k (s ^^^ counter (i / 128))).getLsbD (i % 128)) j =
      E.enc k (s ^^^ counter j) := bv_ext fun i hi => by
    have e : (128 * j + i) / 128 = j ∧ (128 * j + i) % 128 = i ∧ 128 * j + i < 128 * 3 := by omega
    simp [block, e, hi]
  simp [fits, agree, e, (hE _ _).1, BitVec.xor_assoc]

theorem fits_rare {E} (hE : Valid E) (k) : avg (fun σ => ind (fits counter E σ k = true)) ≤ 1 / 2 ^ 128 * (1 / 2 ^ 128) := by
  have e (a b c : Block) (j) : block (glue (128 * 3) [a, b, c]) j = [a, b, c].getD j 0 := bv_ext fun i hi => by
    have e : (128 * j + i) / 128 = j ∧ (128 * j + i) % 128 = i := by omega
    by_cases hj : j < 3
    · have : 128 * j + i < 128 * 3 := by omega
      simp [block, glue, e, hi, this]
    · have : ¬128 * j + i < 128 * 3 := by omega
      simp [block, glue, this, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show [a, b, c].length ≤ j by simp; omega)]
  have one (v : Block) : avg (fun a => ind (a = v)) = 1 / 2 ^ 128 := by
    rw [avg_ind_eq, card_bitVec, Rat.natCast_pow]; rfl
  have back {x y c d : Block} (h : x ^^^ c = E.dec k y ^^^ d) : y = E.enc k (x ^^^ c ^^^ d) := by
    rw [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, (hE _ _).2]
  rw [← mean_glue, show blocks (128 * 3) = 3 from rfl]
  simp only [mean]
  refine avg_le fun a => Rat.le_trans (avg_mono (g := fun b => ind (b = E.enc k (E.dec k a ^^^ counter 0 ^^^ counter 1)) * (1 / 2 ^ 128))
    fun b => ?_) (by rw [avg_mul_right, one]; exact Rat.le_refl)
  rw [← one (E.enc k (E.dec k a ^^^ counter 0 ^^^ counter 2)), ← avg_mul_left]
  refine avg_mono fun c => ?_
  rw [← ind_and]
  refine ind_mono fun h => ?_
  simp only [fits, agree, e, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨back h.1, back h.2⟩

theorem perm_small {counter} (inj : InjectiveBelow (2 ^ 64) counter) {E} (hE : Valid E) (l : List (BitVec 128)) :
    (((adv counter l).given E).lift (S := Streams) (permStreams counter)).prob ≤ 2 * (l.length * (1 / 2 ^ 128 * (1 / 2 ^ 128))) := by
  have s : ((adv counter l).given E).Spends squared 9 := by rw [adv_given]; exact ⟨by decide, fun _ => trivial⟩
  refine Rat.le_trans (distinctBlocks counter _ 9 inj s (by decide)) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (2 : Rat) by decide +kernel) (prob_nonneg' _)) (Rat.mul_le_mul_of_nonneg_left ?_ (by decide)))
  rw [prob_adv, expect_bits]
  exact avg_ind_exists_le_mul l _ fun k _ => fits_rare counter hE k

end Search
open Search

theorem streamKeySearch : StreamKeySearch := fun counter inj g hg => by
  obtain ⟨l, hl, rfl⟩ : ∃ l : List (BitVec 128), l.Nodup ∧ l.length = g :=
    ⟨(Enum.elems : List (BitVec 128)).take g, Enum.nodup.sublist (List.take_sublist _ _), by
      rw [List.length_take]; exact Nat.min_eq_left (by rw [← card_bitVec] at hg; exact hg)⟩
  refine ⟨adv counter l, fun σ => ?_, ⟨by decide, fun σ => ?_⟩, ?_⟩
  · have := atMost_mapList (S := Calling) (p := Sum.isRight) (n := 3) (l := l) (f := tryKey counter σ)
      fun k _ => ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩⟩
    exact (Nat.mul_comm _ _ ▸ this).map _
  · exact ((spends_mapList (w := Sum.elim blocks fun _ => 0) (f := tryKey counter σ) (n := 0)
      fun k => ⟨Nat.le_refl _, fun _ => ⟨Nat.le_refl _, fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩⟩).map _).mono (by simp)
  · have a : (l.length : Rat) / 2 ^ 128 ≤ (adv counter l).accepts fun E => cipherStreams E.enc counter :=
      le_expect_on all_valid fun E hE => by rw [prob_adv]; exact real_ge counter hE hl
    have b : ((adv counter l).accepts fun _ => permStreams counter) ≤ _ := expect_le_on all_valid fun E hE => perm_small inj hE l
    generalize (adv counter l).accepts _ = x at a ⊢
    generalize (adv counter l).accepts _ = y at b ⊢
    grind

end Faest.Rep3.E2E
