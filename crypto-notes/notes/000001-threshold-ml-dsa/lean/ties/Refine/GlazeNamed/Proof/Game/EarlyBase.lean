import Refine.GlazeNamed.Proof.Game.Across
import Refine.GlazeNamed.Proof.Game.Block
import Refine.Glaze.Proof.Honest.Block
/-! # Steps over the check, and states after a step on one block -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Function
variable {G : Game} {O : Outside} {Γ : Setting} {κ : Key} {i : Party G.ρ}

/-! ## Cells -/
/-- The number that the code holds for a cell. -/
def cellVal (ten : Bool) (a : ZMod (2 ^ 11)) : ℕ := if ten then a.val / 2 else a.val
theorem cellVal_lt (ten a) : cellVal ten a < 2 ^ width ten := by
  have := ZMod.val_lt a
  cases ten <;> simp only [cellVal, width, if_true, Bool.false_eq_true, if_false] <;> omega
theorem padList_length (ten) (x : Pad 11) : (padList ten x).length = 6 * 256 := List.length_ofFn
theorem padList_lt (ten) (x : Pad 11) : ∀ v ∈ padList ten x, v < 2 ^ width ten := fun v hv => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
  exact cellVal_lt ten _
theorem padList_get (ten) (x : Pad 11) (t : Fin (6 * 256)) : (padList ten x)[t.val]! = cellVal ten (x t) := by
  rw [getElem!_pos _ _ (by rw [padList_length]; exact t.isLt)]
  exact List.getElem_ofFn _
theorem eq_padList {ten} {l : List ℕ} {x : Pad 11} (hl : l.length = 6 * 256) (h : ∀ t : Fin (6 * 256), l[t.val]! = cellVal ten (x t)) :
    l = padList ten x := by
  refine List.ext_getElem (hl.trans (padList_length ten x).symm) fun t h1 h2 => ?_
  have ht : t < 6 * 256 := lt_of_lt_of_eq h1 hl
  have a : l[t]! = (padList ten x)[t]! := (h ⟨t, ht⟩).trans (padList_get ten x ⟨t, ht⟩).symm
  generalize padList ten x = y at a h2 ⊢
  rwa [getElem!_pos l t h1, getElem!_pos y t h2] at a
theorem padList_trim (ten) (x : Pad 11) : padList ten (JointTest.trim ten x) = padList ten x := by
  refine eq_padList (padList_length ..) fun t => ?_
  have := ZMod.val_lt (x t)
  rw [padList_get]
  cases ten
  · rfl
  · simp only [cellVal, JointTest.trim, if_true, ZMod.val_natCast]; omega
theorem trim_trim (ten) (x : Pad 11) : JointTest.trim ten (JointTest.trim ten x) = JointTest.trim ten x := by
  cases ten
  · rfl
  · funext t
    have := ZMod.val_lt (x t)
    simp only [JointTest.trim, if_true, ZMod.val_natCast]
    congr 1; omega
theorem read_lt (B : Order G) (x : ℕ → Pad 11) {k} (hk : k < B.K) : B.read x k = JointTest.trim B.rules.ten (x k) := dif_pos hk
theorem read_read (B : Order G) (x : ℕ → Pad 11) : B.read (B.read x) = B.read x := funext fun k => by
  by_cases hk : k < B.K
  · rw [read_lt B _ hk, read_lt B _ hk, trim_trim]
  · simp only [Order.read, padWith, dif_neg hk]
theorem padded_read (B : Order G) (x : ℕ → Pad 11) : padded B (B.read x) = padded B x := by
  simp only [padded, read_lt B x (Fin.isLt _), padList_trim]
theorem cells_ok (B : Order G) (x : ℕ → Pad 11) :
    ∀ k < B.K, (padList B.rules.ten (x k)).length = 6 * 256 ∧ ∀ v ∈ padList B.rules.ten (x k), v < 2 ^ width B.rules.ten :=
  fun _ _ => ⟨padList_length .., padList_lt _ _⟩
theorem padded_eq (B : Order G) (x : ℕ → Pad 11) :
    padded B x = pack (width B.rules.ten) ((List.range B.K).flatMap fun k => padList B.rules.ten (x k)) := by
  rw [padded, List.flatMap]
  refine congrArg (fun l => pack _ (List.flatten l)) (List.ext_getElem (by simp) fun k h1 h2 => ?_)
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
theorem padded_length (B : Order G) (x : ℕ → Pad 11) : (padded B x).length = B.K * (6 * 256 * width B.rules.ten / 8) := by
  rw [padded_eq, pack_length, (Honest.pack_flatMap _ B.K _ (cells_ok B x)).2.1]
  cases B.rules.ten <;> simp only [width, if_true, Bool.false_eq_true, if_false] <;> omega
theorem unpack_padded (B : Order G) (x : ℕ → Pad 11) :
    unpack (width B.rules.ten) (B.K * (6 * 256)) (padded B x) = some ((List.range B.K).flatMap fun k => padList B.rules.ten (x k)) := by
  obtain ⟨-, a, b⟩ := Honest.pack_flatMap _ B.K _ (cells_ok B x)
  rw [padded_eq, ← a]
  exact unpack_pack _ _ b
theorem exists_padded (B : Order G) {b : Bytes} (h : b.length = B.K * (6 * 256 * width B.rules.ten / 8)) : ∃ x : ℕ → Pad 11, padded B x = b := by
  let w := width B.rules.ten
  let d (n : ℕ) := number b / 2 ^ (w * n) % 2 ^ w
  let x : ℕ → Pad 11 := fun k t => (((if B.rules.ten then 2 else 1) * d (k * (6 * 256) + t.val) : ℕ) : ZMod (2 ^ 11))
  obtain ⟨-, a, c⟩ := Honest.pack_flatMap _ B.K _ (cells_ok B x)
  refine ⟨x, ?_⟩
  have len : (padded B x).length = b.length := by rw [padded_length, h]
  have lt : number b < 2 ^ (w * (B.K * (6 * 256))) := by
    have := number_lt b
    rwa [h, show 256 = 2 ^ 8 from rfl, ← pow_mul, show 8 * (B.K * (6 * 2 ^ 8 * width B.rules.ten / 8)) = w * (B.K * (6 * 2 ^ 8)) by
      simp only [w]; cases B.rules.ten <;> simp only [width, if_true, Bool.false_eq_true, if_false] <;> omega] at this
  rw [← le_number (padded B x), ← le_number b, len, padded_eq, Rd.number_pack _ _ c, a,
    Fips204.Pack.joined_congr (w := d), Fips204.joined_digits, Nat.mod_eq_of_lt lt]
  intro n hn
  have hk : n / (6 * 256) < B.K := Nat.div_lt_of_lt_mul (by omega)
  have ht : n % (6 * 256) < 6 * 256 := Nat.mod_lt _ (by norm_num)
  have := Honest.flat_get B.K (6 * 256) _ (fun k hk => (cells_ok B x k hk).1) hk ht
  rw [Nat.div_add_mod', padList_get _ _ ⟨_, ht⟩] at this
  rw [List.getD_eq_getElem?_getD, ← show default = 0 from rfl, ← List.getElem!_eq_getElem?_getD, this]
  have l : d n < 2 ^ width B.rules.ten := Nat.mod_lt _ (by positivity)
  simp only [x, cellVal, ZMod.val_natCast, Nat.div_add_mod']
  generalize d n = v at l
  revert l
  cases B.rules.ten <;> simp only [width, if_true, Bool.false_eq_true, if_false] <;> omega

/-! ## One block changes -/
theorem number_ne {K b b' k n : ℕ} (h : b ≠ b') (hk : k < K) (hn : n < K) : b' * K + k ≠ b * K + n := by
  intro e
  have a := congrArg (· / K) e
  have p : 0 < K := by omega
  simp only [Nat.mul_comm _ K, Nat.mul_add_div p, Nat.div_eq_of_lt hk, Nat.div_eq_of_lt hn] at a
  omega

end Refine.Glaze.Play
