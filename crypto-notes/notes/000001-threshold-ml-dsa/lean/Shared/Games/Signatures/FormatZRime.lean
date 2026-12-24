import Shared.Games.Signatures.BytesOneRime
open Common Shared.Games.Strong

noncomputable section
namespace Shared.GamesRime.Strong
open Classical Finset Function

namespace Format

theorem _root_.Shared.Games.Strong.Format.ofDigits_digit (b : ℕ) (hb : 1 < b) : ∀ (L : List ℕ), (∀ a ∈ L, a < b) → ∀ i,
    Nat.ofDigits b L / b ^ i % b = L.getD i 0
  | [], _, i => by simp
  | a :: L, h, 0 => by
    simp only [Nat.ofDigits_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h a (by simp))]
  | a :: L, h, i + 1 => by
    simp only [Nat.ofDigits_cons, List.getD_cons_succ]
    have ha := h a (by simp)
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have : (a + b * Nat.ofDigits b L) / b = Nat.ofDigits b L := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
    rw [this]
    exact ofDigits_digit b hb L (fun x hx => h x (by simp [hx])) i

def _root_.Shared.Games.Strong.Format.bytesOf (N L : ℕ) : Bytes := List.ofFn fun j : Fin L => Fin.ofNat 256 (N / 256 ^ j.val)

theorem _root_.Shared.Games.Strong.Format.ofDigits_bytesOf (N : ℕ) : ∀ L, Nat.ofDigits 256 ((Games.Strong.Format.bytesOf N L).map Fin.val) = N % 256 ^ L
  | 0 => by simp [Games.Strong.Format.bytesOf, Nat.mod_one]
  | L + 1 => by
    have h := ofDigits_bytesOf (N / 256) L
    simp only [Games.Strong.Format.bytesOf, List.ofFn_succ, List.map_cons, Nat.ofDigits_cons, Fin.val_zero, pow_zero, Nat.div_one,
      Fin.val_succ] at h ⊢
    have e : (List.ofFn fun j : Fin L => Fin.ofNat 256 (N / 256 ^ (j.val + 1))) =
        List.ofFn fun j : Fin L => Fin.ofNat 256 (N / 256 / 256 ^ j.val) := by
      congr 1; funext j; rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [e, h, Fin.val_ofNat, pow_succ', Nat.mod_mul]

theorem _root_.Shared.Games.Strong.Format.length_bytesOf (N L : ℕ) : (Games.Strong.Format.bytesOf N L).length = L := by simp [Games.Strong.Format.bytesOf]

def _root_.Shared.Games.Strong.Format.fieldsOf (a : Fin 1280 → ℕ) : ℕ := Nat.ofDigits (2 ^ 20) (List.ofFn a)

theorem _root_.Shared.Games.Strong.Format.field_fieldsOf (a : Fin 1280 → ℕ) (ha : ∀ i, a i < 2 ^ 20) (i : Fin 1280) :
    Games.Strong.Format.fieldsOf a / 2 ^ (20 * i.val) % 2 ^ 20 = a i := by
  have := Games.Strong.Format.ofDigits_digit (2 ^ 20) (by norm_num) (List.ofFn a) (by
    intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact ha j) i
  rw [pow_mul, Games.Strong.Format.fieldsOf, this, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

theorem _root_.Shared.Games.Strong.Format.fieldsOf_lt (a : Fin 1280 → ℕ) (ha : ∀ i, a i < 2 ^ 20) : Games.Strong.Format.fieldsOf a < 256 ^ 3200 := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 20) (l := List.ofFn a) (by norm_num) (by
    intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact ha j)
  simp only [List.length_ofFn] at this
  calc Games.Strong.Format.fieldsOf a < (2 ^ 20) ^ 1280 := this
    _ = 2 ^ (20 * 1280) := (pow_mul 2 20 1280).symm
    _ = (2 ^ 8) ^ 3200 := by rw [← pow_mul]
    _ = 256 ^ 3200 := by norm_num

theorem _root_.Shared.Games.Strong.Format.unpack_field {v : Fq} (h : -524288 < v.valMinAbs ∧ v.valMinAbs ≤ 524288) :
    (524288 - v.valMinAbs).toNat < 2 ^ 20 ∧ (524288 - ((524288 - v.valMinAbs).toNat : ℕ) : Fq) = v := by
  refine ⟨by omega, ?_⟩
  have e : (((524288 - v.valMinAbs).toNat : ℕ) : ℤ) = 524288 - v.valMinAbs := Int.toNat_of_nonneg (by omega)
  have e2 : (((524288 - v.valMinAbs).toNat : ℕ) : Fq) = ((524288 - v.valMinAbs : ℤ) : Fq) := by
    rw [← e]; push_cast; rfl
  rw [e2]
  push_cast
  ring

theorem _root_.Shared.Games.Strong.Format.z_bytes (z : Vec 5 Fq) (h : ∀ i, -524288 < centred z i ∧ centred z i ≤ 524288) :
    ∃ v : Bytes, v.length = 3200 ∧ unpackZ v = z := by
  let a : Fin 1280 → ℕ := fun i => (524288 - (z i).valMinAbs).toNat
  have ha : ∀ i, a i < 2 ^ 20 := fun i => (Games.Strong.Format.unpack_field (h i)).1
  refine ⟨Games.Strong.Format.bytesOf (Games.Strong.Format.fieldsOf a) 3200, Games.Strong.Format.length_bytesOf .., funext fun i => ?_⟩
  rw [unpackZ, Games.Strong.Format.ofDigits_bytesOf, Nat.mod_eq_of_lt (Games.Strong.Format.fieldsOf_lt a ha), Games.Strong.Format.field_fieldsOf a ha i]
  exact (Games.Strong.Format.unpack_field (h i)).2

theorem _root_.Shared.Games.Strong.Format.unpackZ_range (v : Bytes) (i : Fin (5 * 256)) :
    -524288 < centred (unpackZ v) i ∧ centred (unpackZ v) i ≤ 524288 := by
  simp only [centred, unpackZ]
  have a := Nat.mod_lt (Nat.ofDigits 256 (v.map Fin.val) / 2 ^ (20 * i.val)) (by positivity : 2 ^ 20 > 0)
  generalize Nat.ofDigits 256 (v.map Fin.val) / 2 ^ (20 * i.val) % 2 ^ 20 = x at a ⊢
  have e : (524288 - (x : ℕ) : Fq) = ((524288 - x : ℤ) : Fq) := by push_cast; rfl
  rw [e, (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> norm_num [q] <;> omega⟩]
  omega

theorem _root_.Shared.Games.Strong.Format.last_mono {y : Bytes} {o p : Bool} (h : Tests y o p) : ∀ i k, i + k < 6 → lastH y i ≤ lastH y (i + k) := by
  intro i k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    have := (h.1 (i + k + 1) hk).1
    simp only [firstH, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this
    exact (ih (by omega)).trans this

theorem _root_.Shared.Games.Strong.Format.marks_card {y : Bytes} {o p : Bool} (h : Tests y o p) : #{c | marks y c} ≤ 55 := by
  have pick : ∀ c, marks y c → ∃ j, firstH y c.divNat ≤ j ∧ j < lastH y c.divNat ∧ byte y j = c.modNat := by
    intro c hc; simp only [marks] at hc; exact of_decide_eq_true hc
  let g : Fin (6 * 256) → ℕ := fun c => if hc : marks y c then choose (pick c hc) else 0
  have g_spec : ∀ c, marks y c → firstH y c.divNat ≤ g c ∧ g c < lastH y c.divNat ∧ byte y (g c) = c.modNat :=
    fun c hc => by simp only [g, dif_pos hc]; exact choose_spec (pick c hc)
  have inj : Set.InjOn g {c | marks y c} := by
    intro c hc c' hc' e
    obtain ⟨a1, a2, a3⟩ := g_spec c hc
    obtain ⟨b1, b2, b3⟩ := g_spec c' hc'
    have hd : c.divNat = c'.divNat := by
      by_contra ne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l | l
      · have m := Games.Strong.Format.last_mono h c.divNat (c'.divNat - c.divNat - 1) (by have := c'.divNat.isLt; omega)
        have hne : (c'.divNat : ℕ) ≠ 0 := by omega
        have f : firstH y c'.divNat = lastH y (c'.divNat - 1) := by simp only [firstH, hne, if_false]
        rw [show (c.divNat : ℕ) + (c'.divNat - c.divNat - 1) = c'.divNat - 1 by omega] at m
        omega
      · have m := Games.Strong.Format.last_mono h c'.divNat (c.divNat - c'.divNat - 1) (by have := c.divNat.isLt; omega)
        have hne : (c.divNat : ℕ) ≠ 0 := by omega
        have f : firstH y c.divNat = lastH y (c.divNat - 1) := by simp only [firstH, hne, if_false]
        rw [show (c'.divNat : ℕ) + (c.divNat - c'.divNat - 1) = c.divNat - 1 by omega] at m
        omega
    have hm : c.modNat = c'.modNat := Fin.ext (by rw [← a3, ← b3, e])
    exact (finProdFinEquiv.symm.injective (Prod.ext hd hm : finProdFinEquiv.symm c = finProdFinEquiv.symm c'))
  have sub : ∀ c ∈ ({c | marks y c} : Finset _), g c ∈ range 55 := by
    intro c hc
    simp only [Finset.mem_filter, mem_univ, true_and] at hc
    obtain ⟨-, a2, -⟩ := g_spec c hc
    have := Games.Strong.Format.last_mono h c.divNat (5 - c.divNat) (by have := c.divNat.isLt; omega)
    rw [show (c.divNat : ℕ) + (5 - c.divNat) = 5 by have := c.divNat.isLt; omega] at this
    have := (h.1 5 (by norm_num)).2
    exact mem_range.2 (by omega)
  have := card_le_card_of_injOn g sub (fun c hc c' hc' e => inj (by simpa using hc) (by simpa using hc') e)
  simpa using this

end Format
end Shared.GamesRime.Strong
