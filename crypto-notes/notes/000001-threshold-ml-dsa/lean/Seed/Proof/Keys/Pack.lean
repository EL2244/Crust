import Seed.Proof.Keys.Zeros
/-! # pack is one to one on the range, and onto the values that a reader takes -/
noncomputable section
namespace Seed.Keys
open Classical Finset


theorem pack_le {y : Vec} (h : InRange 2 y) (g : Fin 205) : (pack y g).val ≤ 3124 := by
  have hc : ∀ x : Fin 5 → Zp, (∀ e, (x e).val ≤ 4) → (∑ e : Fin 5, 5 ^ (e : ℕ) * x e).val ≤ 3124 := fun x hx => by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
    rw [show ∑ e : Fin 5, 5 ^ (e : ℕ) * x e = (((x 0).val + 5 * (x 1).val + 25 * (x 2).val + 125 * (x 3).val +
      625 * (x 4).val : ℕ) : Zp) by simp [Fin.sum_univ_five]; norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  refine hc _ fun e => ?_
  split_ifs
  · exact h _ _
  · simp


theorem unpack_range (u : Fin 205 → Zp) : InRange 2 (unpack u) := fun i k => by
  rw [unpack, Nat.cast_ofNat, sub_add_cancel, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans (by omega)

theorem pack_unpack {u : Fin 205 → Zp} (h : ∀ g, (u g).val ≤ if g = 204 then 624 else 3124) : pack (unpack u) = u := by
  funext g
  have hg := h g
  have term (e : Fin 5) : (if h : 5 * g.val + e < 1024 then
      unpack u ⟨(5 * g + e) / 256, by omega⟩ (.ofNat _ (5 * g + e)) + 2 else 0) =
        (((u g).val / 5 ^ (e : ℕ) % 5 : ℕ) : Zp) := by
    have he := e.isLt
    split_ifs with h1
    · have e1 : 256 * ((5 * g.val + e) / 256) + (5 * g.val + e) % 256 = 5 * g + e := Nat.div_add_mod _ _
      simp only [unpack, sub_add_cancel, Fin.val_ofNat, e1]
      rw [show (⟨(5 * g.val + e) / 5, by omega⟩ : Fin 205) = g from Fin.ext (by simp only; omega),
        show (5 * g.val + e) % 5 = e by omega]
    · have h2 : g = 204 := Fin.ext (by have := g.isLt; show g.val = 204; omega)
      have h3 : e.val = 4 := by have := g.isLt; omega
      rw [if_pos h2] at hg
      rw [h3, Nat.div_eq_of_lt (by omega)]
      rfl
  have hle : (u g).val ≤ 3124 := hg.trans (by split_ifs <;> omega)
  simp only [pack, term]
  conv_rhs => rw [← ZMod.natCast_zmod_val (u g)]
  generalize (u g).val = N at hle
  have hN : N / 1 % 5 + 5 * (N / 5 % 5) + 25 * (N / 25 % 5) + 125 * (N / 125 % 5) + 625 * (N / 625 % 5) = N := by omega
  rw [Fin.sum_univ_five]
  refine Eq.trans ?_ (congrArg (Nat.cast : ℕ → Zp) hN)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  show (5 : Zp) ^ 0 * ((N / 1 % 5 : ℕ) : Zp) + 5 ^ 1 * ((N / 5 % 5 : ℕ) : Zp) + 5 ^ 2 * ((N / 25 % 5 : ℕ) : Zp) +
    5 ^ 3 * ((N / 125 % 5 : ℕ) : Zp) + 5 ^ 4 * ((N / 625 % 5 : ℕ) : Zp) = _
  ring

theorem pack_last {y : Vec} (h : InRange 2 y) : (pack y 204).val < 625 := by
  have hc : ∀ a b c d : Zp, a.val ≤ 4 → b.val ≤ 4 → c.val ≤ 4 → d.val ≤ 4 →
      (a + 5 * b + 25 * c + 125 * d).val < 625 := fun a b c d ha hb hc hd => by
    rw [show a + 5 * b + 25 * c + 125 * d = ((a.val + 5 * b.val + 25 * c.val + 125 * d.val : ℕ) : Zp) by simp,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [show pack y 204 = (y 3 252 + 2) + 5 * (y 3 253 + 2) + 25 * (y 3 254 + 2) + 125 * (y 3 255 + 2) by
    simp [pack, Fin.sum_univ_five]; norm_num]
  exact hc _ _ _ _ (h 3 252) (h 3 253) (h 3 254) (h 3 255)

theorem packHolds : PackHolds := ⟨secret_range, fun _ hy g => by
    split_ifs with h
    · exact h ▸ Nat.le_of_lt_succ (pack_last hy)
    · exact pack_le hy g,
  pack_inj, fun u hu => ⟨unpack u, unpack_range u, pack_unpack hu⟩⟩


end Seed.Keys
