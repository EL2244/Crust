import Aggregate.Unregistered.Proof.Key.WideAddr
import Aggregate.Unregistered.Proof.Key.WideBytes
import Aggregate.Unregistered.Proof.Key.WideSplit
import Aggregate.Unregistered.Statement.Key.Block
import Aggregate.Unregistered.Statement.Key.Wide

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Wide

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

theorem blockWord_30 (b t : ℕ) (ht : t < 128) : blockWord b (word 30 t) = wordAt (128 * b + t) := by
  unfold blockWord word wordAt; omega

theorem blockWord_31 (k y t : ℕ) (ht : t < 128) : blockWord (k + 8 * y) (word 31 t) = wordAt (lane31 k y t) := by
  unfold blockWord word wordAt lane31; omega

theorem sigWord_mu (i : ℕ) (hi : i < 8) : sigWord (28 * 256 + 16 * 63 + i) = wordAt (muAt i) := by
  unfold sigWord wordAt muAt lane31; omega

theorem poly_lt (b : ℕ) (hb : b < 30) : (poly b).1 < 6 ∧ (poly b).2 < 5 := by
  unfold poly; split_ifs <;> simp only <;> omega

section
variable (row : ℕ → W) (z : ℕ → W) (hp : ∀ a ∈ pubAt, z (wordAt a) = pubWord row a)
include hp

theorem names (b : ℕ) (hb : b < 30) : Names (z ∘ blockWord b) (poly b).1 (poly b).2 := by
  obtain ⟨h1, h2⟩ := poly_lt b hb
  refine ⟨by omega, by omega, ?_⟩
  rw [Function.comp_apply, blockWord_30 b 124 (by omega),
    hp _ ((mem_pubAt _).2 (Or.inl ⟨b, hb, 4, by omega, rfl⟩)), pub_index row b hb, indexWord, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem rho_word (b i : ℕ) (hb : b < 30) (hi : i < 4) : z (blockWord b (word 30 (120 + i))) = row i := by
  rw [blockWord_30 b _ (by omega), ← Nat.add_assoc,
    hp _ ((mem_pubAt _).2 (Or.inl ⟨b, hb, i, by omega, rfl⟩)), pub_rho row b i hb hi]

theorem mu_word (i : ℕ) (hi : i < 8) : z (sigWord (28 * 256 + 16 * 63 + i)) = row (244 + i) := by
  rw [sigWord_mu i hi, hp _ ((mem_pubAt _).2 (Or.inr (Or.inr ⟨i, hi, rfl⟩))), pub_mu row i hi]

end

theorem rho_block (pk mu : List Octet) (hpk : pk.length = 1952) (z : ℕ → W)
    (hp : ∀ a ∈ pubAt, z (wordAt a) = pubWord (rowOf pk mu) a) (b : ℕ) (hb : b < 30) :
    rhoB (z ∘ blockWord b) = (pkDecode pk).1 := by
  rw [← rho_bytes pk hpk, rhoB, wbytes]
  refine Shake.lanesBytes_congr fun i hi => ?_
  rw [Function.comp_apply, rho_word _ z hp b i hb hi, row_rho pk mu i hi]

def blockOf (k p : ℕ) : ℕ := if p < 4 then k + 8 * p else 6 + k % 2 + 8 * (k / 2)

theorem blockOf_spec (k p : ℕ) (hk : k < 6) (hp : p < 5) : blockOf k p < 30 ∧ poly (blockOf k p) = (k, p) := by
  unfold blockOf poly
  split_ifs with h1 h2 h2
  · exact ⟨by omega, Prod.ext (by simp only; omega) (by simp only; omega)⟩
  · omega
  · omega
  · exact ⟨by omega, Prod.ext (by simp only; omega) (by simp only; omega)⟩

theorem aCoef_eq (z : ℕ → W) (hc : ∀ p ∈ copies, z (wordAt p.1) = z (wordAt p.2)) (k p u : ℕ) (hk : k < 6)
    (hu : u < 256) : aCoef z k p u = coef (z ∘ blockWord (blockOf k p)) u := by
  unfold aCoef planes coef blockOf
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  by_cases h : p < 4
  · simp only [if_pos h, Function.comp_apply]
    rw [blockWord_31 k p _ (by omega)]
  · simp only [if_neg h, Function.comp_apply]
    rw [blockWord_31 (6 + k % 2) (k / 2) _ (by omega),
      hc _ ((mem_copies _).2 ⟨k, hk, u / 64, by omega, e, he, rfl⟩)]

theorem t1Coef_eq (pk mu : List Octet) (hpk : pk.length = 1952) (z : ℕ → W)
    (hp : ∀ a ∈ pubAt, z (wordAt a) = pubWord (rowOf pk mu) a) (k : Fin 6) (u : Fin 256) :
    (t1Coef z k u : ℤ) = (pkDecode pk).2 k u := by
  have hk := k.isLt
  have hu := u.isLt
  rw [t1_bits pk hpk]
  congr 1
  unfold t1Coef planes
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  rw [hp _ (t1At_mem _ _ _ hk (by omega) he), pub_t1 _ _ _ _ hk (by omega) he,
    row_t1 pk mu _ _ _ _ hk (by omega) he (by omega), Nat.div_add_mod]

theorem muIn_eq (pk mu : List Octet) (hmu : mu.length = 64) (z : ℕ → W)
    (hp : ∀ a ∈ pubAt, z (wordAt a) = pubWord (rowOf pk mu) a) : muIn (z ∘ sigWord) = mu := by
  rw [muIn, wbytes]
  conv_rhs => rw [← mu_bytes mu hmu]
  refine Shake.lanesBytes_congr fun i hi => ?_
  rw [Function.comp_apply, mu_word _ z hp i hi, row_mu]

end Aggregate.Circuit.Unregistered.Wide

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Unregistered.Wide

theorem wide_sound_of (hb : BlockSound) (hs : SigSound) : WideSound := by
  intro pk mu z hpk hmu hz ⟨hp, hc⟩
  obtain ⟨hblocks, hsig⟩ := (full_iff z).1 hz
  refine ⟨fun k hk p hp5 => ?_, t1Coef_eq pk mu hpk z hp, hs _ hsig, muIn_eq pk mu hmu z hp⟩
  obtain ⟨h30, hpoly⟩ := blockOf_spec k p hk hp5
  have hn := names _ z hp _ h30
  rw [hpoly] at hn
  obtain ⟨n, hn24, hr⟩ := hb _ k p hn (hblocks _ h30)
  refine ⟨n, hn24, ?_⟩
  rw [rho_block pk mu hpk z hp _ h30] at hr
  rw [List.map_congr_left fun u hu => aCoef_eq z hc k p u hk (List.mem_range.1 hu)]
  exact hr

end Aggregate.Circuit.Unregistered
