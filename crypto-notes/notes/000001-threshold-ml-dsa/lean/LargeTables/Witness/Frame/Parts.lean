import LargeTables.Statement.Sampled
import LargeTables.Proof.Rings.Four
import LargeTables.Proof.Rings.Residues
import LargeTables.Proof.Signer.Sampled.Chains
import MoulinTables.Proof.Honest.Point

/-! # The map y ↦ 2^47 y, the field K, the chains and the profile of each row of the specification -/
noncomputable section
namespace LargeTables.Witness
open Common Common.KeyOnly Finset Function Classical LargeTables.Proof LargeTables.Proof.Lanes SeedEngine
open MoulinTables (Name Row Short ChainsFit)

theorem h1763 : 16 ≤ 63 := by norm_num
theorem up_kill (y : GR 63) (h : red h1763 y = 0) : (2 : GR 63) ^ 47 * y = 0 := by
  have c : (2 : GR 63) ^ 47 * y = ((2 : ZMod (2 ^ (63 + 1))) ^ 47) • y := by
    rw [Algebra.smul_def, map_pow]; congr 2
  rw [c]
  refine (basis 63).ext_elem fun k => ?_
  have := repr_red h1763 y k
  rw [h, map_zero, Finsupp.zero_apply, cut_eq] at this
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).1 this.symm
  rw [map_smul, map_zero, Finsupp.zero_apply, Finsupp.smul_apply, smul_eq_mul, ← ZMod.natCast_zmod_val ((basis 63).repr y k), ht]
  have z : ((2 ^ (63 + 1) : ℕ) : ZMod (2 ^ (63 + 1))) = 0 := ZMod.natCast_self _
  push_cast at z ⊢
  linear_combination (t : ZMod (2 ^ (63 + 1))) * z
def raise (y : GR 16) : GR 63 := surjInv (red_onto h1763) y
theorem red_raise (y : GR 16) : red h1763 (raise y) = y := surjInv_eq _ y
theorem up_same {a b : GR 63} (h : red h1763 a = red h1763 b) : (2 : GR 63) ^ 47 * a = 2 ^ 47 * b := by
  have := up_kill (a - b) (by rw [map_sub, h, sub_self]); linear_combination this
def upHom : GR 16 →+ GR 63 := AddMonoidHom.mk' (fun y => 2 ^ 47 * raise y) fun a b => by
  rw [← mul_add]; exact up_same (by rw [map_add, red_raise, red_raise, red_raise])
theorem up_el (a) (y : GR 16) : upHom (el 16 a * y) = el 63 a * upHom y := by
  show 2 ^ 47 * raise _ = _ * (2 ^ 47 * raise y)
  rw [mul_left_comm]; exact up_same (by rw [map_mul, red_raise, red_raise, red_el])
theorem up_out (y : GR 16) (b : Fin 4) : Lanes.out 63 (upHom y) b = 2 ^ 47 * ((Lanes.out 16 y b).val : ZMod (2 ^ (63 + 1))) := by
  have c : upHom y = ((2 : ZMod (2 ^ (63 + 1))) ^ 47) • raise y := by
    show (2 : GR 63) ^ 47 * raise y = _
    rw [Algebra.smul_def, map_pow]; congr 2
  have e := out_red h1763 (raise y) b
  rw [red_raise] at e
  rw [c, map_smul, Pi.smul_apply, smul_eq_mul, e, ZMod.val_natCast]
  generalize Lanes.out 63 (raise y) b = v
  conv_lhs => rw [← ZMod.natCast_zmod_val v, ← Nat.div_add_mod v.val (2 ^ (16 + 1))]
  have z : ((2 ^ (63 + 1) : ℕ) : ZMod (2 ^ (63 + 1))) = 0 := ZMod.natCast_self _
  push_cast at z ⊢
  linear_combination ((v.val / 131072 : ℕ) : ZMod (2 ^ (63 + 1))) * z

abbrev K := GaloisField 2 256
instance : Fintype K := Fintype.ofFinite _
theorem cardK : Fintype.card K = 2 ^ 256 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 256 (by norm_num)
theorem field_of {H σ : Type} (k : Kind H σ) (hN : k.N = 2) (hp : k.p = 2) (hl : k.ℓ = 256) : Nonempty (k.Λ ≃+* K) := by
  have two : ((k.p : ℕ) : k.Λ) = 0 := by
    rw [hp, ← map_natCast (algebraMap (ZMod k.N) k.Λ), ← hN, ZMod.natCast_self, map_zero]
  have f : IsField k.Λ := ⟨exists_pair_ne _, mul_comm, fun {a} ha => (by_contra fun n => ha (by simpa [two] using (k.small a).1 n) : IsUnit a).exists_right_inv⟩
  have c : Fintype.card k.Λ = Fintype.card K := by
    rw [cardK, Fintype.card_congr k.coords.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, hl, ZMod.card, hN]
  letI := f.toField
  exact ⟨FiniteField.ringEquivOfCardEq c⟩
/-- The check ring for bits is the field with 2^256 elements. -/
theorem exists_toK {M κ : ℕ} (h : M + κ ≤ 256) : Nonempty ((galoisKind h 0).Λ ≃+* K) := field_of _ rfl (galoisKind_spec h 0).2.1 (galoisKind_spec h 0).2.2.2
theorem exists_seed : Nonempty (K ≃ Rho) := ⟨Fintype.equivOfCardEq (by
  rw [cardK, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact pow_mul 2 8 32)⟩

/-- A row: holders, corrupt holders, signers, both panels, the digits of Commit, slots, and the slots of a bundle. -/
structure Size where (N f T T₁ T₂ r κ κz : ℕ)
/-- The five rows of section 1 of specs/frazil-large.md. -/
def rows : List Size := [⟨7, 2, 5, 4, 5, 12, 2, 2⟩, ⟨13, 4, 9, 7, 9, 12, 3, 2⟩, ⟨25, 8, 17, 13, 19, 12, 5, 4⟩, ⟨50, 16, 34, 25, 36, 13, 9, 8⟩,
  ⟨100, 33, 67, 50, 68, 13, 17, 16⟩]
/-- The sets of a batch of 576 items, and the wires of the key. -/
def Size.sets (z : Size) : ℕ := (576 + 4 * z.κ - 1) / (4 * z.κ)
def Size.keys (z : Size) : ℕ := (2816 + 4 * z.κ - 1) / (4 * z.κ)
/-- What the instance reads of a row. -/
structure Size.Ok (z : Size) : Prop where
  holders : 2 * (z.f + z.κ - 1) + 1 ≤ z.N ∧ z.N ≤ 100 ∧ z.N + z.f < 2 * z.T ∧ 2 * z.f + 1 ≤ z.T ∧ 1 ≤ z.f ∧ z.T ≤ z.N
  panels : z.f + z.κ ≤ z.T ∧ z.f + z.κ ≤ z.T₁ ∧ z.f + z.κ ≤ z.T₂ ∧ z.T₁ ≤ z.N ∧ z.T₂ ≤ z.N
  slots : 2 ≤ z.κ ∧ z.κ ≤ 17 ∧ z.κz ≤ z.κ ∧ z.κz ∣ 256
  room : 576 ≤ z.sets * (z.κ * 4) ∧ 2816 ≤ z.keys * (z.κ * 4) ∧ z.sets ≤ 128 ∧ z.keys ≤ 512
  digits : MoulinTables.digitError z.r z.T₂ ≤ 40000
theorem rows_ok : ∀ z ∈ rows, z.Ok := by
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

variable {z : Size} (ok : z.Ok)
include ok
theorem fits : z.N + z.κ ≤ 256 := by have := ok.holders; have := ok.slots; omega
theorem fitsQ : z.N + z.κ < Common.q := (fits ok).trans_lt (by norm_num [Common.q])
theorem holders_pos : 0 < z.N := by have := ok.holders; omega
theorem exists_chains : ∃ d : Chains, ChainsFit d ∧ MoulinCores.Picked (2 ^ 17 * √((Row.three.smooth₁ + 32 * 1183 ^ 2) / (z.T₁ - z.f : ℕ))) d.first ∧
    MoulinCores.Picked (2 ^ 17 * √((Row.three.smooth₂ + 1200 ^ 2) / (z.T₂ - z.f : ℕ))) d.second := by
  have := ok.holders; have := ok.panels; have := ok.slots
  exact Signer.chainsExist _ _ (by omega) (by omega) (by omega) (by omega)
/-- The chains by the rule of proofs/serac-keys.md, for the least numbers of honest members of the panels. -/
def chains : Chains := (exists_chains ok).choose
theorem chains_fit : ChainsFit (chains ok) := (exists_chains ok).choose_spec.1
/-- The arc of n holders from the holder a on. -/
def arc (n a : ℕ) : Finset (Fin z.N) := haveI : NeZero z.N := ⟨(holders_pos ok).ne'⟩
  (univ.filter fun j : Fin z.N => j.val < n).map (Equiv.addRight (Fin.ofNat z.N a)).toEmbedding
theorem card_arc {n : ℕ} (h : n ≤ z.N) (a : ℕ) : #(arc ok n a) = n := by
  rw [arc, card_map, Fin.card_filter_val_lt, min_eq_right h]
/-- The profile of the row, with panels on arcs, Moulin's ranking and a coin of 256 bits. -/
@[reducible] def large (chain : Bool) : Profile where
  N := z.N
  f := z.f
  T := z.T
  T₁ := z.T₁
  T₂ := z.T₂
  chain := chain
  wide a i := arc ok z.T₁ (a + i)
  narrow a i := arc ok z.T₂ (a + i)
  dev := devs (chains ok)
  rank := Moulin.ranked
  Toss := K
  toss := ⟨0⟩
theorem large_ok (chain : Bool) : (large ok chain).Ok := by
  obtain ⟨-, ⟨-, -, h₁, -⟩, -, -, h₂, -⟩ := (exists_chains ok).choose_spec
  have wide {V w : ℝ} {n : ℕ} (hn : 0 < n) (hV : 0 ≤ V) (h : 2 ^ 17 * √(V / n) ≤ w) : 0 ≤ w / 2 ^ 17 ∧ V ≤ n * (w / 2 ^ 17) ^ 2 := by
    have l : √(V / n) ≤ w / 2 ^ 17 := by rw [le_div_iff₀ (by positivity)]; linarith
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨(Real.sqrt_nonneg _).trans l, ?_⟩
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) l 2
    rwa [Real.sq_sqrt (by positivity), div_le_iff₀' n0] at this
  have hh := ok.holders; have hp := ok.panels; have hs := ok.slots
  have a := wide (n := z.T₁ - z.f) (by omega) (by simp only [Row.smooth₁]; positivity) h₁
  have b := wide (n := z.T₂ - z.f) (by omega) (by simp only [Row.smooth₂]; positivity) h₂
  exact ⟨hh.2.2.1, ⟨by show z.N ≤ 256; omega, by show z.f + 1 ≤ z.T₁; omega, by show z.f + 1 ≤ z.T₂; omega⟩,
    fun a => ⟨fun i => card_arc ok hp.2.2.2.1 _, fun i => card_arc ok hp.2.2.2.2 _⟩, ⟨a.1, b.1, a.2, b.2⟩, MoulinTables.Honest.ranked_injective⟩

end LargeTables.Witness
