import QuantumJoin.KeyLedgerSystem
/-! Clause 6 in bits, and elements of a finite type as bit strings. -/
open Classical
set_option autoImplicit false
noncomputable section
namespace LedgerJoin.KeyRoute
open FlatLedger.Par FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout
def code [CmWidth] (Z : Side) : Sw (par Z) ↪ ℕ := (nonempty_embedding_nat _).some
/-- The key clause with L bits of ce; the mask is H on (ke, nu; 2 + block; st). -/
def keyCall [CmWidth] (Z : Side) (L : ℕ) : KeyCall (par Z) where
  Ce := Bv L
  tg y ν := Z.H (stIn y ν)
  pad y ν i := ex (Z.H (str 1088 (FlatLedger.Gate.OneCallLayout.blk (ex y) (ex ν) (2 + i / 512) 22))) (i % 512)
  cx a b := a + b
  cx_cancel := a2
  fits _ s := (∀ y ∈ s.2, y.2.1.2.1 < 2 ^ 256 ∧ y.2.1.2.2.1 < 2 ^ 8) ∧ code Z s < 2 ^ L
  rng _ _ h _ hi := h.1 _ (List.mem_map_of_mem (List.mem_range.mpr hi))
  enc s := res L (FlatLedger.Gate.bits (code Z s))
  enc_inj _ s s' h h' e := (code Z).injective (by
    rw [← Nat.mod_eq_of_lt h.2, ← Nat.mod_eq_of_lt h'.2, ← ag_bits]; exact fun i hi => congrFun e ⟨i, hi⟩)
irreducible_def wid (A : Type) [Fintype A] : ℕ := Nat.clog 2 (Fintype.card A)
/-- The index of a, in binary. -/
def bin {A} [Fintype A] (a : A) : Str (wid A) := ⟨str (wid A) (FlatLedger.Gate.bits (Fintype.equivFin A a)), by rw [str_len]; omega⟩
theorem bin_inj {A} [Fintype A] : Function.Injective (bin (A := A)) := fun a b e => by
  have k : ∀ a, (Fintype.equivFin A a).1 < 2 ^ wid A := fun a => by
    rw [wid_def]; exact (Fintype.equivFin A a).2.trans_le (Nat.le_pow_clog one_lt_two _)
  have := (ag_bits _ _ _).1 (str_inj.1 (congrArg Subtype.val e))
  rw [Nat.mod_eq_of_lt (k a), Nat.mod_eq_of_lt (k b)] at this
  exact (Fintype.equivFin A).injective (Fin.ext this)
end LedgerJoin.KeyRoute
