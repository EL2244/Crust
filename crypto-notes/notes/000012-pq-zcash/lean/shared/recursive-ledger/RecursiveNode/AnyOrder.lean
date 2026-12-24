import RecursiveNode.TruthSoundness
/-! Any order: valid rows at distinct unused places pass, however they are listed, and count down need. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {sg : W → W → Bool} {d : Nat} {kr msg : W}
theorem any_order (hd : d ≤ 6) : ∀ (s : List (Rb W)) (n l : U), (s.map (·.place (val o))).Nodup → s.length ≤ n.toNat →
    (∀ r ∈ s, r.shape = (2, 0, 0, d) ∧ sg (r.key (val o)) msg ∧ (r.under (val o) kr).2.ok ∧ l.toNat.testBit (r.place (val o)).toNat = false) →
    ∃ y, rows o sg d kr msg (s.map fun r => (true, r, msg)) n l = some y ∧ y.1.toNat + s.length = n.toNat
  | [], n, l, _, _, _ => ⟨(n, l), rfl, rfl⟩
  | r :: s, n, l, p, c, h => by
    have ⟨⟨a, b, u, q⟩, h⟩ := forall_mem_cons.1 h; have ⟨p1, p⟩ := nodup_cons.1 p
    have k : (r.place (val o)).toNat < 64 := Nat.lt_of_lt_of_le (place_lt (by omega) a).2 (Nat.pow_le_pow_right (n := 2) (by decide) hd)
    have e : 1 ≤ n := by rw [UInt64.le_iff_toNat_le]; simp at c ⊢; omega
    have f : (n - 1).toNat + 1 = n.toNat := by rw [UInt64.toNat_sub_of_le _ _ e]; simp at c ⊢; omega
    obtain ⟨y, g, j⟩ := any_order hd s (n - 1) (.ofNat (l.toNat ||| 2 ^ (r.place (val o)).toNat)) p (by simp at c; omega) fun x m => let ⟨a, b, u, q⟩ := h x m; ⟨a, b, u, by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.or_lt_two_pow l.toNat_lt (Nat.pow_lt_pow_right (by decide) k)), Nat.testBit_or, q, Nat.testBit_two_pow, Bool.false_or]
      exact decide_eq_false fun z => p1 (mem_map.2 ⟨x, m, (UInt64.toNat_inj.1 z).symm⟩)⟩
    exact ⟨y, (ite_eq_left (by simp [a, b, u, q, k, e])).trans g, by rw [length_cons]; omega⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.any_order
