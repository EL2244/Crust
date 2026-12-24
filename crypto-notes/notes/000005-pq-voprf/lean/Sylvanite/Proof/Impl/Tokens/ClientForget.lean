import Sylvanite.Proof.Impl.Tokens.ClientMore
/-! Forgetting empties the wallet. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

theorem Rel.emptied {c o o' old new} (h : Rel c o o') (p : o'.pos = .forgetSwap) (ha : o.act = .Swap 2#u8 old new) :
    ∃ w, record.read_wallet new.deref = .ok (some w) ∧ w.held.val = [] := by
  obtain ⟨x, a, hx⟩ := h.swapW ha
  have g := h.more
  rw [p] at g
  obtain ⟨_, u, -, b⟩ := g
  obtain ⟨-, rfl⟩ := Action.swapW.inj (a.symm.trans b)
  have hv : (u.elim 0 fun w => min (w.version + 1) top) ≤ top := by cases u <;> simp
  obtain ⟨r, e1, q1⟩ := ok_of (c_read_wallet new.deref)
  rw [deref_val', ← vV_eq, hx, decWallet, Wallet.bytes,
    Rec.readWallet_enc ⟨by simp only [top] at hv ⊢; omega, by simp, by simp⟩] at q1
  obtain ⟨w, rfl, q2⟩ := Option.map_eq_some_iff.1 q1
  exact ⟨w, e1, List.map_eq_nil_iff.1 (congrArg Wallet.held q2)⟩

end Sylvanite.Impl.Tok.Cl
