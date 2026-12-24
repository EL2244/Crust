import Nunatak.Proof.Protocol.Facts
/-! # Signing keeps the pieces of each nonce

Each step of signing leaves the list of nonces with the same pieces in the same places. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Function Common
variable {M : EtaMac}

/-- The nonces of `st'` have the pieces of those of `st`, place by place. -/
def SamePieces (st st' : State M) : Prop := st'.nonces.map (·.X) = st.nonces.map (·.X)
theorem SamePieces.refl (st : State M) : SamePieces st st := rfl
theorem samePieces_put {st : State M} {j : ℕ} {t : AttemptRec M} {n : NonceRec} (h : st.find j = some (t, n))
    (t' : AttemptRec M) (n' : NonceRec) (more : Log) (hk : t'.nonce = t.nonce) (hx : n'.X = n.X) :
    SamePieces st (st.put j t' n' more) := by
  have hn : st.nonces[t.nonce]? = some n := by
    unfold State.find at h
    obtain ⟨t₀, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n₀, e, h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact e
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.1 hn
  unfold SamePieces State.put
  rw [List.map_set, hk, hx, ← e]
  have : st.nonces[t.nonce].X = (st.nonces.map (·.X))[t.nonce]'(by simpa using hlt) := by simp
  rw [this, List.set_getElem_self]
theorem SamePieces.endSession {st st' : State M} (h : SamePieces st st') (p : Party) : SamePieces st (st'.endSession p) := by
  unfold SamePieces State.endSession at *
  rw [List.map_map, ← h]
  rfl
theorem SamePieces.abort {st st' : State M} (h : SamePieces st st') (c : Corruption) (roles : Roles) (i : Signer) :
    SamePieces st (st'.abort c roles i) := by
  unfold State.abort; split
  · exact h
  · exact h.endSession _

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession SamePieces in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem parties_samePieces (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (x : Ask M)
    (hx : ∀ b X, x ≠ .nonce b X) (st : State M) : Leaves (fun r => SamePieces st r.2) (parties W c a s piece (.inr x) st) := by
  have more (b t g) : SamePieces st ⟨b, st.nonces, t, g⟩ := by unfold SamePieces; rfl
  cases x
  case nonce b X => exact absurd rfl (hx b X)
  all_goals
    simp only [parties]
    repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (SamePieces.refl _)
      | exact leaves_pure (samePieces_put (by assumption) _ _ _ (by rfl) (by rfl))
      | exact leaves_pure (more _ _ _)
      | exact SamePieces.refl _
      | exact samePieces_put (by assumption) _ _ _ (by rfl) (by rfl)
      | exact leaves_pure (SamePieces.abort (SamePieces.refl _) _ _ _)
      | exact leaves_pure (SamePieces.abort (samePieces_put (by assumption) _ _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (SamePieces.endSession (SamePieces.refl _) _))
end Nunatak.Protocol
