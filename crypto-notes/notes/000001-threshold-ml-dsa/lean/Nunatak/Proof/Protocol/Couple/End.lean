import Nunatak.Proof.Protocol.Couple.StepBase
/-! # Ending a session

A party that ends its session drops and frees every nonce on which it serves an attempt as a signer. The ideal parties
and the simulator do this on their own copies of the marks, so the relation holds after it. This is the step that every
abort of an honest signer ends with. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable {M : EtaMac}

section Marks
variable (n : NonceRec) (p : Party)
@[simp] theorem NonceRec.endBy_roles : (n.endBy p).roles = n.roles := rfl
@[simp] theorem NonceRec.endBy_X : (n.endBy p).X = n.X := rfl
@[simp] theorem NonceRec.endBy_g : (n.endBy p).g = n.g := rfl
theorem NonceRec.endBy_live (i : Signer) : (n.endBy p).live i = if n.roles (roleOf i) = p then none else n.live i := rfl
theorem NonceRec.endBy_spent (i : Signer) :
    (n.endBy p).spent i = if n.roles (roleOf i) = p ∧ n.live i ≠ none then true else n.spent i := rfl
end Marks

theorem NonceRec.endBy_spent_mono {n : NonceRec} {p : Party} {i : Signer} (h : n.spent i = true) :
    (n.endBy p).spent i = true := by
  rw [NonceRec.endBy_spent]; split_ifs <;> simp [h]

/-- An attempt that a signer serves after the end, it served before, and its party did not end its session. -/
theorem NonceRec.endBy_live_some {n : NonceRec} {p : Party} {i : Signer} {j : ℕ} (h : (n.endBy p).live i = some j) :
    n.live i = some j ∧ n.roles (roleOf i) ≠ p := by
  rw [NonceRec.endBy_live] at h
  split_ifs at h with hp
  exact ⟨h, hp⟩

theorem NonceRec.endBy_spent_of_ne {n : NonceRec} {p : Party} {i : Signer} (hp : n.roles (roleOf i) ≠ p) :
    (n.endBy p).spent i = n.spent i := by
  rw [NonceRec.endBy_spent, if_neg fun e => hp e.1]

theorem State.endSession_nonces (st : State M) (p : Party) (k : ℕ) :
    (st.endSession p).nonces[k]? = (st.nonces[k]?).map (·.endBy p) := List.getElem?_map ..

theorem State.endSession_nonce {st : State M} {p : Party} {k : ℕ} {n' : NonceRec}
    (h : (st.endSession p).nonces[k]? = some n') : ∃ n, st.nonces[k]? = some n ∧ n' = n.endBy p := by
  rw [State.endSession_nonces, Option.map_eq_some_iff] at h
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨n, hn, rfl⟩

theorem State.endSession_find (st : State M) (p : Party) (j : ℕ) :
    (st.endSession p).find j = (st.find j).map fun tn => (tn.1, tn.2.endBy p) := by
  unfold State.find
  have ha : (st.endSession p).attempts = st.attempts := rfl
  rw [ha]
  cases st.attempts[j]? with
  | none => rfl
  | some t => simp [State.endSession_nonces, Option.map_map, Function.comp_def]

section Rel
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem NonceRel.endBy {nL nS : NonceRec} {nO : Nunatak.NonceRec} (hn : NonceRel c nL nS nO) (p : Party) :
    NonceRel c (nL.endBy p) (nS.endBy p) nO := by
  refine ⟨hn.roles, hn.g, hn.gX, ?_, ?_, hn.J, hn.X, hn.XS, fun e => ?_⟩
  · funext i; simp only [NonceRec.endBy_live, hn.roles, hn.live]
  · funext i; simp only [NonceRec.endBy_spent, hn.roles, hn.live, hn.spent]
  · have := hn.ospent e
    show (if AtThree c nL.roles then (nL.endBy p).spent 0 = true else (nL.endBy p).spent 1 = true)
    split_ifs at this ⊢ <;> exact NonceRec.endBy_spent_mono this

/-- **Ending a session keeps the relation.** -/
theorem Inv.endSession {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) (p : Party) :
    Inv H E c a s piece (u.1.endSession p, u.2) (({ v.1.1 with st := v.1.1.st.endSession p }, v.1.2), v.2) := by
  refine { h with
    lenN := by simp [State.endSession, h.lenN]
    lenNO := by simp [State.endSession, h.lenNO]
    nonce := ?_
    att := ?_
    started := ?_
    startedIff := ?_
    last2 := ?_
    last1 := ?_
    last0 := ?_
    pending := ?_
    pendingO := ?_
    spentLive := ?_
    opening3 := ?_
    opening4 := ?_
    liveLt := ?_
    liveOn := ?_ }
  all_goals dsimp only
  · intro k n1 n2 n3 a1 a2 a3
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a1
    obtain ⟨m, hm, rfl⟩ := State.endSession_nonce a2
    exact (h.nonce k n m n3 hn hm a3).endBy c p
  · intro j tL tS a1 a2
    obtain ⟨nL, b1, hr⟩ := h.att j tL tS a1 a2
    exact ⟨nL.endBy p, by rw [State.endSession_nonces, b1]; rfl,
      hr.renonce H E c a s piece rfl rfl rfl NonceRec.endBy_spent_mono⟩
  · intro j k w p' hs
    obtain ⟨tL, nL, oa, a1, a2, a3, a4, a5, a6⟩ := h.started j k w p' hs
    exact ⟨tL, nL.endBy p, oa, a1, by rw [State.endSession_nonces, a2]; rfl, a3, a4.renonce H E c a s rfl rfl, a5, a6⟩
  · intro j tL n1 a1 a2
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a2
    rw [started_renonce c (n' := n.endBy p) (n := n) rfl]
    exact h.startedIff j tL n a1 hn
  · intro k n1 n3 j a1 a3 hc hl
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a1
    exact h.last2 k n n3 j hn a3 hc (NonceRec.endBy_live_some hl).1
  · intro k n1 n3 j a1 a3 hc hl
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a1
    exact h.last1 k n n3 j hn a3 hc (NonceRec.endBy_live_some hl).1
  · intro k n1 n3 j tL a1 a3 hc hl ht hs2
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a1
    exact h.last0 k n n3 j tL hn a3 hc (NonceRec.endBy_live_some hl).1 ht hs2
  · intro k n1 j tL a1 hc ht htk hs1 hm
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a1
    rcases h.pending k n j tL hn hc ht htk hs1 hm with hl | ⟨hsp, hl⟩
    · by_cases hp : n.roles (roleOf 0) = p
      · right
        refine ⟨?_, by rw [NonceRec.endBy_live, if_pos hp]⟩
        rw [NonceRec.endBy_spent, if_pos ⟨hp, by rw [hl]; simp⟩]
      · left; rw [NonceRec.endBy_live, if_neg hp, hl]
    · right
      refine ⟨NonceRec.endBy_spent_mono hsp, ?_⟩
      rw [NonceRec.endBy_live]; split_ifs <;> [rfl; exact hl]
  · intro k n1 n3 j tL a1 a3 hc hat ht htk hs1 hm
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a1
    exact h.pendingO k n n3 j tL hn a3 hc hat ht htk hs1 hm
  · intro k n1 j tL a1 hc hsp hl ht
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a1
    obtain ⟨hl', hp⟩ := NonceRec.endBy_live_some hl
    rw [NonceRec.endBy_spent_of_ne hp] at hsp
    exact h.spentLive k n j tL hn hc hsp hl' ht
  · intro j tL n1 a1 a2 hat hs3
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a2
    exact h.opening3 j tL n a1 hn hat hs3
  · intro j tL n1 o a1 a2 hat hs4
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a2
    exact h.opening4 j tL n o a1 hn hat hs4
  · intro k n1 i j a1 hl
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a1
    exact h.liveLt k n i j hn (NonceRec.endBy_live_some hl).1
  · intro k n1 i j a1 hl
    obtain ⟨n, hn, rfl⟩ := State.endSession_nonce a1
    exact h.liveOn k n i j hn (NonceRec.endBy_live_some hl).1

/-- **An abort keeps the relation.** -/
theorem Inv.abort {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) (roles : Roles) (i : Signer) :
    Inv H E c a s piece (u.1.abort c roles i, u.2) (({ v.1.1 with st := v.1.1.st.abort c roles i }, v.1.2), v.2) := by
  unfold State.abort
  split
  · exact h
  · exact h.endSession H E c a s piece _
end Rel
end Nunatak.Protocol
