import Nunatak.Band.Proof.Protocol.CoupleRun
/-! # The coupling of the steps that touch no attempt or an absent one -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

section Base
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)

theorem serve_lookup {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {σ : Type}
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (T : Table) (y : Point) (log : σ) :
    (lookup T y : Prog Q R (Offsets × Table)).serve h log = (fun r => (r, log)) <$> (lookup T y : Prog Q' R' _) := by
  simp only [lookup]
  split
  · rfl
  · rfl

/-- The ideal parties' law, from their program. -/
theorem hostIX_of (piece : Party → ModPair) (x : Ask M) (u : State M × Extra M)
    (q : (PW H E).Prog (Two (PW H E).R Ask.Reply (.inr x) × State M))
    (hq : partiesI (PW H E) c a s piece (.inr x) u.1 = q) :
    hostIX H E c a s piece (.inr x) u =
      law ((fun r : Two (PW H E).R Ask.Reply (.inr x) × State M => (r.1, r.2, book c x u.1 u.2)) <$> q) := by
  unfold hostIX
  exact congrArg (fun q : (PW H E).Prog (Two (PW H E).R Ask.Reply (.inr x) × State M) =>
    law ((fun r : Two (PW H E).R Ask.Reply (.inr x) × State M => (r.1, r.2, book c x u.1 u.2)) <$> q)) hq

/-- The simulator's law above the online game, from its program. -/
theorem hostO_of (x : Ask M) (v : SimState M × Log)
    (q : (PW H E).Prog ((Two (PW H E).R Ask.Reply (.inr x) × SimState M) × Log))
    (hq : (simulator (PW H E) c a (image a.2 s) named (.inr x) v.1).serve (onlineHost H E a s) v.2 = q) :
    hostO H E c a s named (.inr x) v =
      law ((fun r : (Two (PW H E).R Ask.Reply (.inr x) × SimState M) × Log => (r.1.1, r.1.2, r.2)) <$> q) := by
  unfold hostO
  exact congrArg (fun q : (PW H E).Prog ((Two (PW H E).R Ask.Reply (.inr x) × SimState M) × Log) =>
    law ((fun r : (Two (PW H E).R Ask.Reply (.inr x) × SimState M) × Log => (r.1.1, r.1.2, r.2)) <$> q)) hq

/-- Two maps of one draw are coupled along any relation that holds between the two images of each value. -/
theorem coupled_law_maps {α β1 β2 γ1 γ2 : Type} {Rel : γ1 → γ2 → Prop} (L1 L2 : LowerBounds.Exact.Plain α) (hL : L1 = L2)
    (f1 : α → β1) (g1 : β1 → γ1) (f2 : α → β2) (g2 : β2 → γ2) (hR : ∀ a, Rel (g1 (f1 a)) (g2 (f2 a))) :
    Coupled Rel 1 0 (law (g1 <$> (f1 <$> L1))) (law (g2 <$> (f2 <$> L2))) := by
  subst hL
  rw [LowerBounds.Exact.law_map, LowerBounds.Exact.law_map, LowerBounds.Exact.law_map, LowerBounds.Exact.law_map, PMF.map_comp,
    PMF.map_comp]
  exact Coupled.map ((Coupled.refl _).mono (fun r r' e => by subst e; exact hR r) le_rfl le_rfl)

/-- **A question to `G` is coupled.** -/
theorem couple_offsets (piece : Party → ModPair) (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M)) (y : Point)
    (u : State M × Extra M) (v : SimState M × Log) (hi : CInv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s piece r.2 r'.2) 1 0
      (lazyHost H E c a s piece K (.inr (.offsets y)) u) (hostO H E c a s named (.inr (.offsets y)) v) := by
  have hl : lazyHost H E c a s piece K (.inr (.offsets y)) u = hostIX H E c a s piece (.inr (.offsets y)) u := by
    simp [lazyHost, touched]
  rw [hl, hostIX_of H E c a s piece _ u ((fun r : Offsets × Table => (r.1, { u.1 with table := r.2 })) <$>
      (lookup u.1.table y : (PW H E).Prog (Offsets × Table))) rfl, hostO_of H E c a s named _ v
    ((fun r : Offsets × Table => ((r.1, { v.1 with st := { v.1.st with table := r.2 } }), v.2)) <$>
      (lookup v.1.st.table y : (PW H E).Prog (Offsets × Table))) (by
        show ((lookup v.1.st.table y >>= fun r => pure (r.1, { v.1 with st := { v.1.st with table := r.2 } }))).serve _ _ = _
        rw [serve_seq, serve_lookup, LowerBounds.Exact.prog_bind_map]
        rfl)]
  exact coupled_law_maps _ _ (by rw [hi.table]) _ _ _ _ fun r =>
    ⟨rfl, hi.log, rfl, hi.len, fun j t t' ht ht' => hi.rel j t t' ht ht', hi.past⟩
end Base
end Nunatak.Band.Protocol
