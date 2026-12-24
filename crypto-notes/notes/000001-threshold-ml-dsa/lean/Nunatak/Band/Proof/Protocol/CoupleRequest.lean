import Nunatak.Band.Proof.Protocol.CoupleStep2
/-! # A request to the dealer is coupled

Both sides refuse a request until the other signer has taken a message, which settles the attempt. After that they test
the same string and compute the same `c~`. The true coarse cells of the other signer are those that the online game showed. On a
true pass it also showed the fine cells and the response, and the response less the parts of the two known pieces gives the
low bits. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

/-- The low bits read the side of `ψ` alone, and `ψ` is the sum of the three parts. -/
theorem low_rest (p : Piece → ModPair) (z : ModPair) :
    lowOf (((∑ K, p K).1, 0) - p 0 - p 2 + z) = lowOf (p 1 + z) := by
  have e : (((∑ K, p K).1, (0 : Vec 6 Fq)) - p 0 - p 2 + z).1 = (p 1 + z).1 := by
    simp only [Prod.fst_add, Prod.fst_sub, Fin.sum_univ_three]; abel
  unfold lowOf; rw [e]

section Request
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)

/-- What the words open in an attempt whose other signer has taken `msg`. -/
def openedAt (piece : Party → ModPair) (t : AttemptRec M) (msg : Bytes) (r : DealerRequest) : Opened :=
  if r.ct = (trueCh H E a s t msg).2.1 then .cells (trueTop H E a s piece t msg r.signer.rev)
    (if r.signer = 0 ∧ r.band = trueBand H E a s piece t msg ∧ TruePass H E a s piece t msg then
      some (trueFine H E a s piece t msg r.signer.rev, lowOf (trueSent H E a s piece t msg r.signer.rev)) else none)
  else .nothing

theorem dealer_eq (piece : Party → ModPair) {t : AttemptRec M} {msg : Bytes} {r : DealerRequest}
    (hc : c.At t.roles (roleOf r.signer)) (hω : r.omega = (t.own r.signer.rev).2) (hm : t.message r.signer.rev = some msg) :
    dealer (PW H E) c a s piece t r = pure (some (openedAt H E a s piece t msg r)) := by
  simp only [dealer, hm]
  rw [if_pos ⟨hc, hω⟩]
  rfl

variable (named : Party → ModPair)

/-- Off the hidden piece, the simulator's parts are the true ones. -/
theorem partAt_known {t t' : AttemptRec M} {o : Option Shown} (hr : ARel H E c a s (piecesOf s c named) t t' o)
    (ch : Fin 256 → ℤ) (K : Piece) (hK : K ≠ t.hidden c) :
    partAt a.2 named t' ch K = partAt a.2 (piecesOf s c named) t ch K := by
  obtain ⟨hX, hu⟩ := hr.offJ K hK
  simp only [partAt, hr.g, hX, hu, hr.roles, keyPieceAt_named c s named t.roles K hK]

/-- **A request to the dealer is coupled.** -/
theorem couple_request (r : DealerRequest) (u : State M × Extra M) (v : SimState M × Log)
    (hi : CInv H E c a s (piecesOf s c named) u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) (.inr (.request r)) u)
      (hostO H E c a s named (.inr (.request r)) v) := by
  rw [lazyHost_of H E c a s _ _ _ u fun _ ⟨_, _, _, h, _⟩ => by cases h]
  suffices h : ∃ o : Option Opened,
      partiesI (PW H E) c a s (piecesOf s c named) (.inr (.request r)) u.1 = pure (o, u.1) ∧
      (simulator (PW H E) c a (image a.2 s) named (.inr (.request r)) v.1).serve (onlineHost H E a s) v.2 =
        pure ((o, v.1), v.2) by
    obtain ⟨o, h1, h2⟩ := h
    rw [hostIX_of H E c a s _ _ u _ h1, hostO_of H E c a s named _ v _ h2]
    exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_book H E c a s named _ hi⟩
  rcases ht : u.1.attempts[r.attempt]? with _ | t
  · have ht' := sim_none H E c a s named hi ht
    exact ⟨none, by simp only [partiesI, ht], by simp only [simulator, ht']; rfl⟩
  obtain ⟨t', ht', hr⟩ := sim_some H E c a s named hi ht
  rcases hm : t.message r.signer.rev with _ | msg
  · have hm' : t'.message r.signer.rev = none := by rw [hr.message, hm]
    exact ⟨none, by simp only [partiesI, ht]; rw [if_neg fun h => h.2 hm], by simp only [simulator, ht', hm']; rfl⟩
  have hm' : t'.message r.signer.rev = some msg := by rw [hr.message, hm]
  by_cases hc : c.At t.roles (roleOf r.signer)
  swap
  · refine ⟨none, by simp only [partiesI, ht]; rw [if_neg fun h => hc h.1], ?_⟩
    simp only [simulator, ht', hm']
    split
    · rw [if_neg fun h => hc (by rw [← hr.roles]; exact h.1)]; rfl
    · rfl
  have hb : c.At t.roles (roleOf r.signer.rev.rev) := by rw [rev_rev]; exact hc
  have hset : Settled c t := settled_of hm (honest_rev hc) (Or.inl hb)
  obtain ⟨msg', ho, hS, hown, -⟩ := hr.settled hset
  obtain rfl : msg' = msg := by
    have := hS.hmsg _ (honest_rev hc); rw [hm] at this; exact (Option.some.inj this).symm
  by_cases hω : r.omega = (t.own r.signer.rev).2
  swap
  · refine ⟨none, ?_, ?_⟩
    · simp only [partiesI, ht]
      rw [if_pos ⟨hc, by simp [hm]⟩]
      simp only [dealer]
      rw [if_neg fun h => hω h.2]; rfl
    · simp only [simulator, ht', hm', ho]
      rw [if_neg fun h => hω (by rw [← hown]; exact h.2)]; rfl
  refine ⟨some (openedAt H E a s (piecesOf s c named) t msg' r), ?_, ?_⟩
  · simp only [partiesI, ht]
    rw [if_pos ⟨hc, by simp [hm]⟩, dealer_eq H E c a s _ hc hω hm]; rfl
  have hkey : ∑ K, keyPieceAt (piecesOf s c named) t.roles K = (modq s.1, modq s.2) := sum_keyPieceAt_pieces c s named _
  have hx := shownT_eq H E a s (piecesOf s c named) t msg' c hS.g hkey
  have hsend : sender (t.hidden c) = some r.signer.rev := sender_bad hb
  rw [hsend] at hx
  simp only [simulator, ht', hm', ho]
  rw [if_pos ⟨by rw [hr.roles]; exact hc, by rw [hown]; exact hω⟩, hx]
  simp only [lift, digest_eq, challengeOf_eq, pw_pure_bind]
  refine congrArg (fun o : Opened => (pure ((some o, v.1), v.2) : (PW H E).Prog ((Option Opened × SimState M) × Log))) ?_
  refine if_congr Iff.rfl (congrArg (Opened.cells _) ?_) rfl
  by_cases hP : TruePass H E a s (piecesOf s c named) t msg'
  · refine if_ctx_congr (by simp only [hP, and_true]) (fun h => ?_) fun _ => rfl
    have h0 : r.signer = 0 := h.1
    have hJ : t.hidden c = 1 := by rw [hidden_of_at c hc, h0]; rfl
    have hmem : members (trueBand H E a s (piecesOf s c named) t msg') ≤ 190 := hP.1
    rw [if_pos hP, if_pos hmem, h0]
    simp only [Option.map_some, Option.getD_some]
    rw [partAt_known H E c a s named hr _ 0 (by rw [hJ]; decide), partAt_known H E c a s named hr _ 2 (by rw [hJ]; decide)]
    exact congrArg (fun l => some (_, l))
      (low_rest (fun K => partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg').2.2 K) (t.trueOffsets 1))
  · rw [if_neg hP, if_neg fun h : _ ∧ _ ∧ _ => hP h.2.2]
    simp only [Option.map_none, ite_self]
end Request
end Nunatak.Band.Protocol
