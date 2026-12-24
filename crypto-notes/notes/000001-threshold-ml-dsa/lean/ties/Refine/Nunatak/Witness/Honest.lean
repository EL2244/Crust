import Refine.Nunatak.Proof.Agrees
import Nunatak.Proof.Completes
/-! # The five steps on bytes, for an attempt that an honest dealer prepared -/
noncomputable section
namespace Refine.Nunatak.Witness
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open Finset hiding image

/-- The records are as the preparation makes them with no corrupt party: the rounding, the masked high bits and true tags. -/
structure Dealt (K : Keys) (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) : Prop where
  g : n.g = gOf n.X
  masked : r.maskedW1 = highBitsOf K.a.2 n.X r.P + r.eta 0 + r.eta 1
  tags : ∀ i, r.tag i = attemptTags (r.batch.key i).1 (r.key i)
    (xi (n.X (pieceOf i)), xi' K.a.2 n.g (pieceOf i) (n.X (pieceOf i)) (r.P (pieceOf i))) (r.eta i)
  keys : ∀ i, r.batch.keyTag i = keyTags (r.batch.key i) (keyPieceAt K.piece n.roles (pieceOf i))
/-- The key is short and its pieces add up to it. -/
def Shared (K : Keys) : Prop := size K.s.1 ≤ 4 ∧ size K.s.2 ≤ 4 ∧ ∑ p, K.piece p = (modq K.s.1, modq K.s.2)
/-- The true values of the attempt pass both tests on msg and give σ, and the challenge has its 49 coefficients. -/
def Passing (K : Keys) (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) (msg : Bytes) (σ : Sig) : Prop :=
  (∃ J, PassesBoth .specified H K.a K.s K.piece n.roles J n.X r.P msg σ) ∧
    Whole (cOf H (muOf K.a K.t msg) (highBitsOf K.a.2 n.X r.P))

variable {K : Keys} {r r' : Protocol.AttemptRec etaMac} {n n' : Protocol.NonceRec} (L : Link) (log msg : Bytes) {σ : Sig}
/-- The challenge of the attempt on msg. -/
abbrev trueCh (K : Keys) (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) (msg : Bytes) : Challenge :=
  challengeAt (muOf K.a K.t msg) (highBitsOf K.a.2 n.X r.P)
theorem Dealt.eta (D : Dealt K r n) (i : Signer) : (r.tag i).2.2 = etaMac.tag (r.key i).2.2 (r.eta i) := by
  rw [D.tags]; rfl
theorem Dealt.prover (D : Dealt K r n) (c) (i : Signer) : proverTag r c i = expectedTag r c i ((K.at r n).v c (pieceOf i)) :=
  proverTag_eq r c i _ (r.eta i) _ (D.tags i) (D.keys i)
theorem Dealt.prover0 (D : Dealt K r n) (c) : proverTag r c 0 = expectedTag r c 0 ((K.at r n).v c 0) := by
  simpa only [show pieceOf 0 = 0 by decide] using D.prover c 0
theorem Dealt.prover1 (D : Dealt K r n) (c) : proverTag r c 1 = expectedTag r c 1 ((K.at r n).v c 1) := by
  simpa only [show pieceOf 1 = 1 by decide] using D.prover c 1
def msg2 (K : Keys) (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) (msg : Bytes) : Msg2 etaMac :=
  (r.eta 1, (r.tag 1).2.2, topBits ((K.at r n).v (trueCh K r n msg).2.2 1).2)
def msg3 (K : Keys) (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) (msg : Bytes) : Msg3 :=
  ((K.at r n).v (trueCh K r n msg).2.2 0, proverTag r (trueCh K r n msg).2.2 0)
def msg4 (K : Keys) (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) (msg : Bytes) : Msg4 :=
  let v := (K.at r n).v (trueCh K r n msg).2.2
  (lowBits7 (v 1).2, (v 1).1, proverTag r (trueCh K r n msg).2.2 1, dither (n.X 1), maskOf (r.P 1))

theorem honest2 (D : Dealt K r n) : step2 (K.at r n) L log msg (step1 (K.at r n) L log) =
    .ok (trueCh K r n msg, L.seal "2" (log ++ step1 (K.at r n) L log) (body2 (msg2 K r n msg))) := by
  have w : r.maskedW1 - r.eta 0 - r.eta 1 = highBitsOf K.a.2 n.X r.P := by rw [D.masked]; abel
  unfold step2
  rw [if_neg (by simp [step1]), if_neg (not_not.2 (show L.Sealed "1" log (step1 (K.at r n) L log) from sealed_seal _ _ _ _))]
  simp only [step1, reads.one, ne_eq, D.eta 0, not_true, if_false, w]
  rfl
/-- What the tests on true values give. -/
theorem passing_facts (D : Dealt K r n) (S : Shared K) (P : Passing K r n msg σ) :
    let ch := trueCh K r n msg
    let v := (K.at r n).v ch.2.2
    let sum := v 0 + v 1 + v 2
    EarlyRule.specified.opens K.t ch.2.2 ch.1 ((v 0).2 + (v 2).2) (topBits (v 1).2) ∧ Passes K.t ch.2.2 (ch.1, sum.2, sum.1) ∧
      Exact8 n.g sum.1 (ditherSum fun J => dither (n.X J)) ∧ Whole ch.2.2 ∧ LeadsBack K.a.2 K.t ch σ ∧ Accepts K.a K.t msg σ ∧
      assemble K.a.2 K.t n.g ch sum (fun J => dither (n.X J)) r.P (dither (n.X 1)) (maskOf (r.P 1)) = σ := by
  obtain ⟨⟨J, early, x, hx⟩, whole⟩ := P
  obtain ⟨h1, h2, hsum⟩ := S
  intro ch v sum
  have ho : settleOut H K.a.2 K.s J n.X r.P (muOf K.a K.t msg) = (x, some σ) := by
    rw [settle_fixed] at hx; exact Prog.ret.inj hx
  have acc : accepts world.hash 55 (.of K.a K.t) msg σ = pure True :=
    Gyre.Online.passOut_valid (s := K.s) ⟨h1, h2⟩ (passOut_of_settle ⟨h1, h2⟩ (congrArg Prod.snd ho))
  rw [accepts_eq, pure_inj] at acc
  have h2' := congrArg Prod.snd ho
  unfold settleOut at h2'
  dsimp only at h2'
  split_ifs at h2' with ok
  have hpo := passOut_of_settle ⟨h1, h2⟩ (congrArg Prod.snd ho)
  have F := facts (c := cOf H (muOf K.a K.t msg) (w1Of (commit K.a.2 n.X r.P))) (Gyre.Online.bounds _ ⟨h1, h2⟩ _) ok
  have c1 : ch.1 = w1Of (commit K.a.2 n.X r.P) := by simp only [ch, challengeAt, highBitsOf, commit]
  have c2 : ch.2.2 = cOf H (muOf K.a K.t msg) (w1Of (commit K.a.2 n.X r.P)) := by simp only [ch, challengeAt, highBitsOf, commit]
  have c3 : ch.2.1 = ctOf H (muOf K.a K.t msg) (w1Of (commit K.a.2 n.X r.P)) := by simp only [ch, challengeAt, highBitsOf, commit]
  have lead := passOut_hints ⟨h1, h2⟩ hpo
  rw [F.nonce] at lead
  have hv : v = fun J => responsePiece K.a.2 (gOf n.X) J (n.X J) (r.P J) ch.2.2 (keyPieceAt K.piece n.roles J) := by
    funext J; simp only [v, Setting.v, responseAt, D.g]
  have e : sum = (psiOf n.X ch.2.2 K.s, psi'Of (commit K.a.2 n.X r.P) ch.2.2 K.s) := by
    simp only [sum]
    rw [← Fin.sum_univ_three, hv]
    exact sum_responses K.a.2 n.X r.P _ _ K.s (by rw [sum_keyPieceAt, hsum])
  have m : maskOf (r.P 0) + maskOf (r.P 1) + maskOf (r.P 2) = maskSum r.P := by funext i; simp [maskSum, Fin.sum_univ_three]
  refine ⟨by rw [hv, c1, c2]; exact early, by rw [e, c1, c2]; exact ok, ?_, by rw [c2]; exact whole,
    by unfold LeadsBack; rw [c1, c2]; exact lead.symm, acc ▸ trivial, ?_⟩
  · rw [e, D.g, c2]
    exact fun i => ⟨centred (nonceOf n.X r.P + scale (cOf H (muOf K.a K.t msg) (w1Of (commit K.a.2 n.X r.P))) (modq K.s.1)) i +
      maskSum r.P i + (G : ℤ), by linarith [F.psi i]⟩
  · rw [← Option.some.inj h2', e, assemble, m, update_eq_self (1 : Piece) fun J => dither (n.X J), D.g, c1, c2, c3]
theorem honest3 (D : Dealt K r n) (S : Shared K) (P : Passing K r n msg σ) :
    step3 (K.at r n) L log msg (L.seal "2" log (body2 (msg2 K r n msg))) = .ok (some (trueCh K r n msg, (msg2 K r n msg).2.2),
      L.seal "3" (log ++ L.seal "2" log (body2 (msg2 K r n msg))) (body3 (msg3 K r n msg))) := by
  have w : r.maskedW1 - r.eta 0 - r.eta 1 = highBitsOf K.a.2 n.X r.P := by rw [D.masked]; abel
  have o := (passing_facts msg D S P).1
  unfold step3
  rw [if_neg (by simp), if_neg (not_not.2 (sealed_seal _ _ _ _)), reads.two]
  dsimp only
  refine (if_neg fun ⟨k, h⟩ => absurd (o.1 k) (not_le.2 h)).trans ((if_neg (not_not.2 (D.eta 1))).trans ?_)
  simp only [msg2, w]
  exact if_pos o
theorem honest4 (D : Dealt K r n) (S : Shared K) (P : Passing K r n msg σ) :
    step4 (K.at r n) L log (trueCh K r n msg) (L.seal "3" log (body3 (msg3 K r n msg))) =
      .ok (true, L.seal "4" (log ++ L.seal "3" log (body3 (msg3 K r n msg))) (body4 (some (msg4 K r n msg)))) := by
  unfold step4
  rw [if_neg (by simp), if_neg (not_not.2 (sealed_seal _ _ _ _)), reads.three]
  dsimp only
  exact (if_neg (not_not.2 (D.prover0 _))).trans (if_pos (passing_facts msg D S P).2.1)
theorem read_msg4 : read4 (msg2 K r n msg).2.2 (L.seal "4" log (body4 (some (msg4 K r n msg)))) = some (msg4 K r n msg) :=
  reads.four _ _ _ _ _ (inRange_bits _) fun i => mask_range _ i
theorem honest5 (D : Dealt K r n) (S : Shared K) (P : Passing K r n msg σ) :
    step5 (K.at r n) L log msg (trueCh K r n msg) (msg2 K r n msg).2.2 (L.seal "4" log (body4 (some (msg4 K r n msg)))) =
      .ok (some (sigBytes σ)) := by
  obtain ⟨-, a, b, c, d, e, f⟩ := passing_facts msg D S P
  unfold step5
  rw [if_neg (not_not.2 (.inl ⟨by simp, body4_head _ _⟩)), if_neg (not_not.2 (sealed_seal _ _ _ _)), if_neg (by simp),
    read_msg4]
  simp only [msg4, msg2, joinBits_topBits, Prod.mk.eta, update_eq_self (1 : Piece) fun J => dither (n.X J)]
  rw [if_neg (not_not.2 (D.prover1 _)), f, if_pos ⟨a, b, c, congrFun d, e⟩]

end Refine.Nunatak.Witness
