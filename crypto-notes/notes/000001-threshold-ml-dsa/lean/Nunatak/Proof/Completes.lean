import Nunatak.Statement.Completes
import Nunatak.Proof.Protocol.Lin
import Nunatak.Witness.Accept
/-! # Honest parties sign -/
noncomputable section
namespace Nunatak.Protocol
open Classical Function Common
open Finset hiding image

theorem topBits_val (v : Vec 6 Fq) (k) : (topBits v k).val = (v k).val / 128 := by
  have hv : (v k).val < 8380417 := ZMod.val_lt _
  simp only [topBits, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- The top and low bits of values modulo `q` name values below `q`. -/
theorem inRange_bits (v : Vec 6 Fq) : InRange (topBits v) (lowBits7 v) := fun k => by
  have hv : (v k).val < 8380417 := ZMod.val_lt _
  rw [topBits_val]
  simp only [lowBits7, Fin.val_ofNat, q]
  omega

/-- A stock pass that signs gives a hint that leads back to the high bits of `A y`. -/
theorem passOut_hints {H : Bytes → Out} {A : Mat} {s : Pair} {mu : Bytes} {y : Vec 5 Fq} {σ : Sig}
    (hs : Gyre.Online.Short s) (h : Gyre.Online.passOut H A s mu y = some σ) :
    highBits (A.app y) = hintsTo A (image A s) (Gyre.Online.cOf H mu (highBits (A.app y))) σ := by
  unfold Gyre.Online.passOut at h
  dsimp only at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hb : Gyre.Online.Bounds (Gyre.Online.cOf H mu (highBits (A.app y))) s (image A s) := Gyre.Online.bounds _ hs _
  unfold hintsTo
  dsimp only
  generalize Gyre.Online.cOf H mu (highBits (A.app y)) = c at *
  rw [Gyre.Online.rounded_key, Gyre.Online.rest_eq, useHint_makeHint_vec ((size_neg _).trans_lt c3), add_neg_cancel_right]
  have h2 : size (centred (scale c (modq s.2))) ≤ 196 := by
    rw [← modq_scale]
    exact (size_centred_modq _).trans (size_le_iff_abs.2 hb.two)
  have := highBits_stable (w := A.app y - scale c (modq s.2)) (s := scale c (modq s.2)) (by omega)
  rwa [sub_add_cancel] at this

/-- Honest parties finish: from a prepared attempt with true tags whose values pass, E1 outputs the attempt's signature. -/
theorem honest_run [EarlyRule] {M : EtaMac} (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (roles : Roles) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (eta : Signer → Eta)
    (kB kB' : Signer → BatchKey) (kA kA' : Signer → AttemptKey M) (g1 : Signer → Fin 256 → Tag) (g2 : Signer → AttemptTags M)
    (msg : Bytes) (m1 : Msg1 M) (m2 : Msg2 M) (m3 : Msg3)
    (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (mu : Bytes) (hmu : mu = fixedMu H (.of a (image a.2 s)) msg)
    (x' : Piece → Vec 6 (ZMod (16 * q))) (hx : x' = x's a.2 X (fun K => maskImage a.2 (P K)) fun K => dither'Of (P K))
    (v : Piece → ModPair)
    (hv : v = fun K => responsePiece a.2 (gOf X) K (X K) (P K) (cOf H mu (w1Of x')) (keyPieceAt piece roles K))
    (hearly : EarlyRule.opens (image a.2 s) (cOf H mu (w1Of x')) (w1Of x') ((v 0).2 + (v 2).2) (topBits (v 1).2))
    (hpass : Passes (image a.2 s) (cOf H mu (w1Of x')) (w1Of x', psi'Of x' (cOf H mu (w1Of x')) s, psiOf X (cOf H mu (w1Of x')) s))
    (σ : Sig) (hσ : σ = signature a.2 (image a.2 s) (ctOf H mu (w1Of x')) (cOf H mu (w1Of x')) (gOf X)
      (w1Of x', psi'Of x' (cOf H mu (w1Of x')) s, psiOf X (cOf H mu (w1Of x')) s) (ditherSum fun K => dither (X K)) (maskSum P))
    (hacc : accepts (World.plain H E).hash 55 (.of a (image a.2 s)) msg σ = pure True)
    (hexact : Exact8 (gOf X) (psiOf X (cOf H mu (w1Of x')) s) (ditherSum fun K => dither (X K)))
    (hlead : hintsTo a.2 (image a.2 s) (cOf H mu (w1Of x')) σ = w1Of x') (hwhole : Whole (cOf H mu (w1Of x'))) :
    let c : Corruption := ⟨p, false⟩
    let b := newBatch c piece roles kB kB' g1
    let n : NonceRec := ⟨roles, X, gOf X, fun _ => none, fun _ => false⟩
    let t := newAttempt c a.2 b 0 n P eta (w1Of x' + eta 0 + eta 1) kA kA' g2
    ∃ st, (deliver (.plain H E) msg m1 m2 m3).serve (parties (.plain H E) c a s piece) ⟨[b], [n], [t], []⟩ = pure (some σ, st) := by
  intro c b n t
  have hAt : ∀ r, ¬ c.At roles r := fun r h => by simp [c, Corruption.At] at h
  have hb : ∀ {α β : Type} (u : α) (f : α → (World.plain H E).Prog β), (pure u >>= f) = f u := fun _ _ => rfl
  have hb' : ∀ {α β : Type} (u : α) (f : α → (World.plain H E).Prog β), Prog.bind (pure u) f = f u := fun _ _ => rfl
  have hd : digest (World.plain H E).hash (.of a (image a.2 s)) msg = pure mu := by rw [hmu]; rfl
  have hc : ∀ mu w1, challengeOf (World.plain H E).hash mu w1 = pure (ctOf H mu w1, cOf H mu w1) := fun _ _ => rfl
  have w1a : w1Of x' + eta 0 + eta 1 - eta 0 - eta 1 = w1Of x' := by abel
  have hsum3 : v 0 + v 1 + v 2 = (psiOf X (cOf H mu (w1Of x')) s, psi'Of x' (cOf H mu (w1Of x')) s) := by
    rw [← Fin.sum_univ_three, hv, hx]
    exact sum_responses a.2 X P _ _ s (by rw [sum_keyPieceAt, hsum])
  have htag : ∀ (t' : AttemptRec M) (i : Signer), t'.batch = b → t'.key = t.key → t'.tag = t.tag →
      proverTag t' (cOf H mu (w1Of x')) i = expectedTag t' (cOf H mu (w1Of x')) i (v (pieceOf i)) := by
    intro t' i e1 e2 e3
    rw [hv]
    refine proverTag_eq t' _ i _ (eta i) _ ?_ ?_
    · rw [e1, e2, e3]; simp only [t, n, newAttempt, if_neg (hAt 0)]
    · rw [e1]; simp only [b, newBatch, if_neg (hAt 0)]
  have hpt : ∀ (t' : AttemptRec M) (i : Signer), t'.batch = t.batch → t'.tag = t.tag →
      proverTag t (cOf H mu (w1Of x')) i = proverTag t' (cOf H mu (w1Of x')) i := by
    intro t' i e1 e2; simp only [proverTag, e1, e2]
  have p0 : pieceOf 0 = 0 := by decide
  have p1 : pieceOf 1 = 1 := by decide
  have ht0 : ∀ i, (t.tag i).2.2 = M.tag (t.key i).2.2 (eta i) := fun i => by
    simp only [t, n, newAttempt, if_neg (hAt 0), attemptTags]
  have hlog : ∀ (n' : NonceRec) (t' : AttemptRec M), ∃ more, logEntry (World.plain H E) c a s n' t' msg = pure more :=
    fun n' t' => by
      simp only [logEntry, settle, outcome, hd, hc, hb]
      exact ⟨_, rfl⟩
  have e : maskOf (P 0) + maskOf (P 1) + maskOf (P 2) = maskSum P := by funext i; simp [maskSum, Fin.sum_univ_three]
  have e' : update (fun K => dither (X K)) 1 (dither (X 1)) = fun K => dither (X K) := update_eq_self (1 : Piece) fun K => dither (X K)
  have h01 : (0 : Signer) ≠ 1 := by decide
  -- step 1
  let t1 : AttemptRec M := { t with message := update t.message 0 (some msg), sent1 := some (eta 0, (t.tag 0).2.2) }
  let n1 := n.serve 0 (some 0)
  have s1 : parties (.plain H E) c a s piece (.inr (.step1 0 msg)) ⟨[b], [n], [t], []⟩ =
      pure (some (eta 0, (t.tag 0).2.2), ⟨[b], [n1], [t1], []⟩) := by
    have f : State.find (⟨[b], [n], [t], []⟩ : State M) 0 = some (t, n) := rfl
    simp only [parties, f]
    rw [if_pos ⟨hAt 1, rfl, rfl, rfl⟩, if_neg (hAt 2)]; rfl
  -- step 2
  let ch : Challenge := (w1Of x', ctOf H mu (w1Of x'), cOf H mu (w1Of x'))
  have c1 : ch.1 = w1Of x' := by simp only [ch]
  have c2 : ch.2.2 = cOf H mu (w1Of x') := by simp only [ch]
  let o2 : Msg2 M := (eta 1, (t.tag 1).2.2, topBits (v 1).2)
  let t2 : AttemptRec M := { t1 with message := update t1.message 1 (some msg), challenge := update t1.challenge 1 (some ch), sent2 := some o2 }
  let n2 := n1.serve 1 (some 0)
  have s2 : parties (.plain H E) c a s piece (.inr (.step2 0 msg m1)) ⟨[b], [n1], [t1], []⟩ =
      pure (some o2, ⟨[b], [n2], [t2], [(msg, none)]⟩) := by
    have f : State.find (⟨[b], [n1], [t1], []⟩ : State M) 0 = some (t1, n1) := rfl
    have r : received (c.At n1.roles 1) m1 t1.sent1 = some (eta 0, (t.tag 0).2.2) := if_neg (hAt 1)
    have w : t1.maskedW1 - eta 0 - t1.eta 1 = w1Of x' := w1a
    simp only [parties, f, r]
    rw [if_pos ⟨hAt 2, rfl, rfl⟩, if_pos ⟨Or.inr rfl, ht0 0⟩]
    simp only [hd, hc, hb, w]
    subst hv; rfl
  -- step 3
  let o3 : Msg3 := (v 0, proverTag t (cOf H mu (w1Of x')) 0)
  let t3 : AttemptRec M := { t2 with challenge := update t2.challenge 0 (some ch), topHeard := some (topBits (v 1).2), sent3 := some o3 }
  let n3 := n2.spend 0
  have s3 : ∃ l3, parties (.plain H E) c a s piece (.inr (.step3 0 m2)) ⟨[b], [n2], [t2], [(msg, none)]⟩ =
      pure (some (some o3), ⟨[b], [n3], [t3], l3⟩) := by
    have f : State.find (⟨[b], [n2], [t2], [(msg, none)]⟩ : State M) 0 = some (t2, n2) := rfl
    have r : received (c.At n2.roles 2) m2 t2.sent2 = some o2 := if_neg (hAt 2)
    have r' : t2.message 0 = some msg := rfl
    have w : t2.maskedW1 - t2.eta 0 - o2.1 = w1Of x' := w1a
    obtain ⟨more, hm⟩ := hlog n2 t2
    simp only [parties, f, r, r']
    rw [if_pos ⟨hAt 1, rfl, rfl⟩, if_pos (ht0 1)]
    simp only [hd, hc, hb, w, hm]
    subst hv
    exact ⟨_, (if_pos hearly).trans rfl⟩
  obtain ⟨l3, s3⟩ := s3
  -- step 4
  let o4 : Msg4 := (lowBits7 (v 1).2, (v 1).1, proverTag t (cOf H mu (w1Of x')) 1, dither (X 1), maskOf (P 1))
  let t4 : AttemptRec M := { t3 with sent4 := some (some o4) }
  let n4 := (n3.spend 1).serve 1 none
  have s4 : ∃ l4, parties (.plain H E) c a s piece (.inr (.step4 0 m3)) ⟨[b], [n3], [t3], l3⟩ =
      pure (some (some o4), ⟨[b], [n4], [t4], l4⟩) := by
    have f : State.find (⟨[b], [n3], [t3], l3⟩ : State M) 0 = some (t3, n3) := rfl
    have r : received (c.At n3.roles 1) m3 t3.sent3 = some o3 := if_neg (hAt 1)
    have r' : t3.message 1 = some msg := rfl
    have r'' : t3.challenge 1 = some ch := rfl
    have rv : responseAt a.2 piece n3 t3 ch.2.2 = v := by rw [hv]; funext K; simp only [responseAt, n3, n2, n1, n, t3, t2, t1, t, ch, NonceRec.spend, NonceRec.serve, newAttempt]
    have ro : o3.1 = v 0 := rfl
    obtain ⟨more, hm⟩ := hlog n3 t3
    simp only [parties, f, r, r', r'']
    rw [if_pos ⟨hAt 2, rfl, rfl⟩, if_pos (show o3.2 = expectedTag t3 ch.2.2 0 o3.1 by
      have := htag t3 0 rfl rfl rfl
      rw [p0, ← hpt t3 0 rfl rfl] at this
      simpa only [o3, ch] using this)]
    simp only [hb, hm, rv, ro, hsum3]
    simp only [c1, c2, if_pos hpass]
    exact ⟨_, rfl⟩
  obtain ⟨l4, s4⟩ := s4
  have s5 : ∃ st, parties (.plain H E) c a s piece (.inr (.step5 0 none)) ⟨[b], [n4], [t4], l4⟩ = pure (some (some σ), st) := by
    have f : State.find (⟨[b], [n4], [t4], l4⟩ : State M) 0 = some (t4, n4) := rfl
    have r : received (c.At n4.roles 2) none t4.sent4 = some (some o4) := if_neg (hAt 2)
    have r' : t4.message 0 = some msg := rfl
    have r'' : t4.challenge 0 = some ch := rfl
    have r3 : t4.topHeard = some (topBits (v 1).2) := rfl
    have rv : responseAt a.2 piece n4 t4 ch.2.2 = v := by rw [hv]; funext K; simp only [responseAt, n4, n3, n2, n1, n, t4, t3, t2, t1, t, ch, NonceRec.spend, NonceRec.serve, newAttempt]
    have ra : assemble a.2 (image a.2 s) n4.g ch (psiOf X (cOf H mu (w1Of x')) s, psi'Of x' (cOf H mu (w1Of x')) s)
        (fun K => dither (n4.X K)) t4.P (dither (X 1)) (maskOf (P 1)) = σ := by
      rw [hσ, ← e]
      simp only [assemble, n4, n3, n2, n1, n, t4, t3, t2, t1, t, ch, NonceRec.spend, NonceRec.serve, newAttempt, e']
    simp only [parties, f, r, r', r'', r3]
    rw [if_pos ⟨hAt 1, rfl, rfl⟩]
    simp only [o4, rv, joinBits_topBits, Prod.mk.eta, hsum3]
    have tg : proverTag t (cOf H mu (w1Of x')) 1 = expectedTag t4 (cOf H mu (w1Of x')) 1 (v 1) := by
      have := htag t4 1 rfl rfl rfl
      rwa [p1, ← hpt t4 1 rfl rfl] at this
    have hex : Exact8 n4.g (psiOf X (cOf H mu (w1Of x')) s)
        (ditherSum (update (fun K => dither (n4.X K)) 1 (dither (X 1)))) := by
      simpa only [n4, n3, n2, n1, n, NonceRec.spend, NonceRec.serve, e'] using hexact
    have hl : LeadsBack a.2 (image a.2 s) ch σ := by unfold LeadsBack; rw [c1, c2]; exact hlead
    simp only [c1, c2]
    rw [if_pos ⟨inRange_bits _, fun i => mask_range _ i, tg⟩, if_pos ⟨hpass, hex⟩, ra, hacc, hb,
      if_pos ⟨hl, hwhole, trivial⟩]
    exact ⟨_, rfl⟩
  obtain ⟨st, s5⟩ := s5
  refine ⟨st, ?_⟩
  simp only [deliver, Prog.serve, s1, s2, s3, s4, s5, hb']
  rfl

theorem completes : Completes := by
  intro _ H E M p a s piece roles J X P eta kB kB' kA kA' tB tA msg m₁ m₂ m₃ σ h1 h2 hsum ⟨hearly, x, hx⟩ hwhole
  have ho : settleOut H a.2 s J X P (fixedMu H (.of a (image a.2 s)) msg) = (x, some σ) := by
    rw [settle_fixed] at hx; exact Prog.ret.inj hx
  have hacc : accepts (World.plain H E).hash 55 (.of a (image a.2 s)) msg σ = pure True :=
    Gyre.Online.passOut_valid (s := s) ⟨h1, h2⟩ (passOut_of_settle ⟨h1, h2⟩ (congrArg Prod.snd ho))
  have h2' := congrArg Prod.snd ho
  unfold settleOut at h2'
  dsimp only at h2'
  split_ifs at h2' with ok
  have hpo := passOut_of_settle ⟨h1, h2⟩ (congrArg Prod.snd ho)
  have F := facts (c := cOf H (fixedMu H (.of a (image a.2 s)) msg) (w1Of (commit a.2 X P)))
    (Gyre.Online.bounds _ ⟨h1, h2⟩ _) ok
  have hexact : Exact8 (gOf X) (psiOf X (cOf H (fixedMu H (.of a (image a.2 s)) msg) (w1Of (commit a.2 X P))) s)
      (ditherSum fun K => dither (X K)) := fun i =>
    ⟨centred (nonceOf X P + scale (cOf H (fixedMu H (.of a (image a.2 s)) msg) (w1Of (commit a.2 X P))) (modq s.1)) i +
      maskSum P i + (G : ℤ), by linarith [F.psi i]⟩
  have hlead := passOut_hints ⟨h1, h2⟩ hpo
  rw [F.nonce] at hlead
  obtain ⟨st, hst⟩ := honest_run H E p a s piece roles X P eta kB kB' kA kA' tB tA msg m₁ m₂ m₃ hsum _ rfl _ rfl _ rfl
    hearly ok σ (Option.some.inj h2').symm hacc hexact hlead.symm hwhole
  exact ⟨⟨st, hst⟩, hacc⟩

/-- If `own + v` has the value `y` deep inside `[0, q)`, then `own` plus the top bits of `v` has the value `y` less the low bits. -/
theorem own_top (own v : Fq) (l : ℕ) (hl : l < 128) (h0 : 128 ≤ (own + v).val) (h1 : (own + v).val + 128 < q) :
    (own + ((128 * (v.val / 128) + l : ℕ) : Fq)).val + v.val % 128 = (own + v).val + l := by
  have e : own + ((128 * (v.val / 128) + l : ℕ) : Fq) = (((own + v).val + l - v.val % 128 : ℕ) : Fq) := by
    have hm : v.val % 128 ≤ (own + v).val + l := by omega
    have hv : ((v.val : ℕ) : Fq) = ((128 * (v.val / 128) + v.val % 128 : ℕ) : Fq) := by rw [Nat.div_add_mod]
    rw [Nat.cast_sub hm, Nat.cast_add ((own + v).val), ZMod.natCast_zmod_val]
    rw [ZMod.natCast_zmod_val] at hv
    push_cast at hv ⊢
    linear_combination (-1 : Fq) * hv
  rw [e, ZMod.val_cast_of_lt (by omega)]
  omega

theorem canComplete : CanComplete := by
  intro H a s piece roles J X P msg h1 h2 hsum
  obtain ⟨x, -, hy, σ, hσ⟩ := Witness.accepted_draw H a.2 s J X (gOf X) P (fixedMu H (.of a (image a.2 s)) msg) ⟨h1, h2⟩
  have hset : ∃ y, settle (LowerBounds.Exact.fixedHash H) a.2 s J (update X J x) (update P J Witness.piece0)
      (fixedMu H (.of a (image a.2 s)) msg) = pure (y, some σ) := ⟨_, by rw [settle_fixed, ← hσ]⟩
  have hzero : highBitsOf a.2 (update X J x) (update P J Witness.piece0) = 0 := funext fun k =>
    (ZMod.val_eq_zero _).1 (Witness.commit_zero (A := a.2) (c := 0) (s := 0) hy (fun k => by simp [scale, ringMul]) k).1
  refine ⟨x, Witness.piece0, σ, hzero, (fun (h : _ ∧ _) => ⟨⟨h.1, hset⟩, h.2, hset⟩) ?_⟩
  clear hσ hset hzero
  beta_reduce
  generalize update X J x = X' at hy ⊢
  generalize update P J Witness.piece0 = P' at hy ⊢
  generalize hc : cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X' P') = c
  have hb : Gyre.Online.Bounds c s (image a.2 s) := hc ▸ Gyre.Online.bounds _ ⟨h1, h2⟩ _
  have hs3 := congrArg Prod.snd (sum_responses a.2 X' P' c (keyPieceAt piece roles) s (by rw [sum_keyPieceAt, hsum]))
  rw [Fin.sum_univ_three] at hs3
  generalize responsePiece a.2 (gOf X') 0 (X' 0) (P' 0) c (keyPieceAt piece roles 0) = v0 at hs3 ⊢
  generalize responsePiece a.2 (gOf X') 1 (X' 1) (P' 1) c (keyPieceAt piece roles 1) = v1 at hs3 ⊢
  generalize responsePiece a.2 (gOf X') 2 (X' 2) (P' 2) c (keyPieceAt piece roles 2) = v2 at hs3 ⊢
  have key (k : Fin (6 * 256)) : (highBitsOf a.2 X' P' k).val = 0 ∧
      4186000 ≤ ((v0.2 + v2.2) k + v1.2 k).val ∧ ((v0.2 + v2.2) k + v1.2 k).val ≤ 4194400 := by
    obtain ⟨z0, z1⟩ := Witness.commit_zero (A := a.2) hy hb.two k
    have e : (v0.2 + v2.2) k + v1.2 k = psi'Of (commit a.2 X' P') c s k := by
      have := congrFun hs3 k
      simp only [Prod.snd_add, Pi.add_apply] at this ⊢
      exact (by ring : v0.2 k + v2.2 k + v1.2 k = v0.2 k + v1.2 k + v2.2 k).trans this
    have := Witness.mask'Sum_range P' k
    have := Witness.dither'Sum_range P' k
    have := abs_le.1 (hb.two k)
    rw [e]
    simp only [G] at z1
    exact ⟨z0, by omega, by omega⟩
  refine ⟨fun lo => ?_, fun k => ?_, ?_⟩
  rotate_left
  · have hv : (v1.2 k).val < 8380417 := ZMod.val_lt _
    rw [topBits_val]; omega
  · have val (k : Fin (6 * 256)) : 4185800 ≤ ((v0.2 + v2.2) k + ((128 * (topBits v1.2 k).val : ℕ) : Fq)).val ∧
        ((v0.2 + v2.2) k + ((128 * (topBits v1.2 k).val : ℕ) : Fq)).val ≤ 4194600 := by
      obtain ⟨-, k0, k1⟩ := key k
      have := own_top ((v0.2 + v2.2) k) (v1.2 k) 0 (by norm_num) (by omega) (by simp only [q]; omega)
      rw [add_zero] at this
      rw [topBits_val]
      omega
    unfold Early
    dsimp only
    refine ⟨fun k => ?_, (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)⟩
    · have := val k; simp only [q]; split_ifs <;> omega
    · have := val k
      have := abs_le.1 (hb.low k)
      rw [(key k).1]
      simp only [G]
      split_ifs <;> omega
  have val (k : Fin (6 * 256)) : 4185800 ≤ ((v0.2 + v2.2 + joinBits (topBits v1.2) lo) k).val ∧
      ((v0.2 + v2.2 + joinBits (topBits v1.2) lo) k).val ≤ 4194600 := by
    obtain ⟨-, k0, k1⟩ := key k
    have := own_top ((v0.2 + v2.2) k) (v1.2 k) (lo k).val (lo k).isLt (by omega) (by simp only [q]; omega)
    have hl := (lo k).isLt
    rw [Pi.add_apply (v0.2 + v2.2), joinBits, topBits_val]
    omega
  have e2 : (1696 : Fq).val = 1696 := by decide +kernel
  unfold Passes
  dsimp only
  refine ⟨fun k => ?_, ?_, fun i => ?_⟩
  · have := val k; simp only [q]; omega
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)
    have := val k
    have := abs_le.1 (hb.low k)
    rw [(key k).1]
    simp only [G]
    omega
  · rw [e2]; norm_num

theorem canSign : CanSign := by
  intro H a s piece roles J X P msg h1 h2 hsum hw
  obtain ⟨x, p, σ, h0, ha, hb⟩ := canComplete H a s piece roles J X P msg h1 h2 hsum
  exact ⟨x, p, σ, ha, hb, h0 ▸ hw⟩

theorem designMac : DesignMac := by
  letI : Fintype (GaloisField 2 256) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 256) = 2 ^ 256 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 256 (by norm_num)
  have hle : Fintype.card Eta ≤ Fintype.card (Fin 24 → GaloisField 2 256) := by
    rw [Fintype.card_fun, Fintype.card_fun, hc, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
      show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨⟨GaloisField 2 256, 24, f, f.injective⟩, rfl, hc, ?_⟩
  simp only [EtaMac.forgery, hc]
  norm_num

end Nunatak.Protocol
