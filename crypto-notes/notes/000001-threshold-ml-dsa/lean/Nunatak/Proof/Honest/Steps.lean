import Nunatak.Proof.Completes
/-! # The steps from any state

A new attempt on a new nonce stands last in the lists of the state. With no corrupt party the steps draw nothing. If the rule
at step 3 lets `E₁` go on, the test passes and the challenge is whole, `E₁` outputs the attempt's signature, which is the newest
entry of the log. Otherwise it outputs nothing. The lengths of the lists stay as they were. If the rule does not drop the true
top bits, the steps end in order unless both tests pass under a challenge that is not whole. -/
noncomputable section
namespace Nunatak.Protocol
open Classical Function Common
open Finset hiding image

variable {M : EtaMac}

/-- The counts of batches, nonces and attempts. -/
def State.sizes (st : State M) : ℕ × ℕ × ℕ := (st.batches.length, st.nonces.length, st.attempts.length)

theorem set_last {α : Type} (l : List α) (a b : α) : (l ++ [a]).set l.length b = l ++ [b] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

theorem find_last (B : List BatchRec) (N : List NonceRec) (T : List (AttemptRec M)) (L : Log) (n : NonceRec)
    (t : AttemptRec M) (h : t.nonce = N.length) : State.find ⟨B, N ++ [n], T ++ [t], L⟩ T.length = some (t, n) := by
  simp only [State.find, List.getElem?_concat_length, Option.bind_some, h, Option.map_some]

theorem put_last (B : List BatchRec) (N : List NonceRec) (T : List (AttemptRec M)) (L : Log) (n n' : NonceRec)
    (t t' : AttemptRec M) (more : Log) (h : t'.nonce = N.length) :
    State.put ⟨B, N ++ [n], T ++ [t], L⟩ T.length t' n' more = ⟨B, N ++ [n'], T ++ [t'], more ++ L⟩ := by
  simp only [State.put, h, set_last]

theorem sizes_abort (st : State M) (c : Corruption) (roles : Roles) (i : Signer) : (st.abort c roles i).sizes = st.sizes := by
  unfold State.abort
  split_ifs
  · rfl
  · simp only [State.sizes, State.endSession, List.length_map]

theorem sizes_put (st : State M) (j : ℕ) (t : AttemptRec M) (n : NonceRec) (more : Log) :
    (st.put j t n more).sizes = st.sizes := by
  simp only [State.sizes, State.put, List.length_set]

theorem sizes_last (B : List BatchRec) (N : List NonceRec) (T : List (AttemptRec M)) (L : Log) (n : NonceRec)
    (t : AttemptRec M) : State.sizes ⟨B, N ++ [n], T ++ [t], L⟩ = (B.length, N.length + 1, T.length + 1) := by
  simp only [State.sizes, List.length_append, List.length_singleton]

theorem attempts_abort (st : State M) (c : Corruption) (roles : Roles) (i : Signer) :
    (st.abort c roles i).attempts = st.attempts := by
  unfold State.abort
  split_ifs <;> rfl

theorem noAt (p : Party) (roles : Roles) (r : Role) : ¬ (⟨p, false⟩ : Corruption).At roles r :=
  fun h => by simp [Corruption.At] at h

/-- An ask that the host answers with no draw. -/
theorem serve_ask {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {x : Q}
    {k : R x → Prog Q R α} {st : σ} {r : R x × σ} (e : h x st = pure r) :
    (Prog.ask x k).serve h st = (k r.1).serve h r.2 := by
  rw [Prog.serve, e]; rfl

/-- **The steps.** From a state whose last attempt and nonce are new and honest, the steps output the attempt's signature, as the
newest entry of the log, if `E₁` goes on at step 3, the test passes and the challenge is whole, and else nothing. -/
theorem steps_run [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (roles : Roles) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (eta : Signer → Eta)
    (kB kB' : Signer → BatchKey) (kA kA' : Signer → AttemptKey M) (g1 : Signer → Fin 256 → Tag) (g2 : Signer → AttemptTags M)
    (msg : Bytes) (B : List BatchRec) (N : List NonceRec) (T : List (AttemptRec M)) (L : Log)
    (B₀ : List BatchRec) (b₀ : BatchRec) (hB : B = B₀ ++ [b₀])
    (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (mu : Bytes) (hmu : mu = fixedMu H (.of a (image a.2 s)) msg)
    (x' : Piece → Vec 6 (ZMod (16 * q))) (hx : x' = x's a.2 X (fun K => maskImage a.2 (P K)) fun K => dither'Of (P K))
    (v : Piece → ModPair)
    (hv : v = fun K => responsePiece a.2 (gOf X) K (X K) (P K) (cOf H mu (w1Of x')) (keyPieceAt piece roles K))
    (pass : Prop) (hp : pass = Passes (image a.2 s) (cOf H mu (w1Of x'))
      (w1Of x', psi'Of x' (cOf H mu (w1Of x')) s, psiOf X (cOf H mu (w1Of x')) s))
    (σ : Sig) (hσ : σ = signature a.2 (image a.2 s) (ctOf H mu (w1Of x')) (cOf H mu (w1Of x')) (gOf X)
      (w1Of x', psi'Of x' (cOf H mu (w1Of x')) s, psiOf X (cOf H mu (w1Of x')) s) (ditherSum fun K => dither (X K)) (maskSum P))
    (hacc : pass → accepts (World.plain H E).hash 55 (.of a (image a.2 s)) msg σ = pure True)
    (hexact : pass → Exact8 (gOf X) (psiOf X (cOf H mu (w1Of x')) s) (ditherSum fun K => dither (X K)))
    (hlead : pass → hintsTo a.2 (image a.2 s) (cOf H mu (w1Of x')) σ = w1Of x')
    (opens : Prop) (ho : opens = EarlyRule.opens (image a.2 s) (cOf H mu (w1Of x')) (w1Of x') ((v 0).2 + (v 2).2)
      (topBits (v 1).2)) (whole : Prop) (hw : whole = Whole (cOf H mu (w1Of x'))) :
    let c : Corruption := ⟨p, false⟩
    let b := newBatch c piece roles kB kB' g1
    let n : NonceRec := ⟨roles, X, gOf X, fun _ => none, fun _ => false⟩
    let t := newAttempt c a.2 b N.length n P eta (w1Of x' + eta 0 + eta 1) kA kA' g2
    ∃ out st, (honestSteps (.plain H E) T.length msg).serve (parties (.plain H E) c a s piece)
        ⟨B, N ++ [n], T ++ [t], L⟩ = pure (out, st) ∧ st.sizes = (B.length, N.length + 1, T.length + 1) ∧
      (opens ∧ pass ∧ whole → out = some σ ∧ st.log.head? = some (msg, some σ)) ∧ (¬ (opens ∧ pass ∧ whole) → out = none) ∧
      (¬ EarlyRule.drops (topBits (v 1).2) → (¬ Orderly ⟨B₀, N, T, L⟩ out st ↔ opens ∧ pass ∧ ¬ whole)) := by
  intro c b n t
  have hAt : ∀ r, ¬ c.At roles r := fun r => noAt p roles r
  have hb : ∀ {α β : Type} (u : α) (f : α → (World.plain H E).Prog β), (pure u >>= f) = f u := fun _ _ => rfl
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
  have hlog : ∀ (n' : NonceRec) (t' : AttemptRec M), n'.X = X → t'.P = P →
      logEntry (World.plain H E) c a s n' t' msg = pure (if pass then [(msg, some σ)] else []) :=
    fun n' t' e1 e2 => by
      simp only [logEntry, settle, outcome, hd, hc, hb, e1, e2, ← hx]
      by_cases h : pass
      · rw [if_pos h, if_pos (hp ▸ h), hσ]; rfl
      · rw [if_neg h, if_neg (hp ▸ h)]; rfl
  have e : maskOf (P 0) + maskOf (P 1) + maskOf (P 2) = maskSum P := by funext i; simp [maskSum, Fin.sum_univ_three]
  have e' : update (fun K => dither (X K)) 1 (dither (X 1)) = fun K => dither (X K) := update_eq_self (1 : Piece) fun K => dither (X K)
  -- step 1
  let t1 : AttemptRec M := { t with message := update t.message 0 (some msg), sent1 := some (eta 0, (t.tag 0).2.2) }
  let n1 := n.serve 0 (some T.length)
  have s1 : parties (.plain H E) c a s piece (.inr (.step1 T.length msg)) ⟨B, N ++ [n], T ++ [t], L⟩ =
      pure (some (eta 0, (t.tag 0).2.2), ⟨B, N ++ [n1], T ++ [t1], L⟩) := by
    have f := find_last B N T L n t rfl
    simp only [parties, f]
    rw [if_pos ⟨hAt 1, rfl, rfl, rfl⟩, if_neg (hAt 2), put_last _ _ _ _ _ _ _ _ _ rfl]; rfl
  -- step 2
  let ch : Challenge := (w1Of x', ctOf H mu (w1Of x'), cOf H mu (w1Of x'))
  have c1 : ch.1 = w1Of x' := by simp only [ch]
  have c2 : ch.2.2 = cOf H mu (w1Of x') := by simp only [ch]
  let o2 : Msg2 M := (eta 1, (t.tag 1).2.2, topBits (v 1).2)
  let t2 : AttemptRec M := { t1 with message := update t1.message 1 (some msg), challenge := update t1.challenge 1 (some ch), sent2 := some o2 }
  let n2 := n1.serve 1 (some T.length)
  have s2 (m1 : Msg1 M) : parties (.plain H E) c a s piece (.inr (.step2 T.length msg m1)) ⟨B, N ++ [n1], T ++ [t1], L⟩ =
      pure (some o2, ⟨B, N ++ [n2], T ++ [t2], (msg, none) :: L⟩) := by
    have f := find_last B N T L n1 t1 rfl
    have r : received (c.At n1.roles 1) m1 t1.sent1 = some (eta 0, (t.tag 0).2.2) := if_neg (hAt 1)
    have w : t1.maskedW1 - eta 0 - t1.eta 1 = w1Of x' := w1a
    simp only [parties, f, r]
    rw [if_pos ⟨hAt 2, rfl, rfl⟩, if_pos ⟨Or.inr rfl, ht0 0⟩]
    simp only [hd, hc, hb, w]
    rw [put_last _ _ _ _ _ _ _ _ _ rfl]
    subst hv; rfl
  -- step 3
  have f3 := find_last B N T ((msg, none) :: L) n2 t2 rfl
  have r3 (m2 : Msg2 M) : received (c.At n2.roles 2) m2 t2.sent2 = some o2 := if_neg (hAt 2)
  have r3' : t2.message 0 = some msg := rfl
  have w3 : t2.maskedW1 - t2.eta 0 - o2.1 = w1Of x' := w1a
  have rv2 : responseAt a.2 piece n2 t2 (cOf H mu (w1Of x')) = v := by
    rw [hv]; funext K; simp only [responseAt, n2, n1, n, t2, t1, t, NonceRec.serve, newAttempt]
  by_cases hearly : EarlyRule.opens (image a.2 s) (cOf H mu (w1Of x')) (w1Of x') ((v 0).2 + (v 2).2) (topBits (v 1).2)
  swap
  · by_cases hdrop : EarlyRule.drops (topBits (v 1).2)
    · have s3 (m2 : Msg2 M) : parties (.plain H E) c a s piece (.inr (.step3 T.length m2))
          ⟨B, N ++ [n2], T ++ [t2], (msg, none) :: L⟩ =
          pure (none, State.abort ⟨B, N ++ [n2], T ++ [t2], (msg, none) :: L⟩ c n2.roles 0) := by
        simp only [parties, f3, r3, r3']
        rw [if_pos ⟨hAt 1, rfl, rfl⟩, if_pos (ht0 1)]
        simp only [hd, hc, hb, w3, rv2]
        rw [if_neg hearly, if_pos hdrop]
      exact ⟨none, _, (serve_ask s1).trans ((serve_ask (s2 _)).trans ((serve_ask (s3 _)).trans rfl)),
        (sizes_abort _ _ _ _).trans (sizes_last _ _ _ _ _ _), fun h => absurd (ho ▸ h.1) hearly, fun _ => rfl,
        fun h => absurd hdrop h⟩
    let tc : AttemptRec M := { t2 with closed := true }
    let nc := n2.serve 0 none
    have s3 (m2 : Msg2 M) : parties (.plain H E) c a s piece (.inr (.step3 T.length m2))
        ⟨B, N ++ [n2], T ++ [t2], (msg, none) :: L⟩ = pure (some none, ⟨B, N ++ [nc], T ++ [tc], (msg, none) :: L⟩) := by
      simp only [parties, f3, r3, r3']
      rw [if_pos ⟨hAt 1, rfl, rfl⟩, if_pos (ht0 1)]
      simp only [hd, hc, hb, w3, rv2]
      rw [if_neg hearly, if_neg hdrop, put_last _ _ _ _ _ _ _ _ _ rfl]; rfl
    have sc : parties (.plain H E) c a s piece (.inr (.close T.length)) ⟨B, N ++ [nc], T ++ [tc], (msg, none) :: L⟩ =
        pure ((), ⟨B, N ++ [nc.serve 1 none], T ++ [tc], (msg, none) :: L⟩) := by
      have f := find_last B N T ((msg, none) :: L) nc tc rfl
      simp only [parties, f]
      rw [if_pos ⟨hAt 2, Or.inr rfl, rfl, rfl⟩, put_last _ _ _ _ _ _ _ _ _ rfl]; rfl
    refine ⟨none, _, (serve_ask s1).trans ((serve_ask (s2 _)).trans ((serve_ask (s3 _)).trans ((serve_ask sc).trans rfl))),
      sizes_last _ _ _ _ _ _, fun h => absurd (ho ▸ h.1) hearly, fun _ => rfl,
      fun _ => iff_of_false (not_not.2 ⟨b₀, nc.serve 1 none, tc, [(msg, none)], by rw [hB]; rfl, ?_, .inl ⟨rfl, rfl, ?_⟩⟩)
        fun h => hearly (ho ▸ h.1)⟩
    · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    · exact fun _ => rfl
  let o3 : Msg3 := (v 0, proverTag t (cOf H mu (w1Of x')) 0)
  let t3 : AttemptRec M := { t2 with challenge := update t2.challenge 0 (some ch), topHeard := some (topBits (v 1).2), sent3 := some o3 }
  let n3 := n2.spend 0
  have s3 : ∃ l3, (∃ more, l3 = more ++ L) ∧ ∀ m2 : Msg2 M, parties (.plain H E) c a s piece (.inr (.step3 T.length m2))
      ⟨B, N ++ [n2], T ++ [t2], (msg, none) :: L⟩ = pure (some (some o3), ⟨B, N ++ [n3], T ++ [t3], l3⟩) := by
    refine ⟨(if c.role n2.roles = 2 then if pass then [(msg, some σ)] else [] else []) ++ (msg, none) :: L,
      ⟨_ ++ [(msg, none)], (List.append_assoc _ [(msg, none)] L).symm⟩, fun m2 => ?_⟩
    simp only [parties, f3, r3, r3']
    rw [if_pos ⟨hAt 1, rfl, rfl⟩, if_pos (ht0 1)]
    simp only [hd, hc, hb, w3, hlog n2 t2 rfl rfl, rv2]
    rw [if_pos hearly, put_last _ _ _ _ _ _ _ _ _ rfl]
    rfl
  obtain ⟨l3, ⟨more, hl3⟩, s3⟩ := s3
  -- step 4
  have f4 := find_last B N T l3 n3 t3 rfl
  have r4 (m3 : Msg3) : received (c.At n3.roles 1) m3 t3.sent3 = some o3 := if_neg (hAt 1)
  have r4' : t3.message 1 = some msg := rfl
  have r4'' : t3.challenge 1 = some ch := rfl
  have rv4 : responseAt a.2 piece n3 t3 ch.2.2 = v := by
    rw [hv]; funext K; simp only [responseAt, n3, n2, n1, n, t3, t2, t1, t, ch, NonceRec.spend, NonceRec.serve, newAttempt]
  have ro : o3.1 = v 0 := rfl
  have tg4 : o3.2 = expectedTag t3 ch.2.2 0 o3.1 := by
    have := htag t3 0 rfl rfl rfl
    rw [p0, ← hpt t3 0 rfl rfl] at this
    simpa only [o3, ch] using this
  let n4 := (n3.spend 1).serve 1 none
  by_cases hpass : pass
  swap
  · let t4 : AttemptRec M := { t3 with sent4 := some none }
    have s4 (m3 : Msg3) : parties (.plain H E) c a s piece (.inr (.step4 T.length m3)) ⟨B, N ++ [n3], T ++ [t3], l3⟩ =
        pure (some none, ⟨B, N ++ [n4], T ++ [t4], l3⟩) := by
      simp only [parties, f4, r4, r4', r4'']
      rw [if_pos ⟨hAt 2, rfl, rfl⟩, if_pos tg4]
      simp only [hb, hlog n3 t3 rfl rfl, rv4, ro, hsum3]
      simp only [c1, c2, if_neg (hp ▸ hpass), if_neg hpass]
      rw [put_last _ _ _ _ _ _ _ _ _ rfl]; rfl
    have s5 : parties (.plain H E) c a s piece (.inr (.step5 T.length none)) ⟨B, N ++ [n4], T ++ [t4], l3⟩ =
        pure (some none, ⟨B, N ++ [n4.serve 0 none], T ++ [t4], l3⟩) := by
      have f := find_last B N T l3 n4 t4 rfl
      have r : received (c.At n4.roles 2) none t4.sent4 = some none := if_neg (hAt 2)
      have r' : t4.message 0 = some msg := rfl
      have r'' : t4.challenge 0 = some ch := rfl
      have r3 : t4.topHeard = some (topBits (v 1).2) := rfl
      simp only [parties, f, r, r', r'', r3]
      rw [if_pos ⟨hAt 1, rfl, rfl⟩, put_last _ _ _ _ _ _ _ _ _ rfl]; rfl
    refine ⟨none, _, (serve_ask s1).trans ((serve_ask (s2 _)).trans ((serve_ask (s3 _)).trans ((serve_ask (s4 _)).trans
      ((serve_ask s5).trans rfl)))), sizes_last B N T l3 (n4.serve 0 none) t4, fun h => absurd h.2.1 hpass, fun _ => rfl,
      fun _ => iff_of_false (not_not.2 ⟨b₀, n4.serve 0 none, t4, more, by rw [hB, hl3], ?_, .inr (.inl ⟨rfl, rfl, ?_⟩)⟩)
        fun h => hpass h.2.1⟩
    · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  let o4 : Msg4 := (lowBits7 (v 1).2, (v 1).1, proverTag t (cOf H mu (w1Of x')) 1, dither (X 1), maskOf (P 1))
  let t4 : AttemptRec M := { t3 with sent4 := some (some o4) }
  have s4 (m3 : Msg3) : parties (.plain H E) c a s piece (.inr (.step4 T.length m3)) ⟨B, N ++ [n3], T ++ [t3], l3⟩ =
      pure (some (some o4), ⟨B, N ++ [n4], T ++ [t4], (msg, some σ) :: l3⟩) := by
    simp only [parties, f4, r4, r4', r4'']
    rw [if_pos ⟨hAt 2, rfl, rfl⟩, if_pos tg4]
    simp only [hb, hlog n3 t3 rfl rfl, rv4, ro, hsum3]
    simp only [c1, c2, if_pos (hp ▸ hpass), if_pos hpass]
    rw [put_last _ _ _ _ _ _ _ _ _ rfl]; rfl
  have s5 (m4 : Option Msg4) : parties (.plain H E) c a s piece (.inr (.step5 T.length m4))
      ⟨B, N ++ [n4], T ++ [t4], (msg, some σ) :: l3⟩ = if Whole (cOf H mu (w1Of x')) then
        pure (some (some σ), ⟨B, N ++ [n4.serve 0 none], T ++ [t4], (msg, some σ) :: l3⟩)
      else pure (some none, State.abort ⟨B, N ++ [n4], T ++ [t4], (msg, some σ) :: l3⟩ c n4.roles 0) := by
    have f := find_last B N T ((msg, some σ) :: l3) n4 t4 rfl
    have r : received (c.At n4.roles 2) m4 t4.sent4 = some (some o4) := if_neg (hAt 2)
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
      simpa only [n4, n3, n2, n1, n, NonceRec.spend, NonceRec.serve, e'] using hexact hpass
    have hl : LeadsBack a.2 (image a.2 s) ch σ := by unfold LeadsBack; rw [c1, c2]; exact hlead hpass
    simp only [c1, c2]
    rw [if_pos ⟨inRange_bits _, fun i => mask_range _ i, tg⟩, if_pos ⟨hp ▸ hpass, hex⟩, ra, hacc hpass, hb]
    by_cases hwhole : Whole (cOf H mu (w1Of x'))
    · rw [if_pos ⟨hl, hwhole, trivial⟩, if_pos hwhole, put_last _ _ _ _ _ _ _ _ _ rfl]; rfl
    · rw [if_neg fun h => hwhole h.2.1, if_neg hwhole]
  by_cases hwhole : Whole (cOf H mu (w1Of x'))
  · refine ⟨some σ, _, (serve_ask s1).trans ((serve_ask (s2 _)).trans ((serve_ask (s3 _)).trans ((serve_ask (s4 _)).trans
      ((serve_ask ((s5 _).trans (if_pos hwhole))).trans rfl)))), sizes_last _ _ _ _ _ _, fun _ => ⟨rfl, rfl⟩,
      fun h => absurd ⟨ho ▸ hearly, hpass, hw ▸ hwhole⟩ h,
      fun _ => iff_of_false (not_not.2 ⟨b₀, n4.serve 0 none, t4, (msg, some σ) :: more, by rw [hB, hl3]; rfl, ?_,
        .inr (.inr ⟨Option.some_ne_none _, ?_⟩)⟩) fun h => h.2.2 (hw ▸ hwhole)⟩
    · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · refine ⟨none, _, (serve_ask s1).trans ((serve_ask (s2 _)).trans ((serve_ask (s3 _)).trans ((serve_ask (s4 _)).trans
      ((serve_ask ((s5 _).trans (if_neg hwhole))).trans rfl)))), (sizes_abort _ _ _ _).trans (sizes_last _ _ _ _ _ _),
      fun h => absurd (hw ▸ h.2.2) hwhole, fun _ => rfl,
      fun _ => iff_of_true ?_ ⟨ho ▸ hearly, hpass, fun h => hwhole (hw ▸ h)⟩⟩
    rintro ⟨b', n', t', more', e, -, h⟩
    have e' := congrArg State.attempts e
    rw [attempts_abort] at e'
    obtain rfl : t4 = t' := List.singleton_inj.1 (List.append_cancel_left e')
    rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
    · exact Bool.false_ne_true h
    · exact Option.some_ne_none _ (Option.some.inj h)
    · exact h rfl
end Nunatak.Protocol
