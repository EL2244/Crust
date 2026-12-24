import Nunatak.Engine.Proof.Delivers.Moves
import Nunatak.Proof.Honest.FromStart
/-! # A session signs

An untouched attempt with a true record and a free nonce runs its steps from any state. It signs if both tests pass, and a
close leaves its nonce as it was. An attempt on another nonce leaves the nonce as it was, whatever its steps give. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
open Finset hiding image
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

variable {M : EtaMac}
theorem find_put {st : Protocol.State M} {j : ℕ} {t t' n} (h : st.find j = some (t, n)) (n' more) (e : t'.nonce = t.nonce) :
    (st.put j t' n' more).find j = some (t', n') := by
  obtain ⟨h1, h2⟩ := find_iff.1 h
  exact find_iff.2 ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1,
    List.getElem?_set_self (e ▸ (List.getElem?_eq_some_iff.1 h2).1)⟩
/-- The record of attempt `t` on nonce `n` is true. -/
def TrueAt (A : Mat) (piece : Party → ModPair) (t : Protocol.AttemptRec M) (n : Protocol.NonceRec) : Prop :=
  n.g = gOf n.X ∧ t.maskedW1 = highBitsOf A n.X t.P + t.eta 0 + t.eta 1 ∧ ∀ i : Signer,
    t.batch.keyTag i = keyTags (t.batch.key i) (keyPieceAt piece n.roles (pieceOf i)) ∧
    t.tag i = attemptTags (t.batch.key i).1 (t.key i)
      (xi (n.X (pieceOf i)), xi' A n.g (pieceOf i) (n.X (pieceOf i)) (t.P (pieceOf i))) (t.eta i)
theorem trueAt {A : Mat} {piece : Party → ModPair} {st : Protocol.State M} (tr : TrueRecords A piece st) {j t n}
    (h : st.find j = some (t, n)) : TrueAt A piece t n := by
  obtain ⟨h1, h2⟩ := find_iff.1 h
  obtain ⟨n', e1, -, e2⟩ := tr.2 t (List.mem_of_getElem? h1)
  obtain rfl : n' = n := Option.some.inj (e1.symm.trans h2)
  exact ⟨tr.1 _ (List.mem_of_getElem? h2), e2⟩

section Steps
variable [E : EarlyRule] {H : Bytes → Out} (expandA : Rho → Mat) (p : Party) {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}
  {msg : Bytes} (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) {st : Protocol.State M} {j : ℕ} {t : Protocol.AttemptRec M}
  {n : Protocol.NonceRec}
/-- The challenge of an attempt on its true values. -/
def chOf (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes) (t : Protocol.AttemptRec M) (n : Protocol.NonceRec) : Challenge :=
  (highBitsOf a.2 n.X t.P, ctOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 n.X t.P),
    cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 n.X t.P))
/-- The attempt after step 1. -/
def afterOne (msg : Bytes) (t : Protocol.AttemptRec M) : Protocol.AttemptRec M :=
  { t with message := update t.message 0 (some msg), sent1 := some (t.eta 0, (t.tag 0).2.2) }
/-- The attempt after steps 1 and 2. -/
def afterTwo (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (msg : Bytes) (t : Protocol.AttemptRec M)
    (n : Protocol.NonceRec) : Protocol.AttemptRec M :=
  { t with message := update (update t.message 0 (some msg)) 1 (some msg), sent1 := some (t.eta 0, (t.tag 0).2.2),
           challenge := update t.challenge 1 (some (chOf H a s msg t n)),
           sent2 := some (t.eta 1, (t.tag 1).2.2, topBits (responseAt a.2 piece n t (chOf H a s msg t n).2.2 1).2) }
theorem two_steps (f : st.find j = some (t, n)) (tr : TrueAt a.2 piece t n) (hu : Untouched t) (hf : Free n) {α : Type}
    (k : Prog ((World.plain H expandA).Q ⊕ Protocol.Ask M) (Two (World.plain H expandA).R Protocol.Ask.Reply) α) :
    (Prog.ask (.inr (.step1 j msg)) fun _ => Prog.ask (.inr (.step2 j msg m₁)) fun _ => k).serve
        (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece) st =
      k.serve (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece)
        ((st.put j (afterOne msg t)
          (n.serve 0 (some j)) []).put j (afterTwo H a s piece msg t n) ((n.serve 0 (some j)).serve 1 (some j)) [(msg, none)]) := by
  have hAt := noAt p n.roles
  have s1 : Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece (.inr (.step1 j msg)) st = pure (some (t.eta 0, (t.tag 0).2.2),
      st.put j (afterOne msg t) (n.serve 0 (some j)) []) := by
    simp only [Protocol.parties, f]
    rw [if_pos ⟨hAt 1, hu 0, (hf 0).2, (hf 0).1⟩, if_neg (hAt 2)]
    rfl
  have f1 := find_put (t' := (afterOne msg t)) f
    (n.serve 0 (some j)) [] rfl
  have r : received ((⟨p, false⟩ : Corruption).At (n.serve 0 (some j)).roles 1) m₁ (afterOne msg t).sent1 =
      some (t.eta 0, (t.tag 0).2.2) :=
    if_neg (hAt 1)
  have w : (afterOne msg t).maskedW1 - t.eta 0 - (afterOne msg t).eta 1 = highBitsOf a.2 n.X t.P := by
    show t.maskedW1 - t.eta 0 - t.eta 1 = _
    rw [tr.2.1]; abel
  show Protocol.parties _ _ a s piece _ st >>= _ = _
  rw [s1, pure_bind]
  show Protocol.parties _ _ a s piece _ _ >>= _ = _
  simp only [Protocol.parties, f1, r]
  rw [if_pos ⟨hAt 2, hu 1, (hf 1).2⟩, if_pos ⟨Or.inr rfl, by rw [(tr.2.2 0).2]; rfl⟩, w]
  rfl

/-- The attempt after step 3, if `E₁` goes on. -/
def afterThree (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (msg : Bytes) (t : Protocol.AttemptRec M)
    (n : Protocol.NonceRec) : Protocol.AttemptRec M :=
  { afterTwo H a s piece msg t n with
    challenge := update (afterTwo H a s piece msg t n).challenge 0 (some (chOf H a s msg t n)),
    topHeard := some (topBits (responseAt a.2 piece n t (chOf H a s msg t n).2.2 1).2),
    sent3 := some (responseAt a.2 piece n t (chOf H a s msg t n).2.2 0, proverTag t (chOf H a s msg t n).2.2 0) }
theorem step_three (f : st.find j = some (afterTwo H a s piece msg t n, (n.serve 0 (some j)).serve 1 (some j)))
    (tr : TrueAt a.2 piece t n) (hf : Free n) {c : Fin 256 → ℤ} (hc : c = (chOf H a s msg t n).2.2) {v : Piece → ModPair}
    (hv : v = responseAt a.2 piece n t c) : ∃ more,
    Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece (.inr (.step3 j m₂)) st =
      if E.opens (image a.2 s) c (highBitsOf a.2 n.X t.P) ((v 0).2 + (v 2).2) (topBits (v 1).2) then
        pure (some (some (v 0, proverTag t c 0)),
          st.put j (afterThree H a s piece msg t n) (((n.serve 0 (some j)).serve 1 (some j)).spend 0) more)
      else if E.drops (topBits (v 1).2) then pure (none, st.abort ⟨p, false⟩ n.roles 0)
      else pure (some none, st.put j { afterTwo H a s piece msg t n with closed := true }
        (((n.serve 0 (some j)).serve 1 (some j)).serve 0 none) []) := by
  have hAt := noAt p n.roles
  have r : received ((⟨p, false⟩ : Corruption).At ((n.serve 0 (some j)).serve 1 (some j)).roles 2) m₂
    (afterTwo H a s piece msg t n).sent2 = some (t.eta 1, (t.tag 1).2.2, topBits (v 1).2) := by
    rw [hv, hc]; exact if_neg (hAt 2)
  have r' : (afterTwo H a s piece msg t n).message 0 = some msg := rfl
  have w : (afterTwo H a s piece msg t n).maskedW1 - (afterTwo H a s piece msg t n).eta 0 - t.eta 1 = highBitsOf a.2 n.X t.P := by
    show t.maskedW1 - t.eta 0 - t.eta 1 = _
    rw [tr.2.1]; abel
  have hd : digest (World.plain H expandA).hash (.of a (image a.2 s)) msg = pure (fixedMu H (.of a (image a.2 s)) msg) := rfl
  have he (mu w1) : challengeOf (World.plain H expandA).hash mu w1 = pure (ctOf H mu w1, cOf H mu w1) := rfl
  have e1 : cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 n.X t.P) = c := by rw [hc, chOf]
  have e2 : responseAt a.2 piece ((n.serve 0 (some j)).serve 1 (some j)) (afterTwo H a s piece msg t n) c = v := hv.symm
  obtain ⟨more, hm⟩ : ∃ more, logEntry (World.plain H expandA) ⟨p, false⟩ a s ((n.serve 0 (some j)).serve 1 (some j))
    (afterTwo H a s piece msg t n) msg = pure more := ⟨_, rfl⟩
  simp only [Protocol.parties, f, r, r']
  rw [if_pos ⟨hAt 1, rfl, (hf 0).2⟩, if_pos (by show (t.tag 1).2.2 = _; rw [(tr.2.2 1).2]; rfl)]
  simp only [hd, he, pure_bind, w, hm, e1, e2]
  refine ⟨_, if_congr Iff.rfl (congrArg (fun x => pure (some (some (v 0, proverTag t c 0)), st.put j x _ _)) ?_) rfl⟩
  rw [afterThree, ← hc, ← hv, chOf, e1]
  rfl

/-- A close leaves the nonce as it was. -/
theorem closes_step (f : st.find j = some (t, n)) (tr : TrueAt a.2 piece t n) (hu : Untouched t) (hf : Free n)
    (hc : Closes E H a s piece msg t n) (js : List ℕ) : ∃ st' : Protocol.State M,
    (session (.plain H expandA) msg m₁ m₂ m₃ (j :: js)).serve (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece) st =
      (session (.plain H expandA) msg m₁ m₂ m₃ js).serve (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece) st' ∧
    st'.nonces[t.nonce]? = some n ∧ (∀ i ≠ j, st'.attempts[i]? = st.attempts[i]?) ∧
    (TrueRecords a.2 piece st → TrueRecords a.2 piece st') := by
  have hAt := noAt p n.roles
  rw [session, two_steps expandA p m₁ f tr hu hf]
  have f1 := find_put (t' := (afterOne msg t)) f
    (n.serve 0 (some j)) [] rfl
  have v1 := Moves.put (μ := fun _ => True) f [] (t' := (afterOne msg t)) (n' := n.serve 0 (some j)) rfl rfl fun _ _ => .inr trivial
  have f2 := find_put (t' := afterTwo H a s piece msg t n) f1 ((n.serve 0 (some j)).serve 1 (some j)) [(msg, none)] rfl
  have v2 := Moves.put (μ := fun _ => True) f1 [(msg, none)] (t' := afterTwo H a s piece msg t n)
    (n' := (n.serve 0 (some j)).serve 1 (some j)) rfl rfl fun _ _ => .inr trivial
  generalize (st.put j _ _ []).put j _ _ _ = st₂ at f2 v2 ⊢
  have f3 := find_put (t' := { afterTwo H a s piece msg t n with closed := true }) f2
    (((n.serve 0 (some j)).serve 1 (some j)).serve 0 none) [] rfl
  have v3 := Moves.put (μ := fun _ => True) f2 [] (t' := { afterTwo H a s piece msg t n with closed := true })
    (n' := ((n.serve 0 (some j)).serve 1 (some j)).serve 0 none) rfl rfl fun _ _ => .inr trivial
  have s3 : Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece (.inr (.step3 j m₂)) st₂ = pure (some none,
      st₂.put j { afterTwo H a s piece msg t n with closed := true } (((n.serve 0 (some j)).serve 1 (some j)).serve 0 none) []) := by
    obtain ⟨_, e⟩ := step_three expandA p m₂ f2 tr hf
      (c := cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 n.X t.P)) (by rw [chOf])
      (v := fun K => responsePiece a.2 n.g K (n.X K) (t.P K) (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 n.X t.P))
        (keyPieceAt piece n.roles K)) rfl
    unfold Closes at hc
    rw [← tr.1] at hc
    rw [e, if_neg hc.1, if_neg hc.2]
  generalize st₂.put j _ _ [] = st₃ at f3 v3 s3
  have v4 := Moves.put (μ := fun _ => True) f3 [] (t' := { afterTwo H a s piece msg t n with closed := true })
    (n' := (((n.serve 0 (some j)).serve 1 (some j)).serve 0 none).serve 1 none) rfl rfl fun _ _ => .inr trivial
  have back : (((n.serve 0 (some j)).serve 1 (some j)).serve 0 none).serve 1 none = n := by
    obtain ⟨r, X, g, l, sp⟩ := n
    simp only [Protocol.NonceRec.serve, Protocol.NonceRec.mk.injEq, true_and, and_true]
    funext i
    rw [show l i = none from (hf i).1]
    rcases signer_cases i with rfl | rfl <;> rfl
  rw [back] at v4
  refine ⟨_, ?_, (find_iff.1 (find_put (t' := { afterTwo H a s piece msg t n with closed := true }) f3 n [] rfl)).2,
    fun i hi => ?_, fun h => ?_⟩
  · show Protocol.parties _ _ a s piece _ st₂ >>= _ = _
    rw [s3, pure_bind]
    dsimp only
    rw [if_pos rfl]
    show Protocol.parties _ _ a s piece _ st₃ >>= _ = _
    simp only [Protocol.parties, f3]
    rw [if_pos ⟨hAt 2, Or.inr trivial, rfl, (hf 1).2⟩, back]
    rfl
  · rw [v4.attempts.2 i hi, v3.attempts.2 i hi, v2.attempts.2 i hi, v1.attempts.2 i hi]
  · exact v4.trueRecords (v3.trueRecords (v2.trueRecords (v1.trueRecords h)))

/-- An attempt that passes both tests signs. -/
theorem signs_step (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (f : st.find j = some (t, n)) (tr : TrueAt a.2 piece t n) (hu : Untouched t) (hf : Free n)
    (hs : Signs E H a s piece msg t n) (js : List ℕ) : ∃ σ st',
    (session (.plain H expandA) msg m₁ m₂ m₃ (j :: js)).serve (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece) st =
      pure (some σ, st') ∧ accepts (World.plain H expandA).hash 55 (.of a (image a.2 s)) msg σ = pure True := by
  obtain ⟨⟨J, σ, hearly, x, hx⟩, hwhole⟩ := hs
  have ho : settleOut H a.2 s J n.X t.P (fixedMu H (.of a (image a.2 s)) msg) = (x, some σ) := by
    rw [settle_fixed] at hx; exact Prog.ret.inj hx
  have hpo := passOut_of_settle ⟨h1, h2⟩ (congrArg Prod.snd ho)
  have hacc : accepts (World.plain H expandA).hash 55 (.of a (image a.2 s)) msg σ = pure True :=
    Gyre.Online.passOut_valid (s := s) ⟨h1, h2⟩ hpo
  have h2' := congrArg Prod.snd ho
  unfold settleOut at h2'
  dsimp only at h2'
  split_ifs at h2' with ok
  have Fa := facts (c := cOf H (fixedMu H (.of a (image a.2 s)) msg) (w1Of (commit a.2 n.X t.P)))
    (Gyre.Online.bounds _ ⟨h1, h2⟩ _) ok
  have hlead := passOut_hints ⟨h1, h2⟩ hpo
  rw [Fa.nonce] at hlead
  have hAt := noAt p n.roles
  obtain ⟨ch, hch⟩ : ∃ ch, ch = chOf H a s msg t n := ⟨_, rfl⟩
  have hb : highBitsOf a.2 n.X t.P = w1Of (commit a.2 n.X t.P) := rfl
  have c1 : ch.1 = w1Of (commit a.2 n.X t.P) := by rw [hch, ← hb, chOf]
  have c2 : ch.2.2 = cOf H (fixedMu H (.of a (image a.2 s)) msg) (w1Of (commit a.2 n.X t.P)) := by rw [hch, ← hb, chOf]
  obtain ⟨v, hv⟩ : ∃ v, v = responseAt a.2 piece n t ch.2.2 := ⟨_, rfl⟩
  have hsum3 : v 0 + v 1 + v 2 = (psiOf n.X ch.2.2 s, psi'Of (commit a.2 n.X t.P) ch.2.2 s) := by
    rw [← Fin.sum_univ_three, hv]
    unfold responseAt
    rw [tr.1]
    exact sum_responses a.2 n.X t.P _ _ s (by rw [sum_keyPieceAt, hsum])
  have htag (i : Signer) : proverTag t ch.2.2 i = expectedTag t ch.2.2 i (v (pieceOf i)) := by
    rw [hv]; exact proverTag_eq t _ i _ (t.eta i) _ (tr.2.2 i).2 (tr.2.2 i).1
  rw [← tr.1] at hearly h2'
  change _ = hintsTo _ _ (cOf H _ _) σ at hlead
  rw [← c2, ← c1] at ok h2' hlead
  have hexact : Exact8 n.g (psiOf n.X ch.2.2 s) (ditherSum fun K => dither (n.X K)) := fun i =>
    ⟨centred (nonceOf n.X t.P + scale ch.2.2 (modq s.1)) i + maskSum t.P i + (G : ℤ), by
      have := Fa.psi i; rw [← c2, ← tr.1] at this; linarith⟩
  rw [session, two_steps expandA p m₁ f tr hu hf]
  have f2 := find_put (t' := afterTwo H a s piece msg t n) (find_put (t' := (afterOne msg t)) f (n.serve 0 (some j)) [] rfl)
    ((n.serve 0 (some j)).serve 1 (some j)) [(msg, none)] rfl
  generalize (st.put j _ _ []).put j _ _ _ = st₂ at f2 ⊢
  have hlog (n' : Protocol.NonceRec) (t' : Protocol.AttemptRec M) :
    ∃ more, logEntry (World.plain H expandA) ⟨p, false⟩ a s n' t' msg = pure more := ⟨_, rfl⟩
  -- step 3
  let t3 := afterThree H a s piece msg t n
  let n3 := ((n.serve 0 (some j)).serve 1 (some j)).spend 0
  obtain ⟨l3, s3⟩ := step_three expandA p m₂ f2 tr hf (congrArg (·.2.2) hch) hv
  rw [if_pos (by rw [hv, c2]; exact hearly)] at s3
  change _ = pure (_, st₂.put j t3 n3 l3) at s3
  have f3 := find_put (t' := t3) f2 n3 l3 rfl
  generalize st₂.put j t3 n3 l3 = st₃ at f3 s3
  -- step 4
  let o4 : Msg4 := (lowBits7 (v 1).2, (v 1).1, proverTag t ch.2.2 1, dither (n.X 1), maskOf (t.P 1))
  let t4 : Protocol.AttemptRec M := { t3 with sent4 := some (some o4) }
  let n4 := (n3.spend 1).serve 1 none
  obtain ⟨l4, s4⟩ : ∃ l4, Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece (.inr (.step4 j m₃)) st₃ =
      pure (some (some o4), st₃.put j t4 n4 l4) := by
    have r : received ((⟨p, false⟩ : Corruption).At n3.roles 1) m₃ t3.sent3 = some (v 0, proverTag t ch.2.2 0) := by
      rw [hv, hch]; exact if_neg (hAt 1)
    have r' : t3.message 1 = some msg := rfl
    have r'' : t3.challenge 1 = some ch := hch ▸ rfl
    have rv : responseAt a.2 piece n3 t3 ch.2.2 = v := hv ▸ rfl
    obtain ⟨more, hm⟩ := hlog n3 t3
    simp only [Protocol.parties, f3, r, r', r'']
    rw [if_pos ⟨hAt 2, rfl, (hf 1).2⟩, if_pos (by exact htag 0), hm, pure_bind, rv, hsum3, if_pos ok]
    exact ⟨_, rfl⟩
  have f4 := find_put (t' := t4) f3 n4 l4 rfl
  generalize st₃.put j t4 n4 l4 = st₄ at f4 s4
  -- step 5
  obtain ⟨st₅, s5⟩ : ∃ st₅, Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece (.inr (.step5 j none)) st₄ =
      pure (some (some σ), st₅) := by
    have e : maskOf (t.P 0) + maskOf (t.P 1) + maskOf (t.P 2) = maskSum t.P := by funext i; simp [maskSum, Fin.sum_univ_three]
    have e' : update (fun K => dither (n.X K)) 1 (dither (n.X 1)) = fun K => dither (n.X K) :=
      update_eq_self (1 : Piece) fun K => dither (n.X K)
    have r : received ((⟨p, false⟩ : Corruption).At n4.roles 2) none t4.sent4 = some (some o4) := if_neg (hAt 2)
    have r' : t4.message 0 = some msg := rfl
    have r'' : t4.challenge 0 = some ch := hch ▸ rfl
    have r3 : t4.topHeard = some (topBits (v 1).2) := by rw [hv, hch]; rfl
    have rv : responseAt a.2 piece n4 t4 ch.2.2 = v := hv ▸ rfl
    have ra : assemble a.2 (image a.2 s) n4.g ch (psiOf n.X ch.2.2 s, psi'Of (commit a.2 n.X t.P) ch.2.2 s)
        (fun K => dither (n4.X K)) t4.P (dither (n.X 1)) (maskOf (t.P 1)) = σ := by
      change assemble _ _ n.g _ _ (fun K => dither (n.X K)) t.P _ _ = _
      rw [← Option.some.inj h2', assemble, e, e', hch]; rfl
    simp only [Protocol.parties, f4, r, r', r'', r3]
    rw [if_pos ⟨hAt 1, rfl, rfl⟩]
    simp only [o4, rv, joinBits_topBits, Prod.mk.eta, hsum3]
    have tg : proverTag t ch.2.2 1 = expectedTag t4 ch.2.2 1 (v 1) := htag 1
    have hex : Exact8 n4.g (psiOf n.X ch.2.2 s) (ditherSum (update (fun K => dither (n4.X K)) 1 (dither (n.X 1)))) := by
      change Exact8 n.g _ (ditherSum (update (fun K => dither (n.X K)) 1 _))
      rw [e']; exact hexact
    rw [hb, ← c2] at hwhole
    rw [if_pos ⟨inRange_bits _, fun i => mask_range _ i, tg⟩, if_pos ⟨ok, hex⟩, ra, hacc, pure_bind,
      if_pos ⟨hlead.symm, hwhole, trivial⟩]
    exact ⟨_, rfl⟩
  refine ⟨σ, st₅, ?_, hacc⟩
  show Protocol.parties _ _ a s piece _ st₂ >>= _ = _
  rw [s3, pure_bind]
  dsimp only
  rw [if_neg (by simp)]
  show Protocol.parties _ _ a s piece _ st₃ >>= _ = _
  rw [s4, pure_bind]
  show Protocol.parties _ _ a s piece _ st₄ >>= _ = _
  rw [s5, pure_bind]
  rfl
theorem step5_accepts (ok : ∀ t, st.attempts[j]? = some t → ∀ m, t.message 0 = some m → m = msg) :
    Leaves (fun r => ∀ σ : Sig, r.1 = some (some σ) →
        accepts (World.plain H expandA).hash 55 (.of a (image a.2 s)) msg σ = pure True)
      (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece (.inr (.step5 j none)) st) := by
  simp only [Protocol.parties]
  split
  · exact fun _ e => nomatch e
  rename_i t n f
  split
  swap
  · exact fun _ e => nomatch e
  rename_i m _ _ _ e₀ _ _
  obtain rfl := ok t (find_iff.1 f).1 _ e₀
  repeat' split
  all_goals try exact fun _ e => nomatch e
  have ha (σ) : ∃ b, accepts (World.plain H expandA).hash 55 (.of a (image a.2 s)) m σ = pure b := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := ha _
  rw [hb, pure_bind]
  split
  · next w =>
    intro σ e
    obtain rfl := Option.some.inj (Option.some.inj e)
    rw [hb, eq_true w.2.2]
  · exact fun _ e => nomatch e

theorem session_leaves (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (hu : Untouched t)
    (hf : Free n) (hs : Signs E H a s piece msg t n) (after before : List ℕ) : ∀ st : Protocol.State M,
    TrueRecords a.2 piece st → (before ++ j :: after).Nodup → st.find j = some (t, n) →
    (∀ i ∈ before, ∀ t', st.attempts[i]? = some t' → Untouched t' ∧ (t'.nonce = t.nonce → Closes E H a s piece msg t' n)) →
    Leaves (fun r => ∃ σ, r.1 = some σ ∧ accepts (World.plain H expandA).hash 55 (.of a (image a.2 s)) msg σ = pure True)
      ((session (.plain H expandA) msg m₁ m₂ m₃ (before ++ j :: after)).serve
        (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece) st) := by
  induction before with
  | nil =>
    intro st tr _ f _
    obtain ⟨σ, st', e, ha⟩ := signs_step expandA p m₁ m₂ m₃ h1 h2 hsum f (trueAt tr f) hu hf hs after
    rw [List.nil_append, e]
    exact ⟨σ, rfl, ha⟩
  | cons i before ih =>
    intro st tr nd f hb
    rw [List.cons_append, List.nodup_cons] at nd
    have go (st' : Protocol.State M) (tr' : TrueRecords a.2 piece st') (e1 : ∀ k ≠ i, st'.attempts[k]? = st.attempts[k]?)
        (e2 : st'.nonces[t.nonce]? = some n) := ih st' tr' nd.2
      (find_iff.2 ⟨(e1 j fun e => nd.1 (by simp [e])).trans (find_iff.1 f).1, e2⟩) fun k hk t' ht =>
        hb k (List.mem_cons_of_mem _ hk) t' ((e1 k fun e => nd.1 (by simp [← e, hk])).symm.trans ht)
    by_cases same : ∃ t', st.attempts[i]? = some t' ∧ t'.nonce = t.nonce
    · obtain ⟨t', e1, e2⟩ := same
      have f' : st.find i = some (t', n) := find_iff.2 ⟨e1, e2 ▸ (find_iff.1 f).2⟩
      obtain ⟨u, c⟩ := hb i List.mem_cons_self t' e1
      obtain ⟨st', e, a1, a2, a3⟩ := closes_step expandA p m₁ m₂ m₃ f' (trueAt tr f') u hf (c e2) (before ++ j :: after)
      rw [List.cons_append, e]
      exact go st' (a3 tr) a2 (e2 ▸ a1)
    let Inv (st' : Protocol.State M) : Prop := TrueRecords a.2 piece st' ∧ (∀ k ≠ i, st'.attempts[k]? = st.attempts[k]?) ∧
      st'.nonces[t.nonce]? = some n ∧ (∀ t', st'.attempts[i]? = some t' → t'.nonce ≠ t.nonce) ∧
      ∀ t', st'.attempts[i]? = some t' → ∀ m, t'.message 0 = some m → m = msg
    have step {x : Protocol.Ask M} (hx : stepOn x = some i) (hm : ∀ m, x = .step1 i m → m = msg) {u} (hu : Inv u) :
        Leaves (fun r => Inv r.2) (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece (.inr x) u) :=
      leaves_mono (moves _ _ a s piece hx u) fun r h => ⟨h.trueRecords hu.1, fun k hk => (h.attempts.2 k hk).trans (hu.2.1 k hk),
        h.free hu.2.2.2.1 hu.2.2.1 hf, h.away hu.2.2.2.1, (h.mono hm).message hu.2.2.2.2⟩
    have i0 : Inv st := ⟨tr, fun _ _ => rfl, (find_iff.1 f).2, fun t' e1 e2 => same ⟨t', e1, e2⟩, fun t' e m hm =>
      absurd (((hb i List.mem_cons_self t' e).1 0).symm.trans hm) (by simp)⟩
    rw [List.cons_append, session]
    refine leaves_bind.2 (leaves_mono (step rfl (fun m e => by cases e; rfl) i0) fun _ i1 => ?_)
    refine leaves_bind.2 (leaves_mono (step rfl (fun m e => by cases e) i1) fun _ i2 => ?_)
    refine leaves_bind.2 (leaves_mono (step rfl (fun m e => by cases e) i2) fun r i3 => ?_)
    dsimp only
    split
    · exact leaves_bind.2 (leaves_mono (step rfl (fun m e => by cases e) i3) fun _ i4 => go _ i4.1 i4.2.1 i4.2.2.1)
    refine leaves_bind.2 (leaves_mono (step rfl (fun m e => by cases e) i3) fun _ i4 => ?_)
    refine leaves_bind.2 (leaves_mono (leaves_and (step rfl (fun m e => by cases e) i4) (step5_accepts expandA p i4.2.2.2.2)) ?_)
    rintro ⟨_ | _ | σ, u⟩ ⟨i5, ha⟩
    exacts [go _ i5.1 i5.2.1 i5.2.2.1, go _ i5.1 i5.2.1 i5.2.2.1, ⟨σ, rfl, ha σ rfl⟩]
/-- The steps of attempt `i` keep a property that each move on `i` keeps, and the session goes on from there or ends. -/
theorem session_step {I : Protocol.State M → Prop} {Φ : Option Sig × Protocol.State M → Prop} {i : ℕ} {js : List ℕ}
    (keep : ∀ u u', Moves (fun _ => True) i u u' → I u → I u') (hI : I st) (stop : ∀ σ u, I u → Φ (some σ, u))
    (go : ∀ u, I u → Leaves Φ ((session (.plain H expandA) msg m₁ m₂ m₃ js).serve
      (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece) u)) :
    Leaves Φ ((session (.plain H expandA) msg m₁ m₂ m₃ (i :: js)).serve
      (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece) st) := by
  have step {x : Protocol.Ask M} (hx : stepOn x = some i) {u} (hu : I u) :
      Leaves (fun r => I r.2) (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece (.inr x) u) :=
    leaves_mono (moves _ _ a s piece hx u) fun r h => keep _ _ (h.mono fun _ _ => trivial) hu
  rw [session]
  refine leaves_bind.2 (leaves_mono (step rfl hI) fun _ i1 => ?_)
  refine leaves_bind.2 (leaves_mono (step rfl i1) fun _ i2 => ?_)
  refine leaves_bind.2 (leaves_mono (step rfl i2) fun r i3 => ?_)
  dsimp only
  split
  · exact leaves_bind.2 (leaves_mono (step rfl i3) fun _ i4 => go _ i4)
  refine leaves_bind.2 (leaves_mono (step rfl i3) fun _ i4 => leaves_bind.2 (leaves_mono (step rfl i4) ?_))
  rintro ⟨_ | _ | σ, u⟩ i5
  exacts [go _ i5, go _ i5, stop σ u i5]
theorem session_inv {I : Protocol.State M → Prop} (js : List ℕ)
    (keep : ∀ i ∈ js, ∀ u u', Moves (fun _ => True) i u u' → I u → I u') : ∀ st, I st →
    Leaves (fun r => I r.2) ((session (.plain H expandA) msg m₁ m₂ m₃ js).serve
      (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece) st) := by
  induction js with
  | nil => exact fun _ h => h
  | cons i js ih =>
    exact fun st h => session_step expandA p m₁ m₂ m₃ (keep i List.mem_cons_self) h (fun _ _ h => h)
      (ih fun j hj => keep j (List.mem_cons_of_mem _ hj))
theorem session_free {k : ℕ} (hf : Free n) (js : List ℕ) : ∀ st : Protocol.State M, TrueRecords a.2 piece st → js.Nodup →
    st.nonces[k]? = some n → (∀ j ∈ js, ∀ t ∈ st.attempts[j]?, t.nonce = k → Untouched t ∧ Closes E H a s piece msg t n) →
    Leaves (fun r => r.2.nonces[k]? = some n) ((session (.plain H expandA) msg m₁ m₂ m₃ js).serve
      (Protocol.parties (.plain H expandA) ⟨p, false⟩ a s piece) st) := by
  induction js with
  | nil => exact fun _ _ _ h _ => h
  | cons i js ih =>
    intro st tr nd hn hb
    rw [List.nodup_cons] at nd
    have go (st' : Protocol.State M) (tr' : TrueRecords a.2 piece st') (e1 : ∀ j ≠ i, st'.attempts[j]? = st.attempts[j]?)
        (e2 : st'.nonces[k]? = some n) := ih st' tr' nd.2 e2 fun j hj t ht =>
      hb j (List.mem_cons_of_mem _ hj) t ((e1 j fun e => nd.1 (e ▸ hj)).symm.trans ht)
    by_cases same : ∃ t, st.attempts[i]? = some t ∧ t.nonce = k
    · obtain ⟨t, e1, rfl⟩ := same
      have f : st.find i = some (t, n) := find_iff.2 ⟨e1, hn⟩
      obtain ⟨u, c⟩ := hb i List.mem_cons_self t e1 rfl
      obtain ⟨st', e, a1, a2, a3⟩ := closes_step expandA p m₁ m₂ m₃ f (trueAt tr f) u hf c js
      rw [e]
      exact go st' (a3 tr) a2 a1
    exact session_step expandA p m₁ m₂ m₃ (I := fun u => TrueRecords a.2 piece u ∧ (∀ j ≠ i, u.attempts[j]? = st.attempts[j]?) ∧
        u.nonces[k]? = some n ∧ ∀ t, u.attempts[i]? = some t → t.nonce ≠ k)
      (fun u u' h hu => ⟨h.trueRecords hu.1, fun j hj => (h.attempts.2 j hj).trans (hu.2.1 j hj), h.free hu.2.2.2 hu.2.2.1 hf,
        h.away hu.2.2.2⟩) ⟨tr, fun _ _ => rfl, hn, fun t e1 e2 => same ⟨t, e1, e2⟩⟩ (fun _ _ h => h.2.2.1)
      fun u h => go u h.1 h.2.1 h.2.2.1
end Steps

variable {F : Field₂}
/-- The steps of a session go to signing's parties, and leave the engine's state as it is. -/
theorem serve_session [EarlyRule] (G : Ctx F M) (W : World) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3)
    (z : RState F M) (js : List ℕ) : ∀ st : Protocol.State M,
    (Net.signing (F := F) (session W msg m₁ m₂ m₃ js)).serve (G.eng W) (z, st) = (fun r => (r.1, z, r.2)) <$>
      ((session W msg m₁ m₂ m₃ js).serve (Protocol.parties W G.c G.a G.s G.piece) st).via
        fun y => call (R := Two W.R (Call.Reply F M)) (Sum.inl y) := by
  induction js with
  | nil => exact fun _ => rfl
  | cons j js ih =>
    intro st
    rw [session]
    refine serve_step G W z _ (fun _ => rfl) _ (fun _ st => ?_) st
    refine serve_step G W z _ (fun _ => rfl) _ (fun _ st => ?_) st
    refine serve_step G W z _ (fun _ => rfl) _ (fun r st => ?_) st
    split
    · exact serve_step G W z _ (fun _ => rfl) _ (fun _ => ih) st
    refine serve_step G W z _ (fun _ => rfl) _ (fun _ st => ?_) st
    refine serve_step G W z _ (fun _ => rfl) _ (fun r st => ?_) st
    obtain _ | _ | σ := r
    exacts [ih st, ih st, rfl]
theorem on_session [E : EarlyRule] (o : (x : Call F M) → Call.Reply F M x) (H : Bytes → Out) (expandA : Rho → Mat) (G : Ctx F M)
    {p : Party} (hc : G.c = ⟨p, false⟩) {msg : Bytes} (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) {js : List ℕ} (z : RState F M)
    {st : Protocol.State M} (h1 : size G.s.1 ≤ 4) (h2 : size G.s.2 ≤ 4) (h3 : ∑ p, G.piece p = (modq G.s.1, modq G.s.2))
    (tr : TrueRecords G.a.2 G.piece st) (hs : SomeSigns E H G.a G.s G.piece msg st js) :
    On o (fun r => ∃ σ, r.1 = some σ ∧ accepts (World.plain H expandA).hash 55 (.of G.a (image G.a.2 G.s)) msg σ = pure True)
      ((Net.signing (session (.plain H expandA) msg m₁ m₂ m₃ js)).serve (G.eng (.plain H expandA)) (z, st)) := by
  obtain ⟨nd, before, j, after, t, n, rfl, f, hu, hf, hs, hb⟩ := hs
  rw [serve_session, on_map, hc]
  exact on_world o (session_leaves expandA p m₁ m₂ m₃ h1 h2 h3 hu hf hs after before st tr nd f hb)

theorem sessionSigns : SessionSigns := by
  intro E H expandA F M Fpr key p a s piece msg m₁ m₂ m₃ js z st h1 h2 h3 tr hs W
  exact leaves_aside _ fun o => on_session o H expandA ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩ rfl m₁ m₂ m₃ z h1 h2 h3 tr hs
theorem sessionKeeps : SessionKeeps := by
  intro E H expandA F M Fpr key p a s piece msg m₁ m₂ m₃ js z st tr nd W
  refine leaves_aside _ fun o => (congrArg (On o _)
    (serve_session ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩ W msg m₁ m₂ m₃ z js st)).mpr ((on_map o).2 (on_world o ?_))
  have one := session_inv (H := H) (a := a) (s := s) (piece := piece) (msg := msg) expandA p m₁ m₂ m₃
    (I := fun u => u.nonces.map valuesOf = st.nonces.map valuesOf ∧ TrueRecords a.2 piece u ∧
      ∀ j ∉ js, u.attempts[j]? = st.attempts[j]?) js
    (fun i hi u u' h hu => ⟨h.nonces.trans hu.1, h.trueRecords hu.2.1,
      fun j hj => (h.attempts.2 j fun e => hj (e ▸ hi)).trans (hu.2.2 j hj)⟩) st ⟨rfl, tr, fun _ _ => rfl⟩
  have two := leaves_forall fun x : {x : ℕ × Protocol.NonceRec // st.nonces[x.1]? = some x.2 ∧ Free x.2 ∧
      ∀ j ∈ js, ∀ t ∈ st.attempts[j]?, t.nonce = x.1 → Untouched t ∧ Closes E H a s piece msg t x.2} =>
    session_free expandA p m₁ m₂ m₃ x.2.2.1 js st tr nd x.2.1 x.2.2.2
  exact leaves_mono (leaves_and one two) fun r h => ⟨rfl, fun _ _ => Recorded.kept h.1.1, h.1.2.1, h.1.2.2,
    fun k n h1 h2 h3 => h.2 ⟨(k, n), h1, h2, h3⟩⟩
theorem batchSigns (K : Known) : BatchSigns := by
  intro E H expandA F M Fpr key p a s piece plan msg m₁ m₂ m₃ js z st h1 h2 h3 tr ok stock W
  refine leaves_aside _ fun o => ?_
  rw [serve_seq]
  refine on_seq o (Ctx.on_honest (G := ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩) o W K (fun _ _ => (not_at _ _ _).1) ok stock) ?_
  rintro ⟨x, z', st'⟩ ⟨rq, sd, b, rfl, rfl, hd⟩
  dsimp only at hd ⊢
  have tr' := trueRecords_joined sd ok stock tr
  have new (k) (hk : k < rq.plan.attempts.length) : ∃ t n, (joined a.2 piece Fpr key rq sd z st).find (st.attempts.length + k) =
      some (t, n) ∧ Untouched t ∧ (rq.plan.placeOf k < rq.plan.fresh → Free n) := by
    obtain ⟨t, ht, u, hn⟩ : ∃ t, (joined a.2 piece Fpr key rq sd z st).attempts[st.attempts.length + k]? = some t ∧ Untouched t ∧
        (rq.plan.placeOf k < rq.plan.fresh → t.nonce = st.nonces.length + rq.plan.placeOf k) := by
      simp only [joined, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_range hk, Option.map_some]
      exact ⟨_, rfl, fun _ => rfl, fun h => if_pos h⟩
    obtain ⟨n, e, -⟩ := tr'.2 t (List.mem_of_getElem? ht)
    refine ⟨t, n, find_iff.2 ⟨ht, e⟩, u, fun h => ?_⟩
    simp only [hn h, joined, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range h, Option.map_some] at e
    obtain rfl := Option.some.inj e
    exact fun _ => ⟨rfl, rfl⟩
  rw [serve_seq]
  by_cases hx : Unused z sd ∧ SomeSigns E H a s piece msg (joined a.2 piece Fpr key rq sd z st) js
  · obtain rfl : st' = _ := (hd hx.1).2.delivered.records
    exact on_seq o (on_session o H expandA ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩ rfl m₁ m₂ m₃ z' h1 h2 h3 tr' hx.2)
      fun r hr => ⟨rq, sd, b, rfl, rfl, fun _ => ⟨new, fun _ => hr⟩⟩
  · exact on_seq o (on_true o _) fun r _ => ⟨rq, sd, b, rfl, rfl, fun hu => ⟨new, fun h => absurd ⟨hu, h⟩ hx⟩⟩
end Nunatak.Engine.Delivery
