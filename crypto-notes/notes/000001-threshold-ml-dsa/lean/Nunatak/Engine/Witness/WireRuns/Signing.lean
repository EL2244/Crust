import Nunatak.Engine.Witness.WireRuns.Steps
/-! # The five steps under each corruption

On one nonce and one attempt with true records whose values pass both tests, each step of an honest signer that receives the
true message sends the true message. So the five steps give the attempt's signature, with two honest signers or beside a
corrupt one that sends the true messages, and the log holds it. -/
noncomputable section
namespace Nunatak.Engine.Wire.Carried
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 8000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair)
  (piece : Party → ModPair) (roles : Roles) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (msg : Bytes)

/-- What both tests give on true values: the challenge `ch`, the responses `v` of the pieces, and the signature `σ`. -/
structure Passing (ch : Challenge) (v : Piece → ModPair) (σ : Sig) : Prop where
  high : ch.1 = highBitsOf a.2 X P
  hash : (digest (World.plain H E).hash (.of a (image a.2 s)) msg >>= fun mu => challengeOf (World.plain H E).hash mu ch.1) = pure ch.2
  resp : ∀ K, responsePiece a.2 (gOf X) K (X K) (P K) ch.2.2 (keyPieceAt piece roles K) = v K
  early : EarlyRule.opens (image a.2 s) ch.2.2 ch.1 ((v 0).2 + (v 2).2) (topBits (v 1).2)
  pass : Nunatak.Passes (image a.2 s) ch.2.2 (ch.1, (v 0 + v 1 + v 2).2, (v 0 + v 1 + v 2).1)
  exact : Exact8 (gOf X) (v 0 + v 1 + v 2).1 (ditherSum (update (fun K => dither (X K)) 1 (dither (X 1))))
  sig : assemble a.2 (image a.2 s) (gOf X) ch (v 0 + v 1 + v 2) (fun K => dither (X K)) P (dither (X 1)) (maskOf (P 1)) = σ
  leads : LeadsBack a.2 (image a.2 s) ch σ
  whole : Whole ch.2.2
  accepted : accepts (World.plain H E).hash 55 (.of a (image a.2 s)) msg σ = pure True
  out : ∀ J, (settleOut H a.2 s J X P (fixedMu H (.of a (image a.2 s)) msg)).2 = some σ
variable {H a s piece roles X P msg} in
theorem passing (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) {J σ}
    (h : PassesBoth ‹_› H a s piece roles J X P msg σ)
    (hw : Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P))) :
    ∃ ch v, Passing H E a s piece roles X P msg ch v σ := by
  have e0 : highBitsOf a.2 X P = w1Of (commit a.2 X P) := rfl
  unfold PassesBoth at h
  dsimp only at h
  obtain ⟨hearly, x, hx⟩ := h
  have ho : (settleOut H a.2 s J X P (fixedMu H (.of a (image a.2 s)) msg)).2 = some σ := by
    rw [Nunatak.settle_fixed] at hx; exact congrArg Prod.snd (Prog.ret.inj hx)
  have hpo := passOut_of_settle ⟨h1, h2⟩ ho
  have hacc : accepts (World.plain H E).hash 55 (.of a (image a.2 s)) msg σ = pure True :=
    Gyre.Online.passOut_valid (s := s) ⟨h1, h2⟩ hpo
  have out (J') := (Reaches.settleOut_snd a.2 J' J _).trans ho
  have hash (w) : (digest (World.plain H E).hash (.of a (image a.2 s)) msg >>= fun mu => challengeOf (World.plain H E).hash mu w) =
      pure (ctOf H (fixedMu H (.of a (image a.2 s)) msg) w, cOf H (fixedMu H (.of a (image a.2 s)) msg) w) := rfl
  unfold settleOut at ho
  dsimp only at ho
  split_ifs at ho with ok
  have lead := passOut_hints ⟨h1, h2⟩ hpo
  have facts := facts (c := cOf H (fixedMu H (.of a (image a.2 s)) msg) (w1Of (commit a.2 X P))) (Gyre.Online.bounds _ ⟨h1, h2⟩ _) ok
  rw [facts.nonce] at lead
  have psi := facts.psi
  have sum (c) := sum_responses a.2 X P c (keyPieceAt piece roles) s (by rw [sum_keyPieceAt, hsum])
  simp only [Fin.sum_univ_three, show x's a.2 X (fun K => maskImage a.2 (P K)) (fun K => dither'Of (P K)) = commit a.2 X P from rfl] at sum
  have e : maskOf (P 0) + maskOf (P 1) + maskOf (P 2) = maskSum P := by funext i; simp [maskSum, Fin.sum_univ_three]
  have e' : update (fun K => dither (X K)) 1 (dither (X 1)) = fun K => dither (X K) := update_eq_self (1 : Piece) fun K => dither (X K)
  replace lead : w1Of (commit a.2 X P) = hintsTo a.2 (image a.2 s) (cOf H (fixedMu H (.of a (image a.2 s)) msg)
    (w1Of (commit a.2 X P))) σ := lead
  rw [← e0] at ok ho lead psi
  specialize hash (highBitsOf a.2 X P)
  clear facts hpo hx e0
  generalize fixedMu H (.of a (image a.2 s)) msg = mu at ok ho hw hearly hash lead psi
  generalize hw1 : highBitsOf a.2 X P = w at *
  generalize cOf H mu w = c at *
  generalize ctOf H mu w = ct at *
  refine ⟨(w, ct, c), fun K => responsePiece a.2 (gOf X) K (X K) (P K) c (keyPieceAt piece roles K),
    hw1.symm, hash, fun _ => rfl, hearly, ?_, ?_, ?_, lead.symm, hw, hacc, out⟩
  · simp only [sum]; exact ok
  · simp only [sum, e']
    exact fun i => ⟨centred (nonceOf X P + scale c (modq s.1)) i + maskSum P i + (G : ℤ), by linarith [psi i]⟩
  · simp only [sum, assemble, e, e']; exact Option.some.inj ho

variable {H E a s piece roles X P msg} {ch : Challenge} {v : Piece → ModPair} {σ : Sig}
/-- The nonce and the attempt hold true values under true tags. -/
structure Sound (roles : Roles) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (ch : Challenge) (v : Piece → ModPair)
    (n : Protocol.NonceRec) (t : Protocol.AttemptRec M) : Prop where
  (nonce : t.nonce = 0) (roles : n.roles = roles) (pieces : n.X = X) (g : n.g = gOf X) (masks : t.P = P)
  high : t.maskedW1 = ch.1 + t.eta 0 + t.eta 1
  mac : ∀ i, (t.tag i).2.2 = M.tag (t.key i).2.2 (t.eta i)
  tag : ∀ i, proverTag t ch.2.2 i = expectedTag t ch.2.2 i (v (pieceOf i))
section Steps
variable (p : Passing H E a s piece roles X P msg ch v σ) (c : Corruption) {b : List BatchRec} {n : Protocol.NonceRec}
  {t : Protocol.AttemptRec M} {l : Log} (h : Sound roles X P ch v n t)
include h
omit [EarlyRule] in
theorem Sound.find : Protocol.State.find ⟨b, [n], [t], l⟩ 0 = some (t, n) := by simp [Protocol.State.find, h.nonce]
theorem Sound.step1 (hc : ¬ c.At roles 1) (e : t.message 0 = none ∧ n.spent 0 = false ∧ n.live 0 = none) :
    ∃ l', Protocol.parties (.plain H E) c a s piece (.inr (.step1 0 msg)) ⟨b, [n], [t], l⟩ = pure (some (t.eta 0, (t.tag 0).2.2),
      ⟨b, [n.serve 0 (some 0)], [{ t with message := update t.message 0 (some msg), sent1 := some (t.eta 0, (t.tag 0).2.2) }], l'⟩) := by
  simp only [Protocol.parties, h.find, h.roles]
  rw [if_pos ⟨hc, e⟩]
  simp only [Protocol.State.put, h.nonce, List.set_cons_zero]
  exact ⟨_, rfl⟩
include p
theorem Sound.resp : responseAt a.2 piece n t ch.2.2 = v := by
  funext K; rw [responseAt, h.roles, h.pieces, h.g, h.masks, p.resp]
theorem Sound.log : logEntry (.plain H E) c a s n t msg = pure [(msg, some σ)] := by
  rw [Reaches.logEntry_eq, h.pieces, h.masks, p.out]; rfl
theorem Sound.step2 (hc : ¬ c.At roles 2) (e : t.message 1 = none ∧ n.spent 1 = false) {m}
    (r : received (c.At roles 1) m t.sent1 = some (t.eta 0, (t.tag 0).2.2)) (same : c.At roles 1 ∨ t.message 0 = some msg) :
    ∃ l', Protocol.parties (.plain H E) c a s piece (.inr (.step2 0 msg m)) ⟨b, [n], [t], l⟩ =
      pure (some (t.eta 1, (t.tag 1).2.2, topBits (v 1).2), ⟨b, [n.serve 1 (some 0)], [{ t with
        message := update t.message 1 (some msg), challenge := update t.challenge 1 (some ch),
        sent2 := some (t.eta 1, (t.tag 1).2.2, topBits (v 1).2) }], l'⟩) := by
  simp only [Protocol.parties, h.find, h.roles, r]
  rw [if_pos ⟨hc, e⟩, if_pos ⟨same, h.mac 0⟩, show t.maskedW1 - t.eta 0 - t.eta 1 = ch.1 by rw [h.high]; abel, ← bind_assoc, p.hash,
    pure_bind, h.resp p]
  simp only [Protocol.State.put, h.nonce, List.set_cons_zero]
  exact ⟨_, rfl⟩
theorem Sound.step3 (hc : ¬ c.At roles 1) (e : n.live 0 = some 0 ∧ n.spent 0 = false) {m}
    (r : received (c.At roles 2) m t.sent2 = some (t.eta 1, (t.tag 1).2.2, topBits (v 1).2)) (r' : t.message 0 = some msg) :
    Protocol.parties (.plain H E) c a s piece (.inr (.step3 0 m)) ⟨b, [n], [t], l⟩ =
      pure (some (some (v 0, proverTag t ch.2.2 0)), ⟨b, [n.spend 0], [{ t with
        challenge := update t.challenge 0 (some ch), topHeard := some (topBits (v 1).2),
        sent3 := some (v 0, proverTag t ch.2.2 0) }], (if c.role roles = 2 then [(msg, some σ)] else []) ++ l⟩) := by
  simp only [Protocol.parties, h.find, h.roles, r, r']
  rw [if_pos ⟨hc, e⟩, if_pos (h.mac 1), show t.maskedW1 - t.eta 0 - t.eta 1 = ch.1 by rw [h.high]; abel, ← bind_assoc, p.hash,
    pure_bind, h.resp p, if_pos p.early, h.log p c, pure_bind]
  simp only [Protocol.State.put, h.nonce, List.set_cons_zero]
theorem Sound.step4 (hc : ¬ c.At roles 2) (e : n.live 1 = some 0 ∧ n.spent 1 = false) {m}
    (r : received (c.At roles 1) m t.sent3 = some (v 0, proverTag t ch.2.2 0)) (r' : t.message 1 = some msg)
    (r'' : t.challenge 1 = some ch) :
    Protocol.parties (.plain H E) c a s piece (.inr (.step4 0 m)) ⟨b, [n], [t], l⟩ =
      pure (some (some (lowBits7 (v 1).2, (v 1).1, proverTag t ch.2.2 1, dither (X 1), maskOf (P 1))),
        ⟨b, [(n.spend 1).serve 1 none], [{ t with
          sent4 := some (some (lowBits7 (v 1).2, (v 1).1, proverTag t ch.2.2 1, dither (X 1), maskOf (P 1))) }], [(msg, some σ)] ++ l⟩) := by
  simp only [Protocol.parties, h.find, h.roles, r, r', r'']
  rw [if_pos ⟨hc, e⟩, if_pos (show proverTag t ch.2.2 0 = expectedTag t ch.2.2 0 (v 0) from h.tag 0), h.resp p, h.log p c, pure_bind, if_pos p.pass]
  simp only [Protocol.State.put, h.nonce, List.set_cons_zero, h.pieces, h.masks]
theorem Sound.step5 (hc : ¬ c.At roles 1) (e : n.live 0 = some 0 ∧ n.spent 0 = true) {m}
    (r : received (c.At roles 2) m t.sent4 =
      some (some (lowBits7 (v 1).2, (v 1).1, proverTag t ch.2.2 1, dither (X 1), maskOf (P 1))))
    (r₁ : t.message 0 = some msg) (r₂ : t.challenge 0 = some ch) (r₃ : t.topHeard = some (topBits (v 1).2)) :
    Protocol.parties (.plain H E) c a s piece (.inr (.step5 0 m)) ⟨b, [n], [t], l⟩ =
      pure (some (some σ), ⟨b, [n.serve 0 none], [t], l⟩) := by
  simp only [Protocol.parties, h.find, h.roles, r, r₁, r₂, r₃]
  rw [if_pos ⟨hc, e⟩]
  simp only [h.resp p, joinBits_topBits, Prod.mk.eta, h.g, h.pieces, h.masks, p.sig, p.accepted, pure_bind]
  rw [if_pos ⟨inRange_bits _, fun i => mask_range _ i, h.tag 1⟩, if_pos ⟨p.pass, p.exact⟩, if_pos ⟨p.leads, p.whole, trivial⟩]
  simp only [Protocol.State.put, h.nonce, List.set_cons_zero, List.nil_append]
end Steps
omit [EarlyRule] in
theorem Sound.of {n n' : Protocol.NonceRec} {t t' : Protocol.AttemptRec M} (h : Sound roles X P ch v n t)
    (e : n'.roles = n.roles ∧ n'.X = n.X ∧ n'.g = n.g := by exact ⟨rfl, rfl, rfl⟩)
    (e' : (t'.batch, t'.nonce, t'.P, t'.eta, t'.maskedW1, t'.key, t'.tag) = (t.batch, t.nonce, t.P, t.eta, t.maskedW1, t.key, t.tag) :=
      by rfl) : Sound roles X P ch v n' t' := by
  simp only [Prod.mk.injEq] at e'
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e'
  exact ⟨e₂ ▸ h.nonce, e.1 ▸ h.roles, e.2.1 ▸ h.pieces, e.2.2 ▸ h.g, e₃ ▸ h.masks, by rw [e₄, e₅, h.high],
    fun i => by rw [e₄, e₆, e₇, h.mac], fun i => by simpa only [proverTag, expectedTag, e₁, e₆, e₇] using h.tag i⟩

theorem serve_sign (G : Ctx F M) (W : World) (z : RState F M) {x : Protocol.Ask M} {k : x.Reply → Net W F M (Option Sig)} {st y st'}
    (e : Protocol.parties W G.c G.a G.s G.piece (.inr x) st = pure (y, st'))
    (hx : x matches .step1 .. | .step2 .. | .step3 .. | .step4 .. | .step5 .. := by rfl) :
    (Net.ask (.sign x) >>= k).serve (G.eng W) (z, st) = (k y).serve (G.eng W) (z, st') := by
  have : G.eng W (.inr (.sign x)) (z, st) = (fun r => (r.1, z, r.2)) <$> (Protocol.parties W G.c G.a G.s G.piece (.inr x) st).via
      fun y => call (R := Two W.R (Call.Reply F M)) (Sum.inl y) := by cases x <;> first | rfl | cases hx
  rw [serve_seq, Net.ask, serve_call, this, e]
  rfl
/-- No signer has used the nonce or the attempt. -/
def Unspent (n : Protocol.NonceRec) (t : Protocol.AttemptRec M) : Prop :=
  (∀ i, n.live i = none) ∧ (∀ i, n.spent i = false) ∧ ∀ i, t.message i = none
variable (p : Passing H E a s piece roles X P msg ch v σ) {c : Corruption} {b : List BatchRec} {n : Protocol.NonceRec}
  {t : Protocol.AttemptRec M} (h : Sound roles X P ch v n t) (u : Unspent n t) (Fpr : PairKey → Sid → Seed F M)
  (key : Party → PairKey) (z : RState F M)
include p h u
/-- **Two honest signers sign**, whether or not the dealer is corrupt. -/
theorem sign_honest (hh : ∀ i, ¬ c.At roles (roleOf i)) (m₁ m₂ m₃) : ∃ st, (msg, some σ) ∈ st.log ∧
    (Net.signing (F := F) (deliver (.plain H E) msg m₁ m₂ m₃)).serve (Ctx.eng ⟨c, a, s, piece, Fpr, key⟩ (.plain H E))
      (z, ⟨b, [n], [t], []⟩) = pure (some σ, z, st) := by
  obtain ⟨l₁, s₁⟩ := h.step1 (H := H) (E := E) (a := a) (s := s) (piece := piece) (msg := msg) (b := b) (l := []) c (hh 0)
    ⟨u.2.2 0, u.2.1 0, u.1 0⟩
  obtain ⟨l₂, s₂⟩ := Sound.step2 p c (b := b) (l := l₁) (h.of (n' := n.serve 0 (some 0))
    (t' := { t with message := update t.message 0 (some msg), sent1 := some (t.eta 0, (t.tag 0).2.2) })) (hh 1)
    ⟨u.2.2 1, u.2.1 1⟩ (m := m₁) (if_neg (hh 0)) (.inr rfl)
  have ask {x k} {st : Protocol.State M} {y st'} (e : Protocol.parties (.plain H E) c a s piece x st = pure (y, st')) :
      (Prog.ask x k : Prog _ _ (Option Sig)).serve (Protocol.parties (.plain H E) c a s piece) st =
        (k y).serve (Protocol.parties (.plain H E) c a s piece) st' := by
    rw [Prog.serve, e]; rfl
  suffices ∃ st, (msg, some σ) ∈ st.log ∧ (deliver (.plain H E) msg m₁ m₂ m₃).serve (Protocol.parties (.plain H E) c a s piece)
      ⟨b, [n], [t], []⟩ = pure (some σ, st) by
    obtain ⟨st, l, e⟩ := this
    rw [serve_deliver, e]
    exact ⟨st, l, rfl⟩
  apply Exists.intro
  constructor
  swap
  · refine Eq.trans (ask s₁) (Eq.trans (ask s₂) ?_)
    refine Eq.trans (ask (Sound.step3 p c (by exact h.of) (hh 0) (by exact ⟨rfl, u.2.1 0⟩) (by exact if_neg (hh 1)) (by rfl))) ?_
    refine Eq.trans (ask (Sound.step4 p c (by exact h.of) (hh 1) (by exact ⟨rfl, u.2.1 1⟩) (by exact if_neg (hh 0)) (by rfl)
      (by rfl))) ?_
    exact Eq.trans (ask (Sound.step5 p c (by exact h.of) (hh 0) (by exact ⟨rfl, rfl⟩) (by exact if_neg (hh 1)) (by rfl) (by rfl)
      (by rfl))) rfl
  · exact List.mem_cons_self
/-- **A corrupt signer that holds true values signs with the honest one.** -/
theorem sign_beside {me : Signer} (hc : c = ⟨roles (roleOf me), true⟩) {I : Inputs F M} {part st} {own : Party → ModPair}
    (e₀ : I.me = me) (e₁ : (I.seedD I.sid).eta 0 = t.eta me) {tags} (e : Part.tags F M part = some tags)
    (e₂ : tags.1 = t.batch.keyTag me) (e₃ : tags.2 0 = t.tag me) (e₄ : I.w1Hat st 0 = t.maskedW1) (e₅ : I.gFresh st 0 = gOf X)
    (e₆ : (I.seedD I.sid).nonce 0 = X (pieceOf me) ∧ (I.seedD I.sid).attempt 0 = P (pieceOf me))
    (e₇ : (I.seedC I.sid).nonce 0 = X 2 ∧ (I.seedC I.sid).attempt 0 = P 2)
    (e₈ : keyPieceAt own I.rq.plan.roles (pieceOf me) = keyPieceAt piece roles (pieceOf me))
    (e₉ : keyPieceAt own I.rq.plan.roles 2 = keyPieceAt piece roles 2) : ∃ st', (msg, some σ) ∈ st'.log ∧
    (signBeside (.plain H E) (a, image a.2 s) own (I, part, st) msg).serve (Ctx.eng ⟨c, a, s, piece, Fpr, key⟩ (.plain H E))
      (z, ⟨b, [n], [t], []⟩) = pure (some σ, z, st') := by
  have at' : c.At roles (roleOf me) := hc ▸ Ctx.signer_at _ _
  have off : ¬ c.At roles (roleOf (1 - me)) := hc ▸ Ctx.signer_alone _ _ (Ctx.role_ne me).2
  have sign := @serve_sign F M _ ⟨c, a, s, piece, Fpr, key⟩ (.plain H E) z
  have w : t.maskedW1 - t.eta me - t.eta (1 - me) = ch.1 := by
    rw [h.high]; rcases signer_cases me with rfl | rfl <;> simp only [sub_zero, sub_self] <;> abel
  have hash := p.hash
  have own' : responsePiece a.2 (I.gFresh st 0) (pieceOf me) ((I.seedD I.sid).nonce 0) ((I.seedD I.sid).attempt 0) ch.2.2
      (keyPieceAt own I.rq.plan.roles (pieceOf me)) = v (pieceOf me) := by rw [e₅, e₆.1, e₆.2, e₈, p.resp]
  have tag : (tags.2 0).1 + (tags.2 0).2.1 + combine ch.2.2 tags.1 = proverTag t ch.2.2 me := by rw [e₂, e₃]; rfl
  rw [signBeside]
  simp only [e₀, e₁, e₄]
  generalize Part.tags F M part = found at e ⊢
  subst e
  dsimp only [Option.getD_some]
  rcases signer_cases me with rfl | rfl
  · obtain ⟨l₂, s₂⟩ := Sound.step2 p c (b := b) (l := []) h off ⟨u.2.2 1, u.2.1 1⟩
      (m := ((I.seedD I.sid).eta 0, (tags.2 0).2.2)) ((if_pos at').trans (by rw [e₁, e₃])) (.inl at')
    rw [if_pos rfl, sign s₂]
    simp only [show t.maskedW1 - t.eta 0 - t.eta 1 = ch.1 from w, ← bind_assoc, hash, pure_bind, via_pure, Prod.mk.eta]
    apply Exists.intro
    constructor
    swap
    · refine Eq.trans (sign (Sound.step4 p c (by exact h.of) off (by exact ⟨rfl, u.2.1 1⟩)
        (by
          refine (if_pos at').trans ?_
          simp only [show (0 : Piece) ≠ 2 by decide, if_false, tag, show responsePiece _ _ 0 _ _ _ (keyPieceAt _ _ 0) = v 0 from own']
          rfl) (by rfl) (by rfl)))
        (congrArg (fun x => Prog.ret (some x, z, _)) ?_)
      have d : update (fun K : Piece => dither ((if K = 2 then I.seedC I.sid else I.seedD I.sid).nonce 0)) 1 (dither (X 1)) =
          update (fun K => dither (X K)) 1 (dither (X 1)) := by
        funext K
        rcases eq_or_ne K 1 with rfl | q
        · rw [update_self, update_self]
        rw [update_of_ne q, update_of_ne q]
        obtain rfl | rfl : K = 0 ∨ K = 2 := by revert K; decide
        · rw [if_neg (by decide), e₆.1]; rfl
        · rw [if_pos rfl, e₇.1]
      rw [← p.sig, joinBits_topBits]
      simp only [assemble, d, show (0 : Piece) ≠ 2 by decide, if_false, if_true, e₅, e₆.1, e₆.2, e₇.1, e₇.2, e₉,
        show keyPieceAt own I.rq.plan.roles 0 = _ from e₈, show pieceOf 0 = 0 from rfl, p.resp]
    · exact List.mem_cons_self
  · obtain ⟨l₁, s₁⟩ := h.step1 (H := H) (E := E) (a := a) (s := s) (piece := piece) (msg := msg) (b := b) (l := []) c off
      ⟨u.2.2 0, u.2.1 0, u.1 0⟩
    have own₁ : responsePiece _ _ 1 _ _ _ (keyPieceAt _ _ 1) = v 1 := own'
    rw [if_neg one_ne_zero, sign s₁]
    simp only [show t.maskedW1 - t.eta 1 - t.eta 0 = ch.1 from w, ← bind_assoc, hash, pure_bind, via_pure, Prod.mk.eta,
      ← bind_pure_comp]
    rw [bind_assoc]
    apply Exists.intro
    constructor
    swap
    · refine Eq.trans (sign (Sound.step3 p c (by exact h.of) off (by exact ⟨rfl, u.2.1 0⟩) (by
        refine (if_pos at').trans ?_
        simp only [show (1 : Piece) ≠ 2 by decide, if_false, e₁, e₃, own₁]) (by rfl))) ?_
      exact Eq.trans (sign (Sound.step5 p c (by exact h.of) off (by exact ⟨rfl, rfl⟩) (by
        refine (if_pos at').trans ?_
        simp only [show (1 : Piece) ≠ 2 by decide, if_false, tag, own₁]
        rw [e₆.1, e₆.2]; rfl) (by rfl) (by rfl) (by rfl))) rfl
    · exact List.mem_append_left _ (by rw [if_pos (show c.role roles = 2 from at'.2)]; exact List.mem_cons_self)
end Nunatak.Engine.Wire.Carried
