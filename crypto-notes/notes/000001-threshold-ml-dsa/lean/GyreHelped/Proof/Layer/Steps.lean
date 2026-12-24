import GyreHelped.Proof.Layer.Abs
import GyreHelped.Proof.Layer.Inv
import GyreHelped.Proof.Layer.Lin
/-! # The laws of the middle host's hand-off and rounds 1 and 2

The middle host answers a hand-off and rounds 1 and 2 by the simulator above the online parties. Here each case is written
as a draw and a computation: a refused ask changes nothing, a message that does not close its round is uniform, the message
that closes round 1 draws the attempt, and the message that closes round 2 opens it. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open LowerBounds.Exact (fixedHash law)
open Gyre.Online (View Shown signature)
open scoped BigOperators

/-- An attempt under a fixed hash draws its values by `hidPrior`, and shows and signs their `outcome`. -/
theorem law_attemptG (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    law (attemptG (fixedHash H) a.2 s d mu) = hidPrior.map fun h => (outcome H a s d mu h, h) := by
  have e1 : attemptG (fixedHash H) a.2 s d mu = sample maskKey >>= fun e => sample (unif (Vec 5 Fq)) >>= fun xi =>
      sample (unif (Vec 6 (ZMod 16))) >>= fun u => pure (outcome H a s d mu (xi, u, e), (xi, u, e)) := rfl
  have e2 : hidPrior = (unif (Vec 5 Fq)).bind fun xi => (unif (Vec 6 (ZMod 16))).bind fun u =>
      maskKey.bind fun e => PMF.pure (xi, u, e) := rfl
  rw [e1, e2]
  simp only [LowerBounds.Exact.law_sample_bind, LowerBounds.Exact.law_pure, PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_comm]
  congr 1; funext xi
  exact PMF.bind_comm _ _ _

section Steps
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N)

/-! ## The hand-off -/

/-- The record of a nonce that was just handed off. -/
def SimNonce.fresh {L : LockField} {N : ℕ} (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N)
    (coord : Share L N) : SimNonce L N :=
  ⟨d, S, named, coord, fun _ => none, fun _ => none, fun _ => none, 0, 0, 0, none, none⟩
/-- The state after a hand-off that is taken. -/
def afterHandoff (u : MidSt L N) (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N) :
    MidSt L N :=
  (({ u.1.1 with nonces := u.1.1.nonces ++ [SimNonce.fresh d S named coord] },
    { u.1.2 with nonces := u.1.2.nonces ++ [⟨d, none, none⟩] }), u.2)

theorem law_handoff_refused (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N)
    (u : MidSt L N) (h : #S ≠ T) :
    law (viaSim H expandA L T a s C K held (.inr (.handoff d S named coord)) u) = PMF.pure (false, u) := by
  simp only [viaSim, simulator, if_pos h, serve_pure, map_pure, lawW_pure]

theorem law_handoff (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N)
    (u : MidSt L N) (h : #S = T) :
    law (viaSim H expandA L T a s C K held (.inr (.handoff d S named coord)) u) =
      PMF.pure (true, afterHandoff L u d S named coord) := by
  simp only [viaSim, simulator, if_neg (not_not.2 h), serve_seq, serve_call, gParties, serve_pure, pure_bind, map_pure,
    lawW_pure]
  rfl

/-! ## Round 1 -/

/-- The record of a nonce after signer `j` sends `out` in round 1 on `msg`, with the high bits `w1`. -/
def SimNonce.sent1At {L : LockField} {N : ℕ} (r : SimNonce L N) (j : Fin N) (msg : Bytes) (out : Fin 308 → Fq)
    (w1 : Option (Vec 6 (ZMod 16))) : SimNonce L N :=
  { r with msg1 := update r.msg1 j (some msg), sent1 := update r.sent1 j out, w1 := w1 }
/-- The state with the record of nonce `n` replaced. -/
def MidSt.setSim {L : LockField} {N : ℕ} (u : MidSt L N) (n : ℕ) (r : SimNonce L N) : MidSt L N :=
  (({ u.1.1 with nonces := u.1.1.nonces.set n r }, u.1.2), u.2)
/-- The message that closes round 1, from the attempt's draws `h`: what the honest total of `Ē` lacks. -/
def close1Out (r : SimNonce L N) (j : Fin N) (msg : Bytes) (h : Hidden) : Fin 308 → Fq :=
  packE (digits r.d (outcome H a s r.d (muOf H (PK.of a (image a.2 s)) msg) h).1.1.1) - (r.corrupt C).2.2.1 -
    ∑ i ∈ (r.S \ C).erase j, r.sent1 i
/-- The online attempt that closes round 1 on `msg`, from its draws `h`. -/
def attemptRec (count : ℕ) (d : Vec 6 Fq) (msg : Bytes) (h : Hidden) : Online.AttemptRec :=
  let mu := muOf H (PK.of a (image a.2 s)) msg
  ⟨count, msg, mu, (outcome H a s d mu h).1, (outcome H a s d mu h).2, none⟩
/-- The state after the message that closes round 1, from the attempt's draws `h`. -/
def afterClose1 (u : MidSt L N) (n : ℕ) (r : SimNonce L N) (j : Fin N) (msg : Bytes) (h : Hidden) : MidSt L N :=
  (({ u.1.1 with nonces := u.1.1.nonces.set n (r.sent1At j msg (close1Out H L a s C r j msg h)
      (some (attemptRec H a s u.1.2.count r.d msg h).shown.1.1)) },
    ⟨u.1.2.nonces.set n ⟨r.d, some (attemptRec H a s u.1.2.count r.d msg h), some h⟩, u.1.2.count + 1,
      msg :: u.1.2.log⟩), u.2)

theorem law_round1_none (n : ℕ) (j : Fin N) (msg : Bytes) (u : MidSt L N) (h : u.1.1.nonces[n]? = none) :
    law (viaSim H expandA L T a s C K held (.inr (.round1 n j msg)) u) = PMF.pure (none, u) := by
  simp only [viaSim, simulator, h, serve_pure, map_pure, lawW_pure]

theorem law_round1_refused (n : ℕ) (j : Fin N) (msg : Bytes) (u : MidSt L N) {r : SimNonce L N}
    (h : u.1.1.nonces[n]? = some r) (g : ¬ (j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none)) :
    law (viaSim H expandA L T a s C K held (.inr (.round1 n j msg)) u) = PMF.pure (none, u) := by
  simp only [viaSim, simulator, h, if_neg g, serve_pure, map_pure, lawW_pure]

theorem law_round1_open (n : ℕ) (j : Fin N) (msg : Bytes) (u : MidSt L N) {r : SimNonce L N}
    (h : u.1.1.nonces[n]? = some r) (g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none)
    (hc : ¬ ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg) :
    law (viaSim H expandA L T a s C K held (.inr (.round1 n j msg)) u) =
      (unif (Fin 308 → Fq)).map fun out => (some out, u.setSim n (r.sent1At j msg out r.w1)) := by
  simp only [viaSim, simulator, h, if_pos g, if_neg hc, serve_seq, serve_sample, serve_pure, map_bind, bind_map_left,
    map_pure, pure_bind, lawW_bind, lawW_sample, lawW_pure]
  rfl

theorem law_round1_close (n : ℕ) (j : Fin N) (msg : Bytes) (u : MidSt L N) {r : SimNonce L N}
    (h : u.1.1.nonces[n]? = some r) (g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none)
    (hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg) {h0 : Option Hidden}
    (ho : u.1.2.nonces[n]? = some ⟨r.d, none, h0⟩) :
    law (viaSim H expandA L T a s C K held (.inr (.round1 n j msg)) u) =
      hidPrior.map fun z => (some (close1Out H L a s C r j msg z), afterClose1 H L a s C u n r j msg z) := by
  simp only [viaSim, simulator, h, if_pos g, if_pos hc, serve_seq, serve_call, gParties, ho, digest_fixed, serve_pure,
    map_bind, bind_assoc, map_pure, pure_bind, lawW_bind, lawW_pure]
  erw [law_attemptG]
  rw [PMF.bind_map]
  rfl

/-! ## Round 2 -/

/-- The record of a nonce after signer `j` sends `out` in round 2 on the reply `e`, with the opening `opened`. -/
def SimNonce.sent2At {L : LockField} {N : ℕ} (r : SimNonce L N) (j : Fin N) (e : Fin 308 → Fq) (out : Vec 5 Fq × Vec 6 Fq)
    (opened : Option ((Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ))) : SimNonce L N :=
  { r with e2 := update r.e2 j (some e), sent2 := update r.sent2 j out, opened := opened }
/-- What the online game shows when attempt `t` is opened at the high bits `w1`. -/
def revealOut (t : Online.AttemptRec) (w1 : Vec 6 (ZMod 16)) : (Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ) :=
  if w1 = t.shown.1.1 then (t.shown.1.2, t.shown.2)
  else (Online.atChallenge s (Wrapped.chal H t.mu t.shown.1.1) (Wrapped.chal H t.mu w1) t.shown.1, none)
/-- The message that closes round 2, from the opening `o`: what the honest totals lack. -/
def close2Out (r : SimNonce L N) (j : Fin N) (msg : Bytes) (e : Fin 308 → Fq)
    (o : (Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ)) : Vec 5 Fq × Vec 6 Fq :=
  let c := chalAt H L a s r msg e
  (o.1.1, o.1.2 + 16 • scale c (image a.2 s)) -
    (∑ i ∈ r.S ∩ C, (8 • scale c (weight r.S i • (held i).1), 16 • a.2.app (scale c (weight r.S i • (held i).1)))) -
    ((r.corrupt C).1, (r.corrupt C).2.1) - ∑ i ∈ (r.S \ C).erase j, r.sent2 i
/-- The state after the message that closes round 2, which opens the online attempt `t`. -/
def afterClose2 (u : MidSt L N) (n : ℕ) (r : SimNonce L N) (j : Fin N) (msg : Bytes) (e : Fin 308 → Fq) (d : Vec 6 Fq)
    (t : Online.AttemptRec) (h0 : Option Hidden) : MidSt L N :=
  (({ u.1.1 with
      nonces := u.1.1.nonces.set n (r.sent2At j e (close2Out H L a s C held r j msg e (revealOut H s t (highOfPacked r.d e)))
        (some (revealOut H s t (highOfPacked r.d e)))) },
    { u.1.2 with nonces := u.1.2.nonces.set n ⟨d, some { t with opened := some (highOfPacked r.d e) }, h0⟩ }), u.2)

theorem law_round2_none (n : ℕ) (j : Fin N) (e : Fin 308 → Fq) (u : MidSt L N) (h : u.1.1.nonces[n]? = none) :
    law (viaSim H expandA L T a s C K held (.inr (.round2 n j e)) u) = PMF.pure (none, u) := by
  simp only [viaSim, simulator, h, serve_pure, map_pure, lawW_pure]

theorem law_round2_early (n : ℕ) (j : Fin N) (e : Fin 308 → Fq) (u : MidSt L N) {r : SimNonce L N}
    (h : u.1.1.nonces[n]? = some r) (hm : r.msg1 j = none) :
    law (viaSim H expandA L T a s C K held (.inr (.round2 n j e)) u) = PMF.pure (none, u) := by
  simp only [viaSim, simulator, h, hm, serve_pure, map_pure, lawW_pure]

theorem law_round2_again (n : ℕ) (j : Fin N) (e : Fin 308 → Fq) (u : MidSt L N) {r : SimNonce L N} {msg : Bytes}
    (h : u.1.1.nonces[n]? = some r) (hm : r.msg1 j = some msg) (g : r.e2 j ≠ none) :
    law (viaSim H expandA L T a s C K held (.inr (.round2 n j e)) u) = PMF.pure (none, u) := by
  simp only [viaSim, simulator, h, hm, if_neg g, serve_pure, map_pure, lawW_pure]

theorem law_round2_open (n : ℕ) (j : Fin N) (e : Fin 308 → Fq) (u : MidSt L N) {r : SimNonce L N} {msg : Bytes}
    (h : u.1.1.nonces[n]? = some r) (hm : r.msg1 j = some msg) (g : r.e2 j = none)
    (hc : ¬ ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e) :
    law (viaSim H expandA L T a s C K held (.inr (.round2 n j e)) u) =
      (unif (Vec 5 Fq × Vec 6 Fq)).map fun out => (some out, u.setSim n (r.sent2At j e out r.opened)) := by
  simp only [viaSim, simulator, h, hm, if_pos g, if_neg hc, serve_seq, serve_sample, serve_pure, map_bind, bind_map_left,
    map_pure, pure_bind, lawW_bind, lawW_sample, lawW_pure]
  rfl

theorem law_round2_close (n : ℕ) (j : Fin N) (e : Fin 308 → Fq) (u : MidSt L N) {r : SimNonce L N} {msg : Bytes}
    (h : u.1.1.nonces[n]? = some r) (hm : r.msg1 j = some msg) (g : r.e2 j = none)
    (hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e) {d : Vec 6 Fq} {t : Online.AttemptRec}
    {h0 : Option Hidden} (ho : u.1.2.nonces[n]? = some ⟨d, some t, h0⟩) (ht : t.opened = none) :
    law (viaSim H expandA L T a s C K held (.inr (.round2 n j e)) u) =
      PMF.pure (some (close2Out H L a s C held r j msg e (revealOut H s t (highOfPacked r.d e))),
        afterClose2 H L a s C held u n r j msg e d t h0) := by
  have hs : ¬ t.opened.isSome = true := by simp [ht]
  simp only [viaSim, simulator, h, hm, if_pos g, if_pos hc, serve_seq, serve_call, gParties, ho, if_neg hs]
  by_cases hw : highOfPacked r.d e = t.shown.1.1
  · simp only [if_pos hw, digest_fixed, serve_pure, map_pure, pure_bind, lawW_pure, afterClose2, revealOut]
    rfl
  · simp only [if_neg hw, digest_fixed, serve_pure, map_pure, pure_bind, lawW_pure, afterClose2, revealOut]
    rfl

/-- The opening of an attempt at the high bits of a reply is the true values at their challenge. -/
theorem revealOut_eq {d : Vec 6 Fq} {t : Online.AttemptRec} {h : Hidden}
    (ht : (t.shown, t.sig) = outcome H a s d t.mu h) (e : Fin 308 → Fq) :
    revealOut H s t (highOfPacked d e) = openAt H a s d t h e := by
  have hv : t.shown.1 = (rounded d (scaled a.2 h.1 (image a.2 h.2.2) h.2.1) h.2.1,
      h.1 + 8 • scale (Wrapped.chal H t.mu (rounded d (scaled a.2 h.1 (image a.2 h.2.2) h.2.1) h.2.1)) (modq s.1),
      scaled a.2 h.1 (image a.2 h.2.2) h.2.1 -
        16 • scale (Wrapped.chal H t.mu (rounded d (scaled a.2 h.1 (image a.2 h.2.2) h.2.1) h.2.1)) (modq s.2)) := by
    have := congrArg (fun z => z.1.1) ht
    simp only [outcome] at this
    split at this <;> exact this
  unfold revealOut openAt
  by_cases hw : highOfPacked d e = t.shown.1.1
  · simp only [if_pos hw]
    rw [hw, hv]
  · simp only [if_neg hw]
    rw [hv, atChallenge_true]

end Steps
end GyreHelped.Layer
