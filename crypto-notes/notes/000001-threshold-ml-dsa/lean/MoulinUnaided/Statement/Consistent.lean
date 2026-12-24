import MoulinUnaided.Statement.ManyKeys
/-! # Key consistency of unaided Moulin

Two goals of the adversary, over the ideal board and ideal preprocessing: for the scheme of `Scheme`, with one key generation,
and for the scheme with many keys, where they hold for each key generation by itself.

* *Agreement.* Honest parties end key generation and the resharings of a key with one public key, they store one holding for each
  session, and a key moves only along resharings to which enough old parties agreed. This never fails.
* *Truth.* The public key is the public key of the secret that preprocessing holds, and a batch that an honest party loads
  works on that secret. The bound is `P^-3` for each check, load and attempt, and the chance that the reduction wins against the ideal signer.
  That term is computational, and it is loose here. It pays for a shift of the tags of a loaded sum, which needs the key, and
  for the adversary's forgery, and the goal reads neither.

*Left out.* The goals read the states of the machines and the resource, so no claim here reaches real messages or the engine.
One key for each committee is not claimed: the refusal of a second share and the last echo before the output of a key are not
in the model. Agreement covers the key and the committee of a stored share, and not the public sums `D` and `dq` beside it. A load
is tested on the key and not on its tags. A stored share may carry errors of corrupt dealers, as `Prep` allows. The claims say
that a batch on such shares loads the true key or stops, and they say nothing of the shares modulo `q`, whose errors spoil a signature and show nothing. That
all honest parties end a session is not claimed. Corruption is static.
`Strong` states the strong form of unforgeability, for the scheme of `Released`. -/
noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)

/-! ## Agreement -/
section
variable {S : Scheme τ Oracle Oracle.Answer} (M : Model S) (w : Log S) (state : ℕ → Machine)
/-- An honest party noted the key `k` in a run of a session that meets `P`. -/
def NotedIn (P : ℕ → Prop) (k : Key) : Prop := ∃ i n c, w.Started i n c ∧ (∃ sid ∈ session c, P sid) ∧ w.Noted i n (.key k)
/-- An honest party stores a share of the holding `h` from the session `o`. -/
def Stores (o : ℕ) (h : Holding τ) : Prop := ∃ i x, ¬ w.Corrupt i ∧ (state i).stored o = some x ∧ x.hold = h
/-- The holding comes from a key generation that an honest party ended, by resharings to which enough old parties agreed. -/
def Descends (h : Holding τ) : Prop := ∃ c, (∃ i n aux, w.Started i n (.keygen c aux) ∧ w.Noted i n (.key h.key)) ∧ M.Line w true ⟨h.key, c⟩ h
/-- Honest parties disagree, where `P j` holds of the sessions that work on key number `j`. -/
def Disagree (P : ℕ → ℕ → Prop) : Prop := (∃ j k k', NotedIn w (P j) k ∧ NotedIn w (P j) k' ∧ k ≠ k') ∨
  ∃ o h, Stores w state o h ∧ ((∃ h', Stores w state o h' ∧ h ≠ h') ∨ ¬ Descends M w h)
end
/-- **Agreement never fails**, for one key. -/
def Agreement : Prop := ∀ Q C (A : Adversary (scheme Q) Unit), Q.names = 1 →
  (model Q).adv (.random Oracle.law) C (fun _ g => pure (Disagree (model Q) g.log g.state fun _ _ => True)) A = 0
/-- **Agreement never fails**, for each of many keys. -/
def ManyAgreement : Prop := ∀ G Q C (A : Adversary (many G Q) Unit), Q.names = 1 →
  (capped (many G Q) Q).adv (.random Oracle.law) C (fun _ g => pure (Disagree (capped _ Q) g.log g.state (Ours · g.shared.1))) A = 0

/-! ## Truth -/
section
variable {S : Scheme τ Oracle Oracle.Answer} (w : Log S) (state : ℕ → Machine) (b : Prep) (secret : ℕ → Pair)
/-- An honest party loaded a batch whose masks `M`, summed over all shares, and returned sum `D` do not add up to the key. -/
def Misloads : Prop := ∃ i sid x N f, ¬ w.Corrupt i ∧ (state i).loaded sid = some x ∧ b.named sid = some (x.task, N) ∧
  b.drawn sid = some f ∧ let i₀ := x.task.lead w.Corrupt
  ((f i₀).batch + ∑ j ∈ x.task.S.erase i₀, N.batch j + N.batch none).1.1 + x.D.1 ≠ keyVec (secret sid)
/-- An honest party stores a share under the key `k`, whose `t₁` is not the high part of `A s₁ + s₂`, or it loaded a false key. Here
`secret o` is the secret on which the session `o` works. -/
def astray (k : Key) : Prog Oracle Oracle.Answer Prop := do
  let A ← call (Oracle.expandA k.1)
  pure ((∃ o c, Stores w state o ⟨k, c⟩ ∧ k.2 ≠ high (image A (secret o))) ∨ Misloads w state b secret)
end
/-- The adversary names the key as in a forgery, and the goal reads nothing else of its output. -/
def falsehood (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ℝ := (model Q).adv (.random Oracle.law) C
  (fun f g => astray g.log g.state g.shared.1.1 (fun _ => g.shared.1.2) f.origin.key) A
def falsehoodMany (G : ℕ) (Q : Caps) (C : Finset ℕ) (A : Adversary (many G Q) (Forgery τ)) : ℝ :=
  (capped (many G Q) Q).adv (.random Oracle.law) C
    (fun f g => let k := g.shared.1.2; astray g.log g.state g.shared.1.1 (fun o => k.key.getD (k.number o) 0) f.origin.key) A
/-- **Truth fails only with a win against the ideal signer**, or `P^-3` for each check, load and attempt. The bound is that of `Online`. -/
def Truth : Prop := ∀ Q C A, Q.names = 1 →
  falsehood Q C A ≤ (IdealSigner.game Q.signer .message).chance (reduction Q C A) + Q.checks
/-- For many keys it costs the sum over the guesses of `ManyKeys`. -/
def ManyTruth : Prop := ∀ G Q C A, falsehoodMany G Q C A ≤ ∑ g ∈ range G, falsehood Q C (atKey g C A)
end MoulinUnaided
