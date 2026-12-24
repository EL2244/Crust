import MoulinCores.Statement.Wire.Game
import MoulinCores.Statement.Rate

/-! # An honest coordinator on messages

The coordinator of the ideal steps (`coordinate`) runs unchanged on messages, beside a *clerk*. The clerk passes each call on, adds up the
messages under each label, and reads the replies of the ideal steps off the sums. For the verdict it takes off all wraps and locks with calls
of `Hash`. It cannot tell a refusal, which the coordinator's last test catches. No party is corrupt. -/
noncomputable section
namespace MoulinCores.Wire.Witness
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} (R : Rings p)

/-- What the clerk keeps: the senders and the sum under each label, the public part of the top, and the view of a complete Release. -/
structure Tally where
  (who : Label → Finset p.Party := fun _ => ∅) (sum : (l : Label) → l.Msg R := fun _ => 0)
  (lead : Name → High := 0) (last : Name → View := fun _ => { msg := [] })

variable {R} (c : p.Crew)
def play (x : Bytes ⊕ Move R) : Player R (Two (fun _ => Out) Move.Reply x) := call (R := Two (fun _ => Out) Move.Reply) x
/-- `w₁` from the digits of `W`. -/
def topOf (lead : High) (d : Place × Fin R.digits → R.Digit) : High := fun i => lead i + invFun R.split fun k => d (i, k)
def Tally.add (T : Tally R) (j : p.Party) (l : Label) (m : l.Msg R) : Tally R :=
  { T with who := update T.who l (insert j (T.who l)), sum := update T.sum l (T.sum l + m) }
/-- The reply of the ideal step, from the reply and the message of the game. An entry is read when its last sender has sent. The answers of
Check and the truth of a Release are left empty. -/
def Tally.read (T : Tally R) : (x : Call p) → x.Reply × Option (Message R) → x.Reply × Tally R
  | .act n (.round i J ..), (some _, _) => (some (), { T with lead := update T.lead (n, i) fun l => (J l / 2 ^ (p.r - 4) : ℕ) })
  | .act _ (.top _ j _), (_, some ⟨.top a m, y⟩) =>
    let T := T.add j (.top a m) y; let S := T.who (.top a m); let w := topOf (T.lead a) (T.sum (.top a m))
    (some (if p.signers c ⊆ S then w else onSlots {b | j ∈ p.openers c b ∧ p.openers c b ⊆ S} w), T)
  | .act _ (.open _ j _), (_, some ⟨.stage a s v, y⟩) =>
    let T := T.add j (.stage a s v) y; let S := T.who (.stage a s v); let m := T.sum (.stage a s v)
    (some (onSlots {b | p.stage b = s ∧ j ∈ p.openers c b ∧ p.openers c b ⊆ S} m.1,
      if s = p.last ∧ p.signers c ⊆ S then some (m.2, False, none) else none), T)
  | .act _ (.release _ j), (_, some ⟨.release a v, y⟩) =>
    let T := T.add j (.release a v) y
    (some none, if p.signers c ⊆ T.who (.release a v) then { T with last := update T.last a v } else T)
  | _, (r, _) => (r, T)
/-- From the sum `m` of a Release: three keys of each keeper, then the wraps and the fourth keys, then the locks. -/
def takeOff (a : Name) (v : View) (m : Last R) : Player R (Vec 5 Fq) := do
  let wraps ← each (p.f + 1) fun n => (fun o : Option (Fin (p.f + 1) → R.Λ .pass) => o.getD 0) <$>
    play (.inr (.hash (wrapAt a v (R.keeper c n) (m.1 · n))))
  let locks ← each (p.f + 1) fun n => (fun o : Option (Vec 5 Fq) => o.getD 0) <$>
    play (.inr (.hash (.lock a v (R.keeper c n) (update (fun t => m.1 t n) .pass (m.1 .pass n - (∑ i, wraps i) n)))))
  pure (m.2 - ∑ n, locks n)
/-- The clerk for the crew `c`. It names any points. -/
def clerk (named : ℕ → R.Holds) (marks : R.Marks) :
    (x : Bytes ⊕ Call p) → Tally R → Player R (Two (fun _ => Out) Call.Reply x × Tally R)
  | .inl z, T => (·, T) <$> play (.inl z)
  | .inr (.act n (.ask i)), T => (fun z => (some (some z), T)) <$> takeOff c (n, i) (T.last (n, i)) (T.sum (.release (n, i) (T.last (n, i))))
  | .inr x, T => T.read c x <$> play (.inr (.call x named marks))
/-- The coordinator on messages. -/
def onMessages (v : Choices p) (named : ℕ → R.Holds) (marks : R.Marks) (msg : Bytes) : Player R (Option Sig) :=
  Prod.fst <$> (coordinate v msg).serve (clerk v.crew named marks) {}

/-- A run of the game on messages under a key, before its last test. It calls `H` and the further oracles. -/
def played {α : Type} (C' : Finset p.Party) (N : Counts) (key : Key) (A : Player R α) : With (R := R) Bytes (fun _ => Out) (α × State (R := R)) :=
  A.serve (fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move ∅ C' N key x s) ({}, {}, 0)
/-- The functions `H` and `g` as oracles. -/
def oracles (H : Bytes → Out) (g : (z : Table R) → z.Val) : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z
  | .inl x => H x | .inr z => g z

/-- **Honest parties sign on messages.** At each end of a run the message is signed. If the tests pass on the values in the vault, the output is
the signature of these values, and the stock verifier accepts it. -/
def SignsOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C' : Finset p.Party) (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key)
  (N : Counts) (v : Choices p) named marks (msg : Bytes), Runs key N v → R.Ok ε → #C' = p.f → 5 ≤ p.r → p.r ≤ 13 →
  ∀ r ∈ (fixed (oracles H g) (played C' N key (onMessages v named marks msg))).support, let V := r.2.2.1; let t := V.tries (2, 0)
    let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
    let σ := signature key.pub ct c t.arc (modq (t.noise.1 + scale c key.2.1))
    msg ∈ r.2.1.book.signed ∧ (Admitted c → (∀ i, p.Inside i (V.low key (2, 0) c i)) →
      (V.kits (0, 0)).Passes p.k (V.masked key (2, 0) { msg, chal := c, kit := (0, 0) }) → size (centred σ.z) < 524288 - 196 →
      2 * size (scale c (low key.pub.2) - t.noise.2) + p.cellError < 2 * 261888 → weight σ.h ≤ 55 →
      r.1 = some σ ∧ Valid H key.pub.pk msg σ)

/-- **Messages sign as often as the ideal steps.** Each event on the signature, the signed messages and the vault is at least as likely on
messages. -/
def AsOften : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C' : Finset p.Party) (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key)
  (N : Counts) (v : Choices p) named marks (msg : Bytes) (E : Sig → List Bytes → Vault p → Prop), p.Ok → R.Ok ε → #C' = p.f → 1 ≤ N.tests →
  (honestRun H key N v msg).toOuterMeasure {r | ∃ σ, r.1.1 = some σ ∧ E σ r.1.2.signed r.2} ≤
    (fixed (oracles H g) (played C' N key (onMessages v named marks msg))).toOuterMeasure {r | ∃ σ, r.1 = some σ ∧ E σ r.2.1.book.signed r.2.2.1}

/-- The honest run on messages from key generation on, beside random oracles, gives a signature. -/
def signsBy (C' : Finset p.Party) (N : Counts) (v : Choices p) (named : ℕ → R.Holds) (marks : R.Marks) (msg : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let r ← aside Table.law (played C' N key (onMessages v named marks (msg key.pub)))
  pure (r.1 ≠ none)
/-- **Beside random oracles, messages sign at least as often as the ideal steps.** -/
def AtRandom : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C' : Finset p.Party) (N : Counts) (v : Choices p) (named : ℕ → R.Holds) marks
  (msg : Public → Bytes), p.Ok → R.Ok ε → #C' = p.f → 1 ≤ N.tests → Pr (signs N v msg) ≤ Pr (signsBy C' N v named marks msg)
/-- **The rate on messages,** for 17 signers beside 8. -/
def RateOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C' : Finset p.Party) (N : Counts) (v : Choices p) (named : ℕ → R.Holds) marks
  (msg : Public → Bytes), p.Ok → R.Ok ε → #C' = p.f → p.Priced → 1 ≤ N.tries → 1 ≤ N.tests → ∑ j ∈ p.signers v.crew, v.points.unit j = 1 →
  ∑ j ∈ p.signers v.crew, v.points.base j = 0 → p.T = 17 ∧ p.f = 8 ∧ p.k = 480 →
  0.16 * keyShare * challengeShare - bits 20 ≤ Pr (signsBy C' N v named marks msg)

end MoulinCores.Wire.Witness
