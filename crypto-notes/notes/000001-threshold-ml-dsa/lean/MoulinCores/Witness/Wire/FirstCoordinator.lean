import MoulinCores.Statement.Wire.First
import MoulinCores.Witness.Wire.Coordinator

/-! # An honest coordinator on the messages of the first kind

The coordinator of the ideal steps (`coordinate`) runs unchanged beside a *clerk*, as in the second kind. The clerk adds up the messages under each
label. With the last reply it hands each signer the sum of the tags toward it. For the verdict it collects the deposits of the helpers, forms the
reply to Open, collects the answers and takes off all wraps and locks with calls of `Hash`. No party is corrupt. -/
noncomputable section
namespace MoulinCores.Wire.First.Witness
open Common Common.KeyOnly Finset Function Classical
open Wire.Witness (topOf)
variable {p : Profile} (R : Rings p)

/-- What the clerk keeps: the senders and the sum under each label, the public part of the top, the view of each signer's last stage, and the view
of a complete Open. -/
structure Tally where
  (who : Label R → Finset p.Party := fun _ => ∅) (sum : (l : Label R) → l.Msg := fun _ => 0)
  (lead : Name → High := 0) (final : Name → p.Party → View := fun _ _ => { msg := [] }) (last : Name → View := fun _ => { msg := [] })

variable {R} (panel : p.Crew → Finset p.Party) (c : p.Crew) (ν : Name) (named : ℕ → Named R)
def play (x : Bytes ⊕ Move R) : Player R (Two (fun _ => Out) Move.Reply x) := call (R := Two (fun _ => Out) Move.Reply) x
def Tally.add (T : Tally R) (j : p.Party) (l : Label R) (m : l.Msg) : Tally R :=
  { T with who := update T.who l (insert j (T.who l)), sum := update T.sum l (T.sum l + m) }
/-- The reply of the ideal step, from the reply and the message of the game. -/
def Tally.read (T : Tally R) : (x : Call p) → x.Reply × Option ((l : Label R) × l.Msg) × Prop → x.Reply × Tally R
  | .act n (.round i J ..), (some _, _) => (some (), { T with lead := update T.lead (n, i) fun l => (J l / 2 ^ (p.r - 4) : ℕ) })
  | .act _ (.top _ j _), (_, some ⟨.top a m, y⟩, _) =>
    let T := T.add j (.top a m) y; let S := T.who (.top a m); let w := topOf (T.lead a) (T.sum (.top a m))
    (some (if p.signers c ⊆ S then w else onSlots {b | j ∈ p.openers c b ∧ p.openers c b ⊆ S} w), T)
  | .act _ (.open _ j _), (_, some ⟨.stage a s v, y⟩, _) =>
    let T := T.add j (.stage a s v) y; let S := T.who (.stage a s v); let m := T.sum (.stage a s v)
    (some (onSlots {b | p.stage b = s ∧ j ∈ p.openers c b ∧ p.openers c b ⊆ S} m.1,
      if s = p.last ∧ p.signers c ⊆ S then some (m.2.1, False, none) else none),
      if s = p.last then { T with final := update T.final a (update (T.final a) j v) } else T)
  | .act _ (.release _ j), (_, some ⟨.open a v, y⟩, _) =>
    let T := T.add j (.open a v) y
    (some none, if p.signers c ⊆ T.who (.open a v) then { T with last := update T.last a v } else T)
  | _, (r, _) => (r, T)
/-- The reply of Check that goes with a call: the sum of the tags toward the signer. -/
def Tally.reply (T : Tally R) : Call p → Tag R
  | .act n (.tell i j ..) => (T.sum (.stage (n, i) p.last (T.final (n, i) j))).2.2 j
  | _ => 0
/-- The sum of the deposits for a lot. -/
def collect (y : Lot) : Player R (y.Msg R) :=
  List.sum <$> (panel c \ p.signers c).toList.mapM fun j => (fun o : Option (y.Msg R) => o.getD 0) <$> play (.inr (.deposit j y named))
/-- From the sum `m` of all answers and the deposits `d`: the first keys, then the wraps and the second keys, then the locks. -/
def takeOff (a : Name) (v : View) (e : Twin R) (m : (Label.answer a v e).Msg) (d : p.Party → Twin R) : Player R (Vec 5 Fq) := do
  let ξ (j : p.Party) := m.1 j + (d j).1
  let wraps : p.Party → p.Party → R.Λ .pass ← each p.N fun j => play (.inr (.hash (.wrap a v e j (ξ j))))
  let locks : p.Party → Vec 5 Fq ← each p.N fun j =>
    play (.inr (.hash (.lock a v e j (ξ j, m.2.1 j - (∑ l ∈ p.signers c, wraps l) j + (d j).2))))
  pure (m.2.2 - ∑ j ∈ p.signers c, locks j)
/-- The response, from the sum `o` of the messages of Open on the view `v`. -/
def respond (a : Name) (v : View) (o : Twin R) : Player R (Vec 5 Fq) := do
  let d := joined (← collect panel c named (.pool v.kit.1)) (← collect panel c named (.kit v.kit)) (← collect panel c named (.nonce ν))
  let e := o + d.weigh v
  let m ← (p.signers c).toList.mapM fun j => (fun o : Option (Label.answer a v e).Msg => o.getD 0) <$> play (.inr (.answer a j e))
  takeOff c a v e m.sum d.screened
/-- The clerk for the crew `c` and the nonce `ν`. It names any points, and batch 0 as the pool. -/
def clerk : (x : Bytes ⊕ Call p) → Tally R → Player R (Two (fun _ => Out) Call.Reply x × Tally R)
  | .inl z, T => (·, T) <$> play (.inl z)
  | .inr (.act n (.ask i)), T =>
    (fun z => (some (some z), T)) <$> respond panel c ν named (n, i) (T.last (n, i)) (T.sum (.open (n, i) (T.last (n, i))))
  | .inr x, T => T.read c x <$> play (.inr (.call x named 0 (T.reply x)))
/-- The coordinator on messages. -/
def onMessages (v : Choices p) (msg : Bytes) : Player R (Option Sig) :=
  Prod.fst <$> (coordinate v msg).serve (clerk panel v.crew (1, 0) named) {}

/-- A run of the game on messages under a key, before its last test. -/
def played {α : Type} (C' : Finset p.Party) (N : Counts) (key : Key) (A : Player R α) : Code R (α × State R) :=
  A.serve (fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move panel ∅ C' N key x s) {}
/-- The functions `H` and `g` as oracles. -/
def oracles (H : Bytes → Out) (g : (z : Table R) → z.Val) : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z
  | .inl x => H x | .inr z => g z

/-- **Messages sign as often as the ideal steps.** Each event on the signature and the vault is at least as likely on messages, where the
message is then signed in the book too. -/
def AsOften : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (ε : ℝ) (C' : Finset p.Party) (H : Bytes → Out)
  (g : (z : Table R) → z.Val) (key : Key) (N : Counts) (v : Choices p) (named : ℕ → Named R) (msg : Bytes) (E : Sig → List Bytes → Vault p → Prop),
  p.Ok → Ok R panel ε → #C' = p.f → 1 ≤ N.tests → ∑ j ∈ p.signers v.crew, v.points.unit j = 1 →
  (honestRun H key N v msg).toOuterMeasure {r | ∃ σ, r.1.1 = some σ ∧ E σ r.1.2.signed r.2} ≤
    (fixed (oracles H g) (played panel C' N key (onMessages panel named v msg))).toOuterMeasure
      {r | ∃ σ, r.1 = some σ ∧ E σ r.2.desk.book.signed r.2.vault}
/-- **Honest parties sign on messages.** At each end of a run the message is signed. If the tests pass on the values in the vault, the output is
the signature of these values, and the stock verifier accepts it. -/
def SignsOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (ε : ℝ) (C' : Finset p.Party) (H : Bytes → Out)
  (g : (z : Table R) → z.Val) (key : Key) (N : Counts) (v : Choices p) (named : ℕ → Named R) (msg : Bytes), Runs key N v → Ok R panel ε →
  #C' = p.f → 5 ≤ p.r → p.r ≤ 13 → ∀ r ∈ (fixed (oracles H g) (played panel C' N key (onMessages panel named v msg))).support,
    let V := r.2.vault; let t := V.tries (2, 0)
    let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
    let σ := signature key.pub ct c t.arc (modq (t.noise.1 + scale c key.2.1))
    msg ∈ r.2.desk.book.signed ∧ (Admitted c → (∀ i, p.Inside i (V.low key (2, 0) c i)) →
      (V.kits (0, 0)).Passes p.k (V.masked key (2, 0) { msg, chal := c, kit := (0, 0) }) → size (centred σ.z) < 524288 - 196 →
      2 * size (scale c (low key.pub.2) - t.noise.2) + p.cellError < 2 * 261888 → weight σ.h ≤ 55 →
      r.1 = some σ ∧ Valid H key.pub.pk msg σ)
/-- The honest run on messages from key generation on, beside random oracles, gives a signature. -/
def signsBy (C' : Finset p.Party) (N : Counts) (v : Choices p) (msg : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let r ← aside Table.law (played panel C' N key (onMessages panel named v (msg key.pub)))
  pure (r.1 ≠ none)
/-- **Beside random oracles, messages sign at least as often as the ideal steps.** -/
def AtRandom : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (ε : ℝ) (C' : Finset p.Party) (N : Counts) (v : Choices p)
  (named : ℕ → Named R) (msg : Public → Bytes), p.Ok → Ok R panel ε → #C' = p.f → 1 ≤ N.tests → ∑ j ∈ p.signers v.crew, v.points.unit j = 1 →
  Pr (signs N v msg) ≤ Pr (signsBy panel named C' N v msg)

end MoulinCores.Wire.First.Witness
