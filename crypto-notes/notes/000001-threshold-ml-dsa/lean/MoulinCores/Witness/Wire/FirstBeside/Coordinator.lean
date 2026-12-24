import MoulinCores.Witness.Wire.FirstCoordinator
import MoulinCores.Statement.Beside

/-! # The first kind on messages, beside corrupt signers and helpers

The adversary plays the corrupt signers by the steps (`drive`), beside a clerk. It names zero as each point of `C⁺` and takes zero as the keys of its
own signers, so their terms and the deposits of its helpers are zero. The clerk waits for honest senders alone, collects the deposits of the
honest helpers, and takes off the wraps and locks of the honest signers. -/
noncomputable section
namespace MoulinCores.Wire.First.Witness
open Common Common.KeyOnly Finset Function Classical
open Wire.Witness (topOf)
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (c : p.Crew) (ν : Name) (C : Finset p.Party)

/-- The reply of the ideal step, once the honest senders have sent. -/
def Tally.readBy (T : Tally R) : (x : Call p) → x.Reply × Option ((l : Label R) × l.Msg) × Prop → x.Reply × Tally R
  | .act n (.round i J ..), (some _, _) => (some (), { T with lead := update T.lead (n, i) fun l => (J l / 2 ^ (p.r - 4) : ℕ) })
  | .act _ (.top _ j _), (_, some ⟨.top a m, y⟩, _) =>
    let T := T.add j (.top a m) y; let S := T.who (.top a m); let w := topOf (T.lead a) (T.sum (.top a m))
    (some (if p.signers c \ C ⊆ S then w else onSlots {b | j ∈ p.openers c b ∧ p.openers c b \ C ⊆ S} w), T)
  | .act _ (.open _ j _), (_, some ⟨.stage a s v, y⟩, _) =>
    let T := T.add j (.stage a s v) y; let S := T.who (.stage a s v); let m := T.sum (.stage a s v)
    (some (onSlots {b | p.stage b = s ∧ j ∈ p.openers c b ∧ p.openers c b \ C ⊆ S} m.1,
      if s = p.last ∧ p.signers c \ C ⊆ S then some (m.2.1, False, none) else none),
      if s = p.last then { T with final := update T.final a (update (T.final a) j v) } else T)
  | .act _ (.release _ j), (_, some ⟨.open a v, y⟩, _) =>
    let T := T.add j (.open a v) y
    (some none, if p.signers c \ C ⊆ T.who (.open a v) then { T with last := update T.last a v } else T)
  | _, (r, _) => (r, T)

namespace Beside
/-- All named points are zero, and all named tag keys are one fixed value. -/
def zeros : ℕ → Named R := fun _ => {}
/-- The sum of the deposits of the honest helpers for a lot. -/
def collect (y : Lot) : Player R (y.Msg R) :=
  List.sum <$> ((panel c \ p.signers c) \ C).toList.mapM fun j => (fun o : Option (y.Msg R) => o.getD 0) <$> play (.inr (.deposit j y zeros))
/-- From the sum `m` of all answers and the deposits `d`: the first keys, then the wraps and the second keys, then the locks. -/
def takeOff (a : Name) (v : View) (e : Twin R) (m : (Label.answer a v e).Msg) (d : p.Party → Twin R) : Player R (Vec 5 Fq) := do
  let ξ (j : p.Party) := m.1 j + (d j).1
  let wraps : p.Party → p.Party → R.Λ .pass ← each p.N fun j => play (.inr (.hash (.wrap a v e j (ξ j))))
  let locks : p.Party → Vec 5 Fq ← each p.N fun j =>
    play (.inr (.hash (.lock a v e j (ξ j, m.2.1 j - (∑ l ∈ p.signers c \ C, wraps l) j + (d j).2))))
  pure (m.2.2 - ∑ j ∈ p.signers c \ C, locks j)
/-- The response of the honest signers, from the sum `o` of the messages of Open on the view `v`. -/
def respond (a : Name) (v : View) (o : Twin R) : Player R (Vec 5 Fq) := do
  let d := joined (← collect panel c C (.pool v.kit.1)) (← collect panel c C (.kit v.kit)) (← collect panel c C (.nonce ν))
  let e := o + d.weigh v
  let m ← (p.signers c \ C).toList.mapM fun j => (fun o : Option (Label.answer a v e).Msg => o.getD 0) <$> play (.inr (.answer a j e))
  takeOff c C a v e m.sum d.screened
/-- The clerk for the crew `c` and the nonce `ν`. It names batch 0 as the pool. -/
def clerk : (x : Bytes ⊕ Call p) → Tally R → Player R (Two (fun _ => Out) Call.Reply x × Tally R)
  | .inl z, T => (·, T) <$> play (.inl z)
  | .inr (.act n (.ask i)), T =>
    (fun z => (some (some z), T)) <$> respond panel c ν C (n, i) (T.last (n, i)) (T.sum (.open (n, i) (T.last (n, i))))
  | .inr x, T => T.readBy c C x <$> play (.inr (.call x zeros 0 (T.reply x)))
/-- A coordinator of the ideal steps, on messages. -/
def onMessages (v : Choices p) (A : Adversary p (Option Sig)) : Player R (Option Sig) := Prod.fst <$> A.serve (clerk panel v.crew (1, 0) C) {}
/-- A run of the game on messages under a key, before its last test. -/
def played {α : Type} (C' : Finset p.Party) (N : Counts) (key : Key) (A : Player R α) : Code R (α × State R) :=
  A.serve (fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move panel C C' N key x s) {}

/-- **Messages sign as often as the ideal steps,** beside the corrupt set `C`. -/
def AsOften : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (ε : ℝ) (C C' : Finset p.Party) (H : Bytes → Out)
  (g : (z : Table R) → z.Val) (key : Key) (N : Counts) (v : Choices p) (help : List (Pair × Vec 6 Fq)) (msg : Bytes)
  (E : Sig → List Bytes → Vault p → Prop), p.Ok → Ok R panel ε → C ⊆ C' → #C' = p.f → 1 ≤ N.tests → ∑ j ∈ p.signers v.crew \ C, v.points.unit j = 1 →
  (fixed H ((around C N (drive C v help msg)).serve (keeper key) {})).toOuterMeasure {r | ∃ σ, r.1.1 = some σ ∧ E σ r.1.2.signed r.2} ≤
    (fixed (oracles H g) (played panel C C' N key (onMessages panel C v (drive C v help msg)))).toOuterMeasure
      {r | ∃ σ, r.1 = some σ ∧ E σ r.2.desk.book.signed r.2.vault}
/-- **Signing on messages beside corrupt signers.** The claim `SignsBeside`, with Check by tags, deposits, Open and Answer. -/
def SignsOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (ε : ℝ) (C C' : Finset p.Party) (H : Bytes → Out)
  (g : (z : Table R) → z.Val) (key : Key) (N : Counts) (v : Choices p) (help : List (Pair × Vec 6 Fq)) (msg : Bytes), p.Ok → Ok R panel ε →
  C ⊆ C' → #C' = p.f → 1 ≤ N.tries → 1 ≤ N.tests → help.length = #(p.signers v.crew ∩ C) → ∑ j ∈ p.signers v.crew \ C, v.points.unit j = 1 →
  size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 → 5 ≤ p.r → p.r ≤ 13 →
  ∀ r ∈ (fixed (oracles H g) (played panel C C' N key (onMessages panel C v (drive C v help msg)))).support,
    let V := r.2.vault; let t := V.tries (2, 0); let y := t.noise + (help.map (·.1)).sum
    let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
    let σ := signature key.pub ct c t.arc (modq (y.1 + scale c key.2.1))
    msg ∈ r.2.desk.book.signed ∧ (Admitted c → (∀ i, p.Inside i (V.low key (2, 0) c i)) →
      (V.kits (0, 0)).Passes p.k (V.masked key (2, 0) { msg, chal := c, kit := (0, 0) }) → size (centred σ.z) < 524288 - 196 →
      2 * size (scale c (low key.pub.2) - y.2) + p.cellError < 2 * 261888 → weight σ.h ≤ 55 →
      r.1 = some σ ∧ Valid H key.pub.pk msg σ)
/-- The run on messages from key generation on, beside random oracles, gives a signature. All signers draw exact noise. -/
def signsBy (C' : Finset p.Party) (N : Counts) (v : Choices p) (msg : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let r ← aside Table.law (played (R := R) panel C C' N key (onMessages panel C v (follow (p.noise · 0) C v (msg key.pub))))
  pure (r.1 ≠ none)
/-- **Beside random oracles, messages sign at least as often as the ideal steps.** -/
def AtRandom : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (ε : ℝ) (C C' : Finset p.Party) (N : Counts) (v : Choices p)
  (msg : Public → Bytes), p.Ok → Ok R panel ε → C ⊆ C' → #C' = p.f → 1 ≤ N.tests → ∑ j ∈ p.signers v.crew \ C, v.points.unit j = 1 →
  Pr (signsWith (p.noise · 0) C N v msg) ≤ Pr (signsBy (R := R) panel C C' N v msg)

end Beside
end MoulinCores.Wire.First.Witness
