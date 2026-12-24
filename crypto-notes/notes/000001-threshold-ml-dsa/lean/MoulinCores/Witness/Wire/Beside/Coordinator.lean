import MoulinCores.Witness.Wire.Coordinator
import MoulinCores.Statement.Beside

/-! # Messages of the second kind beside corrupt signers that follow the steps

The run of `drive` on messages. The adversary names zero as each point of `C⁺`, so the terms of its signers are zero, and pads with them are left
out in the game. The clerk adds up the messages of the honest signers, and reads an entry when its last honest sender has sent. -/
noncomputable section
namespace MoulinCores.Wire.Witness.Beside
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} (C : Finset p.Party) (c : p.Crew)

/-- Zero as the points of all keys and blinds, and as the keys of the keepers in `C⁺`. -/
def noMarks (R : Rings p) : R.Marks := fun _ _ => (0, default, 0)
/-- The reply of the ideal step, from the reply and the message of the game. An entry is read when its last honest sender has sent. The answers of
Check and the truth of a Release are left empty. -/
def reading (T : Tally R) : (x : Call p) → x.Reply × Option (Message R) → x.Reply × Tally R
  | .act n (.round i J ..), (some _, _) => (some (), { T with lead := update T.lead (n, i) fun l => (J l / 2 ^ (p.r - 4) : ℕ) })
  | .act _ (.top _ j _), (_, some ⟨.top a m, y⟩) =>
    let T := T.add j (.top a m) y; let S := T.who (.top a m); let w := topOf (T.lead a) (T.sum (.top a m))
    (some (if p.signers c \ C ⊆ S then w else onSlots {b | j ∈ p.openers c b ∧ p.openers c b \ C ⊆ S} w), T)
  | .act _ (.open _ j _), (_, some ⟨.stage a s v, y⟩) =>
    let T := T.add j (.stage a s v) y; let S := T.who (.stage a s v); let m := T.sum (.stage a s v)
    (some (onSlots {b | p.stage b = s ∧ j ∈ p.openers c b ∧ p.openers c b \ C ⊆ S} m.1,
      if s = p.last ∧ p.signers c \ C ⊆ S then some (m.2, False, none) else none), T)
  | .act _ (.release _ j), (_, some ⟨.release a v, y⟩) =>
    let T := T.add j (.release a v) y
    (some none, if p.signers c \ C ⊆ T.who (.release a v) then { T with last := update T.last a v } else T)
  | _, (r, _) => (r, T)
/-- From the sum `m` of a Release: three keys of each keeper, then the wraps and the fourth keys, then the locks. Corrupt keepers add none. -/
def takeOff (a : Name) (v : View) (m : Last R) : Player R (Vec 5 Fq) := do
  let wraps ← each (p.f + 1) fun n => (fun o : Option (Fin (p.f + 1) → R.Λ .pass) => o.getD 0) <$>
    play (.inr (.hash (wrapAt a v (R.keeper c n) (m.1 · n))))
  let locks ← each (p.f + 1) fun n => (fun o : Option (Vec 5 Fq) => o.getD 0) <$>
    play (.inr (.hash (.lock a v (R.keeper c n) (update (fun t => m.1 t n) .pass (m.1 .pass n - (∑ i with R.keeper c i ∉ C, wraps i) n)))))
  pure (m.2 - ∑ n with R.keeper c n ∉ C, locks n)
/-- The clerk for the crew `c`. -/
def clerk : (x : Bytes ⊕ Call p) → Tally R → Player R (Two (fun _ => Out) Call.Reply x × Tally R)
  | .inl z, T => (·, T) <$> play (.inl z)
  | .inr (.act n (.ask i)), T => (fun z => (some (some z), T)) <$> takeOff C c (n, i) (T.last (n, i)) (T.sum (.release (n, i) (T.last (n, i))))
  | .inr x, T => reading C c T x <$> play (.inr (.call x (fun _ => default) (noMarks R)))
/-- A coordinator of the ideal steps, on messages. -/
def onMessages {α : Type} (R : Rings p) (A : Adversary p α) : Player R α := Prod.fst <$> A.serve (clerk C c) {}
/-- A run of the game on messages under a key, before its last test. -/
def played {α : Type} (C' : Finset p.Party) (N : Counts) (key : Key) (A : Player R α) : With (R := R) Bytes (fun _ => Out) (α × State (R := R)) :=
  A.serve (fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' N key x s) ({}, {}, 0)

/-- **Messages sign as often as the ideal steps, beside a corrupt set.** -/
def AsOften : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C C' : Finset p.Party) (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key)
  (N : Counts) (v : Choices p) help (msg : Bytes) (E : Sig → List Bytes → Vault p → Prop), p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → 1 ≤ N.tests →
  (fixed H ((around C N (drive C v help msg)).serve (keeper key) {})).toOuterMeasure {r | ∃ σ, r.1.1 = some σ ∧ E σ r.1.2.signed r.2} ≤
    (fixed (oracles H g) (played C C' N key (onMessages C v.crew R (drive C v help msg)))).toOuterMeasure
      {r | ∃ σ, r.1 = some σ ∧ E σ r.2.1.book.signed r.2.2.1}
/-- **Signing on messages beside corrupt signers.** The claim `SignsBeside` for the run on messages. -/
def Signs : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C C' : Finset p.Party) (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key)
  (N : Counts) (v : Choices p) (help : List (Pair × Vec 6 Fq)) (msg : Bytes), p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → 1 ≤ N.tries → 1 ≤ N.tests →
  help.length = #(p.signers v.crew ∩ C) → ∑ j ∈ p.signers v.crew \ C, v.points.unit j = 1 → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 →
  KeyTest key.2.1 → 5 ≤ p.r → p.r ≤ 13 →
  ∀ r ∈ (fixed (oracles H g) (played C C' N key (onMessages C v.crew R (drive C v help msg)))).support,
    let V := r.2.2.1; let t := V.tries (2, 0); let y := t.noise + (help.map (·.1)).sum
    let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
    let σ := signature key.pub ct c t.arc (modq (y.1 + scale c key.2.1))
    msg ∈ r.2.1.book.signed ∧ (Admitted c → (∀ i, p.Inside i (V.low key (2, 0) c i)) →
      (V.kits (0, 0)).Passes p.k (V.masked key (2, 0) { msg, chal := c, kit := (0, 0) }) → size (centred σ.z) < 524288 - 196 →
      2 * size (scale c (low key.pub.2) - y.2) + p.cellError < 2 * 261888 → weight σ.h ≤ 55 →
      r.1 = some σ ∧ Valid H key.pub.pk msg σ)
/-- The run of `follow` on messages from key generation on, beside random oracles, gives a signature. -/
def signsBy (R : Rings p) (C' : Finset p.Party) (N : Counts) (v : Choices p) (msg : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let r ← aside Table.law (played C C' N key (onMessages C v.crew R (follow (p.noise · 0) C v (msg key.pub))))
  pure (r.1 ≠ none)
/-- **Beside random oracles and a corrupt set, messages sign at least as often as the ideal steps.** -/
def AtRandom : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C C' : Finset p.Party) (N : Counts) (v : Choices p) (msg : Public → Bytes),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → 1 ≤ N.tests → Pr (signsWith (p.noise · 0) C N v msg) ≤ Pr (signsBy C R C' N v msg)

end MoulinCores.Wire.Witness.Beside
