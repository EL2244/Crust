import Refine.RangeKeys.Statement.Game
/-! # Two lists of digests under one header

The digest of a dealer's list reads no name of a session, and round 4 tests the list by this digest alone. Under any fixed hash, two lists have one
digest. So a corrupt dealer whose program holds them fails a link with one dealing, in a session that two honest parties run to round 4. -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Common Rust range_keys Spec Code

/-- The header of the dealing d, formed on the list c in place of its own. -/
def headerOn (O : Oracles) (g : Group) (sh : Shape) (sid : Bytes) (i : ℕ) (d : Dealing) (c : Bytes) : Bytes :=
  let front := dig O "range-keys/digests" c ++ (d.front O g sid i).drop 64
  front ++ pack (d.rows.flatMap fun row => scores row (sh.lots g) (testWeights O g sh sid i front))
/-- The premises of Bridge.Passes on a receiver z other than the dealer, for the dealing d with this header and the seal sl. -/
def Ready (O : Oracles) (g : Group) (sh : Shape) (sid : Bytes) (i : ℕ) (d : Dealing) (header sl : Bytes) (z : Dealt) : Prop :=
  let m := z.session.links.me; let k := d.keys[m - 1]!
  m ∈ g.parties ∧ m ≠ i ∧ z.session.sid = sid ∧ z.session.shape = sh ∧ k.1.length = 1568 ∧ sl.length = 7219 ∧
  Sealed O sid i z.once[i - 1]! header sl ∧ cut z.keys (64 * (i - 1)) 64 = d.eks[m - 1]! ∧ O.decaps z.seeds[i - 1]! k.1 = k.2
/-- On the request of round 4 that flags dealer i alone and shows this header, the seal sl and the list e, the receiver z finds the dealing d good. -/
def Takes (O : Oracles) (g : Group) (sid : Bytes) (i : ℕ) (d : Dealing) (header sl e : Bytes) (z : Dealt) : Prop :=
  let m := z.session.links.me
  z.verdicts O g ((zeros g.n).set (i - 1) 1 ++ (header ++ sl ++ e ++ d.sent O g sid i m)) i =
    .good (pointsAt g i d.rows m) (tagKey O sid i m d.keys[m - 1]!.2) e (headerDig O sid i header)
/-- The notes t follow a call of round 4 that found a dealing good with the list e. -/
def Took (t : Notes) (e : Bytes) : Prop := ∃ (t₀ : Notes) (O : Oracles) (g : Group) (seed lasting : Bytes) (streams : ℕ → Vals) (z : Dealt)
  (req : Slice U8) (y : Checked) (r : Bridge.Told) (i : ℕ) (v : Vals) (k h : Bytes), i ∈ g.parties ∧ z.verdicts O g (bytes req.val) i = .good v k e h ∧
    t = t₀.after O g seed lasting streams (.dealt z) (.check req) (.checked y) r
/-- **Two strings of 65 bytes fail a link.** Each shape has two lots or more. For each count of lots there are two lists with one digest, zeros but for their
last 65 bytes, that depend on the fixed hash alone. In every session, receivers take a dealing under one header with either list, and if one party takes
the first and one the second, Apart fails. The claim is on the steps of the specification and plays no adversary, so it gives no chance. -/
def TwoLists : Prop := (∀ (g : Group) (sh : Shape), g.Ok → sh.Fits g → 2 ≤ sh.lots g) ∧
  ∀ (Y : Setting) n, 2 ≤ n → ∃ u u' : Bytes, u.length = 65 ∧ u'.length = 65 ∧ u ≠ u' ∧
    let c := zeros (64 * n - 65) ++ u; let c' := zeros (64 * n - 65) ++ u'
    dig Y.O "range-keys/digests" c = dig Y.O "range-keys/digests" c' ∧
    (∀ (O : Oracles) (g : Group) (sh : Shape) sid i P parts seed rest, dig O "range-keys/digests" = dig Y.O "range-keys/digests" →
      g.Ok → sh.Fits g → sh.lots g = n → i ∈ g.parties → ∀ d ∈ (dealing O g sh sid i P parts seed rest).toOption, ∀ sl z,
        Ready O g sh sid i d (headerOn O g sh sid i d c) sl z → ∀ e ∈ [c, c'], Takes O g sid i d (headerOn O g sh sid i d c) sl e z) ∧
    ∀ (N : Fin Y.n → Notes) j j', Took (N j) c → Took (N j') c' → ¬ Apart N
/-- The premises are met under each hash G, in each group, shape and session and by each other party, with stand-ins for ML-KEM and the one-time key. -/
def ReadyMet : Prop := ∀ (G : Bytes → Bytes → ℕ → Fin 256) (g : Group) (sh : Shape) sid c, ∀ i ∈ g.parties, ∃ (O : Oracles) (d : Dealing) (sl : Bytes), O.g = G ∧
  dealing O g sh sid i g.parties [] [] [] = .ok d ∧ ∀ m ∈ g.parties, m ≠ i → ∃ z : Dealt, z.session.links.me = m ∧ Ready O g sh sid i d (headerOn O g sh sid i d c) sl z

end Refine.RangeKeys.Witness
