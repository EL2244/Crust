import Refine.MoulinUnaided.Statement.Making
/-! # Where each pad and each draw is read

The games take pads and coins as independent values. These claims write out where the specification on bytes reads them, beside a list of names
that differ. Played and PlaysRequest name the pads of loading and of the four rounds, and Wired gives zero-shares and tags. The pair keys, the marks, the
streams inside the engine and those of G are outside, and no claim takes a bound from a random function to these reads. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Streams
open Common _root_.Moulin _root_.MoulinUnaided Classical

/-- **The names differ**, and so do the strings that calls forms from different purposes or parts. -/
def Names : Prop :=
  (["load", "nonce-pad", "share", "check", "online", "prep", "reveal", "encrypt", "stored", "echo", "draw", "coins", "nonce", "pair", "mark"].map purpose).Nodup ∧
  (["piece", "toss-rnd", "kem", "deal", "wide", "engine", "check-rnd", "dither"].map ascii).Nodup ∧ Function.Injective Key.title ∧
  (∀ m < 2 ^ 16, ∀ n < 2 ^ 16, le 2 m = le 2 n → m = n) ∧ ([1, 2, 3, 4].map (le 1)).Nodup ∧
  ∀ s s' ps ps', (∀ p ∈ ps, p.length < 2 ^ 61) → (∀ p ∈ ps', p.length < 2 ^ 61) →
    (ascii "moulin-" ++ s, encode ps) = (ascii "moulin-" ++ s', encode ps') → (s, ps) = (s', ps')
/-- **Pads and encryptions**, each under its purpose and on the digest or sid. -/
def Pads : Prop := ∀ (ε ω : Type) O (ch : Chan), let lw := ch.parties.lw O
  (∀ s x m (v : List (ZMod m)), ch.pad O s x v = List.ofFn fun i => v[i] + ch.zero O s x m v.length i) ∧
  (∀ (s : Batching ε ω) x me, s.loadedShares O ch x = .ok me → me.pads.2 = ch.zero O "share" [ch.dg, lw] q 1280 ∧ ∀ a,
    let z := (List.ofFn (ch.zero O "nonce-pad" [ch.dg, lw] P (2816 * x.2.length))).drop (2816 * x.2.idxOf a)
    me.pads.1 a = (chunk 1280 z 0, chunk 1536 (z.drop 1280) 0)) ∧
  (∀ fs x, (Making.reveal O ch fs x).data.head? = some (packMod (ch.pad O "reveal" [ch.dg] x))) ∧
  (∀ x, Prep.pending O ch x = ch.pad O "prep" [le 2 ch.next, ch.dg] x ∧ (Prep.opening O ch x).data = [packMod (Prep.pending O ch x)]) ∧
  (∀ (p : Prep ε) (E : Engine ε ω) c l i r, p.key O E ch c l i = .ok r → ∃ e ∈ p.engine, ∃ f, c.stream O .early "engine" ch.next [] = .ok f ∧
    r.2.tail = (E.jointKey e l i f ((ch.parties.others .signers ch.place).map fun j =>
      (ch.shared O "prep" [le 2 ch.next, ch.dg] j, decide (j < ch.place)))).2) ∧
  (∀ a b c δ r, Checking.start O ch a b (some (c, δ)) = .ok r → let x := packMod (ch.pad O "check" [ch.dg] (List.ofFn (coords δ)))
    ∃ rnd, c.bytes O .check "check-rnd" 0 [ch.dg, x] = .ok rnd ∧ r.1.rnd = some rnd ∧
      r.2.data = [commit O ch.sid (ch.parties.number ch.place) (ascii b) x rnd]) ∧
  (∀ i j v, veils O ch i j = .ok v → ∃ s, uniform P 5901 (O.prf (ch.key (if i = ch.place then j else i)) (purpose "encrypt")
    [ch.sid, ch.parties.number i, ch.parties.number j]) = .ok (v.1, s) ∧ (·.1) <$> uniform q 1301 s = .ok v.2) ∧
  ∀ g, storedKeys O ch g = (ch.parties.places g).flatMap fun j =>
    if j = ch.place then List.replicate 32 0 else (ch.shared O "stored" [ch.sid] j).first 32
/-- **A party's own draws**, each under its key, step and number. The two dithers of an attempt read four streams each. -/
def Draws : Prop := ∀ (ε ω : Type) O (ch : Chan) (c : Coins),
  (∀ k step n x f, c.stream O k step n x = .ok f → ∃ y ∈ c.key k, f = O.prf y (purpose "draw") (ascii step :: le 2 n :: x)) ∧
  (∀ k step n x y, c.bytes O k step n x = .ok y → ∃ f, c.stream O k step n x = .ok f ∧ y = f.first 64) ∧
  (∀ t y, c.nonce O t = .ok y → ∃ st ∈ c.st, y = (O.prf c.hk (purpose "nonce") (st :: t)).first 64) ∧
  (∀ sid c', c.derive O sid = .ok c' → ∃ st ∈ c.st, ∀ k, c'.key k = some ((O.prf c.hk (purpose "coins") [st, sid, k.title]).first 64)) ∧
  (∀ (s : Batching ε ω) x me, x.2 ≠ [] → s.loadedShares O ch x = .ok me → ∃ dk ∈ s.coins.key .dither, ∀ a,
    let f (n j : ℕ) := O.prf dk (purpose "draw") [ascii "dither", le 2 (n + j), ch.dg]
    (∀ i, (me.dithers a).1 i = wideDraw s.k.row.d₁ (f (8 * slotNo a)) i) ∧ ∀ i, (me.dithers a).2 i = wideDraw s.k.row.d₂ (f (8 * slotNo a + 4)) i) ∧
  (∀ d f f' i, f (i % 4) = f' (i % 4) → wideDraw d f i = wideDraw d f' i) ∧
  (∀ ι L r, tossing O ch c (ι :: L) = .ok r → ∃ piece rnd r', c.bytes O .early "piece" ι [] = .ok piece ∧ c.bytes O .early "toss-rnd" ι [] = .ok rnd ∧
    tossing O ch c L = .ok r' ∧ r = (commit O ch.sid (ch.parties.number ch.place) (tossName ι) piece rnd ++ r'.1, rnd :: r'.2)) ∧
  (∀ K old new r, encapsulate O K ch c old new = .ok r → List.Forall₂ (fun j x => let i := ch.parties.index j
    ∃ f, c.stream O .early "kem" (if ch.parties.IsNew j then 128 + i else i) [] = .ok f ∧
      K.enc ((if ch.parties.IsNew j then new else old).key i) (f.first 32) = some x) (ch.parties.keyed ch.place) r) ∧
  (∀ dst com masks wide r, dealOut O ch c dst com masks wide = .ok r → let first := (ch.parties.places dst).headD 0
    ∃ f f' p p', ∃ ys : List Bytes, c.stream O .early "deal" 0 [] = .ok f ∧ c.stream O .early "deal" 1 [] = .ok f' ∧
      shareOut masks com.T com.N f = .ok p ∧ shareOut (fun i => (wide i : Fq)) com.T com.N f' = .ok p' ∧ r.1 = ys.flatten ∧
      List.Forall₂ (fun j y => ∃ v, veils O ch ch.place j = .ok v ∧
        y = packMod (List.ofFn (v.1 + p (j - first))) ++ packMod (List.ofFn (v.2 + p' (j - first)))) (ch.parties.others dst ch.place) ys ∧
      (ch.place ∈ ch.parties.places dst → r.2 = (p (ch.place - first), p' (ch.place - first)))) ∧
  (∀ K E R (s : Making ε ω) l mine r, ch.party → s.keys O K E R ch l mine = .ok r →
    ∃ f, s.coins.stream O .early "wide" 0 [] = .ok f ∧ r.2.2.wide = wideMasks O f) ∧
  Prep.draws O ch c = c.stream O .early "engine" ch.next []
end Refine.MoulinUnaided.Wire.Streams
