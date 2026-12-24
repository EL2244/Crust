import Refine.SeedEngineFirm.Statement.Sketch
import Refine.SeedEngineFirm.Statement.Tally
/-! # Certificates

Section 6 of specs/exact-robust.md, with the six rings of accounts of specs/frazil-robust.md. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical Finset
open seed_engine.firm.spot (Signed)
open Common (Bytes)

/-- The rings of accounts, the byte that marks some of them, and the rings that a byte marks. -/
def accountRings : List Ring := [.K, .F, .P26, .L 17#usize, .L 22#usize, .Large6]
def ringMark (rings : List Ring) : ℕ := ∑ i ∈ range 6 with accountRings[i]! ∈ rings, 2 ^ i
def markedBy (mark : ℕ) : List Ring := ((List.range 6).filter mark.testBit).map (accountRings[·]!)
/-- The holders whose values in one ring, from byte a on, are off. The value of the prover j counts as zero. -/
def offIn (t : keys.Terms) (ring : Ring) (list : List Entry) (j a : ℕ) : Except Abort ℕ := do
  let y ← orElse .Malformed (list.mapM fun e => decode ring 1 ((e.values.drop a).take (ringBytes ring 1)))
  let H := signerSet list ||| 2 ^ j
  let S ← orElse .Test (agreed t ring 1 H fun l => if l = j then .zero ring 1 else y[(list.map (·.by')).idxOf l]!)
  pure (H - S)
/-- The holders that a certificate on an account names, from the bytes after the first. -/
def accountNames (t : keys.Terms) (b : Board) (x : Bytes) : Except Abort ℕ := do
  let j := (x.getD 0 0).val; let sm := (x.drop 1).take 64; let mark := (x.getD 4692 0).val; let rings := markedBy mark
  let list ← orElse .Malformed ((entriesOf (eachBytes rings) (x.drop 4693)).filter fun l =>
    4693 ≤ x.length ∧ mark ≠ 0 ∧ mark < 64 ∧ Rising t l)
  if Signs b .Summary j sm [] ((x.drop 65).take 4627) ∧ (∀ e ∈ list, Signs b .Value e.by' sm (le 1 mark ++ e.values) e.sig) ∧
    j ∉ list.map (·.by') then
    (List.range rings.length).foldlM (init := 0) fun U i => (U ||| ·) <$> offIn t rings[i]! list j (eachBytes (rings.take i))
  else throw .Test
/-- The same for a certificate on a key. -/
def keyNames (t : keys.Terms) (setup : Bytes) (b : Board) (x : Bytes) : Except Abort ℕ := do
  let s ← orElse .Malformed (spotOf t (x.take 147))
  let len := valueBytes s; let end' := 148 + len + 4627
  let e : Entry := ⟨(x.getD 147 0).val, (x.drop 148).take len, (x.drop (148 + len)).take 4627⟩
  let list ← orElse .Malformed ((entriesOf 32 (x.drop end')).filter fun l => end' ≤ x.length ∧ Rising t l)
  if Claimed b setup s e ∧ ∀ p ∈ list, Signs b .Point p.by' (spotDigest setup s) p.values p.sig then
    orElse .Test (namedBy t setup s [e] (signerSet list) (list.map (·.values))) else throw .Test
/-- The holders that a certificate names. -/
def judged (t : keys.Terms) (setup : Bytes) (b : Board) : Bytes → Except Abort ℕ
  | [] => throw .Malformed
  | c :: x => do
    let U ← if c = 0 then accountNames t b x else if c = 1 then keyNames t setup b x else throw .Malformed
    if U = 0 then throw .Test else pure U

/-- **A holder signs** its values and its point, if some later use gives a signature. It signs values as they are given, so the caller answers
first, and a point only after the tests of the plain answer. -/
def Attests : Prop := Words64 → ∀ s p, IsSigner s p →
  (∀ (kid sm : Array U8 64#usize) (rings : Slice Ring) (values : Slice U8) n sig, values.val.length < 2 ^ 59 →
    p.Gives (claimText (bytes kid.val) .Value p.me (bytes sm.val) (le 1 (ringMark rings.val) ++ bytes values.val)) n sig →
    firm.certificate.sign_value s kid sm rings values ⦃ r s' => bytes r.val = sig ∧ IsSigner s' { p with uses := n } ⦄) ∧
  ∀ k r b (request : Slice U8), Seeded k → IsRoster r b → match pointFor k b (bytes request.val) with
    | .error e => firm.certificate.sign_point s k r request ⦃ x s' => x = .Err e ∧ s' = s ⦄
    | .ok y => ∀ n sig, p.Gives (claimText b.kid .Point p.me y.1 y.2) n sig → firm.certificate.sign_point s k r request ⦃ x s' =>
        (∃ v, x = .Ok v ∧ bytes v.val = y.2 ++ sig) ∧ IsSigner s' { p with uses := n } ⦄

/-- The two forms of a certificate. -/
def Certifies : Prop := Words64 → (∀ mark : U8, firm.certificate.marked mark ⦃ r => r.val = markedBy mark.val ⦄) ∧ ∀ l : Slice Signed,
  (∀ (j : Usize) (sm : Array U8 64#usize) (sig : Slice U8) (rings : Slice Ring), sig.val.length < 2 ^ 57 → Brief l.val →
    firm.certificate.of_account j sm sig rings l ⦃ r => bytes r.val =
      le 1 0 ++ le 1 j.val ++ bytes sm.val ++ bytes sig.val ++ le 1 (ringMark rings.val) ++ l.val.flatMap (entryIn · |>.bytes) ⦄) ∧
  ∀ s c, Brief (c :: l.val) → firm.certificate.of_key s c l ⦃ r =>
    bytes r.val = le 1 1 ++ spotBytes (siteIn s) ++ (entryIn c).bytes ++ l.val.flatMap (entryIn · |>.bytes) ⦄

/-- **A judge returns on all bytes,** with one key for each of 3f + 1 holders. -/
def Judges : Prop := Words64 → ∀ t (setup : Array U8 64#usize) r b (x : Slice U8), Valid t → t.n.val ≤ 3 * t.f.val + 1 → IsRoster r b →
  b.keys.length = t.n.val → firm.certificate.judge t setup r x ⦃ z => Matches (·.val = ·) z (judged t (bytes setup.val) b (bytes x.val)) ⦄

end Refine.SeedEngineFirm
