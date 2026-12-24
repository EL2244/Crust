import Refine.FrazilRobust.Statement.Story
import Refine.FrazilRobust.Statement.Holder
import Refine.FrazilRobust.Statement.Letter
import Refine.SeedEngineFirm.Statement.Certificate
import Rust.FrazilRobust.Funs.Certificate
/-! # Certificates

The last paragraph of section 8 of specs/frazil-robust.md. A value is none if a stream holds too few good strings. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil.view (Name Picked)
open Refine.SeedEngineFirm (Board IsRoster IsOpened layerKey sketchJudged)

/-- An answer or a refusal, if the streams hold enough good strings. -/
abbrev Try := ExceptT Abort Option
def must {α : Type} (e : Abort) (x : Option α) : Try α := some (orElse e x)
def drawn {α : Type} (x : Option α) : Try α := x.map .ok
def sure {α : Type} (x : Except Abort α) : Try α := some x
/-- The rings of sketches. -/
def sketchRing (ring : ℕ) : Batch.Ring := if ring = 0 then .K else .Large6
/-- The sketch of the pair j < l in a ring, from the key and the mask of the pair. -/
def sketchOf (g : Group) (y : Tale) (x : Feud) (j l ring : ℕ) (key : Bytes) (mask : Batch.Vec) : Option Bytes := do
  let kid := bytes g.kid.val; let z := y.sheaves g.profile x.height
  let pads ← padsOn (layerKey kid (2 ^ j ||| 2 ^ l) key) kid z j l
  let w ← x.weights (countsOf z)
  pure (if ring = 0 then kBytes ((pads.under w).1 + mask.ks.getD 0 0) else sixBytes ((pads.under w).2 - mask.large6s.getD 0 0))
/-- The ring, the height, dl, all that d₁ hashes after kid, and for each step its count, challenges and reply. -/
def prefaceOf (y : Tale) (picks : List Chosen) (μ : Bytes) (coin : Ident) (l : List (Bytes × Ident)) (x : Feud) (ring : ℕ) : Bytes :=
  le 1 ring ++ le 1 x.height ++ x.dl ++ le 4 y.signers ++ μ ++ nameBytes 64 coin ++ le 1 l.length ++ l.flatMap (fun a => a.1 ++ nameBytes 64 a.2) ++
  y.steps.zipIdx.flatMap fun s => le 1 s.1.masked ++ ((picks.drop (y.maskedIn s.2)).take s.1.masked).flatMap (challengeBytes ·.pick) ++
    (if s.2 = 0 then y.shown else []) ++ pack 49 ((y.numbers.drop (y.releasedIn s.2)).take s.1.released)
/-- Up to n more steps, which fill the bytes, after one that has masked w positions. -/
def stridesIn : ℕ → ℕ → Tale → Bytes → Option Tale
  | _, _, y, [] => some y
  | 0, _, _, _ => none
  | n + 1, w, y, c :: b => let len := if y.steps = [] then 64 else (w * 49 + 7) / 8
    if 52 * c.val + len ≤ b.length then stridesIn n c.val { y with
      steps := y.steps ++ [⟨stepDigest y.d c.val (b.take (52 * c.val)) ((b.drop (52 * c.val)).take len), c.val, w⟩] } (b.drop (52 * c.val + len))
    else none
/-- The digests and counts, the ring, the height and dl that a preface gives. -/
def prefaced (g : Group) (b : Bytes) : Option (Tale × ℕ × ℕ × Bytes) :=
  let count := (b.getD 200 0).val; let part (a n : ℕ) := (b.drop a).take n
  let l := (List.range count).map fun i => (part (201 + 130 * i) 64, part (265 + 130 * i) 64, number (part (329 + 130 * i) 2))
  let first := listDigest g (number (part 66 4)) (part 70 64) (part 134 64, number (part 198 2)) l
  if 201 + 130 * count ≤ b.length ∧ (b.getD 0 0).val ≤ 1 then
    (stridesIn 33 0 { Tale.empty 0 with first } (b.drop (201 + 130 * count))).map (·, (b.getD 0 0).val, (b.getD 1 0).val, part 2 64) else none
/-- The holders that a certificate on a sketch names, from the bytes after the first. -/
def pairNames (g : Group) (t : Terms) (B : Board) (b : Bytes) : Try ℕ := do
  let parts ← must .Malformed (splitUp 2 b)
  let (y, ring, h, dl) ← must .Malformed (prefaced g parts[0]!)
  let (pair, on, e, off, key, mask) ← sure (sketchJudged t B (sketchRing ring) parts[1]!)
  let x : Feud := ⟨y.d, h, dl⟩; let j := (rising pair)[0]!; let l := (rising pair)[1]!; let n := countsOf (y.sheaves g.profile h)
  sure (need (x.signedOn (bytes g.kid.val) j l ring (if ring = 0 then n.1 else n.2) = on) .Test)
  let v ← drawn (sketchOf g y x j l ring key mask)
  let U := off ||| if v = e.values then 0 else 2 ^ e.by'
  sure (need (U ≠ 0) .Test)
  pure U
/-- The holders that a certificate names. -/
def namedIn (g : Group) (t : Terms) (B : Board) (b : Bytes) : Try ℕ :=
  if b.head? = some 2 then pairNames g t B b.tail else sure (SeedEngineFirm.judged t (bytes g.setup.val) B b)

variable [X : Ext]
omit X in
/-- **The sketch of a pair and the preface.** The counts of masked and released positions and of steps total under 2^27, and the listed positions number under 2^32. -/
def Prefaces : Prop := Words64 → ∀ s x, let y := tale s; 32 * (y.masked + y.released + y.steps.length) < 2 ^ 32 →
  (∀ (g : Group) t (j l ring : Usize) o z v, Robust g.profile → j.val < 32 → l.val < 32 → ring.val < 2 → IsOpened t (sketchRing ring.val) o z →
    z.2.2.There → sketchOf g y (feud x) j.val l.val ring.val z.2.1 z.2.2 = some v → certificate.sketch_of g (s, x) ((j, l), ring) o ⦃ r => bytes r.val = v ⦄) ∧
  ∀ (picks : Slice Picked) c (μ : Digest) coin (l : Slice (Digest × Name)) (ring : Usize), List.Forall₂ IsChosen picks.val c →
    y.masked ≤ c.length → Bounded y.released P y.numbers → y.shown.length ≤ 64 → l.val.length < 2 ^ 32 →
    certificate.preface (s, picks) (μ, coin, l) x ring ⦃ r =>
      bytes r.val = prefaceOf y c (bytes μ.val) (ident coin) (l.val.map fun a => (bytes a.1.val, ident a.2)) (feud x) ring.val ⦄

/-- **A judge returns on all bytes,** and refuses a group, terms and keys that do not fit. -/
def Judges : Prop := ∀ aes, Sound aes → ∀ g t (b : Slice U8), FirmGroup g → Valid t →
  (∀ r B x, Serves t g.profile → IsRoster r B → B.keys.length = t.n.val → namedIn g t B (bytes b.val) = some x →
    certificate.judged g t r b ⦃ z => Matches (·.val = ·) z x ⦄) ∧
  ∀ H, Few H.claims.val → if Seated g t H then ∀ x, namedIn g t (boardOf g H) (bytes b.val) = some x → certificate.judge g t H b ⦃ z => Matches (·.val = ·) z x ⦄
    else certificate.judge g t H b ⦃ z => z = .Err .Order ⦄

end Refine.FrazilRobust
