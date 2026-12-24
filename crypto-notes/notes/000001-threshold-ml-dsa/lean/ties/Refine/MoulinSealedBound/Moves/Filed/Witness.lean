import Refine.MoulinSealedBound.Moves.Filed.Statement
/-! # A witness and controls for the caller in front of the code -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Filed
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.Making.Filed (Notes Holds serve)
open Refine.Moulin (Tables part)
open MoulinMajority.Sessions (types)

/-- The premises of the whole bounds hold for two committees with threshold 128 and 63 corrupt members each, 2^23 keys, caps of 2^64 resharings and 2^67 runs, 2^160 calls and 2^58 messages, with a KEM that never fails, whose spread is at most 2^-256 and whose keys differ. -/
def Met : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem), Suits T G K ∧ T.Codes G ∧ (∀ ρ, 0 < G.threshold ρ) ∧
  K.fail = 0 ∧ RealKem.spread K ≤ 1 / 2 ^ 256 ∧ Injective (fun x => (K.gen x).1) ∧ (∀ ρ ≤ 1, #(G.members ρ) = 128 ∧ G.threshold ρ = 128 ∧ #(G.members ρ ∩ G.corrupt) = 63) ∧ G.maxKeys = 2 ^ 23 ∧ G.maxReshares = 2 ^ 64 ∧ G.maxRuns = 2 ^ 67 ∧
  Fits G (2 ^ 160 + 6 * 2 ^ 58 + G.n + 4 * (2 ^ 58 + G.n) + G.n) (2 ^ 58 + G.n + G.n)
/-- One ask at the caller, in the game on the code. -/
def served {G : Setup} (T : Site) (X : Tables) (x : Ask G) (s : Notes) (w : World G) : PMF ((x.Reply × Notes) × World G) :=
  lawWith (fun x w => .pure (World.move T X x w)) (((offer T X.K x).serve (serve false) s).via (lower T X.K)) w
/-- At all tables, a start on a file whose signature fails, or under a key that nobody stored, changes nothing. A start on a valid file that names a stored part is the first call of the code.
A start of a new party with no file, and an approval under 255 with no report, change nothing. -/
def Tests : Prop := ∀ (G : Setup) (T : Site) (X : Tables) (w : World G) (s : Notes) i run p task period seed key,
  let x : Call G := .step i run (.inr (.open p task period seed (some key)))
  (∀ known report σ, let v := fixed (table X) ((layered (wire G)).verify ([], ()) (known.rho, high known.t) (255 :: List.ofFn (X.hashOf "holds" [report])) σ)
    let law := served T X (.join i run p task period seed key known report σ) s w
    (v = .pure False ∨ (∀ z ∈ s.seen, z.2 ≠ known) → law = .pure ((none, s), w)) ∧
    (v = .pure True → Short (G := G) (.inr (.open p task period seed (some key))) → Brief [report] → (∃ z ∈ s.seen, z.2 = known) → Holds s.cx report (part task 5, key) → (part task 5, key) ∈ s.seen →
      let y := World.move T X x w; law = .pure ((y.1, { s with seen := (y.1.bind fun z => z.stored.map (z.name, ·)).toList ++ s.seen }), y.2))) ∧
  served T X (.call x) s w = .pure ((none, s), w) ∧ ∀ r, r.msg.take 1 = [255] → served T X (.call (.step i run (.inl (.sign r)))) s w = .pure ((none, s), w)
/-- At all tables, a start on a report that does not hold the named part changes nothing. On a valid file whose report no stored share holds, the code starts on the part that the network names, and the file is noted if it is the first.
On a valid file that a stored share z fits, the code starts on the identifiers of z. An approval on a report passes exactly on the hash of a report of a stored share. Approvals that do not start with 255, each bid but the start of a new party, calls of oracles and reads of the directory pass with no test.
Here, as in `Tests`, stored means listed in the notes. -/
def Tells : Prop := ∀ (G : Setup) (T : Site) (X : Tables) (w : World G) (s : Notes) i run,
  let Runs (law : PMF ((Option (Said G) × Notes) × World G)) (x : Command (types G Unit) ⊕ Bid) (s : Notes) := let y := World.move T X (.step i run x) w
    law = .pure ((y.1, { s with seen := (y.1.bind fun z => z.stored.map (z.name, ·)).toList ++ s.seen }), y.2)
  (∀ p task period seed key known report σ, let law := served T X (.join i run p task period seed key known report σ) s w; let u := X.hashOf "holds" [report]
    (¬ Holds s.cx report (part task 5, key) → law = .pure ((none, s), w)) ∧
    (fixed (table X) ((layered (wire G)).verify ([], ()) (known.rho, high known.t) (255 :: List.ofFn u) σ) = .pure True → Short (G := G) (.inr (.open p task period seed (some key))) →
      Brief [report] → (∃ z ∈ s.seen, z.2 = known) → Holds s.cx report (part task 5, key) →
      ((∀ z ∈ s.seen, ¬ Holds s.cx report z) → Runs law (.inr (.open p task period seed (some key)))
        { s with bad := s.bad.or (some ⟨known, report, (s.filed.lookup (255 :: List.ofFn u)).getD report, u, σ, s.cx⟩) }) ∧
      ∀ z, (part task 5, key) ∉ s.seen → s.seen.find? (Holds s.cx report ·) = some z → Runs law (.inr (.open p task period seed (some z.2))) s)) ∧
  (∀ r report, let law := served T X (.approve i run r report) s w; let ok := Brief [report] ∧ r.msg = 255 :: List.ofFn (X.hashOf "holds" [report]) ∧ ∃ z ∈ s.seen, Holds s.cx report z
    (¬ ok → law = .pure ((none, s), w)) ∧ (ok → Runs law (.inl (.sign r)) { s with filed := (r.msg, report) :: s.filed })) ∧
  (∀ r, r.msg.take 1 ≠ [255] → Runs (served T X (.call (.step i run (.inl (.sign r)))) s w) (.inl (.sign r)) s) ∧
  (∀ x, Short (G := G) (.inr x) → joining (G := G) (.inr x) = none → Runs (served T X (.call (.step i run (.inr x))) s w) (.inr x) s) ∧
  (∀ z, served T X (.call (.ora z)) s w = .pure ((X.ora z, s), w)) ∧ (∀ f, served T X (.call (.fn f)) s w = .pure ((X.fn f, s), w)) ∧
  ∀ j, served T X (.call (.key j)) s w = .pure (((X.K.gen (w.seed j)).1, s), w)
end Refine.MoulinSealedBound.Moves.Filed
