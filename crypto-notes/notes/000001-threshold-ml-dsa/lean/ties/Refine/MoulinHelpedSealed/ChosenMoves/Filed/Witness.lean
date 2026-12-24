import Refine.MoulinHelpedSealed.ChosenMoves.Filed.Statement
/-! # A witness and controls for the caller in front of the code -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Filed
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Filed (Notes Holds Shows)
open Refine.Helped (Tables part)
open MoulinHelped.Sessions (types)

/-- The premises of the whole bounds hold for two committees with threshold 128 and 63 corrupt members each (so T = N, with no helper), 2^23 keys, caps of 2^67 runs and 2^64 resharings, 2^160 calls and 2^58 messages, with a KEM that never fails, whose spread is at most 2^-256 and whose keys differ. -/
def Met : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem), Suits G K ∧ T.Codes G ∧ (∀ ρ, 0 < G.threshold ρ) ∧
  K.fail = 0 ∧ RealKem.spread K ≤ 1 / 2 ^ 256 ∧ Injective (fun x => (K.gen x).1) ∧ (∀ ρ ≤ 1, #(G.members ρ) = 128 ∧ G.threshold ρ = 128 ∧ #(G.members ρ ∩ G.corrupt) = 63) ∧ G.maxKeys = 2 ^ 23 ∧
  G.maxRuns = 2 ^ 67 ∧ G.maxReshares = 2 ^ 64 ∧ Fits G (2 ^ 160 + 7 * 2 ^ 58 + 5 * 2 ^ 58) (2 ^ 58 + G.n)
/-- One ask at the caller, in the game on the code. -/
def served {G : Setup} (X : Tables) (x : Ask G) (s : Notes) (w : World X.K G) : PMF ((x.Reply × Notes) × World X.K G) :=
  lawWith (fun x w => .pure (World.move X x w)) (((offer X.K x).serve (Making.Filed.serve false) s).via (lower X.K)) w
/-- At all tables, a start on a file whose signature fails, under a key that nobody stored, or beside bytes with another hash, changes nothing. A start on a valid file that names a stored part is the first call of the code.
A start of a new party with no file, and an approval under 255 with no report, change nothing. -/
def Tests : Prop := ∀ (G : Setup) (X : Tables) (w : World X.K G) (s : Notes) i run p task period seed key old new,
  let x : Call G := .step i run (.inr (.open p task period seed (some key) old new))
  (∀ known report σ, let v := fixed (table X) ((layered (wire X.K G)).verify ([], ()) (known.rho, high known.t) (255 :: List.ofFn (X.hashOf "holds" [report])) σ)
    let law := served X (.join i run p task period seed key known old report σ new) s w
    (v = .pure False ∨ (∀ z ∈ s.seen, z.2.1 ≠ known) ∨ cohortIn report ≠ List.ofFn (X.hashOf "cohort" [old]) → law = .pure ((none, s), w)) ∧
    (v = .pure True → Short (G := G) (.inr (.open p task period seed (some key) old new)) → Brief [report, old] → cohortIn report = List.ofFn (X.hashOf "cohort" [old]) →
      (∃ z ∈ s.seen, z.2.1 = known) → Holds report (part task 5) key → (part task 5, key, old) ∈ s.seen →
      let y := World.move X x w; law = .pure ((y.1, { s with seen := (y.1.bind fun z => z.stored.map (z.name, ·, z.about)).toList ++ s.seen }), y.2))) ∧
  served X (.call x) s w = .pure ((none, s), w) ∧ ∀ r, r.msg.take 1 = [255] → served X (.call (.step i run (.inl (.sign r)))) s w = .pure ((none, s), w)
/-- At all tables, a start on a report that does not hold the named part changes nothing. On a valid file whose report no stored share holds, the code starts on the part that the network names, and the file is noted if it is the first.
On a valid file that a stored share z fits, the code starts on the identifiers of z. An approval on a report passes exactly on the hash of a report of a stored share. Approvals that do not start with 255, each bid but the start of a new party, calls of oracles and reads of the directory pass with no test.
Here, as in `Tests`, stored means listed in the notes. -/
def Tells : Prop := ∀ (G : Setup) (X : Tables) (w : World X.K G) (s : Notes) i run,
  let Runs (law : PMF ((Option (Said G) × Notes) × World X.K G)) (x : Command (types G Unit) ⊕ Bid) (s : Notes) := let y := World.move X (.step i run x) w
    law = .pure ((y.1, { s with seen := (y.1.bind fun z => z.stored.map (z.name, ·, z.about)).toList ++ s.seen }), y.2)
  (∀ p task period seed key known old report σ new, let law := served X (.join i run p task period seed key known old report σ new) s w; let u := X.hashOf "holds" [report]
    (¬ Holds report (part task 5) key → law = .pure ((none, s), w)) ∧
    (fixed (table X) ((layered (wire X.K G)).verify ([], ()) (known.rho, high known.t) (255 :: List.ofFn u) σ) = .pure True → Short (G := G) (.inr (.open p task period seed (some key) old new)) →
      Brief [report, old] → cohortIn report = List.ofFn (X.hashOf "cohort" [old]) → (∃ z ∈ s.seen, z.2.1 = known) → Holds report (part task 5) key →
      ((∀ z ∈ s.seen, ¬ Shows old report z) → Runs law (.inr (.open p task period seed (some key) old new))
        { s with bad := s.bad.or (some ⟨known, old, report, ((s.filed.lookup (255 :: List.ofFn u)).getD (old, report)).1, ((s.filed.lookup (255 :: List.ofFn u)).getD (old, report)).2, u, σ⟩) }) ∧
      ∀ z, (part task 5, key, old) ∉ s.seen → s.seen.find? (Shows old report ·) = some z → Runs law (.inr (.open p task period seed (some z.2.1) old new)) s)) ∧
  (∀ r about report, let law := served X (.approve i run r about report) s w; let ok := Brief [report, about] ∧ r.msg = 255 :: List.ofFn (X.hashOf "holds" [report]) ∧ cohortIn report = List.ofFn (X.hashOf "cohort" [about]) ∧ ∃ z ∈ s.seen, Shows about report z
    (¬ ok → law = .pure ((none, s), w)) ∧ (ok → Runs law (.inl (.sign r)) { s with filed := (r.msg, about, report) :: s.filed })) ∧
  (∀ r, r.msg.take 1 ≠ [255] → Runs (served X (.call (.step i run (.inl (.sign r)))) s w) (.inl (.sign r)) s) ∧
  (∀ x, Short (G := G) (.inr x) → joining (G := G) (.inr x) = none → Runs (served X (.call (.step i run (.inr x))) s w) (.inr x) s) ∧
  (∀ z, served X (.call (.ora z)) s w = .pure ((X.ora z, s), w)) ∧ (∀ f, served X (.call (.fn f)) s w = .pure ((X.fn f, s), w)) ∧
  ∀ j, served X (.call (.key j)) s w = .pure (((X.K.gen (w.seed j)).1, s), w)
end Refine.MoulinHelpedSealed.ChosenMoves.Filed
