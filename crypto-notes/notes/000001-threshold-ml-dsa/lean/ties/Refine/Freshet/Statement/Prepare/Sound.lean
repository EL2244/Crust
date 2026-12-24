import Refine.Freshet.Statement.Prepare.Bounds
import Freshet.Witness.RowsRaw
/-! # The premises of the claims from Hello on can be met, and the bound in figures -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec _root_.Freshet
open Refine.RangeKeys (Wide)

/-- **The premises can be met.** On each pair of hashes there are fixed functions with the lengths that Ok asks, whose calls of ML-DSA are those of
FIPS 204. For each number of parties from 4 to 128, one row of the model has the span of the code. Take any f corrupt parties, up to 16 keys a session,
any number of sessions, any span up to that of the row, any numbers of spares that a shape may have, any identity keys and any fixed functions with these
lengths. Then some shapes, coordinates and calls give a setting that meets Ok, and the other premises of Secure and SecureLate hold at its signer. The claim bounds neither
the chance of a failed link nor that of a forged key in this setting, and its calls are not the crate's own bodies (BodiesFit in Prepare.Bodies puts these at the
fixed functions). -/
def SettingMet : Prop :=
  let Sized (O : Oracles) := Refine.RangeKeys.Code.Lengths O.toRange ∧ ∀ w t, O.score w t < 2 ^ 32
  (∀ X, ∃ O, Sized O ∧ Refine.Nilas.IsStandard X O.toRange.toOracles) ∧
  ∀ [Lock] (s : Spec.Setting), Wide → s.Ok → (∃ C : Finset (Fin s.n), C.card = s.f) ∧ ∃ w ∈ Rows.rows, w.L = s.span ∧
    ∀ (C : Finset (Fin s.n)) (K U span spareNonces spareKeys : ℕ) frame domain lasting SK keygen sign O, C.card = s.f → 1 ≤ K → K ≤ 16 →
      1 ≤ span → span ≤ w.L → spareNonces < 1024 → spareKeys < 1024 → Sized O → ∃ sh coords X,
      let Y : Setting := ⟨s, C, { w with L := span }, K, U, sh, spareNonces, spareKeys, coords, frame, domain, lasting, SK, keygen, sign, O, X⟩
      Y.Ok ∧ Y.G.views.S.Fit w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧ 0 ≤ Rows.imageE ∧ Core.ImageNear Y.G.views.S Rows.imageE (1 / 2 ^ 200) ∧
        0 ≤ Rows.rawE ∧ Core.Late.RawNear w.widths Rows.rawE (1 / 2 ^ 200) ∧ Nonempty Y.G.views.S.Off ∧
        Nonempty (Fin Y.G.D ↪ Party Y) ∧ ∃ (A : Adversary Y) (q n u : ℕ), Counted A q n u
/-- **The bound in figures.** Take a row of the model at any span L up to its own, from 1 to 2^40 sessions of K keys, up to 2^127 calls of the tables and guesses, and 2^64
requests. Let each reduction that Secure names have advantage at most εM against ML-DSA-65's MLWE and εS against its SelfTargetMSIS. Beside failed links
and forged identity keys, each key of each session then costs 1.005 (L + 1) times these advantages and 1.001 (L + 1) times 2^-160 for the budget. Each call
or guess costs 1.01 · 2^-205 once, where a request counts as 2^16 calls and a session as 2^10. This term is the loss of the locks, with room for the loss of the
dealing, for marks that meet and for guesses of seeds and salts. Each name under which the adversary calls a table of a session counts as a session, so the claim leaves out an adversary that
hashes under more than 2^40 names. At L = 1024 and K = 16 the factor on the advantages is 2^14 and the budget 2^-146 for one session, 2^30 and 2^-130 for 2^16, and
2^54 and 2^-106 for 2^40, and the last term is 2^-78 at 2^127 calls (computed).
Secure has no cap on sessions. If each of q calls names a new session, its terms at L = 1024 and K = 16 are these (computed, with the model's estimates of 181.0 bits for MLWE
and 186.3 for SelfTargetMSIS, and advantages taken as linear in the 2 q calls that Carried counts for a solver): the lattice terms pass one at 2^83.0 calls, and at 2^127 calls the budget is 2^-19 and the
locks cost 2^-69.7 at 39 parties. Within the ranges here, the lattice terms pass one at 2^40 sessions and 2^127 calls. -/
def SecureAtRows : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (q n u : ℕ), Y.Ok → Counted A q n u → q + u ≤ 2 ^ 127 → n ≤ 2 ^ 64 →
  1 ≤ Y.U → Y.U ≤ 2 ^ 40 → ∀ w ∈ Rows.rows, Y.row = { w with L := Y.row.L } → ∀ (o₀ : Y.G.views.S.Off) (εM εS : ℝ),
  let B j guess := Core.embedWith o₀ guess (Views.toCore j (Dealing.toViews (toModel E A)))
  0 ≤ εM → 0 ≤ εS → (∀ j < Y.U * Y.K, ∀ guess, World.rom.mlwe65 (ShortLived.toKey w.widths (B j guess)) ≤ εM ∧
    World.rom.stmsis65 (ShortLived.toSis w.widths (B j guess)) ≤ εS) →
  chance A (·.1) ≤ chance A (¬ ·.2) + .ofReal (∑ i, Y.scheme.euf World.rom.env (toForger E A i) +
    Y.U * Y.K * (Y.row.L + 1) * (1.005 * (εM + εS) + 1.001 / 2 ^ 160) + 1.01 * (q + u + 2 ^ 16 * (n + 1) + 2 ^ 10 * Y.U) / 2 ^ 205)
/-- **The second form in figures**, in the same ranges. MLWE and the budget are paid once for each key of each session, and SelfTargetMSIS L + 1 times.
If each call names a new session, the lattice terms of SecureLate pass one at 2^85.6 calls, and the budget is 2^-29 at 2^127 calls (computed as above). -/
def SecureLateAtRows : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (q n u : ℕ), Y.Ok → Counted A q n u → q + u ≤ 2 ^ 127 → n ≤ 2 ^ 64 →
  1 ≤ Y.U → Y.U ≤ 2 ^ 40 → ∀ w ∈ Rows.rows, Y.row = { w with L := Y.row.L } → ∀ εM εS : ℝ,
  let B j := Views.toCore j (Dealing.toViews (toModel E A))
  0 ≤ εM → (∀ j < Y.U * Y.K, World.rom.mlwe65 (Core.Late.toKey w.widths (B j)) ≤ εM ∧
    ∀ guess, World.rom.stmsis65 (Core.Late.toSis w.widths guess (B j)) ≤ εS) →
  chance A (·.1) ≤ chance A (¬ ·.2) + .ofReal (∑ i, Y.scheme.euf World.rom.env (toForger E A i) +
    Y.U * Y.K * (1.004 * εM + 1.005 * (Y.row.L + 1) * εS + 1.001 / 2 ^ 160) + 1.01 * (q + u + 2 ^ 16 * (n + 1) + 2 ^ 10 * Y.U) / 2 ^ 205)

end Refine.Freshet.Whole
