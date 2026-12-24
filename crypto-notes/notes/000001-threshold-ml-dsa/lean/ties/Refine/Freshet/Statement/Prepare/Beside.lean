import Refine.Freshet.Statement.Prepare.Signer
import Refine.Freshet.Statement.Prepare.Sound
import Refine.Freshet.Statement.Prepare.Attempts
/-!
# A finalization beside a notarization of the locks on another message, in one bound

Either the finalization is a win, which Carried bounds, or it is no win, and then the notarization holds a forged vote, which NotarizationCost bounds. So each
identity key is paid twice.

**Limits.**
* The second term is a mean over tables of programs that each hold a table whole. It is not the advantage of one forger, and only the mean can be assumed
  small: on some tables an adversary reads a signature off H. No claim gives a forger that draws the table as it goes, and no count shows the work.
* The forgers run the hashes O of the test with no count, so the bounds have a meaning only where O is cheap. The case that matters is reading.
* The chance that a link fails stands in the event or inside the last mean. Prepare.Linked bounds it apart from these claims, and a broken secret of a link is seen only by a
  guess. The means over tables, on both sides, are lower integrals, and no claim shows that the last one splits into two.
* The limits of Prepare.Game and Prepare.Safety hold. Nullify votes and plain certificates are outside, and no witness meets the event with the
  bounds below one.
-/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare _root_.Freshet
section
variable [Lock] {Y : Setting}

/-- The hashes of a receiver of notarizations: those that read the table, with no mark. -/
def reading (κ : Fin Y.U) (T : Y.Table) (a : Rho × Mat) : Oracles := tabled a T κ [] [] 0 fun _ _ => none
abbrev Claiming (Y : Setting) := Giving Y (Code.Output × Slice U8 × Slice U8)
/-- A finalization passes, the host kept its duty for the message, and the crate's test takes a notarization on another message of the view. -/
def Rival (O : Y.Table → Rho × Mat → Oracles) (T : Y.Table) (a : Rho × Mat) (o : Code.Output × Slice U8 × Slice U8) (s : State Y) : Prop :=
  s.Once (bytes o.1.M.val) ∧ Final T a o.1 s ∧ Notarized (O T a) s o.2.1 o.2.2 ∧ SameView Y (bytes o.1.M.val) (bytes o.2.1.val) ∧
    bytes o.1.M.val ≠ bytes o.2.1.val
/-- With all links holding, this event has at most the chance b plus the mean over tables of the forgeries of NotarizationCost. The whole event has at most
the chance b plus the mean of these forgeries and of a failed link. -/
def Priced (O : Y.Table → Rho × Mat → Oracles) (B : Claiming Y) (b : ℝ) : Prop :=
  let forged T : ENNReal := .ofReal (∑ i, Y.scheme.euf World.rom.env (toSigner T i (O T) B))
  let failed T : ENNReal := Common.fixed (fun _ => ()) ((¬ ·.2) <$> game T fun j => Prod.fst <$> B j) True
  odds B (fun T a o s => s.sound ∧ Rival O T a o s) ≤ .ofReal b + overTables forged ∧
    odds B (Rival O) ≤ .ofReal b + overTables fun T => forged T + failed T
end

/-- **The test of a voter is the test on the table.** The hashes reading meet the side conditions of Notarized, which speak of lengths, scores and the verifier
and of no hash. In the specification, the test of a notarization in each call of a voter gives the same result as on these hashes. -/
def OwnHashes : Prop := ∀ [Lock] (Y : Setting), Y.Ok → ∀ a (T : Y.Table) κ, let O := reading κ T a
  Refine.RangeKeys.Code.Lengths O.toRange ∧ (∀ w t, O.score w t < 2 ^ 32) ∧ O.verify = Y.O.verify ∧
    ∀ g s κ' l R τ h c m M x, checkClaim (oraclesFor g T a s κ' l R (.voter τ h) c) Y.s m M x = checkClaim O Y.s m M x
/-- **A win, or a forged vote.** The first term is the bound of Carried without its term for failed links. -/
def Beside : Prop := ∀ [Lock] (Y : Setting) E (B : Claiming Y) O (q n u : ℕ), Y.Ok → let A : Adversary Y := fun j => Prod.fst <$> B j
  Counted A q n u → Priced O B (Dealing.chance (toModel E A) Dealing.Ending.Forged + loss E A q n + guessed Y n u)
/-- **The same in figures**, in the ranges and at the problems of SecureAtRows. For up to 39 parties, two sessions of 16 keys of 1,024 views, 2^127 calls and
guesses and 2^64 requests the first term is about 2^15 (εM + εS) + 2^-145 + 2^-78 beside the forged keys (computed). At the corner of the ranges its lattice terms pass one, as there. -/
def BesideAtRows : Prop := ∀ [Lock] (Y : Setting) E (B : Claiming Y) O (q n u : ℕ), Y.Ok → let A : Adversary Y := fun j => Prod.fst <$> B j
  Counted A q n u → q + u ≤ 2 ^ 127 → n ≤ 2 ^ 64 → 1 ≤ Y.U → Y.U ≤ 2 ^ 40 → ∀ w ∈ Rows.rows, Y.row = { w with L := Y.row.L } →
  ∀ (o₀ : Y.G.views.S.Off) (εM εS : ℝ), let C j guess := Core.embedWith o₀ guess (Views.toCore j (Dealing.toViews (toModel E A)))
  0 ≤ εM → 0 ≤ εS → (∀ j < Y.U * Y.K, ∀ guess, World.rom.mlwe65 (ShortLived.toKey w.widths (C j guess)) ≤ εM ∧
    World.rom.stmsis65 (ShortLived.toSis w.widths (C j guess)) ≤ εS) →
  Priced O B (∑ i, Y.scheme.euf World.rom.env (toForger E A i) +
    Y.U * Y.K * (Y.row.L + 1) * (1.005 * (εM + εS) + 1.001 / 2 ^ 160) + 1.01 * (q + u + 2 ^ 16 * (n + 1) + 2 ^ 10 * Y.U) / 2 ^ 205)
/-- **The event can be met on the hashes reading**, in a run with two sessions whose identity keys bind nothing, and with a finalization that is no win. -/
def BesideLive : Prop := ∀ [Lock], Refine.RangeKeys.Wide → ∃ Y T a s o κ, TwoSessions Y T a s ∧ ¬ Forged T a o.1 s ∧ Rival (reading κ) T a o s

end Refine.Freshet.Whole
