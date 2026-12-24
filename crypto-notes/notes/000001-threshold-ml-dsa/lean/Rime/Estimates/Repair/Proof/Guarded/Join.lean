import Rime.Estimates.Proof.Guarded.Join
import Rime.Estimates.Repair.Proof.Bound.Bound
import Rime.Estimates.Repair.Proof.Guarded.Four
import Rime.Estimates.Repair.Proof.Guarded.Guard
import Rime.Estimates.Repair.Proof.Guarded.Mass
import Rime.Estimates.Repair.Proof.Guarded.Point
import Rime.Estimates.Repair.Proof.Guarded.Spec
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
variable [Caps]
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
export Rime.Estimates.Strict (row_few)
omit [Caps] in
theorem fit_strict {ρ : Row} (h : ρ ∈ rows) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Bound.Fit C' ld) :
    Keygen.Fit (Masked.signer ρ W) C' ld (Rest.Share.work ρ) :=
  let k := fitFlags h f
  ⟨k.pos, k.le, k.honest, k.sub, k.lead, k.small, k.count, k.sound, (Masked.fits ρ W (row_few ρ h).1 (mass ρ h)).2.2.2, k.wide, k.pairs,
    Masked.blind ρ W⟩
variable (H : Layers) {r : Route} (K : r.Holds)
include H K
theorem bound : Bound r := fun ρ hl W C' ld x f ok A v N p b n => by
  have z := row_sizes ρ hl
  obtain ⟨⟨R, m⟩, s, ⟨D, mark, rare, names⟩, -⟩ := Masked.fits ρ W (row_few ρ hl).1 (mass ρ hl)
  have c := (fitFlags hl f).count
  have k (c') : (game _ c').chance A ≤ termsFlags r C' x c' ld A v N := whole_le H K (fit_strict hl f) c' A p b n fun weak B v N p b n => by
    have b' := (passed _ _ _ _ _ B).1 v b; have n' := (passed _ _ _ _ _ B).2 N n
    have := guards _ _ _ _ _ _ R (if weak then .weak else .released) C' B c m
    have e := H.passed ρ W C' _ N n'
    have := (H.shows ρ W C' _ _ z.1 z.2.1 f.sub).trans (masked_le H hl f ok weak _ _ N (pos_under p _ _) (e.1 v b') e.2)
    have := kinds (Masked.watch ρ W) C' ((laxFlags ρ W).run B)
    have := draws _ _ _ C' _ N _ c (by positivity) s n'
    have := points H.tools _ _ _ C' _ v N D mark rare _ _ _ c (by positivity) (by positivity) (row_few ρ hl).2 names b' n'
    simp only [plain]; linarith
  exact ⟨k, (fourMasked ρ W A v N b n).trans (add_le_add (k .released) le_rfl)⟩
theorem counted_of : Counted r := fun ρ hl W C' ld x f ok A q N h n =>
  bound H K ρ hl W C' ld x f ok A _ N (pos_counted q) ((H.tools.meets _ _ _ _ _).1 A q h) n
theorem quantum_of : Quantum r := fun ρ hl W C' ld x f ok A q d h N c n =>
  bound H K ρ hl W C' ld x f ok _ _ N (pos_quantum q d h) ((H.tools.meets _ _ _ _ _).2 A q d h c) n
end Rime.Estimates.Repair.Strict
