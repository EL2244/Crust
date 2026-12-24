import NistP.Small.Aeneas.Extra.Group
import NistP.Small.Aeneas.Extra.Weigh
import NistP.Small.Aeneas.Extra.Spare
import NistP.Small.Aeneas.Extra.BatchTables
import NistP.Small.Aeneas.Extra.Bands
import NistP.Small.Aeneas.Extra.Rooms
import NistP.Small.Aeneas.Extra.Claim
/-! # check_claims -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp
variable {C : Curve} {K : Kit C} {L : Usize} {e : curve.public.Extra L}

/-- Facts on the dump that are checked by evaluation. -/
def fineBatch (C : Curve) (D : Dump) : Prop := (∀ j ∈ List.range' 7 12, D.extras.getD j [] ≠ [] ∨ j = 13 ∧ C.bits = 384) ∧ D.consts.rr = 2 ^ (128 * ((C.bytes + 7) / 8)) % C.n

/-- STATUS: check_claims answers as Checked says, for all counts and keys. -/
theorem check_claims_spec (H : Halving K e) (h : L.val = 48 ∧ C = P384 ∨ L.val = 66 ∧ C = P521) (r : Roomy K) (le : Rising K) (b : fineBatch C K.D) (s : Singles C e) (w room claims random) :
    curve.public.Extra.check_claims e w room claims random ⦃ y => Checked C room claims.val random.val y.1 ⦄ := by
  have k : Kitted K L e.plan e.programs := ⟨H.g, H.f, H.x.plan, H.o, r.rooms, H.x.curve.size, by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide, b.1, r.entry, r.twice, le, r.apart⟩
  obtain ⟨y, sp⟩ : ∃ y, Spared C L y := by
    rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨_, (UScalar.eq_of_val_eq a : L = 48#usize) ▸ Weigh.spared384⟩
    · exact ⟨_, (UScalar.eq_of_val_eq a : L = 66#usize) ▸ Weigh.spared521⟩
  refine check_claims_of (group_spec H.x k (.of H.fp) (Weigh.weighs k b.2 sp) (tables k) (bands k) (fun m pt x y Q A v E ep lx ly af c sm ar => ?_) ?_) s w room claims random
  · refine spec_mono (equal_spec H c ⟨sm.1, sm.2.1, K.X.rep_mono le.2.2.2 sm.2.2.1, K.X.rep_mono le.2.2.2 sm.2.2.2⟩ ar pt ep ⟨lx, ly, af⟩) ?_
    rintro ⟨_ | _ | _, _⟩ ⟨-, t⟩ <;> simp_all [Told]
  · exact spec_mono (generator_spec h) fun _ ⟨x, y, a, ex, ey⟩ => ⟨x, y, a, ex ▸ C.gx_lt, ey ▸ C.gy_lt, ex ▸ ey ▸ C.G_isAff⟩

end NistP.Small.Aeneas
