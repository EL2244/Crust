import Graupel.Proof.Tamper.Five
import Graupel.Proof.UpCountSign
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: from ideal noise to one ideal signer -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Proof.Up.Held (Ends)
open Graupel.Proof.Sign (Top Holder)
variable {α D D' : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ) (v : Ends E α)
  (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E)

/-- The game is lost on keys that miss the bounds on phases. -/
theorem flooded_lost (law g) {κ : Up.Keys E} (ex : ¬ R.Exact κ) (p s c) :
    val (flooded C R H law g v).host (flooded C R H law g v).fin p ((κ, s), c) ≤ 0 := by
  refine (val_le_falls (fun s => if R.Exact s.1.1 then 1 else 0) ?_ ?_ _ _).trans (if_neg ex).le
  · rintro o ⟨⟨κ, s⟩, c⟩
    refine (flooded_fin ..).trans_le ?_
    split_ifs with e
    exacts [Hyb.avg_le_one _ fun _ => PMF.coe_le_one _ _, by simp [e, avg]]
  · rintro x ⟨⟨κ, s⟩, c⟩
    exact (flooded_host ..).trans_le (le_trans (by exact le_rfl) (avg_const ..).le)
theorem layered_ora (g z r off T u F) : avg ((layered C R H g v).host (.sum (.ora z) r off) ((T, State.start), u)) F =
    F (g z, (T, State.start), u) :=
  (layered_host ..).trans ((val_sum ..).trans (val_ora (Sums.reads_below C g) ..))
theorem known_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (tab : D → Up.Table E → Up.Table E) (down : D → D')
    (shift : D' → Holder × GeneratorSeed → Holder × GeneratorSeed) (lost : α) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, κ.k.pk = κ.table.pk → (low d κ).k.pk = (low d κ).table.pk) (B) :
    (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((asking R C H v pass low).run B) ≤
      (game (signed C E v) Sign.Call.isOra fun d s => (true, shift d s.1, s.2)).chance
        ((passing (Reductions.toSign R C H α) Up.Held.Call.isOra any lost down fun d s => pure (tab d s.1, s.2)).run B) := by
  have := @Up.Sums.top_countable E
  rw [chance_asking]
  refine le_of_le_of_eq ?_ (chance_passing _ _ (counts_sign R C H α).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩) _ _ _ _ _).symm
  refine late_compare' (ν := Top.dist E) (floodedPart C R H _ v) (layeredPart C R H v) B (flooded C R H _ · v) (layered C R H · v)
    (fun _ => flooded_eq ..) (fun _ => layered_eq ..) (floodMove R C H v pass low _)
    (fun _ d s => (true, (tab d s.1.1, s.1.2), shift (down d) s.2.1, s.2.2)) (fun _ => .rfl) (fun _ => .rfl) fun g => ?_
  refine (flooded_first ..).trans_le (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) (layered_first ..).symm)
  obtain ⟨same, pk₀⟩ := Sums.start_keys g hκ
  rw [same]
  refine early_all (M := flooded C R H _ g v) (M' := layered C R H g v) (fun x F F' hx le => ?_) (fun d q h => ⟨rfl, ?_⟩) _
  · rcases x with _ | ⟨z | _ | _ | _ | _, r, off⟩ | _ <;> try cases hx
    exact (flooded_ora ..).trans_le ((le _).trans_eq (layered_ora ..).symm)
  · by_cases ex : R.Exact (low d κ)
    · have := flooded_le H g v fitted listed fits cap ex (pk d κ pk₀) q
      rw [table, ← keys] at this
      exact this
    · exact (flooded_lost R C H v _ g ex ..).trans zero_le
theorem partsValue_add {B : Type} [CommRing B] (y x z u : B) (v w : Parts) :
    partsValue y x z u (v + w) = partsValue y x z u v + partsValue y x z u w := by
  simp only [partsValue, Pi.add_apply, add_smul, Finset.sum_add_distrib]
theorem seedOf_add (x : SkSecret) (m : Fin 3 → Parts) : seedOf (x.1, x.2 + m) = seedOf x + seedOf (0, m) := by
  have slot (y z : FieldP2) : (y + z).toSlot = y.toSlot + z.toSlot := rfl
  funext b r a
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, seedOf, seedOf, seedOf, ← slot, slotValue, ← partsValue_add]
  rfl
theorem game_congr {I Q α D : Type} {R : Q → Type} [∀ x, Nonempty (R x)] {Γ Γ' : Game I R α} (e : Γ = Γ') {o}
    {mv : D → Γ.σ → Bool × Γ.σ} {mv' : D → Γ'.σ → Bool × Γ'.σ} (h : HEq mv mv') : game Γ o mv = game Γ' o mv' := by
  subst e; cases h; rfl
theorem signed_sign : (game (signed caps engine Up.Held.forging) Sign.Call.isOra fun d s => (true, shifted d s.1, s.2)) = sign :=
  game_congr (same caps engine) .rfl
theorem known : Known := fun E _ T N C fits B => signed_sign ▸ known_le (rosters E T N C) caps 0 Up.Held.forging Change.passes Change.low
  fits le_rfl Change.below Change.shift shifted none (fun _ _ => rfl)
  (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (seedOf_add κ.x d.seed).symm) (fun _ _ h => h) B
end Graupel.Tamper
