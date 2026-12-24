import Graupel.Proof.Release.Counts
import Graupel.Proof.Release.Known
import Graupel.Proof.Tamper.Known
import Graupel.Proof.Tamper.Release.Avoids
import Graupel.Proof.Tamper.Release.Five
import Graupel.Proof.Tamper.Release.Relayed
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel after a tampered key generation: a lock that opens belongs to an attempt that the layer guard lists -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Sign (Top Caps Holder)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Release (Linked Freed left_lost left_stays left_fin right_fin left_host guarded_step val_mapped val_start sums_reads
  signer_reads signer_first first_passing leftPart rightPart left_eq right_eq)
namespace Known
variable {D D' : Type} {E : Two.Sign.Engine} {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ)
section
variable (g : (z : Sign.Top) → z.Ans E) (h : Offsets.Cell 128 → S.Share × Values)
variable (C) in
abbrev above := Graupel.Release.left C R H g h
variable (C) in
abbrev beneath := Graupel.Release.right C R H g h
theorem rest (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (κ : Up.Keys E) (pk : κ.k.pk = κ.table.pk) (d : Bare S) (p) :
    val (above C R H g h).host (above C R H g h).fin p ((κ, ⟨0, [], fun _ => none, []⟩), d, (κ, State.start), (0 : SmudgeStep → ℕ)) ≤
      val (beneath C R H g h).host (beneath C R H g h).fin p
        (d, (κ.table, State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ()), Freed.start) := by
  by_cases ex : R.Exact κ
  swap; · exact ((left_stays C R H g h).zero (left_lost C R H g h) _ _ (.inl ex)).trans_le zero_le
  refine Up.Held.val_le_lost (fun s t => ∃ γ d a b, s = ((κ, γ), d, a) ∧ t = (d, b) ∧ Linked C R H g κ γ a b) _ (left_lost C R H g h)
    (left_stays C R H g h) ?_ ?_ _ _ _ ⟨_, _, _, _, rfl, rfl, .start, (0 : SmudgeStep → ℕ), .start, .start, rfl, rfl, .start, .start,
      fun _ _ e => by simp [Held.State.start, Up.Tries.start] at e, .start, List.Subset.refl _⟩
  · rintro o _ _ ⟨γ, d, _, _, rfl, rfl, s, c, u, n, rfl, rfl, -, -, -, -, sub⟩
    refine (left_fin ..).trans_le (le_of_le_of_eq (le_trans ?_ ((fair E).1 g o _ _ _ sub)) (right_fin ..).symm)
    rw [pk, ← Hyb.avg_ind]
    exact Hyb.avg_mono _ fun b => by
      cases b
      exacts [by simp, PMF.coe_le_one _ _]
  · rintro x _ _ F F' ⟨γ, d, a, b, rfl, rfl, l⟩ next zero
    exact (left_host ..).trans_le (guarded_step H h fits cap ex pk l x d _ F' (fun _ _ _ _ l => next _ _ _ ⟨_, _, _, _, rfl, rfl, l⟩)
      fun _ _ _ d => zero _ _ (.inr d))
end
variable (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Disks S → Disks S)
  (tab : D → Up.Table E → Up.Table E) (down : D → D') (shift : D' → Holder × GeneratorSeed → Holder × GeneratorSeed)
section
variable (g : (z : Sign.Top) → z.Ans E) (h : Offsets.Cell 128 → S.Share × Values)
abbrev aboveMove (d : D) (s : (above C R H g h).σ) : Bool × (above C R H g h).σ :=
  (pass d s.2.2.1.1, (low d s.1.1, s.1.2), ⟨tab d s.2.1.T, disks d s.2.1.d, s.2.1.y⟩, (low d s.2.2.1.1, s.2.2.1.2), s.2.2.2)
abbrev beneathMove (d : D) (s : (beneath C R H g h).σ) : Bool × (beneath C R H g h).σ :=
  (true, ⟨tab d s.1.T, disks d s.1.d, s.1.y⟩, (tab d s.2.1.1, s.2.1.2), (shift (down d) s.2.2.1.1, s.2.2.1.2), s.2.2.2)
theorem worth (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, κ.k.pk = κ.table.pk → (low d κ).k.pk = (low d κ).table.pk)
    (B : Up.Given S → Prog (Ask S ⊕ D) (Named Ask.Reply D) Sign.Output) :
    (avg (above C R H g h).first fun y => since _ Ask.isOra any (aboveMove R H pass low disks tab g h) (B y.1) y.2) ≤
      avg (beneath C R H g h).first fun y => since _ Ask.isOra any (beneathMove R H disks tab down shift g h) (B y.1) y.2 := by
  refine ((first_under ..).trans ((first_passing ..).trans (flooded_first ..))).trans_le
    (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) ((first_under ..).trans (signer_first ..)).symm)
  obtain ⟨same, pk₀⟩ := Two.Up.Sums.start_keys g hκ
  refine (val_start R g h _ (sums_reads R H g · 0 0) ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_)
    (val_start R g h _ (signer_reads R H g · 0 0) ..).symm)
  refine (val_pure ..).trans_le ?_
  rw [same]
  refine early_all (M := above C R H g h) (M' := beneath C R H g h) (fun x F F' hx le => ?_) (fun d q _ => ⟨rfl, ?_⟩) _
  · rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
    refine (left_host ..).trans_le ((Graupel.Release.held_host ..).trans_le (le_of_le_of_eq ?_ (Graupel.Release.held_host ..).symm))
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    refine (sums_reads ..).trans_le (le_of_le_of_eq ?_ (signer_reads ..).symm)
    exact le _
  · have := rest R H g h fits cap (low d κ) (pk d κ pk₀) ⟨tab d κ.table, disks d (R.targets.shared 0 a).2, fun _ => none⟩ q
    rw [table, ← keys] at this
    exact this
end
theorem known_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, κ.k.pk = κ.table.pk → (low d κ).k.pk = (low d κ).table.pk) (B) :
    (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((Five.sums R C H Graupel.Release.given pass low).run
      ((passing (Graupel.Release.passing (Reductions.toHeld R (Sign.Output × List Bytes)) (Up.Keys E)) Ask.isOra any (none, []) id
        fun d s => pure ⟨tab d s.T, disks d s.d, s.y⟩).run ((passing (Graupel.Release.guard R) Ask.isOra any (none, []) id
          fun (d : D) s => pure (low d s.1, s.2)).run B))) ≤
      (game (Graupel.Release.sign C E) Sign.Call.isOra fun d s => (true, (shift d s.1.1, s.1.2), s.2)).chance
        ((passing (Graupel.Release.toSign R C H Sign.Output) Up.Held.Call.isOra any none down fun d s => pure (tab d s.1, s.2)).run
          ((passing (Reductions.toHeld R Sign.Output) Ask.isOra any none id fun d s => pure ⟨tab d s.T, disks d s.d, s.y⟩).run B)) := by
  have := @Up.Sums.top_countable E
  have : ∀ z : Sign.Top ⊕ Offsets.Cell 128, Countable (Two (Top.Ans E) (fun _ => S.Share × Values) z) := by
    rintro (z | z) <;> infer_instance
  refine (Five.chance_sums ..).trans_le ((chance_passing _ _ (Relayed.profile_moved R) (Relayed.only_moved R) _ _ _ _ _).trans_le
    ((chance_passing _ _ (Avoids.profile_guard R) (fun _ => trivial) _ _ _ _ _).trans_le ?_))
  refine le_of_le_of_eq ?_ (chance_passing _ _ (Graupel.Release.counts_toSign R C H Sign.Output).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩) _ _ _ _ _).symm
  refine le_of_le_of_eq ?_ (chance_passing _ _ (counts_held (R := R) (look := fun (a : Sign.Output) _ _ => a)).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩) _ _ _ _ _).symm
  refine late_compare' (leftPart C R H) (rightPart C R H) B (fun t => above C R H (fun z => t (.inl z)) fun z => t (.inr z))
    (fun t => beneath C R H (fun z => t (.inl z)) fun z => t (.inr z)) (left_eq C R H) (right_eq C R H)
    (fun _ => aboveMove R H pass low disks tab _ _) (fun _ => beneathMove R H disks tab down shift _ _) (fun _ => .rfl)
    (fun _ => .rfl) fun t => ?_
  exact worth R H pass low disks tab down shift _ _ fits cap table keys pk B
end Known
theorem known : Known := fun E _ T N C fits B => Known.known_le (rosters E T N C) 0 Change.passes Change.low (·.disks E T N C 0)
  Change.below Change.shift shifted fits le_rfl (fun _ _ => rfl)
  (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (seedOf_add κ.x d.seed).symm) (fun _ _ h => h) B
end Graupel.Tamper.Release
