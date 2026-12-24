import Graupel.Adaptive.Whole.Proof.WaitAll
import Graupel.Resets.Proof.WaitServe
/-! # The hop Waits -/
noncomputable section
namespace Graupel.Resets.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law table_countable)
open Graupel.Falls.Wide.Wait (boxL boxR gLeft gRight givesL givesR d_forges pure_le val_map' clash_stays law Late)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool)
namespace Wait
variable (g g' : (z : Table') → z.Ans)
theorem d_dealing {Q τ : Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {r : (z : Table') → Prog Q R z.Ans}
    (h : ∀ z, Gives H (r z) (g z)) : Draws H (dealing n fun z => r (.top z)) (fixed g (dealing n Falls.Wide.Wait.tp)) := by
  simpa only [dealing, Common.via_bind, via_via, via_call, via_sample, Common.via_pure] using Draws.via h (dealing n Falls.Wide.Wait.tp)
theorem fin_left (o κ m a t) : ((boxL g).under (committed F n N C rel) (gLeft g g')).fin o ((κ, m, a), t) =
    avg (fixed g (Up.forges κ.keys.table Falls.Wide.Wait.tp o (if rel then m.freed else m.mus))) fun b =>
      PMF.pure ((b && decide (¬ m.bad ∧ True)) && !t.1.clash) true := by
  refine (val_map' (d_forges (givesL g g') _ _ _) _ (boxL g).fin t).trans (congrArg (avg _) (funext fun b => ?_))
  show PMF.pure _ true = _; congr!
theorem fin_right (o κ m b r) : ((boxR g).under (tossing F n N C rel) (gRight g g')).fin o ((κ, m, b), r) =
    avg (fixed g (Up.forges κ.keys.table Falls.Wide.Wait.tp o (if rel then m.freed else m.mus))) fun c =>
      PMF.pure ((c && decide (¬ m.bad ∧ ¬ b.seals.clash ∧ ¬ b.pads.bad)) && decide (r.bad → r.hit)) true := by
  refine (val_map' (d_forges (givesR g g') _ _ _) _ (boxR g).fin r).trans (congrArg (avg _) (funext fun b => ?_))
  show PMF.pure _ true = _; congr!
/-- A clash loses the left game. -/
theorem fin_lost (o κ m a) {t : Late} (d : t.1.clash) : ((boxL g).under (committed F n N C rel) (gLeft g g')).fin o ((κ, m, a), t) = 0 := by
  refine (fin_left ..).trans (le_antisymm ((avg_le_avg fun b _ => pure_le (b' := false) ?_).trans ((avg_const ..).trans_le (by simp))) zero_le)
  simp_all
theorem fin_le {κ m a t b r} (k : Rel g (setting F n N C κ) κ m a t b r) (o) :
    ((boxL g).under (committed F n N C rel) (gLeft g g')).fin o ((κ, m, a), t) ≤
      ((boxR g).under (tossing F n N C rel) (gRight g g')).fin o ((κ, m, b), r) := by
  refine (fin_left ..).trans_le (le_of_le_of_eq (avg_le_avg fun c _ => pure_le fun h => ?_) (fin_right ..).symm)
  have := k.tossed.bad; have e := k.seals; have e' := k.pads
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', e, e'] at h ⊢
  exact ⟨⟨h.1.1, h.1.2.1, by simp [h.2], k.good.pads.calm⟩, this⟩
/-- The first states are related. -/
theorem rel_start (P : Setting E) (κ) : Rel g P κ .start .start (.start _, fun _ => none) (.start .start ()) (.start coins) :=
  ⟨rfl, rfl, rfl, good_start, sealing_start, ⟨nofun, nofun, nofun, nofun, zero_le⟩, nofun, fun _ _ => rfl⟩
theorem worth (B) : ((boxL g).under (committed F n N C rel) (gLeft g g')).worth B ≤
    ((boxR g).under (tossing F n N C rel) (gRight g g')).worth B := by
  refine worth_le ((boxL g).under (committed F n N C rel) (gLeft g g')) ((boxR g).under (tossing F n N C rel) (gRight g g'))
    (fun s s' => s.1.1 = s'.1.1 ∧ s.1.2.1 = s'.1.2.1 ∧ Rel g (setting F n N C s.1.1) s.1.1 s.1.2.1 s.1.2.2 s.2 s'.1.2.2 s'.2)
    (fun s => s.2.1.clash) ?_ ?_ ?_ ?_ ?_ B
  · rintro x ⟨⟨κ, m, a⟩, t⟩ d _ h
    obtain ⟨u, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact clash_stays g g' d u h'
  · rintro o ⟨⟨κ, m, a⟩, t⟩ d
    exact fin_lost F n N C rel g g' o κ m a d
  · refine Sim.congr (q := _) (q' := _) ?_ ((PMF.pure_bind ..).trans (congrArg _ ((d_dealing n g (givesL g g')).seqMap _ _)))
      ((PMF.pure_bind ..).trans (congrArg _ ((d_dealing n g (givesR g g')).seqMap _ _)))
    exact .map (.draw _ fun κ _ => .pure (.inr ⟨rfl, rfl, rfl, rel_start g _ κ⟩))
  · rintro x ⟨⟨κ, m, a⟩, t⟩ ⟨⟨_, _, b⟩, r⟩ ⟨rfl, rfl, k⟩ -
    refine Sim.congr (q := _) (q' := _) ?_ (congrArg (PMF.map _) (lawWith_map ..)) (congrArg (PMF.map _) (lawWith_map ..))
    exact .map (.map ((serve_sim k x).mono fun _ _ h => h.imp id fun h => ⟨h.1, rfl, h.2⟩))
  · rintro o ⟨⟨κ, m, a⟩, t⟩ ⟨⟨_, _, b⟩, r⟩ ⟨rfl, rfl, k⟩ -
    exact fin_le F n N C rel g g' k o
def leftPart : Up.Part ((committed F n N C rel).comp (Commit.last _)) law :=
  let p := Falls.Wide.Wait.leftPart F n N rel; ⟨p.e, p.m, p.inj, p.law⟩
def rightPart : Up.Part ((tossing F n N C rel).comp (Toss.real coins)) law :=
  let p := Falls.Wide.Wait.rightPart F n N rel; ⟨p.e, p.m, p.inj, p.law⟩
end Wait
theorem waits : Waits := fun E F n N C rel B _ _ _ => by
  have : ∀ z : Table' ⊕ Table', Countable (Two Table'.Ans Table'.Ans z) := fun | .inl z | .inr z => table_countable z
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (Wait.leftPart F n N C rel) (Wait.rightPart F n N C rel) B B fun G => ?_
  convert Wait.worth F n N C rel (fun z => G (.inl z)) (fun z => G (.inr z)) B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((Up.fix_on ..).trans ?_) (funext fun z => by cases z <;> rfl))
    exact congrArg (Up.Fix.on · _ _ _) (funext fun z => by cases z <;> rfl)
  · exact (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (Up.fix_on ..) (funext fun z => by cases z <;> rfl))
end Graupel.Resets.Wide
