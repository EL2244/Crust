import Graupel.Proof.Release.Sums
import Graupel.Proof.Tamper.Relayed
import Graupel.Proof.Tamper.Release.Plan
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: from stored shares to offsets, for a caller that is shown the keys -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Layer)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Proof.Up.Held (Ends)
open Graupel.Release (shown first_shown fix_showing first_passing sidePart side_eq)
namespace Relayed
variable {α D : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ) (v : Ends E α)
  (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Up.Keys E → Disks S → Disks S)
  (bare : D → Disks S → Disks S) (tab : D → Up.Table E → Up.Table E)
/-- The game below the layer on offsets, at a fixed table. -/
abbrev moved (G : (z : Sign.Top ⊕ Offsets.Cell 128) → Both S z) :=
  (shown ((Up.Held.held R C H v).fix fun z => G (.inl z)) (·.1)).under
    (Graupel.Release.passing (Reductions.toHeld R α) (Up.Keys E)) fun c => G (.inr c)
theorem moved_first (G F) : avg (moved R C H v G).first F = avg (fixed (fun z => G (.inl z)) (start E)) fun κ => avg (unif _) fun a =>
    let y := R.targets.shared (0 : S.Share) a
    F ((κ, κ.table.toPublic, y.1), ⟨Up.Sums.tableOf (fun z => G (.inl z)) κ.table.toPublic, y.2, fun _ => none⟩, κ, Held.State.start) := by
  refine ((first_passing ..).trans (held_first ..)).trans (congrArg _ (funext fun κ => ?_))
  have read (z fin) := (val_held R C H (fun z => G (.inl z)) κ (fun c => G (.inr c)) v (.sum (.ora z) 0 0) fin .start).trans
    ((fixed_still ..).trans ((Hyb.val_map ..).trans (val_ora reads_still ..)))
  exact (Hyb.val_bind ..).trans ((read ..).trans ((Hyb.val_bind ..).trans ((read ..).trans ((Hyb.val_bind ..).trans
    ((read ..).trans ((Hyb.val_bind ..).trans ((Hyb.val_sample ..).trans (congrArg _ (funext fun a => Hyb.val_pure ..)))))))))
theorem stock_fix (G) : Game.fix _ ((Up.Part.self (Graupel.Release.handed R C H v)).pull G) = shown (stock R C H v G) (·.1) :=
  fix_showing (Up.Held.handed R C H v) (·.1) G
theorem moved_fix (G) : Game.fix _ ((Graupel.Release.relayPart R C H v).pull G) = moved R C H v G :=
  (side_eq ..).trans (congrArg (Up.Fix.under · (Graupel.Release.passing (Reductions.toHeld R α) _) fun c => G (.inr c))
    (fix_showing (Up.Held.held R C H v) (·.1) fun z => G (.inl z)))
theorem worth (fits : R.Fits) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (whole : ∀ d κ, S.whole (low d κ) = S.whole κ)
    (keep : ∀ d κ x x₀, Lifted R (S.whole κ) x x₀ → Lifted R (S.whole κ) (disks d κ x) (bare d x₀))
    (B : Up.Keys E × Up.Given S → Prog (Ask S ⊕ D) (Named Ask.Reply D) α) (free : ∀ i, Law.Calls (onBelow hands) (B i) 0) (G) :
    (avg (shown (stock R C H v G) (·.1)).first fun y => since (shown (stock R C H v G) (·.1)) Ask.isOra any
      (fun d s => (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2)) (B y.1) y.2) ≤
    avg (moved R C H v G).first fun y => since (moved R C H v G) Ask.isOra any
      (fun d s => (pass d s.2.1, ⟨tab d s.1.T, bare d s.1.d, s.1.y⟩, low d s.2.1, s.2.2)) (B y.1) y.2 := by
  have targets : R.targets.Fits := ⟨(fits.each 0).roster.unit, (fits.each 0).roster.apart, fun r => (fits.each r).room.1,
    fun r => (fits.each r).few⟩
  refine ((first_shown ..).trans (stock_first ..)).trans_le (le_of_le_of_eq (avg_le_avg fun κ m => ?_) (moved_first ..).symm)
  rw [(Sums.start_keys _ m).1, Up.avg_shift fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ]
  refine Hyb.avg_mono _ fun a => ?_
  have e := targets.shared_add (S.whole κ) (fun _ => 0) a
  have lift : Lifted R (S.whole κ) (R.targets.shared (S.whole κ) (a + fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ)).2
      (R.targets.shared 0 a).2 := by rw [e]; rfl
  dsimp only
  rw [congrArg Prod.fst e]
  refine early_at (M := shown (stock R C H v G) (·.1)) (M' := moved R C H v G) (Law.Calls (onBelow hands) · 0) (fun _ _ _ h => h)
    (fun _ _ h r => by simpa using h.2 r) (fun x F F' hx le => ?_) (fun d q h k => ⟨k, ?_⟩) _ (free _)
  · rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
    exact (stock_ora R C H v G z r name κ _ F).trans_le ((le _).trans_eq (relay_ora R C H v G z r name _ κ F').symm)
  · have := relayed_val R C H v G (low d κ) ((congrArg (Lifted R · _ _) (whole d κ)).mpr (keep d κ _ _ lift)) (fun _ => none) _ (calls_erase h)
    rw [table] at this
    exact this
theorem profile_moved : (Graupel.Release.passing (Reductions.toHeld R α) (Up.Keys E)).Profile Ask.isOra Up.Held.Call.isOra id :=
  (counts_held (R := R) (look := fun (a : α) _ _ => a)).profile
theorem only_moved (i) : Only Up.Held.Call.isOra ((Graupel.Release.passing (Reductions.toHeld R α) (Up.Keys E)).first i) :=
  ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩
theorem relayed_le (fits : R.Fits) (lost : α) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (whole : ∀ d κ, S.whole (low d κ) = S.whole κ)
    (keep : ∀ d κ x x₀, Lifted R (S.whole κ) x x₀ → Lifted R (S.whole κ) (disks d κ x) (bare d x₀)) (B)
    (free : ∀ i, Law.Calls (onBelow hands) (B i) 0) :
    (game (Graupel.Release.handed R C H v) Ask.isOra fun d s => (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2)).chance B ≤
      (game (Graupel.Release.held R C H v) Up.Held.Call.isOra fun d s => (pass d s.1, low d s.1, s.2)).chance
        ((passing (Graupel.Release.passing (Reductions.toHeld R α) (Up.Keys E)) Ask.isOra any lost id
          fun d s => pure ⟨tab d s.T, bare d s.d, s.y⟩).run B) := by
  have := @Up.Sums.top_countable E
  have : ∀ z, Countable (Both S z) := by rintro (z | z) <;> infer_instance
  refine le_of_le_of_eq ?_ (chance_passing _ _ (profile_moved R) (only_moved R) _ _ _ _ _).symm
  refine late_compare' (V := Both S) (.self (Graupel.Release.handed R C H v)) (Graupel.Release.relayPart R C H v) B
    (fun G => shown (stock R C H v G) (·.1)) (moved R C H v) (stock_fix R C H v)
    (moved_fix R C H v) (fun _ d s => (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2))
    (fun _ d s => (pass d s.2.1, ⟨tab d s.1.T, bare d s.1.d, s.1.y⟩, low d s.2.1, s.2.2)) (fun _ => .rfl) (fun _ => .rfl) fun G => ?_
  exact worth R C H v pass low disks bare tab fits table whole keep B free G
end Relayed
theorem relayed : Relayed := fun E _ T N C fits B free => Relayed.relayed_le (rosters E T N C) caps 0 Graupel.Release.given
  Change.passes Change.low (Change.records E T N C) (·.disks E T N C 0) Change.below fits (none, []) (fun _ _ => rfl)
  (fun _ _ => rfl) lifted_records B (resharing_eq ▸ free)
end Graupel.Tamper.Release
