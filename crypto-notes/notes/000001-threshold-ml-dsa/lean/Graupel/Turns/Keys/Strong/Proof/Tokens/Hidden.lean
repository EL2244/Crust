import Graupel.Turns.Keys.Proof.Tokens.Paid
import Graupel.Turns.Keys.Strong.Proof.Lock
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
open Common.Hop
/-! # After key generation, the strong forms with tokens: the search for an unlock string, priced by the attempts under the cap -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
namespace Hides
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign Graupel.Proof.Sign.Boxed Graupel.Proof.Hops.Keygen
open Graupel.Proof.Hops (tools)
open Graupel.Proof.Two.Sign.Boxed (layer_profile)
open Graupel.Proof.Sign.Labels (Tied)
open Graupel.Proof.Sign.Tokens (onOra isHide granted hide_counted sending_pays sending_hash unsent)
open Graupel.Release.Marks (noting noting_eq pointed_profile)
open Graupel.Tamper (any profile_late)
open Graupel.IdealKeygen (late_tied)
open Cells (law turning calls_won triedAt)
open Locked (triedBy tried_by boxing onBox follows_on onBox_own)
open WithTokens.Credit (credit keeps_credit)
variable {C : Caps} {E : Two.Sign.Engine} {o : Origin} {up : Sign.Output → Prop}

theorem seeds_eq (shut : seeds.Name → Hide.X seeds Fine) (B) : (Hide.boxed seeds shut).chance ((onBox C E o up (sending C E)).run B) =
    (triedBy C E o up fun k => Sign.late C E k (shown C shut)).chance B := by
  rw [Hide.boxed, ← on_via (ν' := Inner.dist) route fun p => tools.tables.1 _ _ _ _ _ _ _ place same p place_inj
    (by rintro ((_ | _) | _) <;> exact PMF.map_id _)]
  exact follows_on (pure ((), [])) (routed shut) (fun k _ => k) Spent (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl)
    (fun k _ => sending_follows shut k) (.refl _) nofun B
/-- Codes that differ in the lock alone, where they have one law at each table, give one chance. -/
theorem closes_congr {closes closes' : Holder → (x : Close) → Held → Prog Inner Inner.Ans x.Value}
    (h : ∀ g k x y, fixed g (closes k x y) = fixed g (closes' k x y)) (B) :
    (triedBy C E o up fun k => Sign.late C E k (closes k)).chance B = (triedBy C E o up fun k => Sign.late C E k (closes' k)).chance B := by
  have step (g x s) : fixed g (noting C (fun k => Sign.late C E k (closes k)) (·.pk) x s) =
      fixed g (noting C (fun k => Sign.late C E k (closes' k)) (·.pk) x s) := by
    obtain ⟨⟨k, t, s⟩, l⟩ := s
    rcases x with z | x | x | x
    · rfl
    · rfl
    · rfl
    by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, r⟩ := r
      simp only [noting_eq, serve_ready _ _ r, fixed_map]
      exact congrArg _ (congrArg _ (h ..))
    · simp only [noting_eq, serve_idle _ _ r]
  have same {β γ : Type} (p : PMF (β × γ)) : Tied (Labels.Both Eq) p p := fun F F' u =>
    Tied.refl p F F' fun a _ e => e ▸ u a a ⟨rfl, rfl⟩
  refine late_tied id (fun _ v => v) injective_id (fun _ => PMF.map_id _) Eq (fun g => same _) ?_ ?_ ?_
  · rintro g x s _ rfl; exact .eqs (step g x s) rfl (same _)
  · rintro g a s _ rfl; rfl
  · rintro d s _ rfl; exact ⟨rfl, fun _ => rfl⟩
theorem sends (B) : Law.Calls Hide.Call.releases ((onBox C E o up (sending C E)).run B ()) C.tries :=
  Hide.sent _ _ _ (Pass.sends_layer (L := onBox C E o up (sending C E)) (c := id) (profile_late (pointed_profile (layer_profile (up := upHide)
    (fun _ => rfl) (by rintro ((_ | _) | _) _ <;> exact weigh_below rfl le_rfl))))
    (onBox_own (code := sending C E) (w := 1) (fun _ s y => calls_read s unsent y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens unsent) (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by omega) B))
/-- The masked z of an attempt that is shut becomes uniform, for a caller with one mask at most for each attempt. -/
theorem hidden_le {B} (h : ∀ i, ((credit (onOra isHide) granted).gate True Sign.Call.isOra).Runs (B i) (false, 0) fun _ _ => True) :
    (triedAt C E o up .ideal).chance B ≤ (triedAt C E o up .hidden).chance B + (C.tries + C.tries) * eSeed := by
  have cells := ((keeps_credit (L := boxing C E up (sending C E)) (fun s => C.tries - s.1.2.1.used.length) (n := C.tries)
    (fun _ _ _ => le_rfl) (fun x s => Sign.Tokens.Pays.bind ((sending_pays C E x s.1).imp fun _ _ u => u))
    fun a s => calls_won (d := 0) (sending_hash C E _ _)).late (no := any) (lost := false)
      (move := fun d s => (fun γ => (true, turning o d γ s)) <$> sample (law o d s)) fun _ _ _ _ l _ _ => l).run h ()
  have := hide_counted seeds ((onBox C E o up (sending C E)).run B) cells.calls (sends B)
  rw [Hide.real, Hide.ideal, seeds_eq, seeds_eq, closes_congr fun g _ => shown_real g, closes_congr fun g _ => shown_ideal g] at this
  rw [tried_by, tried_by]
  exact this
end Hides
theorem hidden : Hidden := fun o B => (Cells.tried_at ..).trans_le
  ((Hides.hidden_le (WithTokens.Credit.masks_few o none B)).trans_eq (congrArg (· + _) (Cells.tried_at ..).symm))
end Graupel.Turns.Keys.Strong.Tokens
