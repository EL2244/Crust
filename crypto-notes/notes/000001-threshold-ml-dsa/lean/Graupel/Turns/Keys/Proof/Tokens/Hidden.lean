import Graupel.Proof.IdealKeygen.LowLock
import Graupel.Turns.Keys.Proof.Tokens.Paid
open Common.Hop
/-! # After key generation, Graupel with tokens: the search for an unlock string, priced by the attempts under the cap -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
namespace Hides
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign Graupel.Proof.Sign.Boxed Graupel.Proof.Hops.Keygen
open Common (Game)
open Graupel.Proof.Hops (tools)
open Graupel.Proof.Two.Sign.Boxed (begun layer_profile)
open Graupel.Proof.Sign.Labels (Tied)
open Graupel.Proof.Sign.Tokens (onOra isHide isCell granted hide_counted sending_pays sending_hash unsent)
open Graupel.Release (Freed noting_eq boxing boxing_profile)
open Graupel.Tamper (Named any ora own_late profile_late)
open Graupel.IdealKeygen (sampled drawOn bare_late late_drop late_tied late_on)
variable {D : Type} (C : Caps) (E : Two.Sign.Engine) (mv : D → Holder → PMF Holder)

/-- The law of the holder at the change, and the state with the new holder. -/
abbrev law {σ : Type} (d : D) (s : (Holder × σ) × Freed) : PMF Holder := mv d s.1.1
abbrev put {σ : Type} (_ : D) (k : Holder) (s : (Holder × σ) × Freed) : (Holder × σ) × Freed := ((k, s.1.2), s.2)
def triedBy (code : Holder → InCode E) : Game Sign.Given (Named InReply D) Sign.Output :=
  drawOn Inner.dist ((fun y => (y.1, y.2, Freed.start)) <$> begun E) (Release.noting C code (·.pk))
    (fun a s => (code s.1.1).forges s.1.1.pk a (Graupel.Release.read s)) Sign.Call.isOra any (law mv) put
theorem tried_by (m B) : Game.chance (sampled (Graupel.Release.tried C E m) Sign.Call.isOra any false (law mv) put) B =
    (triedBy C E mv (code C E m)).chance B := by
  refine late_on.trans ?_
  simp only [decide_true, Bool.and_true, id_map']; rfl
/-- The signer's steps over the box on seeds, with the record and the change. -/
def onBox := sampled (boxing C E (sending C E)) Sign.Call.isOra any false (law mv) put
theorem seeds_eq (shut : seeds.Name → Hide.X seeds Fine) (B) : (Hide.boxed seeds shut).chance ((onBox C E mv).run B) =
    (triedBy C E mv fun k => Sign.late C E k (shown C shut)).chance B := by
  rw [Hide.boxed, ← on_via (ν' := Inner.dist) route fun p => tools.tables.1 _ _ _ _ _ _ _ place same p place_inj
    (by rintro ((_ | _) | _) <;> exact PMF.map_id _)]
  have e : onBox C E mv = sampled ⟨_, Empty, Nothing, fun e => e.elim, fun _ => (fun y => (y.1, y.2, Freed.start)) <$> begun E,
      Release.noting C (sending C E) (·.pk), fun a s => (sending C E s.1.1).forges s.1.1.pk a (Graupel.Release.read s)⟩
      Sign.Call.isOra any false (law mv) put := by
    unfold onBox boxing Graupel.Release.noted Graupel.Release.recorded
    rfl
  rw [e]
  refine (bare_late (μ := law mv) (put := put) _ _ _ _ (pure ((), [])) (routed shut)).trans ?_
  refine late_drop Prod.fst (fun s => Spent s.1.1.2.1.used.length s.1.1.2.1.stage s.2) (.refl _) (fun _ => nofun)
    (fun x s j => ?_) (fun a s _ => ?_) fun _ _ j => ⟨rfl, fun _ => ⟨rfl, j⟩⟩
  · obtain ⟨a, b⟩ := (sending_follows shut s.1.1.1).serve (pk := s.1.1.1.pk) x s.1.1.2 s.2 ⟨j, rfl⟩
    simp only [noting_eq, Boxed.serve_map, Functor.map_map]
    refine ⟨?_, leaves_fmap (leaves_mono b fun r e => e.1)⟩
    rw [← a, Functor.map_map]
  · rw [(sending_follows shut s.1.1.1).forges, bind_map_left]; exact bind_pure _
variable {C E mv}
theorem closes_congr {closes closes' : Holder → (x : Close) → Held → Prog Inner Inner.Ans x.Value}
    (h : ∀ g k x y, fixed g (closes k x y) = fixed g (closes' k x y)) (B) :
    (triedBy C E mv fun k => Sign.late C E k (closes k)).chance B = (triedBy C E mv fun k => Sign.late C E k (closes' k)).chance B := by
  have step (g x s) : fixed g (Release.noting C (fun k => Sign.late C E k (closes k)) (·.pk) x s) =
      fixed g (Release.noting C (fun k => Sign.late C E k (closes' k)) (·.pk) x s) := by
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
theorem sends (B) : Law.Calls Hide.Call.releases ((onBox C E mv).run B ()) C.tries := by
  have hh (k s y) : Law.Calls (onBelow (!Hide.Call.isOra ·)) ((sending C E k).hash s y) 0 := calls_read s unsent y
  refine Hide.sent _ _ _ (Pass.sends_layer (L := onBox C E mv) (c := id) (profile_late (boxing_profile (layer_profile (up := upHide)
    (fun _ => rfl) (by rintro ((_ | _) | _) _ <;> exact weigh_below rfl le_rfl)))) ?_)
  exact own_late (L := boxing C E (sending C E)) (move := fun d s => (fun k => (true, put d k s)) <$> sample (law mv d s))
    (fun s => Boxed.left C 0 0 1 s.1.2.1) (fun _ _ _ => left_start.trans_le (by omega))
    (fun x s k hx u => Law.spends_map.2 (Law.spends_map.2 (serve_left (hh _) (fun x n s => calls_fresh s x n) (fun _ _ _ _ => trivial)
      (calls_opens unsent _) (fun _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) x s.1.2 k hx u)))
    (fun _ _ _ l _ _ => l) (fun _ _ => Law.calls_mono (calls_forges (hh _) ..) (Nat.le_add_left ..)) B
/-- The masked z of an attempt that is shut becomes uniform, for a caller with one mask at most for each attempt. -/
theorem hidden_le {B} (h : ∀ i, ((Credit.credit (onOra isHide) granted).gate True Sign.Call.isOra).Runs (B i) (false, 0) fun _ _ => True) :
    (triedBy C E mv (code C E .ideal)).chance B ≤ (triedBy C E mv (code C E .hidden)).chance B + (C.tries + C.tries) * eSeed := by
  have cells := ((Credit.keeps_credit (L := boxing C E (sending C E)) (fun s => C.tries - s.1.2.1.used.length) (n := C.tries)
    (fun _ _ _ => le_rfl) (fun x s => Tokens.Pays.bind ((sending_pays C E x s.1).imp fun _ _ u => u))
    fun a s => calls_forges (d := 0) (sending_hash C E _) ..).late (no := any) (lost := false)
      (move := fun d s => (fun k => (true, put d k s)) <$> sample (law mv d s)) fun _ _ _ _ l _ _ => l).run h ()
  have := hide_counted seeds ((onBox C E mv).run B) cells.calls (sends B)
  rw [Hide.real, Hide.ideal, seeds_eq, seeds_eq, closes_congr fun g _ => shown_real g, closes_congr fun g _ => shown_ideal g] at this
  exact this
end Hides
theorem hidden : Hidden := fun o B => (Hides.tried_by caps engine (move o) ..).trans_le
  ((Hides.hidden_le (Credit.masks_few o none B)).trans_eq (congrArg (· + _) (Hides.tried_by caps engine (move o) ..).symm))
end Graupel.Turns.Keys.WithTokens
