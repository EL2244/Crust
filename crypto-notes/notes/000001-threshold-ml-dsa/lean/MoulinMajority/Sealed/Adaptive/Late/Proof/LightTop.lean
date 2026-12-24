import MoulinMajority.Sealed.Adaptive.Late.Light
import MoulinMajority.Sealed.Adaptive.Late.Proof.LightRename
import MoulinMajority.Sealed.Adaptive.Late.Proof.TopKey
import MoulinMajority.Adaptive.Proof.LightTop
/-! # The reductions over the light simulator with late names -/
open Common.Hop MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Reduction Common MoulinMajority.Adaptive.Calls MoulinMajority.Adaptive.Late
open Common.Hop (tools)
open Quantum (Same)
open MoulinMajority.LightSimulator (run_same)
open MoulinMajority.KeyOnly (kinds kinds_comp none_kind flat_ora leads_for leads_low made_solver passes_one passes_core passes_sis coreFor solverFor
  solver forger_eq)
variable {G : Setup} {α β : Type}

theorem sim_sameLate (hG : G.Fit) (A : Attacker G Win) : Same ((simulatorLate G).run A ()) ((simulatorFallsLate G).run A ()) := by
  have e {τ : Type} (h : (x : Act G) → τ → OverIdeal (x.Reply × τ)) (z : τ) (L : Win × τ → OverIdeal Box.Output) :
      ((A ()).serve (fun x z => lowered (h x z)) z >>= fun r => lowered (L r)) = lowered ((A ()).serve h z >>= L) :=
    (congrArg (· >>= _) (MoulinMajority.LightSimulator.lowered_serve h (A ()) z)).trans (MoulinMajority.LightSimulator.lowered_bind ..).symm
  refine Same.aside _ ((Same.of_eq (e answerLate _ fun r => ending r.1 (r.2.z, r.2.n))).trans
    (Same.trans (fun σ h s => ?_) (Same.of_eq (e fullLate _ fun r => ending r.1 r.2).symm)))
  exact (MoulinMajority.LightSimulator.lowered_law ..).trans ((boxed_sameLate hG ending ending_full (A ()) _ _ s).trans (MoulinMajority.LightSimulator.lowered_law ..).symm)
theorem quiet_late {k : Kept G} {x : Act G} (h : Calls.Quiet k.z) : Calls.Quiet (k.late x).z := by
  let _ := Bad.of k.z.fallen
  refine ⟨fun b m => ?_, by simpa only [late_z, late_s] using h.2⟩
  obtain ⟨a, m', r⟩ := late_mem_back (late_w (x := x) ▸ late_z (k := k) ▸ m)
  exact r.transcript ▸ h.1 a m'
theorem host_ora (all : Bool) (x : Act G) (s : Kept G) (h : x.isOra = true) : (trimmedLightLate G all).host x s = (trimmedLight G all).host x s := by
  rcases x with (_ | _ | _ | _ | y) | _ <;> first | rfl | cases h
theorem leads_lightLate (all : Bool) : ShapedAbove (trimmedLightLate G all) Act.isOra Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  have a := steps_light (G := G) (c := Sum.elim Call.isOra fun _ => true) (w := 1024) (A := 1) (B := 0) (fun _ => le_rfl)
    (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num)
  have b := steps_light (G := G) (c := onBelow (!Call.isOra ·)) (w := 32) (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num)
  refine ⟨ansFalls, fun k : Kept G => Calls.Quiet k.z, ⟨fun s x h => ?_, (reads_falls ∅).weigh⟩,
    ⟨a.first, fun x s h i => a.host x _ h (quiet_late i), fun o => a.last _⟩,
    ⟨b.first, fun x s h i => b.host x _ h (quiet_late i), fun o => b.last _⟩, fun _ _ => trivial, False.elim⟩
  rw [host_ora all x s h]
  rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | rfl | cases h
theorem passes_lightLate (all : Bool) : KeyOnly.Forwards (trimmedLightLate G all) Act.isOra Call.isOra := fun x s h => by
  rw [host_ora all x s h]; exact passes_light all x s h
theorem run_trimmedLate (all : Bool) (A : Attacker G Win) : (trimmedLightLate G all).run A = (simulatorLate G).run fun i => trim all <$> A i := by
  funext i
  have e {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
      (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    induction p generalizing s with
    | ret => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
  simp only [Layer.run, trimmedLightLate, e, bind_map_left]
  rfl

theorem sameLate : LightSameLate := fun G hG => by
  have seen (all κ A i) : Same (seenLightLate G all κ A i) (seenFallsLate G all κ A i) := run_same _ (fun _ => sim_sameLate hG _) i
  refine ⟨fun t => few hG, fun A => ⟨sim_sameLate hG A, fun κ k => ⟨fun all => ?_, fun pre => ?_⟩⟩⟩
  · exact (Same.refl _).bind fun ω => run_same _ (run_same _ (seen all κ A)) _
  · exact Same.bind (run_same _ (run_same _ (seen true κ A)) _) fun _ => .refl _
theorem drawnLate : LightDrawsLate := fun _ hG => ⟨⟨Inv, ⟨nofun, rfl, rfl, nofun, nofun⟩,
  fun x k i => draws_lowered (answer_draws hG (fun _ => few hG) x (k.late x) (inv_late i)),
  fun o k => draws_lowered ((still_ending o (k.z, k.n)).draws fun _ => trivial)⟩, not_narrow⟩
theorem algorithmsLate : LightAlgorithmsLate := fun G κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  refine ⟨fun all => Hop.Shaped.reduction (L := forgingLightLate G all κ)
    (joinedFalls κ (leads_lightLate all) (leads_for _) (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2))
      (fun _ => le_max_left ..) le_rfl)
    (fun A => ?_) rfl (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))) small_falls (Hop.small_const Out)
    (.inr (.inr ⟨KeyOnly.Forwards.comp (passes_lightLate all) (.comp (passes_one _ κ)
      (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _))), le_rfl⟩)),
    fun pre => signs_counted (L := findingLightLate G κ)
      (joinedFalls κ (leads_lightLate true) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl)
      (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)))
      (KeyOnly.Forwards.comp (passes_lightLate true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))) pre fun A => ?_⟩
  · simp only [forgingLightLate, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedLate]
    exact funext fun i => (forger_eq ..).symm
  · simp only [findingLightLate, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedLate]; rfl
theorem forger_valueLate (hG : G.Fit) (all κ A) : World.rom.nma65 true (forgerLightLate G all κ A) = World.rom.nma65 true (forgerFallsLate G all κ A) :=
  Forms.nma_same _ _ fun k => (((sameLate G hG).2 A).2 κ k).1 all
theorem signer_valueLate (hG : G.Fit) (κ A pre) : World.rom.nma65 true (signerLightLate G κ A pre) = World.rom.nma65 true (signerFallsLate G κ A pre) :=
  Forms.nma_same _ _ fun k => (((sameLate G hG).2 A).2 κ k).2 pre
theorem forgeryLate (u : Late.Unforgeable) : UnforgeableLightLate := fun G A n M h => by
  simp only [forger_valueLate h.1.1]; exact u G A n M h
theorem forgery_quantumLate (u : Late.UnforgeableQuantum) : UnforgeableLightQuantumLate := fun G A n d h M s c a m => by
  simp only [forger_valueLate s.1]; exact u G A n d h M s c a m
theorem secrecyLate (u : Late.Secret) : SecretLightLate := fun G A n M pre h => by
  simp only [forger_valueLate h.1.1, signer_valueLate h.1.1]; exact u G A n M pre h
theorem secrecy_quantumLate (u : Late.SecretQuantum) : SecretLightQuantumLate := fun G A n d h M pre s c a m => by
  simp only [forger_valueLate s.1, signer_valueLate s.1]; exact u G A n d h M pre s c a m
theorem value_nonneg (hG : G.Fit) (κ) (A : Attacker G Win) (n M : ℕ) : 0 ≤ World.rom.nma65 true (forgerLightLate G false κ A) + fixedPoint n M := by
  rw [forger_valueLate hG]; exact Late.first_nonneg κ A n M
theorem fromStockLate (u : UnforgeableLightLate) : UnforgeableLightFromStockLate := fun G A n M h L pre S l₁ l₂ => (u G A n M h).trans (add_le_add
  (loss_mono (value_nonneg h.1.1 · A n M) fun _ => add_le_add (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le
    ((LowBits.Main.forStockKeys L l₁ l₂).1 pre S (2 ^ 38) _).1).trans (add_le_add le_rfl LowBits.Main.total)) le_rfl) le_rfl)
theorem fromLatticesLate (u : UnforgeableLightLate) : UnforgeableLightFromLatticesLate := fun G A n M h => (u G A n M h).trans (add_le_add
  (loss_mono (value_nonneg h.1.1 · A n M) fun _ => add_le_add
    ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl) le_rfl)
end MoulinMajority.Adaptive.Light
