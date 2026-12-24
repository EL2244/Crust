import MoulinMajority.Adaptive.Light
import MoulinMajority.Adaptive.Main
import MoulinMajority.Adaptive.Proof.LightDrawn
import MoulinMajority.Adaptive.Proof.LightJoin
import MoulinMajority.Adaptive.Proof.LightSigner
/-! # The reductions over the light simulator -/
open Common.Hop MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Reduction Common MoulinMajority.Adaptive.Calls
open Common.Hop (tools calls_sample)
open Common.Hop.Pass (spends_up)
open Quantum (Same)
open MoulinMajority.LightSimulator (run_same)
open MoulinMajority.KeyOnly (kinds kinds_comp none_kind flat_ora leads_for leads_low made_solver passes_one passes_core passes_sis coreFor solverFor
  solver forger_eq)
variable {G : Setup} {α β : Type}

theorem few (hG : G.Fit) {t : Task G} (ht : t.Ok) : #(seats t) ≤ 256 := by
  have u (ρ) : #(G.members ρ) ≤ 128 := (card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => mem_coe.2 (mem_Icc.2 (hG.1 j)))
    (hG.2 ρ).1.injOn).trans (by simp)
  have v : #t.receivers ≤ 128 := by cases t <;> first | exact Nat.zero_le _ | exact u _
  have := (card_le_card ht.1).trans (u _)
  exact (card_union_le _ _).trans (by omega)
/-- The last step of both simulators. -/
def ending (o : Win) (z : Stand G × Notes G) : OverIdeal Box.Output :=
  if z.1.Counts o then (letI := Bad.of z.1.fallen; Sim.last o z.1.s) else pure ⟨none, []⟩
theorem ending_full (o : Win) (k : Kept G) (U : Ghost G) : ending o (full k U) = ending o (k.z, k.n) := by
  have e : (full k U).1.Counts o ↔ k.z.Counts o := by
    simp only [Stand.Counts, Stand.Capped, full, fill, List.countP_map]
    rfl
  exact if_congr e rfl rfl
theorem sim_same (hG : G.Fit) (A : Attacker G Win) : Same ((simulator G).run A ()) ((simulatorFalls G).run A ()) := by
  have e {τ : Type} (h : (x : Act G) → τ → OverIdeal (x.Reply × τ)) (z : τ) (L : Win × τ → OverIdeal Box.Output) :
      ((A ()).serve (fun x z => lowered (h x z)) z >>= fun r => lowered (L r)) = lowered ((A ()).serve h z >>= L) :=
    (congrArg (· >>= _) (MoulinMajority.LightSimulator.lowered_serve h (A ()) z)).trans (MoulinMajority.LightSimulator.lowered_bind ..).symm
  refine Same.aside _ ((Same.of_eq (e answer _ fun r => ending r.1 (r.2.z, r.2.n))).trans
    (Same.trans (fun σ h s => ?_) (Same.of_eq (e (Sim.answer ∅) _ fun r => ending r.1 r.2).symm)))
  exact (MoulinMajority.LightSimulator.lowered_law ..).trans ((boxed_same hG ending ending_full (A ()) _ _ s).trans (MoulinMajority.LightSimulator.lowered_law ..).symm)

section
variable {e : Call → Bool} {A B : ℕ}
theorem calls_draw (j : Party G) (rows : Rows G) (I : SessionId G) : Law.Calls e (draw j rows I) 0 := by
  unfold draw; split
  exacts [trivial, Law.calls_map.2 (calls_sample (n := 0) _)]
theorem calls_draws (j : Party G) (l : List (SessionId G)) (rows : Rows G) : Law.Calls e (l.foldlM (draw j) rows) 0 := by
  induction l generalizing rows with
  | nil => trivial
  | cons I l ih => exact calls_add (m := 0) (n := 0) (calls_draw j rows I) ih
variable (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include ha hb
theorem spends_move (x : Move G) (k : Kept G) (hz : Calls.Quiet k.z) : Law.Spends e (move x k) (A * 1024 + 32 * B) fun y _ => Calls.Quiet y.2.z :=
  let c := counts_mode ha hb k.z.fallen k.z.fallen
  Law.spends_map.2 (pays_move (μ := modeFor _ _) (counts_hooks ha hb _) ⟨fun _ _ hs _ => Law.spends_map.2
    (Law.spends_of_calls (calls_sample (n := 0) _) le_rfl fun _ _ _ => hs), c.dith, c.takes, c.first, c.enter, c.after⟩ (by omega) x k.z hz k.n)
theorem spends_light (x : Act G) (k : Kept G) (hz : Calls.Quiet k.z) : Law.Spends e (answer x k) (A * 1024 + 32 * B) fun y _ => Calls.Quiet y.2.z := by
  rcases x with (_ | _ | c | _ | _) | j
  case move.abort =>
    refine Law.spends_bind.2 ((spends_move ha hb (.abort c) k hz).imp fun y _ h => ?_)
    cases k.z.w.runs[c]? with
    | none => exact h
    | some a =>
      obtain ⟨_ | _ | _ | _, k'⟩ := y <;> try exact h
      simp only [Option.elim_some, disclose]
      cases a.transcript.sid with
      | none => exact h
      | some I => exact Law.spends_map.2 (Law.spends_of_calls (calls_draw ..) (Nat.zero_le _) fun _ _ _ => h)
  case fall =>
    show Law.Spends e (ite _ _ _) _ _
    split
    · exact Law.spends_bind.2 (Law.spends_of_calls (calls_draws ..) (Nat.zero_le _) fun _ _ _ =>
        quiet_without (quiet_patches _ _ _ (k.z, k.n) hz) j)
    · exact hz
  all_goals exact spends_move ha hb _ k hz
end
theorem steps_light {c : Call ⊕ Empty → Bool} {A B w : ℕ} (ha : ∀ z, (c (.inl (.ora z))).toNat ≤ A)
    (hb : ∀ x, x.isOra = false → (c (.inl x)).toNat ≤ B) (hw : A * 1024 + 32 * B ≤ w) :
    (simulator G).Steps Act.isOra c (fun k => Calls.Quiet k.z) w :=
  let _ : Bad := ⟨fun _ => False⟩
  { first := fun _ => quiet_init
    host := fun x k _ hz => spends_lowered (spends_up (spends_light (e := fun y => c (.inl y)) ha hb x k hz) hw fun _ _ _ h _ => h)
    last := fun o k h => (steps_falls ∅ ha hb hw).last o (k.z, k.n) h }
theorem leads_light (all : Bool) : ShapedAbove (trimmedLight G all) Act.isOra Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  have a := steps_light (G := G) (c := Sum.elim Call.isOra fun _ => true) (w := 1024) (A := 1) (B := 0) (fun _ => le_rfl)
    (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num)
  have b := steps_light (G := G) (c := onBelow (!Call.isOra ·)) (w := 32) (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num)
  refine ⟨ansFalls, fun k : Kept G => Calls.Quiet k.z, ⟨fun s x h => ?_, (reads_falls ∅).weigh⟩, ⟨a.first, a.host, fun o => a.last _⟩,
    ⟨b.first, b.host, fun o => b.last _⟩, fun _ _ => trivial, False.elim⟩
  rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | rfl | cases h
theorem passes_light (all : Bool) : KeyOnly.Forwards (trimmedLight G all) Act.isOra Call.isOra := fun x s h => by
  rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem run_trimmed (all : Bool) (A : Attacker G Win) : (trimmedLight G all).run A = (simulator G).run fun i => trim all <$> A i := by
  funext i
  have e {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
      (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    induction p generalizing s with
    | ret => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
  simp only [Layer.run, trimmedLight, e, bind_map_left]
  rfl

theorem same : LightSame := fun G hG => by
  have seen (all κ A i) : Same (seenLight G all κ A i) (seenFrom G all κ A i) := run_same _ (fun _ => sim_same hG _) i
  refine ⟨fun t => few hG, fun A => ⟨sim_same hG A, fun κ k => ⟨fun all => ?_, fun pre => ?_⟩⟩⟩
  · exact (Same.refl _).bind fun ω => run_same _ (run_same _ (seen all κ A)) _
  · exact Same.bind (run_same _ (run_same _ (seen true κ A)) _) fun _ => .refl _
theorem still_ending (o : Win) (z : Stand G × Notes G) : Still (ending o z) := by
  unfold ending
  split
  · cases o with
    | shareModQ no x =>
      simp only [Sim.last]
      cases z.1.s.stored[no]? with
      | none => trivial
      | some y => exact (still_ideal (still_call _)).map _
    | _ => trivial
  · trivial
theorem drawn : LightDraws := fun _ hG => ⟨⟨Inv, ⟨nofun, rfl, rfl, nofun, nofun⟩, fun x k i => draws_lowered (answer_draws hG (fun _ => few hG) x k i),
  fun o k => draws_lowered ((still_ending o (k.z, k.n)).draws fun _ => trivial)⟩, not_narrow⟩
theorem algorithms : LightAlgorithms := fun G κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  refine ⟨fun all => Hop.Shaped.reduction (L := forgingLight G all κ)
    (joinedFalls κ (leads_light all) (leads_for _) (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2))
      (fun _ => le_max_left ..) le_rfl)
    (fun A => ?_) rfl (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))) small_falls (Hop.small_const Out)
    (.inr (.inr ⟨KeyOnly.Forwards.comp (passes_light all) (.comp (passes_one _ κ)
      (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _))), le_rfl⟩)),
    fun pre => signs_counted (L := findingLight G κ)
      (joinedFalls κ (leads_light true) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl)
      (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)))
      (KeyOnly.Forwards.comp (passes_light true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))) pre fun A => ?_⟩
  · simp only [forgingLight, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmed]
    exact funext fun i => (forger_eq ..).symm
  · simp only [findingLight, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmed]; rfl
theorem forger_value (hG : G.Fit) (all κ A) : World.rom.nma65 true (forgerLight G all κ A) = World.rom.nma65 true (forgerFalls G all κ A) :=
  Forms.nma_same _ _ fun k => (((same G hG).2 A).2 κ k).1 all
theorem signer_value (hG : G.Fit) (κ A pre) : World.rom.nma65 true (signerLight G κ A pre) = World.rom.nma65 true (signerFalls G κ A pre) :=
  Forms.nma_same _ _ fun k => (((same G hG).2 A).2 κ k).2 pre
theorem forgery : UnforgeableLight := fun G A n M h => by
  simp only [forger_value h.1.1]; exact unforgeable G A n M h
theorem forgery_quantum : UnforgeableLightQuantum := fun G A n d h M s c a m => by
  simp only [forger_value s.1]; exact unforgeable_quantum G A n d h M s c a m
theorem secrecy : SecretLight := fun G A n M pre h => by
  simp only [forger_value h.1.1, signer_value h.1.1]; exact secret G A n M pre h
theorem secrecy_quantum : SecretLightQuantum := fun G A n d h M pre s c a m => by
  simp only [forger_value s.1, signer_value s.1]; exact secret_quantum G A n d h M pre s c a m
end MoulinMajority.Adaptive.Light
