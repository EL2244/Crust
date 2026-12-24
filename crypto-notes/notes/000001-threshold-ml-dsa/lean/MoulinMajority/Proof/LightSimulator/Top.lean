import MoulinMajority.Proof.KeyOnly.RowTop
import MoulinMajority.Proof.LightSimulator.Stop
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Proof.Simulation.ShapeDigest
open Common.Hop MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.LightSimulator
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Reduction Common MoulinMajority.KeyOnly
open Shared.Gauss (Key)
open Common (Layer)
open Common.Hop (tools lasts)
open Common.Hop (Flat)
open Common.Hop.Pass (spends_up)
open Quantum (Same)
open Moulin.Proof.Chain (Written)
variable {G : Setup} {α β : Type}

theorem few (hG : G.Ok) {t : Task G} (ht : t.Ok) : #(partiesOf t) ≤ 256 := by
  have u (ρ) : #(G.members ρ) ≤ 128 := (card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => mem_coe.2 (mem_Icc.2 (hG.1 j)))
    (hG.2 ρ).1.injOn).trans (by simp)
  have v : #t.receivers ≤ 128 := by cases t <;> first | exact Nat.zero_le _ | exact u _
  have := (card_le_card ht.1).trans (u _)
  exact (card_union_le _ _).trans (by omega)
theorem lowered_bind (p : OverIdeal α) (f : α → OverIdeal β) : lowered (p >>= f) = lowered p >>= fun a => lowered (f a) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem lowered_serve {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → OverIdeal (R x × σ)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => lowered (h x s)) s = lowered (p.serve h s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (bind_congr (x := lowered (h x s)) fun r => ih r.1 r.2).trans (lowered_bind _ _).symm
theorem lowered_law {σ : Type} (h) (p : OverIdeal α) (s : σ) : lawWith h (lowered p) s = lawWith (fun x => h (.inl x)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact congrArg (h (.inl x) s).bind (funext fun r => ih r.1 r.2)
theorem sim_same (hG : G.Ok) (A : Adversary G Win) : Same ((simulator G).run A ()) ((MoulinMajority.simulator G).run A ()) := by
  have e (h : (x : Move G) → GameState G → OverIdeal (x.Reply × GameState G)) : ((A ()).serve (fun x z => lowered (h x z)) .init >>= fun r =>
      lowered (Sim.last r.1 r.2.2)) = lowered ((A ()).serve h .init >>= fun r => Sim.last r.1 r.2.2) := by
    rw [lowered_serve, lowered_bind]
  refine Same.aside _ ((Same.of_eq (e _)).trans (Same.trans (fun σ h s => ?_) (Same.of_eq (e _).symm)))
  rw [lowered_law, lowered_law]
  exact boxed_same hG Sim.last (A ()) _ _ s
theorem run_same {I Q I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') {B B' : I → Prog Q R α}
    (h : ∀ i, Same (B i) (B' i)) (i : I') : Same (L.run B i) (L.run B' i) :=
  Same.aside _ ((Same.refl _).bind fun y => ((h y.1).serve _ _).bind fun _ => .refl _)

section
variable {e : Call → Bool} {A B : ℕ} (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include hb in
theorem calls_first' (w : World G) (a : PrepRun G) (κ : PrepResult G) (ha : a.transcript.task.Ok) : Law.Calls e (firstCommit w a κ) (8 * B) := by
  have u := calls_first hb w a κ ha
  rw [first_eq] at u
  unfold firstCommit
  revert u
  cases (a.transcript.task.parties \ G.corrupt).min with
  | top => exact id
  | coe h => exact fun u π _ x _ => u (π, x) (PMF.mem_support_uniformOfFintype _)
include ha hb in
theorem spends_light (x : Move G) (z : GameState G) (hz : z.1.Oks ∧ z.2.Tame) :
    Law.Spends e (host x z) (A * 1024 + 32 * B) fun y _ => y.2.1.Oks ∧ y.2.2.Tame := by
  have u (s x) : Law.Spends e (MoulinMajority.host (mode s) x z) (A * 1024 + 32 * B) fun y _ => y.2.1.Oks ∧ y.2.2.Tame :=
    let c := mode_counts (counts_sim ha hb) firstCommit (F := 8 * B) fun w r κ hr => calls_first' hb w r κ hr
    Law.spends_map.2 (spends_answerW (μ := mode s) ⟨fun _ _ h _ _ => h, c.dith, c.takes, c.first, c.enter, c.after⟩ Task.plan x z.1 z.2 hz.1 hz.2 (by omega))
  cases x with
  | abort c => exact Law.spends_bind.2 ((u ∅ (.abort c)).imp fun y _ h _ _ => h)
  | _ => exact u _ _
end
theorem steps_light {c : Call ⊕ Empty → Bool} {A B w : ℕ} (ha : ∀ z, (c (.inl (.ora z))).toNat ≤ A)
    (hb : ∀ x, x.isOra = false → (c (.inl x)).toNat ≤ B) (hw : A * 1024 + 32 * B ≤ w) :
    (simulator G).Steps Move.isOra c (fun z => z.1.Oks ∧ z.2.Tame) w :=
  let u := steps_sim (G := G) ha hb hw
  ⟨u.first, fun x s _ hs => spends_lowered (spends_up (spends_light (e := fun y => c (.inl y)) ha hb x s hs) hw fun _ _ _ h _ => h), u.last⟩
theorem reads_light : (simulator G).Reads Move.isOra Call.isOra (fun _ => ()) ansSim id := by
  refine ⟨fun s x h => ?_, reads_sim.weigh⟩
  cases x with
  | online y => cases y <;> first | rfl | cases h
  | _ => cases h
theorem leads_light : ShapedAbove (simulator G) Move.isOra Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False :=
  ⟨ansSim, _, reads_light,
    steps_light (A := 1) (B := 0) (fun _ => le_rfl) (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num),
    steps_light (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num), fun _ _ => trivial, False.elim⟩
theorem leads_cut (all : Bool) : ShapedAbove (trimmed G all) Move.isOra Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  obtain ⟨ans, Inv, r, a, b, -⟩ := leads_light (G := G)
  exact ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun o => a.last _⟩, ⟨b.first, b.host, fun o => b.last _⟩, fun _ _ => trivial, False.elim⟩
theorem passes_light : Forwards (simulator G) Move.isOra Call.isOra := fun x s h => by
  rcases x with _ | _ | _ | _ | (z | _ | _ | _) <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem run_cut (all : Bool) (A : Adversary G Win) : (trimmed G all).run A = (simulator G).run fun i => trim all <$> A i := by
  funext i
  have e {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
      (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    induction p generalizing s with
    | ret => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
  simp only [Layer.run, trimmed, e, bind_map_left]
  rfl
theorem claims : Claims := fun G hG => by
  refine ⟨fun t => few hG, sim_same hG, fun κ => ⟨fun all => ⟨⟨fun A i => ?_, fun _ => rfl, ?_, ?_, ?_⟩, fun A i => ?_, fun _ => rfl, ?_, ?_, ?_⟩,
    ⟨fun A i => ?_, fun _ => rfl, ?_, ?_, ?_⟩, fun A i => ?_, fun _ => rfl, ?_, ?_, ?_⟩⟩
  · simp only [forging, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_cut]
    exact (run_same _ (run_same _ (run_same _ fun _ => sim_same hG _)) i).trans (.of_eq (forger_eq ..))
  · exact joined κ (leads_cut all) (leads_for _) (made_solver (I' := (Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact Forwards.comp (L := trimmed G all) passes_light (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _)))
  · simp only [finding, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_cut]
    exact run_same _ (run_same _ (run_same _ fun _ => sim_same hG _)) i
  · exact joined κ (leads_cut all) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact Forwards.comp (L := trimmed G all) passes_light (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))
  · simp only [deciding, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
    exact run_same _ (run_same _ (run_same _ fun _ => sim_same hG _)) i
  · obtain ⟨ans, Inv, a, b, c, -⟩ := made_key (j := 2) le_rfl False lasts G.caps
    exact joined κ leads_light (leads_low _) ⟨ans, Inv, a, b, c, False.elim⟩ (fun _ => le_max_right ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora ⟨fun _ => ⟨_, inferInstanceAs (Nonempty Out), rfl⟩, fun _ => .head _⟩))
  · exact Forwards.comp passes_light (.comp (passes_one _ κ) (.comp (passes_core _) (passes_key _)))
  · simp only [solving, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
    exact run_same _ (run_same _ (run_same _ fun _ => sim_same hG _)) i
  · obtain ⟨ans, Inv, a, b, c, -⟩ := made_sis (j := 2) le_rfl False lasts G.caps
    exact joined κ leads_light (leads_low _) ⟨ans, Inv, a, b, c, False.elim⟩ (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact Forwards.comp passes_light (.comp (passes_one _ κ) (.comp (passes_core _) (passes_sis _)))
end MoulinMajority.LightSimulator
