import Ml87.Glaze.Centred.ReadsOn.Proof.Steps
import Ml87.Glaze.Centred.Proof.Check.Listing
import Ml87.Glaze.Centred.Game.Proof.Pool.CountsTools
-- A copy of `Glaze.Centred.ReadsOn.Proof.Top` at the constants of ML-DSA-87.
/-! The calls of H in the run on real messages. -/
noncomputable section
namespace Glaze.Game.Dealt.ReadsOn
open Common hiding Vec
open Common.Threshold _root_.ReadsOn Named OnEngine Classical
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {oneKey : Bool} {d : ℕ}

/-- Marks the calls of H below the oracles of the dealer. -/
abbrev onH₇ : Hash₇ Γ → Bool := onH
theorem calls_wrapped {Q σ : Type} {R : Q → Type} {o : Q → Bool} {a} {pub : {β : Type} → Public₇ β → Prog Q R β} {below} {same : σ} {s : Shelf}
    (hp : ∀ β (p : Public₇ β) n, Law.Calls Sum.isLeft p n → Law.Calls o (pub p) n) (hb : ∀ y, Law.Calls o (below y) (2 ^ 19)) (x) :
    Law.Calls o (wrapped (Γ := Γ) a pub below same s x) (2 ^ 19) := by
  rcases x with t | x
  · exact zero_map (hb _)
  cases x
  case install => exact zero_map (hp _ _ _ (install_calls (k := 1) (j := 0) (fun _ => le_rfl) (fun _ => Nat.zero_le _) ..).law)
  all_goals exact zero_elim trivial fun _ => calls_add (m := 0) (hb _) fun _ => zero_map (hp _ _ _ (outward_calls (fun _ _ => rfl) ..).law)
theorem calls_named (hK : ∀ r, (Γ.row r).K ≤ 388) (i run x r s) :
    Law.Calls (Sum.elim onH₇ fun _ => false) ((scheme₇ D).step i run x r s) (2 ^ 19) := by
  refine zero_map (calls_wrapped (fun _ _ _ h => calls_through (fun y => ?_) h) (fun y => zero_map (calls_through ?_ (calls_drawn D hK i run y () s.1))) _)
  · cases y <;> exact calls_call _ le_rfl
  · rintro (y | ⟨y, _⟩)
    · exact calls_call _ le_rfl
    · cases y <;> exact calls_call _ le_rfl
theorem isH_eq : (hash D oneKey d).isH = Sum.elim onH₇ fun _ => false := by
  funext z; rcases z with ((_ | _) | _) | _ <;> rfl
theorem calls_answer (hK : ∀ r, (Γ.row r).K ≤ 388) (M : Model (protocol D oneKey d).scheme) (x g) :
    Law.Calls (Sum.elim onH₇ fun _ => false) (M.answer x g) (x.isOracle.toNat + 2 ^ 19 * (!x.isOracle).toNat) := by
  cases x with
  | oracle x => exact zero_map (Law.calls_mono (calls_one x) (Nat.le_add_right ..))
  | step i run x =>
    refine calls_ite (fun r _ => calls_le (m := 0) (p := Prog.serve _ _ _) (calls_host (o := Sum.elim (Sum.elim onH₇ fun _ => false) fun _ => false)
      (fun y z => ?_) (zero_map (calls_through (fun y => ?_) (calls_named hK i run x r _))) _) (fun _ => trivial)
      (by simp [Move.isOracle])) trivial
    · cases y
      exacts [zero_map (calls_call _ le_rfl), calls_sample _]
    · cases y <;> exact calls_call _ le_rfl
  | corrupt i => trivial
  | ideal i x => rw [Model.answer]; split; exacts [zero_map (calls_sample _), trivial]
attribute [local irreducible] layout MoulinUnaided.EngineWire.constants Moulin.Engine.crs OnWire.openGame in
theorem wins (hK : ∀ r, (Γ.row r).K ≤ 388) {C cap n Qr} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)} (r) {A : OnWire.Attacker (model D oneKey d n Qr) Φ}
    (h : OnWire.Counted A n.q n.qM) : Wins r A (OnWire.forgery r A + term n) := by
  refine within_random _ (Law.calls_mono ?_ (show n.q + 2 ^ 19 * (n.qM / 2) + 4 ≤ n.q + 2 ^ 18 * n.qM + 4 by omega)) le_rfl
  rw [isH_eq]
  have hand (v e s) : Law.Calls (Sum.elim onH₇ fun _ => false) ((rest C cap (model D oneKey d n Qr)).handOver v e s) 0 := by
    unfold MoulinUnaided.Engine.Rest.handOver; split <;> trivial
  refine OnWire.calls_run (K := (rest C cap (model D oneKey d n Qr)).after layout) _ (b := Sum.elim Move.isOracle fun _ => false) (b' := Sum.elim (!·.isOracle) fun _ => false)
    (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) ?_ (fun y s => ?_) (fun _ _ _ => hand ..)
    (fun f s => zero_map (calls_forged _ (fun _ _ _ _ => ?_) ..)) (fun x => calls_less (fun y => ?_) (h x).1) fun x => calls_less (fun y => ?_) (h x).2
  · exact zero_map (zero_map (calls_through (o := fun _ => false) (fun _ => zero_call rfl) (Prog.Calls.none _ 0).law))
  · rcases y with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩
    any_goals trivial
    exacts [zero_map (calls_answer hK (model D oneKey d n Qr) (.oracle _) _), zero_map (calls_answer hK (model D oneKey d n Qr) (.step ..) _),
      calls_ite (zero_map (calls_sample _)) trivial,
      @calls_ite _ _ _ _ _ _ _ _ (_) (zero_bind (calls_sample _) fun _ => Law.calls_mono (hand ..) (Nat.zero_le _)) trivial]
  · refine calls_through (o := onH₇) (fun _ => ?_) (calls_through (o := Sum.isLeft) (fun _ => ?_) (Prog.Calls.accepts (k := 1) (fun _ => .call_one _) ..).law)
    all_goals exact calls_call _ le_rfl
  all_goals rcases y with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact id | nofun
theorem step : Step := fun _ _ _ ρ hρ L _ cut _ _ _ _ _ _ _ r _ h =>
  wins (Γ := L.setting cut) (fun r => (Hybrid.Count.rows_le ((Centred.listSound ρ hρ L cut).1 r)).2) r h
theorem lead_of (h : InNumbers) : Lead :=
  fun a b s ρ hρ L l cut R Qa Qs q₀ qM h1 h2 h3 h4 h5 oneKey C cap Qr Φ r U j A m q e1 e2 e3 e4 e5 e6 e7 e8 =>
  (step a b s ρ hρ L l cut oneKey 256 C cap _ Qr Φ r A e3).mono
    (add_le_add (h a b s ρ hρ L l cut R Qa Qs q₀ qM h1 h2 h3 h4 h5 oneKey C cap Qr Φ r U j A m q e1 e2 e3 e4 e5 e6 e7 e8) le_rfl)
end Glaze.Game.Dealt.ReadsOn
