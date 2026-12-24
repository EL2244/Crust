import MoulinUnaided.Requests.Plain.Proof.Path
import MoulinUnaided.Requests.Tries.Proof.Played
/-! # These paths pass the screen -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol')
open Active (Ora)
set_option linter.unusedSectionVars false
open Common Common.Threshold Moulin Classical Function MoulinUnaided.Joined
open Common.Channels hiding Fine
open Active.Keyed (Fine)
open IdealSigner (Oracle)
namespace Screen
open MoulinUnaided.Played
open OneKey (seat)
open OneKey.Played (G₃ trio limits made loaded stored fine0 origin0)
open MoulinUnaided.Requests.Played (caps Moves Net Codes relay forger opening signing inEngine resource oracle go need paths handing isStored)
open Bare (opened)
open EngineWire.Played (nonces crowd turn)
open EngineWire.Apart (leaves_state leaves_map leaves_mono)
open EngineWire.Apart.Witness (walk_leaves walk_unvia)
open Active.Keyed (any members seated turn_fine unvoided_pos)
open Active.Played (unvia only no_extra read_walk)
open MoulinUnaided.Witness (table mem_unif)
variable {T : Tools G₃} {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots} {party : Fin σ.U → Fin 3} {w : Known T σ} {g : Cfg 1 caps T limits 4}
theorem wonAfter_eq (w : Log (Requests.heard caps T limits 4).onBoard) (a) :
    (Requests.logged Plain.wonAfter a w).via (forget T) = Bare.logged (Plain.wonAfter (S := (opened caps T limits 4).onBoard)) a (across w) := by
  have A := alike w
  simp only [Requests.logged, Bare.logged, onLog, Plain.wonAfter, Plain.won, via_bind, via_pure, forget_inner, Plain.Unsigned, Log.Born, A.corrupt, A.started, A.noted, A.party,
    A.given, A.answered]
attribute [local irreducible] Played.keygen Played.sign Played.load EngineWire.Played.session opening chance digest in
theorem plain_wins : Plain.Wins := fun T num msg _ _ _ _ _ _ _ party F₀ Ψ a b c ha hb hf l nd blk x mem => by
  have ok := Fine.leaves (mild_opening c) (opening_name c)
  have path := ((Played.plain_paths EngineWire.Played.plays c (fine0 msg) Played.values origin0).1 l nd blk x mem).2 rfl
  have e {γ δ : Type} (q : Key × ℕ × (Slot → Vec 5 Fp × Vec 6 Fp) → Net T δ) (hq : ∀ y, Mild false (q y)) (k : _ → Moves T γ)
      (hk : ∀ r, Fine (moveOk T false) any (fun _ => True) (k r)) : ∃ f, (Played.ready T num >>= q).run >>= k = (opening T num).run >>= f ∧
      ∀ x, (True ∧ ∀ y ∈ x, T.name y.2.1 = (first T).1) → Fine (moveOk T false) any (fun _ => True) (f x) := by
    refine ⟨_, (Prog.bind_assoc ..).trans (Prog.bind_assoc ..), ?_⟩
    rintro (_ | ⟨key, old, s⟩) h
    · exact hk _
    refine Fine.bind (P := fun _ => True) (Mild.bind (mild_engine (session_fine (b := false) (o := 2) ⟨old, rfl, h.2 _ rfl⟩ nofun _ _ fun _ => nofun)) fun _ => .need fun _ =>
      .need fun _ => (mild_load ..).bind fun _ => by trivial) ?_
    rintro (_ | _) -
    · exact hk _
    exact Fine.bind (hq _) fun _ _ => hk _
  refine ⟨fun m ne => ?_, ?_⟩
  · obtain ⟨f, e, h⟩ := e (fun y => do Played.sign y.1 y.2.1 (y.2.2 x) msg l x; pure (y.1, y.2.1)) (fun _ => Mild.bind (mild_sign ..) fun _ => by trivial)
      (fun r => do let y := r.getD (keyOf 0 0, 0); pure (← Played.bet T y.1 m, Played.request y.1 y.2 msg l)) fun _ => Fine.bind (bet_fine ..) fun _ _ => trivial
    have p := path.1 m ne
    rw [show Played.second T num msg l x m = _ from e] at p ⊢
    exact screened_pos F₀ Ψ ha hb hf (fun _ => Plain.wonAfter) (fun a w => wonAfter_eq w a) _ f ok opening_few h p
  · obtain ⟨f, e, h⟩ := e (fun y => do let _ ← go 0 2 (.inl (.sign (Played.request y.1 y.2.1 msg l))) .none; pure (y.1, y.2.1))
      (fun _ => Mild.bind (mild_go _ _ _ (by trivial)) fun _ => by trivial)
      (fun r => do let y := r.getD (keyOf 0 0, 0); pure (← Played.bet T y.1 msg, Played.request y.1 y.2 msg l)) fun _ => Fine.bind (bet_fine ..) fun _ _ => trivial
    have p := path.2
    rw [show Played.half T num msg l = _ from e] at p ⊢
    exact screened_pos F₀ Ψ ha hb hf (fun _ => Plain.wonAfter) (fun a w => wonAfter_eq w a) _ f ok opening_few h p
end Screen
end MoulinUnaided.Requests.Tries
