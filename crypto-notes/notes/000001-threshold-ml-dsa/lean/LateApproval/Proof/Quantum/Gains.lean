import LateApproval.Statement.Quantum
import LateApproval.Proof.Quantum.Signer
import LateApproval.Proof.Quantum.Ruled
import LateApproval.Proof.Whole
import LateApproval.Proof.Two
import LateApproval.Proof.Three
import MoulinTables.Proof.Known
import MoulinTables.Proof.Verdict
import LateApproval.Proof.Tops.Glue
import LateApproval.Proof.Gate.Three
import LateApproval.Proof.Gate.Two
import MoulinTables.Proof.Keys.Gains

/-! # The bound for any gains -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Function Classical
open MoulinTables
open MoulinTables.Keys (inside step_three step_two)
open MoulinCores (Costs costs_iff bits smoothFactor)
open MoulinCores.Gained

/-- The gate keeps the gains and the count of moves. -/
theorem Door.shut_gains {p : Profile} {Q α : Type} {R : Q → Type} (d : Door p R) {A : Announcer p R α} {v : Gains} {m : ℕ}
    (sends : Sends Sum.isLeft (fun _ : Unit => A) m) : Sends Sum.isLeft (fun _ : Unit => d.shut A) m ∧
    (v.Bounds Sum.isLeft (fun _ : Unit => A) → v.Bounds Sum.isLeft fun _ : Unit => d.shut A) := by
  have e : d.shut A = wrapped (pure {}) d.step (fun a _ => pure a) A := rfl
  have f : KeyOnly.Forwards d.step Sum.isLeft Sum.isLeft := by
    rintro (x | c) s hx
    · exact ⟨.inl x, id, rfl, rfl⟩
    · cases hx
  have one (o : Bytes ⊕ Q → Bool) (x G) {n} (h : (beside (p := p) o x).toNat ≤ n) : Law.Spends o (d.step x G) n fun _ _ => True :=
    spends_of_costs ((Costs.of_calls (d.step_calls o x G)).le (by omega))
  have : Nonempty (Gate p) := ⟨{}⟩
  rw [e]
  refine ⟨?_, fun b => ?_⟩
  · simpa using sends_wrapped (j := 1) (e := 0) (p := pure {}) (last := fun (a : α) _ => pure a) trivial f sends
      (fun x G _ => one _ x G (Bool.toNat_le _)) fun _ _ => trivial
  · have := bounds_wrapped (j := 0) (e := 0) (p := pure {}) (last := fun (a : α) _ => pure a) trivial f sends
      (fun x G hx => one _ x G (by rcases x with x | x | x <;> simp_all [beside])) (fun _ _ => trivial) b
    simpa [Gains.under] using this

theorem anyGains : AnyGains := by
  intro s ν A v m y ok bounds sends n x e x0 le
  obtain ⟨sends, bounds'⟩ := (Keys.door s).shut_gains (v := v) sends
  replace bounds := bounds' bounds
  cases s with
  | three p C C' Q =>
    obtain ⟨b, c⟩ := inside (I := Counted.Short) Call.refuse (h := fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C C' Q x B)
      (s₀ := {}) (v := atLeast v n) (j := 544) (n := 32) (fun _ _ => rfl)
      (by rintro (x | x) B i
          exacts [fun _ => i, (step_three C C' Q (c := fun _ => 0) (n := 0) (j := 0) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
            (fun _ _ _ => le_rfl) (fun _ => le_rfl) le_rfl x i).2])
      (fun _ _ _ e => nomatch e)
      (fun x B i => (step_three C C' Q (j := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
        (fun _ => Nat.zero_le _) le_rfl x i).1)
      (fun x B i => (step_three C C' Q (j := 0) (a := 1) (b := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
        (fun _ => by simp) le_rfl x i).1) sends
    obtain ⟨fr, light⟩ := stepFresh p ⟨Q, 32 * m + 1⟩ ok.1
    have g : Pr (Three.game C C' Q ν A) ≤ Pr (Three.but C C' Q Three.Released (Three.door.shut A)) :=
      Three.game_le (Ends.mono (Three.orders p C C' Q _ A ok.1 ok.2.1 ok.2.2.1) fun r k e => by
        by_cases hν : ν = .released
        · subst hν; exact e
        · exact k.1.excused hν (k.2 _ e))
    have r := Three.ruled_le p C C' Q _ m ok.1 ok.2.1 ok.2.2.1 c
    have cl := Three.close stepCore (threeOk (verdict coinTail knownErrors) knownErrors) ok.1 ⟨Q, 32 * m + 1⟩
    simp only [← caps_eq] at fr r cl
    refine g.trans (r.trans (add_le_add_right ?_ _))
    exact signer_gains (ruled p _) (Three.sparer p _) Three.excused .three ok.2.2.2 (Prod.fst <$> around C C' Q (Three.door.shut A)) rfl fr light.step Three.calls_simulate (fun _ _ => trivial)
      (fun k x s hA => Three.only_simulate ok.1.ranks _ k.pub hA x s) cl (b (atLeast_bounds bounds _)) (Law.calls_map.2 c) rfl rfl x0
      (by rw [Three.toNma_ruled]; exact le)
  | two p C C' Q =>
    obtain ⟨b, c⟩ := inside (I := Two.Book.Short) Two.Call.refuse
      (h := fun | .inl x, B => (·, B) <$> Two.hash x | .inr x, B => Two.Book.step C C' Q x B)
      (s₀ := {}) (v := atLeast v n) (j := 544) (n := 16) (fun _ _ => rfl)
      (by rintro (x | x) B i
          exacts [fun _ => i, (step_two C C' Q (c := fun _ => 0) (n := 0) (j := 0) (u := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl
            (fun _ => le_rfl) x i).2])
      (fun _ _ _ e => nomatch e)
      (fun x B i => (step_two C C' Q (j := 1) (u := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl (fun _ => Nat.zero_le _) x i).1)
      (fun x B i => (step_two C C' Q (j := 0) (u := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl (fun _ => by simp) x i).1) sends
    obtain ⟨fr, light⟩ := Two.stepFresh p ⟨Q, 32 * m + 1⟩ ok.1
    obtain ⟨short, fit⟩ := Two.stepFits p ⟨Q, 32 * m + 1⟩ ok.1
    have g : Pr (Two.game C C' Q ν A) ≤ Pr (Two.but C C' Q Two.Released (Two.door.shut A)) :=
      Two.game_le (Ends.mono (Two.orders p C C' Q _ A ok.1 ok.2.1 ok.2.2.1) fun r k e => by
        by_cases hν : ν = .released
        · subst hν; exact e
        · exact k.1.excused hν (k.2 _ e))
    have r := Two.ruled_le p C C' Q _ m ok.1 ok.2.1 ok.2.2.1 c
    have cl := Two.close stepCore Two.stepTrack Two.stepAlike (Two.formOk Two.knownErrors (Two.verdict coinTail)) ok.1 ⟨Q, 32 * m + 1⟩
    simp only [← caps_eq] at fr fit r cl
    refine g.trans (r.trans (add_le_add_right ?_ _))
    exact signer_gains (Two.ruled p _) (Two.ruledSim p _) Two.excused p.row ok.2.2.2 (Prod.fst <$> Two.around C C' Q (Two.door.shut A)) rfl fr light.step short (fun _ _ => trivial)
      (fun k => fit k.pub) cl (b (atLeast_bounds bounds _)) (Law.calls_map.2 (Law.calls_mono c (by omega))) rfl rfl x0
      (by rw [Two.forger_ruled]; exact le)

end LateApproval
