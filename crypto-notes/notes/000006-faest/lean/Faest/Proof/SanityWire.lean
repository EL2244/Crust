import Faest.Proof.SanityWin
import Faest.Proof.AuxDefs
import Faest.Spec.Statement
import Faest.Proof.Wire
/-! A forger that knows a key wins the bit-string games. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

/-- Recover a key and sign the empty message with it; no signing queries. -/
noncomputable def wireForger (C : Ctx) : C.WForger := fun pk =>
  ((C.sign (C.findKey pk) pk [] 0).lift fun q => ask (S := C.WSig) (.ro q)).bind fun o =>
    .pure ([], (o.map Signature.toBits).getD [])

theorem wireForger_bounded : C.WBounded C.wireForger C.signCost 0 := fun pk =>
  ⟨fun t => ((atMost_sign t _ pk [] 0).lift (S' := C.WSig) (p' := WQ.isRO t) fun q =>
      atMost_ask (S := C.WSig) (p := WQ.isRO t) (.ro q)).map _,
    (atMost_lift_zero (S' := C.WSig) (p' := WQ.isSign)
      (fun q => atMost_ask (S := C.WSig) (p := WQ.isSign) (.ro q)) _).map _⟩

private theorem win_aux {pk : PK C.P} {p : Prog C.O (Option (Signature C.P))}
    (hp : All (fun r => ∀ σ, r.1 = some σ → evalIn r.2 (C.verify pk [] σ) = some true) (Faest.run p [])) :
    1 - wp p [] (fun r => ind (r.1 = none)) ≤ wp p [] fun r =>
      wp (C.verifyBits pk [] ((r.1.map Signature.toBits).getD [])) r.2 fun r' => ind (r'.1 = true) := by
  have h1 := wp_add p [] (fun r => ind (r.1 = none)) (fun r => ind (r.1 ≠ none))
  have h2 : (fun r : Option (Signature C.P) × Cache C.P.M => ind (r.1 = none) + ind (r.1 ≠ none))
      = fun _ => 1 := funext fun r => by
    by_cases h : r.1 = none
    · rw [ind_true h, ind_false (fun g => g h)]; grind
    · rw [ind_false h, ind_true h]; grind
  rw [h2, wp_const] at h1
  refine Rat.le_trans (b := wp p [] fun r => ind (r.1 ≠ none)) (by grind) (wp_mono_on hp ?_)
  rintro ⟨o, c⟩ hr
  cases o with
  | none => rw [ind_false (fun g => g rfl)]; exact wp_nonneg _ _ fun _ => ind_nonneg _
  | some σ =>
    simp only [Option.map_some, Option.getD_some, verifyBits, Signature.parse_toBits]
    rw [wp_of_evalIn (hr σ rfl), ind_true (p := true = true) rfl]
    exact ind_le_one _

private theorem sim_lift {α : Type} (det k pk) (p : Prog C.O α) (s) :
    (p.lift fun q => ask (S := C.WSig) (.ro q)).simulate (C.wireOracles det k pk) s =
      p.bind fun o => .pure (o, s) := by
  induction p with
  | pure a => rfl
  | unif n g ih => simp only [lift_unif, simulate_unif, unif_bind, ih]
  | query q g ih =>
    show Prog.query q _ = Prog.query q _
    congr 1; funext r; exact ih r

/-- Both games are winnable. -/
theorem wireForger_wins (hC : C.OK) (det : Bool) :
    1 - (1 - C.padm) ^ 2 ^ 32 ≤ C.advEUFWire det C.wireForger ∧
    1 - (1 - C.padm) ^ 2 ^ 32 ≤ C.advSUFWire det C.wireForger := by
  unfold advEUFWire advSUFWire
  rw [probROM_eq, probROM_eq]
  simp only [bind_eq, pure_eq, wp_bind, wp_keyGen]
  constructor <;>
  · refine le_expect_on keyGen_valid fun kp hk => ?_
    have hex : ∃ k, C.validKey kp.2 k = true := ⟨_, hk⟩
    have hv : C.validKey kp.2 (C.findKey kp.2) = true := by
      unfold findKey; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have := win_aux (sign_then_verify hC hv [] 0 [])
    rw [sign_none] at this
    simp only [wireForger, simulate_bind, sim_lift, simulate_pure, wp_bind, wp_pure]
    simpa only [List.map_nil, List.contains_nil, Bool.not_false, Bool.and_true] using this

end Ctx
end Faest
