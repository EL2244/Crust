import Quantum.Witness.HideControlClaims
import Quantum.Proof.HideTop
import Quantum.Witness.HideRelay
import Common.Oracle
import Common.Prog
/-! # The way back under a relay, and the control on the factor k in HideBy -/
noncomputable section
namespace Quantum.Hiding
open Classical Common MeasureTheory
open scoped ENNReal

theorem returnsBy : ReturnsBy := by
  intro Q α R A o j q d h k n μ hA Q' X R' Y W fit Z V C out ok _ hid
  have hμ := hidden_nonneg hid
  have : Nonempty α := by
    obtain ⟨s, _⟩ := (lazy C.ν C.start fun _ => none).support_nonempty
    obtain ⟨r, _⟩ := (lazy C.ν ((W.run (A.shadow ())).serve (C.answer true) s) fun _ => none).support_nonempty
    exact ⟨r.1⟩
  obtain ⟨Ω, mΩ, μΩ, hP, T, hT, hM⟩ := bridge Q (Hide.Call Q' X) α R (Hide.Call.Reply R' Y) A W o _
    (Law.Plain o · j) k q d h fit.1 hA (fun f hf => ⟨j, hf⟩)
  have caps (g' : Ω) : (T g').Caps (fun _ => false) (Few id · [] (j * k)) q d 0 := by
    refine ((hT g').1).mono (fun f' hf' => ?_) le_rfl le_rfl le_rfl
    obtain ⟨f, s, v, hf, rfl⟩ := hf'
    exact plain_few (fun c hc => by cases c <;> simp_all) (bridgeCounts.1 _ _ _ _ _ W o _ j k f s v fit.1 hf)
  have hD : MeanEq μΩ (W.run (A.shadow ())) fun g' => (T g').shadow A.start := fun σ host s φ => hM σ host s φ
  have ch (b : Bool) (D : Hide.Player R' Y α) : Hide.chance C b D out =
      (lazy C.ν (C.start >>= fun u => D.serve (C.answer b) (id u) >>= fun r => out r.1 r.2) (fun _ => none) true).toReal := rfl
  have lin : Linear (Hide.chance C false (W.run (A.shadow ())) out) (Hide.chance C true (W.run (A.shadow ())) out)
      (4 * (↑(j * k) * d * q * μ)) (↑(n + k * h) * μ) := by
    rw [ch, ch, lazy_family hD, lazy_family hD]
    refine linear_integral _ _ (fun _ => PMF.coe_le_one _ _) (fun _ => PMF.coe_le_one _ _) (by positivity) (by positivity)
      fun g' => ?_
    have := gameHide Q' X α R' Y A.S (T g') A.start id (j * k) q d (n + k * h) μ hA.1
      ((caps_of_skel (caps g') ((hT g').2.2 _ n fit)).congr_mark fun c => by cases c <;> rfl) Z V C out ok (fun _ _ => rfl) hid false
    rwa [ch, ch] at this
  have := linearNear _ _ _ _ (add_nonneg ENNReal.toReal_nonneg (by positivity)) (by positivity) lin
  rw [sqrt_four_mul] at this
  push_cast at this
  exact this
namespace Wit
/-- The adversary that makes one classical call and gives the answer. -/
def caller : Attacker Unit (Option (Fin 4)) (fun _ => Bool) Bool := ⟨regs 1, vec (flat 1), fun _ => .ask (some 0) .ret⟩
theorem caller_chance (b : Bool) :
    Hide.chance (host Unit (spot 8)) b ((relay both).run (caller.shadow ())) (fun r _ => pure r) = if b then 2 / 8 else 0 := by
  rw [chance_run (spot 8) b (fun s x => x.elim false fun x => spot 8 b s (low x) != spot 8 b s (high x)) fun s x => by cases x <;> rfl]
  have e (s : Fin 8) (v : Option (Fin 4) → Bool) : (fixed v (caller.shadow ()) true).toReal = if v (some 0) then 1 else 0 := by
    show ((PMF.pure (v (some 0)) : PMF Bool) true).toReal = _
    cases v (some 0) <;> simp
  have l : ∀ (b : Bool) (s : Fin 8), (spot 8 b s (low 0) != spot 8 b s (high 0)) = (b && decide (half s = 0)) := by
    unfold spot; decide
  have c : (Finset.univ.filter fun s : Fin 8 => half s = 0).card = 2 := by decide
  simp only [e 0, Option.elim, l]
  cases b <;> simp [c]
theorem needsCalls : NeedsCalls := by
  have hid : Hide.Hidden (host Unit (spot 8)) (1 / 8) := by simpa using spot_hidden (M := 8) Unit
  refine ⟨_, _, caller, Option.isSome, ⟨mass_flat, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun r => ?_⟩
  have := r Unit (Fin 8) _ _ (relay both) (fits_of_own _ (fun
    | some x, _, _ => ⟨both (some x), ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩, rfl⟩) (own_quiet rfl _)) _ _ _
    (fun r _ => pure r) (host_ok _) hid
  rw [caller_chance, caller_chance] at this
  refine not_near le_rfl ?_ this
  simp only [Bool.false_eq_true, if_false, if_true, zero_add, add_zero]
  rw [Real.sq_sqrt (by norm_num)]; norm_num
end Wit
end Quantum.Hiding
