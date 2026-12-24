import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Par
/-! # The steps together -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

set_option exponentiation.threshold 2100
variable {T : Site} {K : MoulinMajority.Kem} {win : Goal (layered (wire K G)) α}
section Read
variable {Z : Type} {V : Z → Type} (r : (z : Mixed G) → Prog Z V (Mixed.Ans G z)) (w : Pinned G)
def askL (z : Octet G) : Mixeds G (Octet.Ans G z) := .ask (.inl z) .ret
def askR (z : Oracle G) (l : Tops) : Mixeds G (Oracle.Ans G z × Tops) := .ask (.inr z) fun y => .ret (y, l)
theorem via_left (p : Octets G β) : (p.via askL).via r = p.via fun z => r (.inl z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.bind (r (.inl x))) (funext ih)
theorem via_right (p : Prog (Oracle G) (Oracle.Ans G) β) (l) : (p.serve askR l).via r = p.serve (fun z l => (·, l) <$> r (.inr z)) l := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show _ = ((·, l) <$> r (.inr x)) >>= fun y => (k y.1).serve (fun z l => (·, l) <$> r (.inr z)) y.2
    rw [bind_map_left]; exact congrArg (Prog.bind (r (.inr x))) (funext ih)
theorem read_answering (x c) : (answering K w askL askR x c).via r = answering K w (fun z => r (.inl z)) (fun z l => (·, l) <$> r (.inr z)) x c := by
  cases x with
  | oracle z => exact (Hop.via_map ..).trans (congrArg _ (bind_pure (r (.inl z))))
  | corrupt i => rfl
  | ideal b j => rfl
  | step i run x =>
    simp only [answering]; split_ifs
    · rw [Hop.via_bind, via_left]; exact congrArg _ (funext fun o => by rw [Hop.via_map, via_right])
    · rfl
theorem via_run (A y) : (parRun K win w askL askR A y).via r = parRun K win w (fun z => r (.inl z)) (fun z l => (·, l) <$> r (.inr z)) A y := by
  have serve (p : Prog (Threshold.Move (onBytes K G)) Threshold.Move.Reply α) (c) : (p.serve (answering K w askL askR) c).via r =
      p.serve (answering K w (fun z => r (.inl z)) fun z l => (·, l) <$> r (.inr z)) c := by
    induction p generalizing c with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b c)
    | ask x k ih =>
      show Prog.via _ (answering K w askL askR x c >>= fun y => (k y.1).serve (answering K w askL askR) y.2) = _
      rw [Hop.via_bind, read_answering]
      exact congrArg (Prog.bind _) (funext fun y => ih y.1 y.2)
  rw [parRun, Hop.via_bind, serve]
  refine congrArg (Prog.bind _) (funext fun e => ?_)
  simp only [ending, Hop.via_map, via_left]
end Read
theorem lazy_never {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : Leaves (¬ ·) p) (t) : lazy ν p t True = 0 := by
  induction p generalizing t with
  | ret a => exact PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
  | draw q k ih => simp only [lazy, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
  | ask z k ih =>
    unfold lazy
    cases t z with
    | some v => exact ih v (h v) t
    | none => simp only [PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
theorem bind_le_add {p : PMF β} {f f' : β → PMF Prop} {ε : ℝ≥0∞} (h : ∀ b, f b True ≤ f' b True + ε) : p.bind f True ≤ p.bind f' True + ε :=
  (bind_le (ε := fun _ => ε) h).trans_eq (congrArg _ (avg_const ..))
theorem swapped (h : Swaps) (hG : G.Ok) (co : T.Codes G) (A) :
    (parGame K win (Veiled.law G) (veiled T) fun w z l => (·, l) <$> fromMask T w z).chance A ≤
      (parGame K win (Broad.law G) (fun w z => onRight T w (.inl z)) fun w z l => (·, l) <$> onRight T w (.inr z)).chance A + 1 / 2 ^ 1900 := by
  rw [chance_run, chance_run, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 ^ 1900 by positivity), ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (bind_le_add fun u => bind_le_add fun hedge => bind_le_add fun x => bind_le_add fun c => ?_)
  by_cases g : Pinned.Good (G := G) (RealKem.publicKeys K x, c)
  · have := h G T _ hG co g (parRun K win (RealKem.publicKeys K x, c) askL askR A
      (([], ()), fun i => ((((fun j => u (pairOf i j), hedge i), {}), { seed := x i, pk := RealKem.publicKeys K x }), [], []), RealKem.publicKeys K x))
    rw [via_run, via_run] at this; exact this
  · refine le_trans (le_of_eq (lazy_never _ ?_ _)) zero_le
    exact Rule.leaves_bind (Rule.leaves_true _) fun e _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ u => g u.1
theorem reach_le (a : Draws) (m : Masks) (b : Veils) (c : Forgets) (d : Swaps) (e : Relayed') (hG : G.Ok) (ev : Even K) (co : T.Codes G) (sw : Seemly K win) {v : Gains} {M A}
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    reach K win A ≤ RealKem.reach K (wire K G) win ((relay T K G α).run A) + byteTerm K G v M := by
  have h₁ := a G K α win A ev; have h₀ := m G T K α win v M A sw hv hM; have h₂ := b G T K α win v M A sw hv hM; have h₃ := c G T K α win A hG co
  have h₄ := swapped (K := K) (win := win) d hG co A; have h₅ := e G T K α win A sw
  refine h₁.trans ((add_le_add (h₀.trans (add_le_add (h₂.trans (add_le_add (h₃.trans (h₄.trans (add_le_add h₅ le_rfl))) le_rfl)) le_rfl)) le_rfl).trans_eq ?_)
  unfold byteTerm
  generalize (1 / 2 ^ 1900 : ℝ) = x; generalize (G.n : ℝ) ^ 2 * sameKey K = y; ring
theorem toProcess_of (a : Draws) (m : Masks) (b : Veils) (c : Forgets) (d : Swaps) (e : Relayed') : ToProcess := fun _ _ _ _ _ hG ev co =>
  ⟨fun _ hv hM => ⟨reach_le a m b c d e hG ev co seemly_forged hv hM, reach_le a m b c d e hG ev co seemly_here hv hM⟩,
    fun _ hv hM => reach_le a m b c d e hG ev co seemly_exposed hv hM⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
