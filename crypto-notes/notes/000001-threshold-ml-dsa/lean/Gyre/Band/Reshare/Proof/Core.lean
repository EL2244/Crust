import Gyre.Band.Reshare.Statement
import Gyre.Band.Engine.Proof.Good
import Gyre.Reshare.Proof.Core
/-! # The middle game is the game of the reduction -/
noncomputable section
namespace Gyre.Band.Reshare
open Common Classical Finset Gyre.Reshare
open Gyre.Circuit (KeyDraw)
open Gyre.Engine (Setup Coins opensOf Valid ahead_law run run_map run_sample run_serve_abs accepts_eq)
open Gyre.Band.Engine (band good Opens opens ask ask_law)
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ)

theorem toBand_eq (𝒜 : Adversary p) (pk : Online.Key) : toBand H E g N 𝒜 pk =
    sample (unif (Coins p)) >>= fun ω => (·.1.2) <$> (core band H E g N 𝒜 pk.1.1 pk.2 ω).via ask := by
  simp only [core_via]
  rfl
theorem starts (𝒜 : Adversary p) : Starts (.plain H E) (toBand H E g N 𝒜) N := fun pk => by
  rw [toBand_eq]
  intro ω
  refine Prog.Calls.map ?_
  rw [← one_mul N]
  exact Prog.Calls.via (k := 1) (fun x => (Prog.Calls.call _).map) (by rw [one_mul]; exact core_calls ..)

/-- With one key and one set of coins. -/
theorem keyed (G : band.Good) (hG : Opens G) (𝒜 : Adversary p) (k : KeyDraw) (ω : Coins p) :
    letI := G.fin; letI := G.inh
    ((unif (Fin N → G.Draw)).bind fun δ => run (middle band H E G g N 𝒜 ω k δ >>= fun y =>
      pure (Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) y.1.2.1 y.1.2.2 ∧ y.1.2.1 ∉ y.2.2.2.2))) =
    run (((·.1.2) <$> (core band H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω).via ask).serve
      (Circuit.Reduce.host H (k.2.2, E k.2.2) k.key) [] >>= fun r =>
        Gyre.Circuit.Reduce.last H false (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) r.1 r.2) := by
  let _ := G.fin; let _ := G.inh
  have h1 := ahead_law (fun x d => opensOf G H E k x d) Prod.snd G.inh.some
    (core band H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω) [] (core_calls band H E g N ..) (j := 0) (N := N) (by omega)
  have h2 := run_serve_abs (List.map Prod.fst) (ask_law H E G hG k) (core band H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω) []
  have h3 := congrArg (PMF.bind · fun y => PMF.pure
    (Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) y.1.1.2.1 y.1.1.2.2 ∧ y.1.1.2.1 ∉ y.2)) (h1.trans h2.symm)
  simp only [run_map, PMF.bind_bind, PMF.bind_map, Function.comp_def] at h3
  simp only [middle_eq, serve_map, serve_via, Gyre.Engine.run_bind, run_map, Gyre.Engine.run_pure, PMF.bind_map, Function.comp_def, Gyre.Circuit.Reduce.last,
    accepts_eq, PMF.pure_bind, Bool.false_eq_true, if_false]
  exact h3
theorem middle_band (G : band.Good) (hG : Opens G) (𝒜 : Adversary p) :
    middleWins band H E G g N 𝒜 = (World.plain H E).Pr (Band.game _ false (toBand H E g N 𝒜)) := by
  let _ := G.fin; let _ := G.inh
  refine congrArg (fun l : PMF Prop => (l True).toReal) (?_ : run _ = run _)
  have hk {α : Type} (rho) (f : Pair → PMF α) : Stock.key.bind f = (unif (Vec 5 (Fin 9))).bind fun a =>
      (unif (Vec 6 (Fin 9))).bind fun b => f (KeyDraw.key (a, b, rho)) := by
    simp only [Stock.key, boxInt, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.pmf_map, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def]
    rfl
  rw [Circuit.Reduce.band_eq, Gyre.Engine.run_bind, run_sample, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [Gyre.Circuit.Reduce.unif_key, Gyre.Engine.run_bind, run_sample]
  refine congrArg _ (funext fun rho => ?_)
  rw [Gyre.Engine.run_bind, run_sample, hk rho]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  rw [toBand_eq, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, Gyre.Engine.run_bind, run_sample, PMF.bind_comm]
  exact congrArg _ (funext fun ω => keyed H E g N G hG 𝒜 (a, b, rho) ω)
theorem realizes_of (h : ToMiddleAll) (hL : LuckBound) : Realizes := fun p H E 𝒜 NG N qG a hb =>
  ⟨((h p band good H E 𝒜 NG N).trans (add_le_add_right (hL p band H E 𝒜 qG a hb) _)).trans_eq
    (by simp only [middle_band H E _ N good opens]), fun g => starts H E g N 𝒜⟩
theorem unforgeable_of (h : Realizes) : Unforgeable := fun p H E 𝒜 NG N qG a L hb hL => by
  obtain ⟨h1, h2⟩ := h p H E 𝒜 NG N qG a hb
  refine h1.trans (add_le_add_left ?_ _)
  refine (sum_le_sum fun g _ => (Band.unforgeable H E N L _ (h2 g) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
end Gyre.Band.Reshare
