import Gyre.Reshare.Proof.StrongCarry
import Gyre.Reshare.Proof.Core
import Gyre.Reshare.Proof.Top
import Gyre.Reshare.Proof.Release
import Gyre.Reshare.Proof.LuckQuantum
/-! # The late reduction on draws made ahead is the game on released signatures -/
noncomputable section
namespace Gyre.Reshare.Strong
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party View Event Coins Plan Suite Note Twin gyre gyreGood keyVec opensFrom Valid)
open Gyre.Engine.Strong (fed publicPart pieces accepted result third views fulls entries results Late Two' lateHost keyOf askView serve_views
  dOf set_facts flat_views views_short openAt_get openAt_opened openAt_length opensFrom_eq third_length twin_trans front_three range_getD)
open Gyre.Online.Released (Entry openAt)
open Gyre.Engine (Within padded run run_map run_sample accepts_eq roots_le)
open Gyre.Engine.Strong (LateWin within_up within_views host last released_eq late_law sum_shift)
open Gyre.Online.Released (isStart)
open Function
variable {p : Setup} {Q Z σ α : Type} {R : Q → Type} {V : Z → Type}

theorem same_within {o : Q → Bool} {hook : Hook p Q R σ} {I : σ → ℕ → Prop} {z m} (hz : I z m)
    (hh : ∀ s sid j V note v, Within o (hook s sid j V note v z) m fun y n => I y.2 n) {a a'}
    (h : Same hook hook z z a a') : Within (Sum.elim o fun _ => false) a m fun y n => I y.2.2 n := by
  induction h with
  | ret v s => exact hz
  | ask x _ ih => exact ⟨Nat.zero_le _, ih⟩
  | give s sid j V note v post => exact (within_up (hh s sid j V note v)).bind fun _ _ h => h
theorem game_calls' (Γ : Suite) (H E) (ω : Coins p) {o : Q → Bool} {hook : Hook p Q R σ} {I : σ → ℕ → Prop}
    (hh : ∀ s sid j V note v z m, I z m → Within o (hook s sid j V note v z) m fun y n => I y.2 n)
    (𝒜 : Prog (Move p) (fun _ => List Fq) α) (s) {z m} (hz : I z m) :
    (aside Ask.law (𝒜.serve (answer Γ H E hook ω) (s, z))).Calls o m := by
  have h := (Within.serve (o := Sum.elim o fun _ => false) (h := answer Γ H E hook ω) (I := fun u n => I u.2 n)
    (fun x u m hu => same_within hu (fun _ _ _ _ _ _ => hh _ _ _ _ _ _ _ _ hu) (answer_same Γ H E ω x u.1)) 𝒜 (s := (s, z)) hz).calls
  refine Prog.Calls.map ?_
  rw [← one_mul m]
  refine Prog.Calls.serve (o' := o) (k := 1) (fun x T => ?_) h _
  rcases x with x | a
  · rw [one_mul]; exact (Prog.Calls.call _).map
  · simp only [Common.keeps]
    cases T a
    · exact (Prog.Calls.sample _ _).map
    · trivial
variable (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ)
def lateCore (𝒜 : Adversary p) (pk : Online.Key) (ω : Coins p) :
    Prog (Empty ⊕ Late) Two' ((Name p × Bytes × Sig) × State p × Memory p) :=
  aside Ask.law (𝒜.serve (answer gyre H E (late H E g N pk ω) ω) (⟨[], [], [], [], []⟩, ([], 0), []))
theorem lateCore_calls (𝒜 : Adversary p) (pk) (ω : Coins p) : (lateCore H E g N 𝒜 pk ω).Calls isStart N := by
  refine game_calls' gyre H E ω (I := fun z m => N ≤ z.1.2 + m) (fun s sid j V note v z m hz => ?_) 𝒜 _ (by simp)
  unfold late
  split
  · exact ⟨Nat.zero_le _, fun _ => hz⟩
  refine Within.bind (P := fun y n => N ≤ y.2.2 + n) ?_ fun _ _ h => h
  obtain ⟨⟨kind, r⟩, M⟩ := sid
  cases kind
  rotate_left 2
  · exact hz
  · exact hz
  · simp only [planted]
    split
    · exact hz
    · split
      · exact hz
      · rename_i h
        have h' : note.length ≤ m := by have := not_lt.1 fun x => h (.inr (.inr x)); omega
        rw [bind_map_left]
        refine (within_views note h').bind fun a n hn => ?_
        show N ≤ z.1.2 + note.length + n
        omega
theorem toReleased_eq (𝒜 : Adversary p) (pk : Online.Key) : toReleased H E g N 𝒜 pk =
    sample (unif (Coins p)) >>= fun ω => (·.1.2) <$> lateCore H E g N 𝒜 pk ω := rfl
theorem starts (𝒜 : Adversary p) : Online.Released.Starts (.plain H E) (toReleased H E g N 𝒜) N := fun pk => by
  rw [toReleased_eq]
  exact fun ω => (lateCore_calls H E g N 𝒜 pk ω).map
theorem lateGame_eq (𝒜 : Adversary p) (ω : Coins p) (k : KeyDraw) (δ : Fin N → Draw) :
    lateGame H E g N 𝒜 ω k δ = (fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2)) <$>
      (lateCore H E g N 𝒜 (keyOf E k) ω).serve (lateHost H E k (padded gyreGood.inh.some δ)) [] :=
  (game_serve _ Prod.mk gyre H E ω (fun _ _ _ _ _ _ _ _ => rfl) 𝒜 _ _ _).symm
theorem keyed (𝒜 : Adversary p) (k : KeyDraw) (ω : Coins p) :
    ((unif (Fin N → Draw)).bind fun δ => run (lateGame H E g N 𝒜 ω k δ >>= fun y =>
      pure (LateWin H E k y.1.2.1 y.1.2.2 y.2.2.2))) =
    run (((·.1.2) <$> lateCore H E g N 𝒜 (keyOf E k) ω).serve (host H (k.2.2, E k.2.2) k.key) [] >>=
      last H (k.2.2, E k.2.2) (image (E k.2.2) k.key)) := by
  have h1 := late_law H E N k gyreGood.inh.some (lateCore H E g N 𝒜 (keyOf E k) ω) [] (lateCore_calls H E g N ..) (by simp)
  have h3 := congrArg (PMF.bind · fun y => PMF.pure (LateWin H E k y.1.1.2.1 y.1.1.2.2 y.2)) h1
  simp only [PMF.bind_bind] at h3
  simp only [lateGame_eq, serve_map, Engine.run_bind, run_map, Engine.run_pure, PMF.bind_map, Function.comp_def, last, accepts_eq, PMF.pure_bind]
  exact h3
theorem late_released (𝒜 : Adversary p) :
    lateWins H E g N 𝒜 = (World.plain H E).Pr (Online.Released.game _ (toReleased H E g N 𝒜)) := by
  refine congrArg (fun l : PMF Prop => (l True).toReal) (?_ : run _ = run _)
  have hk {α : Type} (rho) (f : Pair → PMF α) : Stock.key.bind f = (unif (Vec 5 (Fin 9))).bind fun a =>
      (unif (Vec 6 (Fin 9))).bind fun b => f (KeyDraw.key (a, b, rho)) := by
    simp only [Stock.key, boxInt, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.pmf_map, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def]
    rfl
  rw [released_eq, Engine.run_bind, run_sample, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [Reduce.unif_key, Engine.run_bind, run_sample]
  refine congrArg _ (funext fun rho => ?_)
  rw [Engine.run_bind, run_sample, hk rho]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  rw [toReleased_eq, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, Engine.run_bind, run_sample, PMF.bind_comm]
  exact congrArg _ (funext fun ω => keyed H E g N 𝒜 (a, b, rho) ω)
/-- For every adversary, with the chance of luck as a term. -/
theorem toReleasedAll (𝒜 : Adversary p) (NG : ℕ) : (World.plain H E).Pr (game H E NG N 𝒜) ≤
    ∑ g ∈ range NG, (World.plain H E).Pr (Online.Released.game _ (toReleased H E g N 𝒜)) + luckChance gyre H E 𝒜 :=
  (toLate thetaExists stepParts stepRelease stepReceive stepOther 𝒜 NG N).trans_eq (by simp only [late_released])
theorem realizes : Realizes := fun p H E 𝒜 NG N qG a hb =>
  ⟨(toReleasedAll H E N 𝒜 NG).trans (add_le_add_right (luckBound p gyre H E 𝒜 qG a hb) _), fun g => starts H E g N 𝒜⟩
theorem unforgeable : Unforgeable := fun p H E 𝒜 NG N qG a L hb hL => by
  obtain ⟨h1, h2⟩ := realizes p H E 𝒜 NG N qG a hb
  refine h1.trans (add_le_add_left ?_ _)
  refine (sum_le_sum fun g _ => Online.Released.unforgeable H E N L _ (h2 g) hL).trans_eq ?_
  exact sum_shift _ _ _ _ _ _
theorem releasedQuantum (A : Quantum.Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig)) (NG a q d k : ℕ)
    (caps : A.Caps hashes 1 q d k) (ha : Law.Calls driving (A.shadow ()) a) : (World.plain H E).Pr (game H E NG N (A.shadow ())) ≤
    ∑ g ∈ range NG, (World.plain H E).Pr (Online.Released.game _ (toReleased H E g N (A.shadow ()))) +
      (8 * d * q + 2 * (k + p.T * a)) * luck p := by
  have l := luck_nonneg p
  refine (toReleasedAll H E N _ NG).trans (add_le_add_right (luckRule gyre H E _ (by positivity) ha
    fun W X Z Y V Γ ε' R o m f => ?_) _)
  refine (Quantum.searchRule _ _ _ A _ 1 q d k caps 1 (p.T * a) (luck p) W X Z Y V Γ ε' R o m f).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (roots_le (by positivity) (by positivity)).trans_eq ?_
  push_cast; ring
theorem againstQuantum : AgainstQuantum := fun p H E A NG N a q d k caps ha => by
  have h1 := releasedQuantum H E N A NG a q d k caps ha
  refine ⟨h1, fun L hL => h1.trans (add_le_add_left ?_ _)⟩
  refine (sum_le_sum fun g _ => Online.Released.unforgeable H E N L _ (starts H E g N _) hL).trans_eq ?_
  exact sum_shift _ _ _ _ _ _
end Gyre.Reshare.Strong
