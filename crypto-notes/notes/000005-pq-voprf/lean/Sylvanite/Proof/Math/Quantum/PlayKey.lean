import Sylvanite.Proof.Math.Quantum.PlayHard
import Sylvanite.Proof.Math.Protocol.Omu.KeyGen
/-! From KeyGen to a simulated key proof, for any experiment after KeyGen. -/
open ENNReal
namespace Sylvanite.Suite
open Sylvanite.Comp Privacy Params
variable {S : Suite}

/-- The rest of the game once the prover has returned. -/
noncomputable def pafter (C : S.Play) (pk : PubKey S.H) (M : S.P.MatA) :
    Option S.pk.Proof → S.Logs → S.Sym Bool
  | none, _ => Comp.pure false
  | some π, L => S.onLogs (hash (.kid pk π)) L >>= fun o => C.after ⟨pk, π, o.1, M⟩ o.2

/-- The chance of winning after KeyGen has returned, with the symbols of its key. -/
noncomputable def pwon (C : S.Play) (o : Option S.ServerKey × S.Logs) : ℝ≥0∞ :=
  o.1.elim 0 fun sk => Pr ((C.after sk.pub o.2).eval (symK sk.coins.k)) (· = true)

/-- The chance of winning once the simulator has its inputs. -/
noncomputable def psimWin (C : S.Play) (L : S.Logs) (pk : PubKey S.H) (M : S.P.MatA)
    (k : S.P.Blk → S.P.F) (raw : S.H.RA) (ρ : C.X.Chal) (z : C.X.Z) : ℝ≥0∞ :=
  Ex (C.X.sim pk M ρ z L.2.2) fun o =>
    Pr ((pafter C pk M o.1 (⟨.expA pk.seed, raw⟩ :: L.1, L.2.1, o.2)).eval (symK k)) (· = true)

theorem psimWin_le_one (C : S.Play) (L pk M k raw ρ z) : psimWin C L pk M k raw ρ z ≤ 1 :=
  ex_le_of_le _ fun _ _ => Pr_le_one _ _

/-- Simulating the key proof costs at most `d` against this experiment. -/
def Play.ZkStep (C : S.Play) (T₀ : ℕ) (d : ℝ≥0∞) : Prop :=
  ∀ pk M (c : S.P.KeyCoins), S.HonPk pk M c.wit → ∀ m (L : S.Logs), L.2.2.length ≤ T₀ →
    (Ex ((liftPk (S.pk.prove pk M c.wit m)).run S.rom L) fun o =>
        Pr ((pafter C pk M o.1 o.2).eval (symK c.k)) (· = true))
      ≤ (Ex C.X.Dchal fun ρ => Ex (C.X.sim pk M ρ (C.X.proj pk M c.wit m ρ) L.2.2) fun o =>
        Pr ((pafter C pk M o.1 (L.1, L.2.1, o.2)).eval (symK c.k)) (· = true)) + d

theorem pr_pplayKey (C : S.Play) (k M mat) :
    Pr (C.playKey k M mat) (· = true) = Ex (PMF.uniformOfFintype S.H.Seed) fun seed =>
      Ex C.X.Dchal fun ρ => Ex C.Z fun z => Ex C.DL fun L => Ex (C.resample M) fun raw =>
        psimWin C L ⟨seed, mat⟩ M k raw ρ z := by
  simp only [Play.playKey, Play.play, eval_bind, eval_coin, pr_bind_ex]
  rw [ex_comm_kg]; congr 1; funext seed
  simp only [ex_comm_kg (C.resample M) C.X.Dchal, ex_comm_kg (C.resample M) C.Z]
  rw [ex_comm_kg]; congr 1; funext ρ
  rw [ex_comm_kg]; congr 1; funext z
  congr 1; funext L
  congr 1; funext raw
  unfold psimWin
  congr 1; funext o
  obtain ⟨_ | π, L⟩ := o <;> rfl

open Classical in
/-- One attempt, written out. -/
theorem ex_pkeyAttempt (C : S.Play) (L : S.Logs) :
    Ex (S.keyAttempt.run S.rom L) (pwon C)
    = Ex (PMF.uniformOfFintype S.H.Seed) fun seed =>
      Ex (ro (unif S.HR) (.expA seed) L.1) fun o => (S.H.toA o.1).elim 0 fun M =>
      Ex S.keyCoins fun c => if S.cert c.wit ∧ c.K2 then Ex S.DpkMask fun m =>
        Ex ((liftPk (S.pk.prove ⟨seed, c.pub M⟩ M c.wit m)).run S.rom (o.2, L.2)) fun o =>
          Pr ((pafter C ⟨seed, c.pub M⟩ M o.1 o.2).eval (symK c.k)) (· = true)
      else 0 := by
  simp only [keyAttempt, run_bind, run_coin, ex_bind, ex_map]
  congr 1; funext seed
  erw [run_hash_rom]
  rw [ex_map]
  congr 1; funext o
  cases S.H.toA o.1 with
  | none => simp [ex_pure, pwon]
  | some M =>
    simp only [run_bind, run_coin, ex_bind, ex_map, Option.elim]
    congr 1; funext c
    by_cases hc : S.cert c.wit ∧ c.K2
    · simp only [hc, run_bind, run_coin, ex_bind, ex_map, and_self, not_true, if_true,
        if_false]
      congr 1; funext m
      congr 1; funext o
      obtain ⟨_ | π, L⟩ := o
      · simp [ex_pure, pafter, pwon]
      · simp only [pafter, onLogs, eval_bind, eval_coin, run_bind, ex_bind, pr_bind_ex, pure_def,
          run_pure, ex_pure]
        rfl
    · simp [hc, ex_pure, pwon]

open Classical in
/-- The simulated game from tables `L`, with the real projection and tested keys. -/
noncomputable def ptested (C : S.Play) (L : S.Logs) (seed : S.H.Seed) (raw : S.H.RA)
    (M : S.P.MatA) : ℝ≥0∞ :=
  Ex S.keyCoins fun c => if S.cert c.wit ∧ c.K2 then Ex S.DpkMask fun m => Ex C.X.Dchal fun ρ =>
    psimWin C L ⟨seed, c.pub M⟩ M c.k raw ρ (C.X.proj ⟨seed, c.pub M⟩ M c.wit m ρ) else 0

open Classical in
theorem attempt_le_ptested (C : S.Play) {T₀ : ℕ} {d : ℝ≥0∞} (hz : C.ZkStep T₀ d)
    (hr : S.ExpandsUniformly C.resample) {L : S.Logs} (hL : S.Leftover T₀ L) :
    Ex (S.keyAttempt.run S.rom L) (pwon C)
    ≤ (Ex (PMF.uniformOfFintype S.H.Seed) fun seed => Ex (PMF.uniformOfFintype S.P.MatA) fun M =>
        Ex (C.resample M) fun raw => ptested C L seed raw M)
      + (d + T₀ / Fintype.card S.H.Seed) := by
  rw [ex_pkeyAttempt]
  calc _ ≤ Ex (PMF.uniformOfFintype S.H.Seed) fun seed =>
        (Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex (C.resample M) fun raw =>
          ptested C L seed raw M) + d + if L.1.get (.expA seed) ≠ none then 1 else 0 := by
        refine ex_mono _ fun seed _ => ?_
        cases hs : L.1.get (.expA seed) with
        | some r =>
          rw [if_pos (by simp)]
          refine le_add_left (ex_le_of_le _ fun o _ => ?_)
          cases S.H.toA o.1 with
          | none => exact zero_le
          | some M =>
            refine ex_le_of_le _ fun c _ => ?_
            split
            exacts [ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ => Pr_le_one _ _, zero_le]
        | none =>
          rw [ro_of_none _ hs, ex_map]
          refine le_add_right (le_trans (ex_le_add _ fun raw _ => ?_)
            (add_le_add_left (ex_resample hr (ptested C L seed)) _))
          dsimp only
          cases S.H.toA raw with
          | none => exact zero_le
          | some M =>
            refine ex_le_add _ fun c _ => ?_
            split
            · rename_i h
              refine ex_le_add _ fun m _ => ?_
              exact hz ⟨seed, c.pub M⟩ M c ⟨⟨rfl, rfl⟩, h.1⟩ m (⟨.expA seed, raw⟩ :: L.1, L.2)
                hL.2.2.2
            · exact zero_le
    _ ≤ _ := by
        rw [ex_add, ex_add, ex_const, ex_ite_eq_pr, add_assoc]
        gcongr
        refine (pr_seed_used _).trans ?_
        gcongr
        exact hL.2.1

open Classical in
/-- One attempt from the tables that `C.DL` samples, followed by the game. -/
theorem attempt_ple (C : S.Play) {T₀ : ℕ} {d : ℝ≥0∞} (hz : C.ZkStep T₀ d)
    {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Monotone φ) (hp : S.PkHides C.X C.Z φ)
    (hr : S.ExpandsUniformly C.resample) (hL : ∀ L ∈ C.DL.support, S.Leftover T₀ L) :
    (Ex C.DL fun L => Ex (S.keyAttempt.run S.rom L) (pwon C))
    ≤ d + T₀ / Fintype.card S.H.Seed + φ (C.real true) := by
  let f : PubKey S.H × S.P.MatA × S.P.KeyCoins → C.X.Chal → C.X.Z → ℝ≥0∞ := fun k ρ z =>
    if k.1.mat = k.2.2.pub k.2.1 ∧ S.cert k.2.2.wit ∧ k.2.2.K2 then
      Ex C.DL fun L => Ex (C.resample k.2.1) fun raw => psimWin C L k.1 k.2.1 k.2.2.k raw ρ z else 0
  let K : PMF (PubKey S.H × S.P.MatA × S.P.KeyCoins) :=
    (PMF.uniformOfFintype S.P.MatA).bind fun M => S.keyCoins.bind fun c =>
      (PMF.uniformOfFintype S.H.Seed).map fun seed => (⟨seed, c.pub M⟩, M, c)
  refine (ex_le_add _ fun L h => attempt_le_ptested C hz hr (hL L h)).trans ?_
  rw [add_comm]
  gcongr
  calc _ ≤ Ex K fun k => Ex S.DpkMask fun m => Ex C.X.Dchal fun ρ =>
          f k ρ (C.X.proj k.1 k.2.1 k.2.2.wit m ρ) := by
        simp only [K, ex_bind, ex_map, ptested, f, true_and]
        simp only [ex_comm_kg S.keyCoins (PMF.uniformOfFintype S.H.Seed)]
        rw [ex_comm_kg C.DL, ex_comm_kg (PMF.uniformOfFintype S.P.MatA)]
        refine ex_mono _ fun seed _ => ?_
        rw [ex_comm_kg]
        refine ex_mono _ fun M _ => ?_
        simp only [ex_comm_kg (C.resample M) S.keyCoins]
        rw [ex_comm_kg]
        refine ex_mono _ fun c _ => ?_
        split
        · simp only [ex_comm_kg (C.resample M) S.DpkMask, ex_comm_kg (C.resample M) C.X.Dchal]
          rw [ex_comm_kg]
          exact ex_mono _ fun m _ => (ex_comm_kg _ _ _).le
        · simp [ex_const]
    _ ≤ φ (Ex K fun k => Ex C.X.Dchal fun ρ => Ex C.Z fun z => f k ρ z) := by
        refine hp K f (fun k ρ z => ?_) fun k ρ z h => ?_
        · dsimp only [f]
          split
          exacts [ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ => psimWin_le_one .., zero_le]
        · obtain ⟨⟨seed, mat⟩, M, c⟩ := k
          obtain ⟨(rfl : mat = c.pub M), h1, -⟩ := (ite_ne_right_iff.1 h).1
          exact ⟨⟨rfl, rfl⟩, h1⟩
    _ ≤ _ := by
        refine hφ ?_
        rw [← pr_true_eq, Play.real]
        simp only [K, ex_bind, ex_map, pr_bind_ex, pr_pplayKey, f]
        refine ex_mono _ fun M _ => ex_mono _ fun c _ => ex_mono _ fun seed _ =>
          ex_mono _ fun ρ _ => ex_mono _ fun z _ => ?_
        split
        exacts [le_rfl, zero_le]

end Sylvanite.Suite
