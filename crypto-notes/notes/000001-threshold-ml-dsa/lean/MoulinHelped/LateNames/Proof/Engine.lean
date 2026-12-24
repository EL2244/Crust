import MoulinHelped.LateNames.Proof.Base
/-! # The steps before the commit point joined, and the counts of the hosts -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped
open MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (val_le_rel avg_le_avg)
open MoulinHelped.Fast.Top MoulinHelped.Fast
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem worth_redraw_leLate (hG : G.Ok) (U : Above G) (k : ℕ) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) :
    worthLate Task.plan (mode' Task.plan U true (·.redraw Task.plan) k) pay A s ≤ worthLate Task.plan (mode' Task.plan U true World.ideal k) pay A s := by
  have hρ : Fitting (G := G) Task.plan := planned G hG
  obtain ⟨h0, h1, -⟩ := keeps G Task.plan hG hρ
  set μR := mode' Task.plan U true (·.redraw Task.plan) k
  set μI := mode' Task.plan U true World.ideal k
  have same (x : Move G) (z : World G × U.σ) (hz : z.1.Sane Task.plan) : stepLate Task.plan μI x z = stepLate Task.plan μR x z := by
    have e : μI = { μR with firstCommit := μI.firstCommit } := rfl
    unfold stepLate step
    rw [e, answer_eq h1 μR μI.firstCommit (fun w a κ g => (first_eq programs hG U k g).symm) (late_sane hz) x]
  unfold worthLate
  refine val_le_rel (fun (z z' : World G × U.σ) => z = z' ∧ z.1.Sane Task.plan) (fun a z z' e => by rw [e.1]) (fun x z z' F F' e hF => ?_) A
    (World.empty, s) (World.empty, s) ⟨rfl, h0⟩
  obtain ⟨rfl, hz⟩ := e
  rw [same x z hz]
  exact avg_le_avg fun r hr => hF r.1 r.2 r.2 ⟨rfl, (keepsLate hG hρ μR x z hz r hr).1⟩
theorem engineLate (stops : CheckSoundLate) (redraws : RedrawsLate) (U : Above G) (pay : Pay U α) (A s) (hG : G.Ok) (hU : U.Ok pay) :
    worthLate Task.plan (mode' Task.plan U false World.ideal 0) pay A s ≤
      worthLate Task.plan (mode' Task.plan U true World.ideal G.maxRuns) pay A s + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) := by
  have hρ : Fitting (G := G) Task.plan := planned G hG
  have up (k : ℕ) : worthLate Task.plan (mode' Task.plan U true (·.redraw Task.plan) 0) pay A s ≤
      worthLate Task.plan (mode' Task.plan U true (·.redraw Task.plan) k) pay A s := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (redraws G α _ U pay A s hG hρ hU k)
  rw [mode'_zero Task.plan U World.ideal (·.redraw Task.plan)]
  exact (stops G α _ U pay A s hG hρ hU _).trans (add_le_add ((up _).trans (worth_redraw_leLate hG U G.maxRuns pay A s)) le_rfl)
theorem worthLate_probe {U : Above G} (π : U.σ → ℕ → Broadcast G → Step) (stop aim k) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) :
    worthLate Task.plan (mode' Task.plan (U.probe π) stop aim k) pay A s = worthL (mode' Task.plan U stop aim k) π pay A s := by
  refine congrArg (fun h => Hop.val h (fun a (z : World G × U.σ) => pay a z.2) A (.empty, s)) (funext fun x => funext fun z => ?_)
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)
  all_goals first | rfl | skip
  show PMF.map _ (PMF.bind (PMF.pure _) _) = _
  exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..)
theorem endsLate (g) (last : α → State G → X Bool) (A : Adversary G α) : fixed g ((gameLate last).play A) true =
    worthL (mode' Task.plan (later G g) false World.ideal 0) (tests g) (paid g last) (A ()) (GameState.init.2, false) := by
  rw [show (gameLate last).play A = _ from play_on Ora.law _ _ _ A]
  rw [show ∀ (H : (x : Move G) → GameState G → X (x.Reply × GameState G)) (L : α → GameState G → X Bool),
    play (pure ((), (GameState.init : GameState G))) H L A = (A ()).serve H GameState.init >>= fun r => L r.1 r.2 from
      fun _ _ => rfl]
  refine (fixed_run g _ (fun a (z : GameState G) => last a z.2) (A ()) GameState.init).trans ?_
  refine (val_embed _ _ _ _ (fun z => (z.1, z.2, false)) (fun x z => ?_) (fun a z => ?_) (A ()) GameState.init).symm
  · obtain ⟨c, r, rfl⟩ | h := peek_or x
    · refine (stepP_peek (U := later G g) ..).trans ?_
      rw [hostLate, hostProbed_peek, fixed_map, fixed_probe g (fun _ => rfl), PMF.pure_map, PMF.pure_map]; rfl
    refine (stepP_other (U := later G g) _ _ h _).trans ?_
    rw [hostLate, hostProbed_other _ _ h]
    simp only [step, host, fixed_map, StateT.run]
    rw [(fixHom_carries g).answer Task.plan x (z.1.late Task.plan x)]
    simp only [fixHom, PMF.map_comp]
    rfl
  · simp only [paid, Bool.false_eq_true, if_false]

theorem late_oks {w : World G} (h : w.Oks) (x : Move G) : (w.late Task.plan x).Oks := fun _ m =>
  let ⟨a, m', r⟩ := late_mem_back m; r.transcript ▸ h a m'
theorem profilesLate (G : Setup) : (∃ ans, (simulatorLate G).Reads Move.isOra Call.isOra (fun _ => ()) ans id) ∧
    ∃ Inv, (simulatorLate G).Steps Move.isOra (Sum.elim Call.isOra fun _ => true) Inv 1024 ∧
      (simulatorLate G).Steps Move.isOra (onBelow (!Call.isOra ·)) Inv 32 := by
  have a := steps_simProbed (G := G) (c := Sum.elim Call.isOra fun _ => true) (w := 1024) (A := 1) (B := 0) (fun _ => le_rfl)
    (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num)
  have b := steps_simProbed (G := G) (c := onBelow (!Call.isOra ·)) (w := 32) (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num)
  refine ⟨⟨ansSim, fun s x h => ?_, reads_simProbed.weigh⟩, fun z : GameState G => z.1.Oks ∧ z.2.Tame,
    ⟨a.first, fun x s h i => a.host x _ h ⟨late_oks i.1 x, i.2⟩, a.last⟩, ⟨b.first, fun x s h i => b.host x _ h ⟨late_oks i.1 x, i.2⟩, b.last⟩⟩
  cases x with
  | online y => cases y <;> first | rfl | cases h
  | _ => cases h
abbrev hostRealLate (G : Setup) := hostLate (G := G) (modeProbed realHooks fun _ _ _ => pure 0)
section
open Shared.Gauss
theorem splitLate (A : Adversary G Win) :
    (gameLate (adversaryWins false)).chance A ≤ (gameLate (adversaryWins true)).chance A + (gameLate clash).chance A := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have F (last : Win → State G → Box.X Bool) := tools.fixes _ _ _ _ _ _ _ Box.Ora.law (pure ((), GameState.init)) (hostRealLate G)
    (fun a z => last a z.2) A
  have e (last : Win → State G → Box.X Bool) : (gameLate last).chance A =
      (lazy Box.Ora.law (play (pure ((), GameState.init)) (hostRealLate G) (fun a z => last a z.2) A) (fun _ => none) true).toReal :=
    (F last).2.1
  have := (F (adversaryWins false)).2.2
    (play (pure ((), GameState.init)) (hostRealLate G) (fun a z => adversaryWins false a z.2) A)
    (play (pure ((), GameState.init)) (hostRealLate G) (fun a z => adversaryWins true a z.2) A)
    (play (pure ((), GameState.init)) (hostRealLate G) (fun a z => clash a z.2) A) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top
    fun O => by
      simp only [play, pure_bind, one_mul, add_zero, Up.fixed_bind, bind_true]
      rw [← Core.avg_add]
      exact Core.avg_mono fun r => verdict_le O r.1 r.2.2
  rw [e, e, e]
  simpa only [ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero] using this

end
section
open Common.Hop (Apart)
open Shared.Gauss.Share (leaves_logger calls_lower)
theorem clash_leLate (A : Adversary G Win) (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) :
    (gameLate clash).chance A ≤ v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  let I (z : GameState G) := z.1.Oks ∧ z.2.Tame
  have i0 : I GameState.init := calm_init
  have hI (x : Move G) (z) (hz : I z) : Law.Spends Up.watched (hostRealLate G x z) 1024 fun y _ => I y.2 :=
    spends_hostProbed (counts_real _) (fun _ _ _ => pure 0) (F := 0) (fun _ _ _ _ => trivial) (Nat.zero_le _) x _ ⟨late_oks hz.1 x, hz.2⟩
  show (Game.on Ora.law (pure ((), GameState.init)) (hostRealLate G) (fun a z => clash a z.2)).chance A ≤ _
  refine Tools.collide_le Ora.law (pure ((), GameState.init)) (hostRealLate G) A Up.watched tools Move.isOra (fun a z => clash a z.2)
    Up.mark (fun z L => Logged z.2 L) (fun _ h => nomatch h) ?_ (fun x s L _ h => hostProbed_logged x (s.1.late Task.plan x, s.2) L h)
    (fun o z L h => last_logged o z L h) v 1 _ _ (by positivity) ?_ hv ?_ ?_
  · intro x s L hx h
    cases x with
    | online y =>
      cases y with
      | ora z => exact fun _ => h
      | _ => cases hx
    | _ => cases hx
  · intro x s hx
    cases x with
    | online y =>
      cases y with
      | ora z => exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      | _ => cases hx
    | _ => cases hx
  · intro z z' y a b _
    cases z <;> first | exact Up.take_mass _ | cases a
  · refine (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 I 1024 ⟨?_, ?_, ?_⟩
    · intro _
      exact i0
    · intro x s _ hs
      exact spends_lower (hI x s hs)
    · intro o s _
      exact calls_lower _ (calls_clash o s.2)

end
theorem clashesLate (G : Setup) (A : Adversary G Win) (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) :
    (gameLate (adversaryWins false)).chance A ≤ (gameLate (adversaryWins true)).chance A + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) :=
  (splitLate A).trans (add_le_add le_rfl (clash_leLate A v M hv hM))
end MoulinHelped
