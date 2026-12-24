import MoulinHelped.Adaptive.Counted.Proof.Code.GameServBase
import MoulinHelped.Adaptive.Counted.Proof.AidsCall
import MoulinHelped.Adaptive.Counted.Proof.Quiet
/-! # The move before a step of a signing session -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code.Aid
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common Simulator Safe MoulinMajority
open Cost.Data (code)
open Moulin.Engine (nth)
open Stored (Note)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

/-- The matrix, which only the move for z reads. -/
def matrixFor (G : Setup) (key : KeyInfo) (x : Step) : Stored.Over G Mat :=
  if x matches .accept _ then Stored.up (viaIdeal (call (Box.Ora.a key.rho))) else pure 0
def stepTag : Step → ℕ | .other => 0 | .commit => 1 | .w .. => 2 | .testValue _ => 3 | .accept _ => 4 | .release _ => 5 | .tag .. => 6
theorem matrixFor_made : Made (2 ^ 12) fun c => ∀ (G : Setup) E δ β φ key x wk wx, record key wk → step x wx →
    Cost.Ex E δ (notePort β φ) (pair wk wx) (matrixFor G key x) matrix c (2 ^ 29 + 8 * β + φ.ora) :=
  ⟨_, fun G E δ β φ key x wk wx hk hx => by
    have Y : Ev E (pair wk wx) key record _ _ := fetch hk
    have T : Ev E (pair wk wx) (stepTag x) (upto 6) _ _ := evAt (.comp .fst .snd)
      ⟨by cases x; exacts [hx.2, hx.2, hx.2.1, hx.2.1, hx.2.1, hx.2.1, let ⟨_, _, _, _, _, e, _⟩ := hx.2; e ▸ rfl], by cases x <;> simp [stepTag]⟩ rfl
    refine exLe (exIte ((ev (stepTag x = 4)).test (by cases x <;> simp [stepTag])) (fun _ => ex_lift (ex_matrix' (ev key.rho)))
      fun _ => exPure Ev.blank) ?_
    simp only [big, wd_eq, Code.sizes, show Nat.size 6 = 3 from rfl]; omega, Sized.out.trans (by decide +kernel)⟩
section
variable [Bad] {a : OnlineRun G} (x : Step) (s : State G)
theorem ahead_batch {S key K} (e : a.transcript.task = .batch S key K) : Stored.ahead a x s = call (Note.marked a.own.1) >>= fun o =>
    o.elim (pure s) fun y => matrixFor G key x >>= fun M => Stored.up (Sim.step key a (a.transcript.past.getD 1 {}).request y.secret x M) >>= fun v => call (Note.bump a.own.1 v) >>= fun _ =>
      pure (shifted s a.own.1 fun p => zAt G a.transcript.task.committee p • v) := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; subst e
  refine congrArg (Prog.bind _) (funext fun o => ?_)
  have (b : OnlineRun G) (no) (u : OutputShares) : (if b.own.1 = no then { b with own := (b.own.1, u) } else b) =
      if b.own.1 = no then { b with own := (no, u) } else b := by split_ifs with q; exacts [q ▸ rfl, rfl]
  cases o; rfl
  cases x <;> simp only [this] <;> rfl
theorem ahead_other (e : a.transcript.task.cap.1 ≠ 1) : Stored.ahead a x s = pure s := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; cases t; exacts [rfl, absurd rfl e, rfl]
end
theorem ahead_made : Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] δ φ [Bad] n (a : OnlineRun G) x s wa wx ws,
    lateRun β a wa → step x wx → state β n s ws →
    Cost.Ex E δ (notePort β φ) (tuple [wa, wx, ws]) (Stored.ahead a x s) (fun s' w => state β n s' w ∧ Kin s s') c
      (2 ^ 48 + 2 ^ 18 * π + 32 * φ.move + φ.ora + 2 * φ.sec) :=
  ⟨_, fun E β π l δ φ _ n a x s wa wx ws ha hx hs => by
    rw [tuple3]
    generalize hv : pair wa (pair wx (pair ws (num 0))) = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u) [Inside (pair wa (pair wx (pair ws (num 0)))) u c n] : Ev E v x r c n := hv ▸ fetch p
    have A := at' ha; have X := at' hx; have S := at' hs
    clear at'
    have N : Ev E v a.own.1 cnt _ _ := (ev a.own).comp fun u p => evAt .fst p.1 rfl
    have T := ev (E := E) (v := v) a.transcript.task
    have same := S.as (r' := fun s' w => state β n s' w ∧ Kin s s') fun _ g => ⟨g, rfl, rfl⟩
    have := l.large.2.1
    refine' exLe (exAs _ (ite_self _).symm (exIte (d := inferInstance) (ev (a.transcript.task.cap.1 = 1)) (fun e => ?ga)
      fun e => ahead_other x s e ▸ exPure same)) ?gb
    case ga =>
      obtain ⟨S', key, K, e⟩ : ∃ S key K, a.transcript.task = .batch S key K := by cases h : a.transcript.task <;> simp_all [Task.cap]
      have Y := T.comp (e' := key) fun w p => evAt (.comp .fst (.comp .snd .snd)) (task_batch (e ▸ p)).2.2.1 rfl
      have W := use2 (ev (E := E) (v := v) a.transcript) (evAt (r := upto 128) (x := 1) (.num 1) ⟨rfl, by decide⟩ rfl)
        fun u w p p' => (pastAt_made G).spec E β a.transcript 1 u w (lends_low l (by decide)) p p'
      have V := ev (E := E) (v := v) (a.transcript.past.getD 1 {}).request
      have move u (y : Held (moved (G := G))) (M : Held matrix) := ex_up (G := G) (ex_meets (exUse2 (v := pair (pair (pair v u) y.w) M.w)
        (p := Sim.step key a (a.transcript.past.getD 1 {}).request y.a.secret x M.a) (s := brief) (T.inRound.inRound.inRound.two
          (N.inRound.inRound.inRound.two (V.inRound.inRound.inRound.two (Y.inRound.inRound.inRound.two
          (((fetch y.ok).place (y := y.a.secret) 1 fun _ p => p.2.1).two ((ev_snd M.ok).two evEnd)))))) X.inRound.inRound.inRound (by
            rintro _ _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, _, _, rfl, p₅, rfl⟩ p₆
            exact (move_made k).spec E β π δ φ a key _ _ _ x _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ p₆)) (quiet_step ..))
      rw [ahead_batch x s e]
      exact exBind (ex_marked N) fun o => Ex.caseOption (·.elim _ _) (ev_snd o.ok) (exPure same.inRound) fun y =>
        exBind (exUse2 Y.inRound.inRound X.inRound.inRound (matrixFor_made.spec G E δ β φ key x)) fun M => exBind (move o.w y M) fun w =>
          exBind (ex_bump N.inRound.inRound.inRound.inRound (ev_snd w.ok.1.1) w.ok.2) fun _ => exPure (use3 S.inRound.inRound.inRound.inRound
            N.inRound.inRound.inRound.inRound (use3 (ev (v := v) a.transcript.task.committee).inRound.inRound.inRound.inRound (ev_snd w.ok.1)
              (state_flags S).inRound.inRound.inRound.inRound (spread_made.spec G k E β π _ _)) ((shift_made k).spec E β π n s _ _)).inRound
    case gb => simp only [wd_eq, Code.sizes]; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Aid
