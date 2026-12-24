import MoulinHelped.Adaptive.Counted.Proof.AidsCall
import MoulinHelped.Adaptive.Counted.Proof.Quiet
/-! # The first commit in a session -/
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

theorem record_made : Made (2 ^ 25 + 2 ^ 23) fun c => ∀ E β π [Lends E G k β π] δ φ [Bad] n, n < 2 ^ 299 → ∀ (z : World G) a κ ω wz wa wκ wω,
    world β n z wz → earlyRun β a wa → passedBy β a κ wκ → coinsAt a.transcript.task ω wω →
    Cost.Ex E δ (boxPort β φ) (pair (tuple [wz, wa, wκ]) wω) (Sim.opening z a κ 0 ω) moved c (2 ^ 50 + 2 ^ 19 * π + 8 * φ.move) :=
  ⟨_, fun E β π _ δ φ _ n hn z a κ ω wz wa wκ wω hz ha hκ hω => by
    have tot := fun e => ((totals_made k).spec E β π n z a κ wz wa wκ hz ha hκ e).inRound (s := wω)
    rw [tuple3] at tot ⊢
    generalize hv : pair (pair wz (pair wa (pair wκ (num 0)))) wω = v at tot ⊢
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u) [Inside (pair (pair wz (pair wa (pair wκ (num 0)))) wω) u c n] : Ev E v x r c n := hv ▸ fetch p
    have Z := at' hz; have A := at' ha; have W := at' hω; have K := at' hκ; have F := world_flags Z
    clear at'
    have T := ev (E := E) (v := v) a.transcript.task
    have U := ev_pair (W.place (y := fun i => nth (ω.u i)) (r' := three') 3 fun _ p => p.2.2.2.1) (use2 A K ((revealed_made k).spec E β π a κ))
    have R := W.place (y := excessOf a.transcript.task ω) (r' := fun R w => a.transcript.task.attempts ≠ 0 → table (pairs 70) R w) 4 fun _ p e => by
      rw [excessOf, dif_pos T.ok.2.1]; exact p.2.2.2.2.1 e _ (coe_min' _).symm
    have H := evIte (E := E) (v := v) (α := Option (Party G)) (d := inferInstance) (ev (a.transcript.task.cap.1 = 2)) (fun _ => evNone)
      fun _ => ev (α := Option (Party G)) (a.transcript.task.holders \ G.corrupt).min
    have aim (h wh) (p : seat h wh) (e : h ∈ seats a.transcript.task) (x : Held keep) : Cost.Ex E δ (boxPort β φ) (pair (pair v wh) x.w)
        (aimAt z a.transcript x.a h (fun i => nth (ω.u i), κ.revealed) (excessOf a.transcript.task ω)) aims _ _ :=
      Ex.from (Z.inRound.inRound.two (A.inRound.inRound.two ((ev_snd x.ok).two ((fetch p).two (U.inRound.inRound.two (R.inRound.inRound.two evEnd)))))) (by
        rintro _ ⟨_, _, rfl, g₀, _, _, rfl, g₁, _, _, rfl, g₂, _, _, rfl, ⟨rfl, -⟩, _, _, rfl, g₄, _, _, rfl, g₅, rfl⟩
        exact (aimAt_made k).spec E β π δ φ n hn z a _ _ _ _ _ _ _ _ _ g₀ g₁ g₂ e g₄ g₅)
    refine' exLe ((ex_meets (r := fun y w => keep y.total (place 0 w) ∧ keep y.secret (place 1 w) ∧ vals y.own (place 2 w) ∧ w.size ≤ 2 ^ 40 ∧
      keep y.first (place 3 w))
      (Chain.Ex.some H (fun e => ?ga) fun h wh e p => ?gb) (quiet_opening T.ok hκ ..)).mono
      (fun _ _ g => ⟨g.1.1, g.1.2.1, g.1.2.2.1, g.1.2.2.2.1, g.2, g.1.2.2.2.2⟩) le_rfl) ?gc
    case ga =>
      rw [opening_none ((Classical.em _).imp_right fun q => (if_neg q).symm.trans e)]
      exact exPure (evEnd.as fun _ g => g ▸ ⟨keep_zero, keep_zero, Blank.out, by decide, keep_zero⟩)
    case gb =>
      have q : a.transcript.task.cap.1 ≠ 2 := fun q => nomatch (if_pos q).symm.trans e
      replace e := (if_neg q).symm.trans e
      rw [opening_eq e (class_eq T.ok) q]
      exact Ex.once (fun x => (fun y => (⟨0, a.transcript.task.holders, y.1 - x, y.1 - x, y.1, y.2⟩ : Moved G)) <$>
          aimAt z a.transcript x h (fun i => nth (ω.u i), κ.revealed) (excessOf a.transcript.task ω))
        (tot (by cases t : a.transcript.task <;> first | rfl | exact absurd (by rw [t]; rfl) q)).inRound fun x =>
        exMap (aim h wh p (mem_seats.2 (mem_union_left _ (holders_sub _ (mem_sdiff.1 (mem_of_min e)).1))) x) fun y =>
          (call2 (f := (· - ·)) (subK.spec E) (evAt (.comp .fst .snd) y.ok.1 rfl) (fetch x.ok)).keep fun u g =>
            ((ev_snd g).two ((evAt (.comp .fst (.comp .snd .fst)) y.ok.1 rfl).two ((evAt (.comp .snd (.comp .snd .fst)) y.ok.2 rfl).two
              ((ev_snd g).two evEnd)))).as (by
            rintro _ ⟨_, _, rfl, g, _, _, rfl, g', _, _, rfl, g'', _, _, rfl, g₃, rfl⟩
            exact ⟨g, g', g'', by have := g.1; have := g'.1; have := g''.1.2; have := g₃.1; simp only [Val.size, Nat.size_zero]; omega, g₃⟩)
    case gc => clear aim; simp only [wd_eq, Code.sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem opening_made : Made (2 ^ 26) fun c => ∀ E β π [Lends E G k β π] δ φ [Bad] n, n < 2 ^ 299 → ∀ (I : SessionId G) z a κ wz wa wκ wI,
    world β n z wz → earlyRun β a wa → passedBy β a κ wκ → rid I wI → a.transcript.sid = some I →
    Cost.Ex E δ (notePort β φ) (tuple [wz, wa, wκ, wI]) (Stored.opening I z a κ) (atSeats a.transcript.task keep) c
      (2 ^ 52 + 2 ^ 21 * π + 8 * φ.move + 2 * φ.sec) :=
  ⟨_, fun E β π _ δ φ _ n hn I z a κ wz wa wκ wI hz ha hκ hI e => by
    generalize hv : tuple [wz, wa, wκ, wI] = v
    have at' {α} {r : Cost.Rep α} {x : α} (i : ℕ) (p : r x (place i (tuple [wz, wa, wκ, wI]))) : Ev E v x r (placeCode i) (2 * i + 1) :=
      hv ▸ evAt (placeCode i) p (run_place i _)
    have Z := at' 0 hz
    have N := (ev_count (ev (E := E) (v := v) z.committed) (fun _ p => p.1) hz.1.2.2).cnt (by omega)
    refine exLe (exBind (ex_coins (at' 3 hI)) fun o => Chain.Ex.some (ev_snd o.ok) (fun q => by rw [q]; exact exPure Ev.blank) fun ω wω q p => by
      rw [q]
      exact exBind (ex_up (exUse2 (ev_three Z (at' 1 ha) (at' 2 hκ)).inRound.inRound (ev_snd p) (by
        rintro _ _ ⟨_, _, _, rfl, p₀, p₁, p₂⟩ p₃
        exact (record_made k).spec E β π δ φ n hn z a κ ω _ _ _ _ p₀ p₁ p₂ (rid_task e ▸ p₃)))) fun y =>
        exBind (ex_mark N.inRound.inRound.inRound (ev_snd y.ok)) fun _ => exPure Ev.blank) ?_
    omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Aid
