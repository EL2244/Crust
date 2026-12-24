-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyShow`.
import MoulinMajority.Adaptive.Counted.Proof.Code.AlgRoot
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyDeal
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShowRoot
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShowRound
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgStub
import MoulinMajority.Adaptive.Counted.Proof.Code.RunNatKey
import MoulinMajority.Adaptive.Static.Proof.Programs.All
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {β : ℕ}

abbrev askCode : Code := .pair (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))
  (.pair (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) (.comp .snd (.comp .fst (.comp .fst .fst))))
theorem shows_from {x : Ctx G} {Q wa D} {s : Stage G} (hD : D < 16)
    (H : ∀ R n wR, replies R wR → n ≤ 64 → Ev E (pair wa (pair wR (num n))) (reach R n 0 Q) (ahead outs) c k) (h : stage x Q wa D s v) :
    PlaysEarly β E x.t x.o v (s.flow x) (shownAt x)
      (rounds' D (.comp round_made.code (.pair (.comp (.pair .id (.comp c askCode)) .fst) .snd))) (D * (k + 67 * 2 ^ 32 + 100) + 50) :=
  (rounds (m := k + 67 * 2 ^ 32 + 40) (Stage.flow x) (Stage.round x) (flow_round x) (stage x Q wa)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, u⟩ => absurd u.few.1 (lt_irrefl 0))
    (fun d s _ ⟨wx, R, wR, j, wc, ws, wb, e, h1, h2, h3, h4, h5, h6⟩ => by
      subst e
      exact (Plays.once (Ev.comp (m := 29) (e := ()) (r := fun _ t => t = pair wa (pair wR (num j))) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e =>
        e ▸ H R j wR h2 (by have := h6.few; omega)) fun u p => round_made.spec G E β x Q s d R j wx wa wR wc ws wb u h1 h2 h3 h4 h5 h6 p).le
        (by omega)) hD h).le (le_of_eq (congrArg (D * · + 50) (by omega)))
def Ctx.linear (x : Ctx G) : Affine →ₗ[Fp] Fp := ⟨⟨x.at, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def firstStage (t : Task G) (r : Broadcast G) (b : PartyState G → Message G) : Stage G :=
  ⟨t.plan.program (signsOf r.sum) (candidateOf t r), t.plan.start,
    (List.range t.plan.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1), 4, b⟩
theorem first_stands {x : Ctx G} {r b Q D} (hG : G.Ok) (ht : x.t.Ok) (h : view x.t w) (hk : x.t.slots = 0) (hD : D ≤ 13)
    (h1 : (x.t.plan.program (signsOf r.sum) (candidateOf x.t r)).Maps x.at (fun o o' => Outputs.map x.at o = o') Q)
    (h2 : Deep D (x.t.plan.program (signsOf r.sum) (candidateOf x.t r))) :
    Stands x Q (D + 1) (firstStage x.t r b) (fun _ _ => 0) 0 := by
  have f := planned G hG x.t ht hk
  have := f.counts; have := h.kept.2; have := h.masks.2
  refine ⟨rfl, by omega, by rwa [reach_zero], h2, _, _, _, _, _, fun b => ?_, f.within r.sum r, ?_, ?_⟩
  · cases b <;> simp <;> omega
  · simp [firstStage]; omega
  · simp [firstStage, products, Function.comp_def]; omega
theorem kept_made : Made 500 fun g => ∀ E (z : Held vals), Ev E z.w (fun n => (z.a n).1) (table fp) g (2 ^ 31) :=
  ⟨_, fun E z => Ev.le (ev_table (N := 2 ^ 22) (n := 2 ^ 22) Ev.want (fun i _ => seekAs E _ _ fp) fun i l => by
    rw [z.ok.2 i l]; exact (Blank.out : fp 0 _)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem points_far {x : Ctx G} {y : Bool} (h : view x.t w) (e : 2200000 ≤ n) : x.t.plan.points x.t x.i x.o y n = 0 := by
  have := span_le h y
  unfold Plan.points Plan.outputs; split_ifs
  exacts [cut_zero ((le_max_left ..).trans (this.1.trans (this.2.trans e))) ((le_max_right ..).trans (this.1.trans (this.2.trans e))), rfl]
theorem signs_made : Made 8000 fun g => ∀ E (z : Held (_root_.Cost.both vals (short 2200000))),
    Ev E z.w (fun n => (sqrtLow (z.a.1 n).1)⁻¹ * (z.a.2 n).1) (table fp) g (65 * 2 ^ 34) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have h1 := fun w w' (i : Held (upto 2200000)) => seekAs E (pair (pair (pair z.w w) w') i.w) (z.a.1 i.a).1 fp
    have h2 := fun w w' (i : Held (upto 2200000)) => seekAs E (pair (pair (pair z.w w) w') i.w) (z.a.2 i.a).1 fp
    exact Ev.le ((turns_made.spec E z.w).keep fun w T => (call1 (f := (·⁻¹)) (invP_made.spec E) (noRoot_made.spec E _ _ undo_other)).keep fun w' d =>
      ev_table (N := 2200000) (ev_upto (by decide)) (fun i _ => call2 (f := (· * ·)) (mulF_made.spec E)
        (use3 (x := ()) (r₁ := fun _ => turns 256) (c₁ := .comp .snd (.comp .fst .fst)) (m₁ := 5) ⟨_, _, rfl, T, le_rfl⟩
          (c₂ := .comp .snd .fst) (m₂ := 3) ⟨_, _, rfl, d, le_rfl⟩ (h1 w w' i) fun _ _ _ p₁ p₂ p₃ =>
          unrootAny_made.spec E _ _ _ _ _ p₁ ⟨p₂⟩ ⟨p₃⟩ fun _ h => by rw [root_other h undo_other]) (h2 w w' i)) fun i l => by
        rw [z.ok.2.2 i l]; simpa using (Blank.out : fp 0 _)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem squares_made : Made 1000 fun g => ∀ E (z : Held (_root_.Cost.both (upto (2 ^ 21)) (_root_.Cost.both vals vals))), Ev E z.w ((List.range z.a.1).map fun n =>
    (([((z.a.2.1 n).1, (z.a.2.1 n).1)], (0 : Fp)), (z.a.2.2 n).1)) (many shownAs (2 ^ 22)) g (2 ^ 31) :=
  ⟨_, fun E z => Ev.le (seekAs E z.w _ _) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
attribute [local irreducible] Deep in
theorem make_stands {x : Ctx G} {r b} (h : view x.t w) (hk : x.t.slots = 0) (e : x.t.attempts = 0) : Stands x (keygenProgram x.t.row
    (fun n => (x.t.plan.points x.t x.i x.o true n).1) fun n => (sqrtLow (r.sum n).1)⁻¹ * (x.t.plan.points x.t x.i x.o false n).1) 14
    (firstStage x.t r b) (fun _ _ => 0) 0 := by
  have run : x.t.plan.program = fun e _ => keygenProgram x.t.row (cell true) e := by
    obtain ⟨_ | ⟨_, _, K, _, _⟩ | _, _, _⟩ := x
    exacts [by simp only [Task.plan], absurd h.ok.2.2.2.1 (by rw [show K = 0 from e]; omega), by simp only [Task.plan]]
  have hd := deep_making x.t.row (cell true) (signsOf r.sum)
  have nat := (natural _ _ x.linear rfl x.t.row (cell true) (signsOf r.sum) x.t.attempts (candidateOf x.t r)).2
  rw [show x.linear ∘ cell true = fun n => (x.t.plan.points x.t x.i x.o true n).1 from rfl, show x.linear ∘ signsOf r.sum =
    fun n => (sqrtLow (r.sum n).1)⁻¹ * (x.t.plan.points x.t x.i x.o false n).1 from rfl, show ⇑x.linear = x.at from rfl] at nat
  exact first_stands h.fair.ok h.ok h hk (by omega) (by rw [run]; exact nat) (D := 13) (by rw [run]; exact hd)
theorem batch_stands {x : Ctx G} {r b} (h : view x.t w) (hk : x.t.slots = 0) (e : ¬ x.t.attempts = 0) : Stands x (batchProgram x.t.row
    (fun n => (x.t.plan.points x.t x.i x.o true n).1) (fun n => (sqrtLow (r.sum n).1)⁻¹ * (x.t.plan.points x.t x.i x.o false n).1)
    x.t.attempts (candidateOf x.t r)) 8 (firstStage x.t r b) (fun _ _ => 0) 0 := by
  have run : x.t.plan.program = fun e live => batchProgram x.t.row (cell true) e x.t.attempts live := by
    obtain ⟨_ | ⟨_, _, K, _, _⟩ | _, _, _⟩ := x
    exacts [absurd rfl e, by simp only [Task.plan, Task.attempts], absurd rfl e]
  have nat := (natural _ _ x.linear rfl x.t.row (cell true) (signsOf r.sum) x.t.attempts (candidateOf x.t r)).1
  rw [show x.linear ∘ cell true = fun n => (x.t.plan.points x.t x.i x.o true n).1 from rfl, show x.linear ∘ signsOf r.sum =
    fun n => (sqrtLow (r.sum n).1)⁻¹ * (x.t.plan.points x.t x.i x.o false n).1 from rfl, show ⇑x.linear = x.at from rfl] at nat
  exact first_stands h.fair.ok h.ok h hk (by omega) (by rw [run]; exact nat) (D := 7) (by rw [run]; exact deep_batching ..)
theorem first_made : Made 3000 fun g => ∀ (G : Setup) E β (x : Ctx G) (r : Broadcast G) (b : PartyState G → Message G) Q D u₁ u₂ u₃ wa,
    Has ctx x u₁ → Has (common β) r u₂ → Has body (b x.o) u₃ → Stands x Q D (firstStage x.t r b) (fun _ _ => 0) 0 →
    Ev E (pair (pair (pair u₁ u₂) u₃) wa) (firstStage x.t r b) (stage x Q wa D) g (2 ^ 32) := by
  apply Exists.intro; refine ⟨fun G E β x r b Q D u₁ u₂ u₃ wa h₁ _ h₃ h => ?_, ?_⟩
  · have a1 := seekAs E (pair (pair (pair u₁ u₂) u₃) wa) (x.t.plan.signs, x.t.plan.firstKeptMask) (_root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22)))
    have a2 := (ev_pair (seek E (pair (pair (pair u₁ u₂) u₃) wa) x.t.plan.signs) (ev_pair (seek E _ (x.t.plan.points x.t x.i x.o false))
      (seek E _ r.sum))).once (f := fun z => (List.range z.1).map fun n => (([((z.2.1 n).1, (z.2.1 n).1)], (0 : Fp)), (z.2.2 n).1))
      (squares_made.spec E)
    have a0 : Ev E (pair (pair (pair u₁ u₂) u₃) wa) () (fun _ t => t = pair (pair (pair u₁ wa) (num 0)) (num 0))
      (.pair (.pair (.pair (.comp .fst (.comp .fst .fst)) .snd) (.num 0)) (.num 0)) 11 := ⟨_, _, rfl, rfl, le_rfl⟩
    have a3 : Ev E (pair (pair (pair u₁ u₂) u₃) wa) () (fun _ t => t = u₃) (.comp .snd .fst) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    refine Ev.le ((((a0.two a1).two a2).two a3).as ?_) (by decide +kernel)
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, rfl, p₁⟩, p₂⟩, rfl⟩
    refine ⟨u₁, _, num 0, 0, _, _, _, rfl, h₁.out, fun _ _ => ?_, p₁, ?_, h₃.out, h⟩
    · rw [get_zero, get_zero]; exact Blank.out
    · rw [firstStage, List.map_map]; exact p₂
  · exact Sized.out.trans (by decide +kernel)

theorem showing_made : Made (2 ^ 22) fun g => ∀ (G : Setup) E β (x : Ctx G) (r : Broadcast G) (b : PartyState G → Message G) u₁ u₂ u₃,
    Has ctx x u₁ → Has (common β) r u₂ → Has body (b x.o) u₃ → x.t.receivers = ∅ → Squared x.t r → x.t.slots = 0 →
    PlaysEarly β E x.t x.o (pair (pair u₁ u₂) u₃) (showing x.t x.i r b) (shownAt x) g (94 * 2 ^ 36) := by
  apply Exists.intro; refine ⟨fun G E β x r b u₁ u₂ u₃ h₁ h₂ h₃ hn _ hk => ?_, ?_⟩
  · have hv := h₁.out.1.1
    have a1 := call1 (f := fun z : Vals => fun n => (z n).1) (kept_made.spec E)
      (seek E (pair (pair u₁ u₂) u₃) (x.t.plan.points x.t x.i x.o true))
    have a2 := call2 (f := fun y z : Vals => fun n => (sqrtLow (y n).1)⁻¹ * (z n).1) (signs_made.spec E)
      (seek E (pair (pair u₁ u₂) u₃) r.sum) ((seek E _ (x.t.plan.points x.t x.i x.o false)).as (r' := short 2200000) fun _ p =>
        ⟨p.1, fun _ => points_far hv⟩)
    have a3 := seek E (pair (pair u₁ u₂) u₃) x.t.row
    have a4 := seek E (pair (pair u₁ u₂) u₃) x.t.attempts
    have a5 := seekAs E (pair (pair u₁ u₂) u₃) (candidateOf x.t r) (table (sized 8))
    have g1 : x.t.attempts = 0 → PlaysEarly β E x.t x.o (pair (pair u₁ u₂) u₃) (showing x.t x.i r b) (shownAt x) _ _ := fun e =>
      Plays.once (ev_pair a3 (ev_pair a1 a2)) fun wa p => Plays.on (first_made.spec G E β x r b _ 14 u₁ u₂ u₃ wa h₁ h₂ h₃ (make_stands hv hk e)) fun _ q =>
        shows_from (s := firstStage x.t r b) (by omega) (fun R n wR p' l => making_made.spec E _ _ _ R n _ ⟨p, p', rfl, l⟩) q
    have g2 : ¬ x.t.attempts = 0 → PlaysEarly β E x.t x.o (pair (pair u₁ u₂) u₃) (showing x.t x.i r b) (shownAt x) _ _ := fun e =>
      Plays.once (ev_pair a3 (ev_pair a1 (ev_pair a2 (ev_pair a4 a5)))) fun wa p =>
        Plays.on (first_made.spec G E β x r b _ 8 u₁ u₂ u₃ wa h₁ h₂ h₃ (batch_stands hv hk e)) fun _ q =>
        shows_from (s := firstStage x.t r b) (by omega) (fun R n wR p' l => batching_made.spec E _ _ _ _ _ R n _ ⟨p, p', rfl, l⟩) q
    exact Plays.le (Plays.branch (seek E _ (x.t.attempts = 0)) (fun _ => test_zero) g1 g2) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Early
