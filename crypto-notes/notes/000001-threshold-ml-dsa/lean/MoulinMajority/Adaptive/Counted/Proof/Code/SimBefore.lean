-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SimBefore`.
import Cost.Proof.StepPick
import MoulinMajority.Adaptive.Counted.Proof.Code.GameLists
import MoulinMajority.Adaptive.Counted.Proof.Code.SimTotal
import MoulinMajority.Adaptive.Counted.Proof.Code.SimTry
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {G : Setup} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

section
variable {α γ Q : Type} {R : Q → Type}
theorem leaves_map {T : γ → Prop} {f : α → γ} (h : ∀ a, T (f a)) : ∀ p : Prog Q R α, Leaves T (f <$> p)
  | .ret a => h a | .draw _ k => fun b => leaves_map h (k b) | .ask _ k => fun b => leaves_map h (k b)
theorem sim_meets {δ} {J : Port Q R} {P : α → γ → ℕ → Prop} {p : Prog Q R α} {M : Cost.Run γ} (h : Sim δ J P p M)
    {T : α → Prop} : Leaves T p → Sim δ J (fun a y g => P a y g ∧ T a) p M := by
  induction h with
  | ret h => exact fun l => .ret ⟨h, l⟩
  | ask hc _ ih => exact fun l => .ask hc fun r w hr => ih r w hr (l r)
  | draw C b hC _ ih => exact fun l => .draw C b hC fun z hz => ih z hz (l _)
  | alike h h' _ ih => exact fun l => .alike h h' (ih (h.2.leaves l))
theorem ex_meets {δ} {J : Port Q R} {p : Prog Q R α} {r : Cost.Rep α} {T : α → Prop} (h : Cost.Ex E δ J v p r c n) (h' : Leaves T p) :
    Cost.Ex E δ J v p (fun a w => r a w ∧ T a) c n := ⟨(sim_meets h.out h').mono fun _ _ _ g => ⟨⟨g.1.1, g.2⟩, g.1.2⟩⟩
end
def brief : Cost.Rep OutputShares := fun o w => keep o w ∧ low o = o
theorem low_single (x : Output) {y : Vals} (h : ∀ i, 2816 ≤ i → y i = 0) : low (Pi.single x y) = Pi.single x y := by
  funext x' i; by_cases e : x' = x <;> simp [low, e]; exact fun l => (h i l).symm
theorem low_add {o o' : OutputShares} (h : low o = o) (h' : low o' = o') : low (o + o') = o + o' := by
  conv_rhs => rw [← h, ← h']
  funext x i; by_cases e : i < 2816 <;> simp [low, e]
theorem low_zero : low 0 = 0 := by funext x i; simp [low]
theorem leaves_try (z : Scene) (x : Step) (τ : Fin 32) : Leaves (fun o => low o = o) (tryAt z x τ) := by
  have m {β : Type} {p : OverIdeal β} {f : β → OutputShares} (h : ∀ y, low (f y) = f y) : Leaves (fun o => low o = o) (f <$> p) := leaves_map h p
  cases x with
  | w A img =>
    simp only [tryAt]; split_ifs
    · exact m fun y => by
        cases y; exacts [low_zero, low_single _ fun i l => by simp [ofQ, flat, nth, show ¬ i < 1280 by omega, show ¬ i - 1280 < 1536 by omega]]
    · exact low_zero
  | testValue y =>
    simp only [tryAt]; cases y τ
    · exact low_zero
    · exact m fun y => by cases y; exacts [low_zero, low_single _ fun i l => by simp [ofP, show i ≠ 0 by omega]]
  | accept y =>
    simp only [tryAt]; cases y τ
    · exact low_zero
    · refine m fun y => ?_
      cases y.join
      · exact low_zero
      · exact low_add (low_single _ fun i l => by simp [kept, ofQ, flat, nth, show ¬ i < 1280 by omega, show ¬ i - 1280 < 1536 by omega])
          (low_single _ fun i l => by rw [hot_eq]; exact if_neg (by omega))
  | _ => exact low_zero
abbrev allTries (c : Code) : Code := .comp (Cost.times (.num 32) (.num 0) (eachBody c)) (.pair .fst (.comp .snd .snd))
theorem ex_tries {β φ δ} {z : Scene} {x : Step} {u w : Val}
    (h : ∀ τ : Try, Cost.Ex E δ (boxPort β φ) (pair (pair u w.snd) τ.w) (tryAt z x τ.a) keep c (2 ^ 39 + β + φ.move)) :
    Cost.Ex E δ (boxPort β φ) (pair u w) (each 32 (tryAt z x)) (table brief) (allTries c) (2 ^ 44 + 2 ^ 11 + 32 * β + 32 * φ.move) := by
  have : Up E (pair u w.snd) 32 32 (.num 32) 7 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide +kernel⟩
  exact ((Ex.each (s := fun _ => brief) (h := fun τ => ex_meets (h τ) (leaves_try z x τ.a))).after rfl).mono (fun _ _ => id) (by simp only [nsz]; omega)
theorem tries_made : Made (2 ^ 17) fun g => ∀ E β φ δ (z : Held (scene β)) (x : Held step),
    Cost.Ex E δ (boxPort β φ) (pair z.w x.w) (each 32 (tryAt z.a x.a)) (table brief) g (2 ^ 44 + 2 ^ 12 + 32 * β + 32 * φ.move) := by
  refine ⟨Cost.pick (.comp .fst .snd) [allTries (.num 0), allTries (.num 0), allTries tryW_made.code, allTries tryGv_made.code,
    allTries tryAcc_made.code] 0, fun E β φ δ z ⟨x, w, _, h⟩ => ?_, Sized.out.trans (by decide +kernel)⟩
  have T {k : ℕ} (e : w.fst = num k) : run E (.comp .fst .snd) (pair z.w w) = pure (num k, 3) := e ▸ rfl
  have Z {x} (e : ∀ τ, tryAt z.a x τ = pure 0) (τ : Try) :
      Cost.Ex E δ (boxPort β φ) (pair (pair z.w w.snd) τ.w) (tryAt z.a x τ.a) keep (.num 0) (2 ^ 39 + β + φ.move) :=
    e τ.a ▸ Ex.mono inferInstance (fun _ _ => id) (by omega)
  have := sizes
  cases x with
  | other => exact (Ex.pick (T h) rfl (ex_tries (Z fun _ => rfl))).mono (fun _ _ => id) (by simp only [Nat.size_zero]; omega)
  | commit => exact (Ex.pick (T h) rfl (ex_tries (Z fun _ => rfl))).mono (fun _ _ => id) (by simp only [Nat.size_one]; omega)
  | w A img => exact (Ex.pick (T h.1) rfl (ex_tries fun τ => (tryW_made.spec E β φ δ z ⟨(A, img), _, h.2⟩ τ).mono (fun _ _ => id)
      (by omega))).mono (fun _ _ => id) (by simp only [this]; omega)
  | testValue y => exact (Ex.pick (T h.1) rfl (ex_tries fun τ => (tryGv_made.spec E β φ δ z ⟨y, _, h.2⟩ τ).mono (fun _ _ => id)
             (by omega))).mono (fun _ _ => id) (by simp only [this]; omega)
  | accept y => exact (Ex.pick (T h.1) rfl (ex_tries fun τ =>
      tryAcc_made.spec E β φ δ z ⟨y, _, h.2⟩ τ)).mono (fun _ _ => id) (by simp only [this]; omega)
theorem step_made : Made (2 ^ 18) fun g => ∀ E β φ δ (z : Held (scene β)) (x : Held step), Cost.Ex E δ (boxPort β φ) (pair z.w x.w)
    ((fun y => ∑ τ, y τ) <$> each 32 (tryAt z.a x.a)) brief g (2 ^ 45 + 32 * β + 32 * φ.move) :=
  ⟨_, fun E β φ δ z x => ((tries_made.spec E β φ δ z x).mapThrough' fun y =>
    have : Has (table keep) y.a y.w := ⟨fun τ => (y.ok τ).1⟩
    (Ev.want (e := ∑ τ, y.a τ) (r := keep)).as fun _ p =>
      ⟨p, sum_induction _ (fun o => low o = o) (fun _ _ => low_add) low_zero fun τ _ => (y.ok τ).2⟩).mono (fun _ _ => id)
    (by simp only [wd_eq, nsz]; omega), Sized.out.trans (by decide +kernel)⟩
theorem ev_lowMul {y : Twin} {o : OutputShares} (h : Ev E v y twin c m) (h' : Ev E v o keep c' m') : Ev E v (low (0 + y • o)) keep
    (.comp lowMac_made.code (.pair (.num 0) (.pair c c'))) (1 + (m + m' + 1) + 1 + 3 * 2 ^ 30 + 1) :=
  (ev_pair (Ev.blank (x := (0 : OutputShares)) (r := keep)) (ev_pair h h')).comp fun u p => lowMac_made.spec E ⟨_, u, p⟩
theorem spread_made : Made (2 ^ 14) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] [Bad] (ρ : ℕ) o wρ wo wF, sized 257 ρ wρ → brief o wo →
    flags G.corrupt wF → Ev E (tuple [wρ, wo, wF]) (fun p => zAt G ρ p • o) (lower 129 keep) g (2 ^ 40 + 129 * 2 ^ 10 * π) :=
  ⟨_, fun G k E β π _ _ ρ o wρ wo wF h h' h'' => by
    have e (y : Twin) : low (0 + y • o) = y • o := by
      conv_rhs => rw [← h'.2]
      funext x i; by_cases l : i < 2816 <;> simp [low, l]
    rw [← funext fun p => e (zAt G ρ p)]
    refine (ev_lower (ev_upto (N := 129) (by decide)) fun i e => ev_lowMul (ev_zAt (evAt (placeCode 0) h (run_place 0 _)).inRound
      (ev_snd (r := upto 128) ⟨i.ok.1, by omega⟩) (evAt (placeCode 2) h'' (run_place 2 _)).inRound) (evAt (placeCode 1) h'.1 (run_place 1 _)).inRound).le ?_
    simp only [nsz]; omega, Sized.out.trans (by decide +kernel)⟩
def sceneOf (key : KeyInfo) (a : OnlineRun G) (o : OutputShares) (M : Mat) : Scene :=
  (key.keyNo, a.own.1, (a.transcript.past.getD 1 {}).request.1, (a.transcript.past.getD 1 {}).request.2, o, a.transcript.task.row, M)
theorem step_eq [Bad] (key : KeyInfo) (a : OnlineRun G) (o x M) :
    Sim.step key a o x M = (fun y => ∑ τ, y τ) <$> each 32 (tryAt (sceneOf key a o M) x) := by
  have e (τ : ℕ) (r y) : ((List.range 120).find? (Admitted r y ·)).elim 0 (fun n => Pi.single (.noise τ) (ofP (Pi.single (1 + n) 1))) =
      (Pi.single (.noise τ) (hot r y) : OutputShares) := by unfold hot; cases List.find? _ _ <;> simp
  cases x <;> simp only [Sim.step, e] <;> rfl
variable (k : Kit G)
theorem scene_made : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] (a : OnlineRun G) key o M wa wk wo wM, lateRun β a wa → record key wk →
    keep o wo → matrix M wM → Ev E (pair (pair wa wk) (pair wo wM)) (sceneOf key a o M) (scene β) g (2 ^ 24 + 2 ^ 4 * π) :=
  ⟨_, fun E β π l a key o M wa wk wo wM ha hk ho hM => by
    have A : Ev E (pair (pair wa wk) (pair wo wM)) a (lateRun β) _ _ := evAt (.comp .fst .fst) ha rfl
    have Y : Ev E (pair (pair wa wk) (pair wo wM)) key record _ _ := evAt (.comp .snd .fst) hk rfl
    have T : Ev E (pair (pair wa wk) (pair wo wM)) a.transcript.task task _ _ := inferInstance
    have N : Ev E (pair (pair wa wk) (pair wo wM)) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
    have W := use2 (inferInstance : Ev E (pair (pair wa wk) (pair wo wM)) a.transcript _ _ _) (evAt (r := upto 128) (x := 1) (.num 1) ⟨rfl, by decide⟩ rfl)
      fun u w p p' => (pastAt_made G).spec E β a.transcript 1 u w (lends_low l (by decide)) p p'
    have O := (inferInstance : Ev E (pair (pair wa wk) (pair wo wM)) key.keyNo _ _ _).as (r' := sized (2 ^ 16)) fun _ => sized_le (by decide)
    have V := (inferInstance : Ev E (pair (pair wa wk) (pair wo wM)) (a.transcript.past.getD 1 {}).request _ _ _)
    have V₁ := (inferInstance : Ev E (pair (pair wa wk) (pair wo wM)) (a.transcript.past.getD 1 {}).request.1 _ _ _).as (r' := many (sized 9) 32)
      fun _ p => many_mono (fun x _ g => ⟨g.1, g.1 ▸ size_le_of_lt (d := 8) (g.2.trans_lt (by decide))⟩) p p.1
    refine (ev_pair O (ev_pair N (ev_pair V₁ (ev_pair inferInstance (ev_pair (evAt (.comp .fst .snd) ho rfl)
      (ev_pair inferInstance (evAt (.comp .snd .snd) hM rfl))))))).le ?_
    simp only [Nat.size_one]; omega, Sized.out.trans (by decide +kernel)⟩
theorem move_made : Made (2 ^ 18 + 2 ^ 14) fun g => ∀ E β π [Lends E G k β π] [Bad] δ φ (a : OnlineRun G) key o M x wa wk wo wM wx, lateRun β a wa →
    record key wk → keep o wo → matrix M wM → step x wx → Cost.Ex E δ (boxPort β φ) (pair (pair (pair wa wk) (pair wo wM)) wx)
      (Sim.step key a o x M) brief g (2 ^ 45 + 2 ^ 25 + 48 * π + 32 * φ.move) :=
  ⟨_, fun E β π l _ δ φ a key o M x wa wk wo wM wx ha hk ho hM hx => by
    have := l.large.2.1
    rw [step_eq]
    refine (exUse2 ((scene_made k).spec E β π a key o M wa wk wo wM ha hk ho hM).inRound (ev_snd hx) fun u w p p' =>
      step_made.spec E β φ δ ⟨_, u, p⟩ ⟨_, w, p'⟩).mono (fun _ _ => id) ?_
    omega, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Simulator
