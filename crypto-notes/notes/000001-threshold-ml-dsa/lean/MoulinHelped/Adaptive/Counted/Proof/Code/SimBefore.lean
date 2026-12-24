-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SimBefore`.
import Cost.Proof.StepPick
import MoulinHelped.Adaptive.Counted.Proof.Code.GameTab
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatRead
import MoulinHelped.Adaptive.Counted.Proof.Code.SimTotal
import MoulinHelped.Adaptive.Counted.Proof.Code.SimTry
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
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
    allTries tryAcc_made.code, allTries (.num 0), allTries (.num 0)] 0, fun E β φ δ z ⟨x, w, _, h⟩ => ?_, Sized.out.trans (by decide +kernel)⟩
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
  | release y => exact (Ex.pick (T h.1) rfl (ex_tries (Z fun _ => rfl))).mono (fun _ _ => id) (by simp only [show Nat.size 5 = 3 from rfl]; omega)
  | tag k of x s =>
    obtain ⟨_, _, _, _, _, e, -⟩ := h
    exact (Ex.pick (T (k := 6) (e ▸ rfl)) rfl (ex_tries (Z fun _ => rfl))).mono (fun _ _ => id) (by simp only [show Nat.size 6 = 3 from rfl]; omega)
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
theorem step_eq [Bad] (key : KeyInfo) (a : OnlineRun G) (q o x M) : Sim.step key a q o x M =
    (fun y => ∑ τ, y τ) <$> each 32 (tryAt (key.keyNo, a.own.1, q.1, q.2, o, a.transcript.task.row, M) x) := by
  have e (τ : ℕ) (r y) : ((List.range 120).find? (Admitted r y ·)).elim 0 (fun n => Pi.single (.noise τ) (ofP (Pi.single (1 + n) 1))) =
      (Pi.single (.noise τ) (hot r y) : OutputShares) := by unfold hot; cases List.find? _ _ <;> simp
  cases x <;> simp only [Sim.step, e] <;> rfl
variable (k : Kit G)
/-- The calls of a step, from the task, the number of the batch, the request, the key, the secrets and the matrix. -/
theorem move_made : Made (2 ^ 18 + 2 ^ 14) fun g => ∀ E β π [Lends E G k β π] [Bad] δ φ (a : OnlineRun G) key q o M x wt wn wq wk wo wM wx,
    task a.transcript.task wt → cnt a.own.1 wn → opening β q wq → record key wk → keep o wo → matrix M wM → step x wx →
    Cost.Ex E δ (boxPort β φ) (pair (tuple [wt, wn, wq, wk, wo, wM]) wx) (Sim.step key a q o x M) brief g (2 ^ 45 + 2 ^ 25 + 48 * π + 32 * φ.move) :=
  ⟨_, fun E β π l _ δ φ a key q o M x wt wn wq wk wo wM wx ht hn hq hk ho hM hx => by
    have := l.large.2.1
    generalize hv : tuple [wt, wn, wq, wk, wo, wM] = v
    have at' {α} {r : Cost.Rep α} {x : α} (i : ℕ) (p : r x (place i (tuple [wt, wn, wq, wk, wo, wM]))) : Ev E v x r (placeCode i) (2 * i + 1) :=
      hv ▸ evAt (placeCode i) p (run_place i _)
    have T := at' 0 ht; have V := at' 2 hq; have Y := at' 3 hk
    have O := (inferInstance : Ev E v key.keyNo _ _ _).as (r' := sized (2 ^ 16)) fun _ => sized_le (by decide)
    have V₁ := (inferInstance : Ev E v q.1 _ _ _).as (r' := many (sized 9) 32)
      fun _ p => many_mono (fun x _ g => ⟨g.1, g.1 ▸ size_le_of_lt (d := 8) (g.2.trans_lt (by decide))⟩) p p.1
    rw [step_eq]
    refine (exUse2 (ev_pair O (ev_pair (at' 1 hn) (ev_pair V₁ (ev_pair inferInstance (ev_pair (at' 4 ho)
      (ev_pair inferInstance (at' 5 hM))))))).inRound (ev_snd hx) fun u w p p' => step_made.spec E β φ δ ⟨_, u, p⟩ ⟨_, w, p'⟩).mono (fun _ _ => id) ?_
    omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Simulator
