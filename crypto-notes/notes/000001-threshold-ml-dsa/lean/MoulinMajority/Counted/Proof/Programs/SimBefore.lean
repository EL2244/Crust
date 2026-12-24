import Cost.Proof.StepPick
import MoulinMajority.Counted.Proof.Programs.SimBank
import MoulinMajority.Counted.Proof.Programs.SimTotal
import MoulinMajority.Counted.Proof.Programs.SimTry
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Programs.Simulator
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {G : Setup} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

def brief : Cost.Rep OutputShares := fun o w => keep o w ∧ low o = o
theorem low_single (x : Output) {y : Vals} (h : ∀ i, 2816 ≤ i → y i = 0) : low (Pi.single x y) = Pi.single x y := by
  funext x' i; by_cases e : x' = x <;> simp [low, e]; exact fun l => (h i l).symm
theorem low_add {o o' : OutputShares} (h : low o = o) (h' : low o' = o') : low (o + o') = o + o' := by
  conv_rhs => rw [← h, ← h']
  funext x i; by_cases e : i < 2816 <;> simp [low, e]
theorem low_zero : low 0 = 0 := by funext x i; simp [low]
theorem leaves_try (z : Scene) (x : Step) (τ : Fin 32) : Leaves (fun o => low o = o) (tryAt z x τ) := by
  have m {β : Type} {p : OverIdeal β} {f : β → OutputShares} (h : ∀ y, low (f y) = f y) : Leaves (fun o => low o = o) (f <$> p) :=
    leaves_then (f := fun y => .ret (f y)) (T := fun o => low o = o) (fun y _ => h y) (leaves_any p)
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
      · refine low_add (low_single _ fun i l => by simp [ofQ, nth, show ¬ i < 1280 by omega]) (low_single _ fun i l => ?_)
        rename_i g _
        have := List.findIdx_le_length (p := (Admitted z.2.2.2.2.2 g ·)) (xs := List.range 120)
        rw [List.length_range] at this
        simp only [ofP]; rw [Pi.single_eq_of_ne (by omega)]; rfl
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
theorem ev_zAt {k β π} [Lends E G k β π] {ρ x : ℕ} (h : Ev E v ρ (sized 257) c m) (h' : Ev E v x (upto 128) c' m') :
    Ev E v (zAt G ρ x) twin (.comp zAt_made.code (.pair c c')) (m + m' + 1 + (2 ^ 30 + 2 ^ 10 * π) + 1) :=
  call2 (f := zAt G) (zAt_made.spec G k E β π) h h'
theorem ev_lowMul {y : Twin} {o : OutputShares} (h : Ev E v y twin c m) (h' : Ev E v o keep c' m') : Ev E v (low (0 + y • o)) keep
    (.comp lowMac_made.code (.pair (.num 0) (.pair c c'))) (1 + (m + m' + 1) + 1 + 3 * 2 ^ 30 + 1) :=
  (ev_pair (Ev.blank (x := (0 : OutputShares)) (r := keep)) (ev_pair h h')).comp fun u p => lowMac_made.spec E ⟨_, u, p⟩
theorem spread_made : Made (2 ^ 14) fun g => ∀ (G : Setup) k E β π [Lends E G k β π]
    (z : Held (Cost.both (sized 257 : Cost.Rep ℕ) (table brief : Cost.Rep (Fin 32 → OutputShares)))),
    Ev E z.w (fun p => zAt G z.a.1 p • ∑ τ, z.a.2 τ) (lower 129 keep) g (48 * 2 ^ 38 + 129 * 2 ^ 10 * π) :=
  ⟨_, fun G k E β π _ z => by
    have e (y : Twin) : low (0 + y • ∑ τ, z.a.2 τ) = y • ∑ τ, z.a.2 τ := by
      have : low (∑ τ, z.a.2 τ) = ∑ τ, z.a.2 τ := sum_induction _ (fun o => low o = o) (fun _ _ => low_add) low_zero fun τ _ => (z.ok.2 τ).2
      conv_rhs => rw [← this]
      funext x i; by_cases l : i < 2816 <;> simp [low, l]
    have : Has (Cost.both (sized 257) (table keep)) z.a z.w := ⟨z.ok.1, fun τ => (z.ok.2 τ).1⟩
    rw [← funext fun p => e (zAt G z.a.1 p)]
    refine (Ev.once (x := (z.a.1, ∑ τ, z.a.2 τ)) (f := fun y p => low (0 + zAt G y.1 p • y.2)) (ev_pair inferInstance (Ev.want (r := keep))) fun y =>
      ev_lower (ev_upto (N := 129) (by decide)) fun i e => ev_lowMul (y := zAt G y.a.1 i.a) (o := y.a.2)
        (ev_zAt inferInstance (ev_snd (r := upto 128) ⟨i.ok.1, by omega⟩)) (evAt (.comp .snd .fst) y.ok.2 rfl)).le ?_
    simp only [wd_eq, nsz]; omega, Sized.out.trans (by decide +kernel)⟩
def sceneOf (a : OnlineRun G) (s : State G) (S : Finset (Party G)) (key : KeyInfo) : Scene :=
  (key.keyNo, a.own.1, (a.transcript.past.getD 1 {}).request.1, (a.transcript.past.getD 1 {}).request.2,
    low (secretOf S a.transcript.task.f fun j => (s.runs.find? fun b => b.party = j ∧ b.own.1 = a.own.1).elim 0 (·.own.2)), a.transcript.task.row)
theorem tryAt_low (i j l m o r x) : tryAt (i, j, l, m, low o, r) x = tryAt (i, j, l, m, o, r) x := by
  funext τ
  rcases x with _ | _ | ⟨A, img⟩ | _ | _
  case w =>
    have : both (fun k => (low o (.nonce τ) k).2) = both fun k => (o (.nonce τ) k).2 :=
      Prod.ext (funext fun k => by simp only [both, low]; rw [if_pos (by omega)]) (funext fun k => by simp only [both, low]; rw [if_pos (by omega)])
    simp only [tryAt, imageOf]; rw [this]
  all_goals simp only [tryAt]
theorem before_batch {a : OnlineRun G} {S key K} (e : a.transcript.task = .batch S key K) (x : Step) (s : State G) : Sim.before a x s =
    (fun y => shifted s a.own.1 fun p => zAt G a.transcript.task.committee p • ∑ τ, y τ) <$> each 32 (tryAt (sceneOf a s S key) x) := by
  rw [sceneOf, tryAt_low]; obtain ⟨_, ⟨t, past⟩, _⟩ := a; subst e; rfl
theorem before_other {a : OnlineRun G} (e : a.transcript.task.cap.1 ≠ 1) (x : Step) (s : State G) : Sim.before a x s = pure s := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; cases t; exacts [rfl, absurd rfl e, rfl]
variable (k : Kit G)
theorem scene_made : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] n (a : OnlineRun G) (s : State G) S key K wa ws,
    a.transcript.task = .batch S key K → lateRun β a wa → state β n s ws → Ev E (pair wa ws) (sceneOf a s S key) (scene β) g (92 * 2 ^ 38 + (2 ^ 14 + 2 ^ 9) * π) :=
  ⟨_, fun E β π l n a s S key K wa ws e ha hs => by
    have := Has.mk ha; have := Has.mk hs
    have T : Ev E (pair wa ws) a.transcript.task task _ _ := inferInstance
    have P := T.comp (e' := (S, key, K)) fun w p => evAt .snd (task_batch (e ▸ p)).2 rfl
    have N : Ev E (pair wa ws) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
    have W := use2 (inferInstance : Ev E (pair wa ws) a.transcript _ _ _) (evAt (r := upto 128) (x := 1) (.num 1) ⟨rfl, by decide⟩ rfl)
      fun u w p p' => (pastAt_made G).spec E β a.transcript 1 u w (lends_low l (by decide)) p p'
    have tot := use2 (ev_pair (inferInstance : Ev E (pair wa ws) s _ _ _) N)
      (ev_pair (P.comp (e' := S) fun u p => evAt .fst p.1 rfl) (inferInstance : Ev E _ a.transcript.task.f (upto 63) _ _))
      (e := low (secretOf S a.transcript.task.f fun j => (s.runs.find? fun b => b.party = j ∧ b.own.1 = a.own.1).elim 0 (·.own.2))) fun u w p p' =>
      (lowTotal_made _ _).spec G k E β π u _ ⟨_, w, p'⟩ _ fun j _ =>
      evAfter (k := 11) (c' := three (.comp .fst .fst) .snd (.comp .snd .fst)) ((ownAt_made k).spec E β π n s j a.own.1 _ _ p.1 p.2) rfl
    have Y := P.comp (e' := key) fun u p => evAt (.comp .fst .snd) p.2.1 rfl
    have O := (inferInstance : Ev E (pair wa ws) key.keyNo _ _ _).as (r' := sized (2 ^ 16)) fun _ => sized_le (by decide)
    have V := (inferInstance : Ev E (pair wa ws) (a.transcript.past.getD 1 {}).request _ _ _)
    have V₁ := (inferInstance : Ev E (pair wa ws) (a.transcript.past.getD 1 {}).request.1 _ _ _).as (r' := many (sized 9) 32)
      fun _ p => many_mono (fun x _ g => ⟨g.1, g.1 ▸ size_le_of_lt (d := 8) (g.2.trans_lt (by decide))⟩) p p.1
    refine (ev_pair O (ev_pair N (ev_pair V₁ (ev_pair inferInstance (ev_pair tot inferInstance))))).le ?_
    simp only [Nat.size_one]; omega, Sized.out.trans (by decide +kernel)⟩
def beforeFee (π f : ℕ) : ℕ := 389 * 2 ^ 38 + (2 ^ 17 + 2 ^ 14 + 2 ^ 11) * π + 32 * f
theorem before_proved : Made (2 ^ 22) fun c => ∀ E β π [Lends E G k β π] δ φ n, n < 2 ^ 299 → ∀ (a : OnlineRun G) x s wa wx ws,
    lateRun β a wa → step x wx → state β n s ws → Cost.Ex E δ (boxPort β φ) (tuple [wa, wx, ws]) (Sim.before a x s)
      (fun s' w => state β n s' w ∧ Kin s s') c (beforeFee π φ.move) := by
  apply Exists.intro; refine ⟨fun E β π l δ φ n _ a x s wa wx ws ha hx hs => ?_, ?_⟩
  · have A : Ev E (tuple [wa, wx, ws]) a (lateRun β) _ _ := evAt (placeCode 0) ha (run_place 0 _)
    have X : Ev E (tuple [wa, wx, ws]) x step _ _ := evAt (placeCode 1) hx (run_place 1 _)
    have S : Ev E (tuple [wa, wx, ws]) s (state β n) _ _ := evAt (placeCode 2) hs (run_place 2 _)
    have T : Ev E (tuple [wa, wx, ws]) (a.transcript.task.cap.1 = 1) _ _ _ := inferInstance
    have yes (e : a.transcript.task.cap.1 = 1) : Cost.Ex E δ (boxPort β φ) (tuple [wa, wx, ws]) (Sim.before a x s) (fun s' w => state β n s' w ∧ Kin s s')
        (.comp (.comp (shift_made k).code (three (.comp (placeCode 2) .fst) (.comp (.comp .fst (.comp (placeCode 2) (placeCode 0))) .fst)
          (.comp spread_made.code (.pair (.comp (.comp (home_made G).code (.comp (placeCode 0) (.comp (placeCode 1) (placeCode 0)))) .fst) .snd))))
          (.pair .id (.comp tries_made.code (.pair (.comp (scene_made k).code (.pair (placeCode 0) (placeCode 2))) (placeCode 1)))))
        (beforeFee π φ.move - 100) := by
      obtain ⟨S', key, K, e'⟩ : ∃ S key K, a.transcript.task = .batch S key K := by cases h : a.transcript.task <;> simp_all [Task.cap]
      rw [before_batch e']
      have N : Ev E (tuple [wa, wx, ws]) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
      have H : Ev E (tuple [wa, wx, ws]) a.transcript.task.committee _ _ _ := inferInstance
      have := l.large
      refine ((exUse2 (use2 A S fun u w p p' => (scene_made k).spec E β π n a s S' key K u w e' p p') X fun u w p p' =>
        tries_made.spec E β φ δ ⟨_, u, p⟩ ⟨_, w, p'⟩).mapThrough' fun y => use3 S.inRound N.inRound
          (use2 H.inRound (ev_snd y.ok) fun u w p p' => spread_made.spec G k E β π ⟨(_, _), pair u w, p, p'⟩)
          fun u u' u'' => (shift_made k).spec E β π n s _ _ u u' u'').mono (fun _ _ => id) ?_
      unfold beforeFee; omega
    refine ⟨Sim.test (c'' := placeCode 2) T (fun m hm e => (yes e).out.mono fun _ _ _ g => ⟨g.1, ?_⟩) fun m hm e => ?_⟩
    · have := g.2; simp only [wd_eq, Programs.sizes, beforeFee] at *; omega
    · rw [before_other e]
      exact (Ex.pure (r := fun s' w => state β n s' w ∧ Kin s s') (h := S.as fun _ g => ⟨g, rfl⟩)).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; simp only [wd_eq, Programs.sizes, beforeFee] at *; omega⟩
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Simulator
