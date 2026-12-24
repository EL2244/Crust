import Cost.Proof.StepPick
import MoulinHelped.Counted.Proof.Programs.SimMeets
import MoulinHelped.Counted.Proof.Programs.SimRetag
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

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
def sceneAt (a : OnlineRun G) (key : KeyInfo) (i : ℕ) (tot : OutputShares) : Scene :=
  (key.keyNo, a.own.1, (a.transcript.past.getD i {}).request.1, (a.transcript.past.getD i {}).request.2, tot, a.transcript.task.row)
theorem tryAt_low (i j l m o r x) : tryAt (i, j, l, m, low o, r) x = tryAt (i, j, l, m, o, r) x := by
  funext τ
  rcases x with _ | _ | ⟨A, img⟩ | _ | _ | _ | _
  case w =>
    have : both (fun k => (low o (.nonce τ) k).2) = both fun k => (o (.nonce τ) k).2 :=
      Prod.ext (funext fun k => by simp only [both, low]; rw [if_pos (by omega)]) (funext fun k => by simp only [both, low]; rw [if_pos (by omega)])
    simp only [tryAt, imageOf]; rw [this]
  all_goals simp only [tryAt]
def isTag : Step → Prop | .tag .. => True | _ => False
theorem before_batch {a : OnlineRun G} {S key K} (e : a.transcript.task = .batch S key K) {x : Step} (e' : ¬ isTag x) (s : State G) : Sim.before a x s =
    (fun y => shifted s a.own.1 fun p => zAt G a.transcript.task.committee p • ∑ τ, y τ) <$>
      each 32 (tryAt (sceneAt a key 1 (low (secretOf S a.transcript.task.f (s.sharesOf a.own.1)))) x) := by
  rw [sceneAt, tryAt_low]; obtain ⟨_, ⟨t, past⟩, _⟩ := a; subst e
  have m {α β γ : Type} (f : β → γ) (g : α → β) (p : OverIdeal α) : f <$> g <$> p = (fun y => f (g y)) <$> p := bind_bind _ _ _
  cases x with
  | tag => exact absurd trivial e'
  | _ => simp only [Sim.before, calls_eq, summedTries, m]; rfl
theorem before_other {a : OnlineRun G} (e : a.transcript.task.cap.1 ≠ 1) {x : Step} (e' : ¬ isTag x) (s : State G) : Sim.before a x s = pure s := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a
  cases x with
  | tag => exact absurd trivial e'
  | _ => cases t; exacts [rfl, absurd rfl e, rfl]
theorem before_tag (a : OnlineRun G) (i of y sums) (s : State G) : Sim.before a (.tag i of y sums) s = viaIdeal (s.retag a i of y sums) := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; cases t <;> rfl
theorem ev_isTag {x : Step} (h : Ev E v x step c m) : Ev E v (isTag x) (sized 2) (ap .eq (.comp .fst c) (.num 6)) (m + 20) := by
  have A : Ev E v () (fun _ w => ∃ j < 8, w = num j ∧ (j = 6 ↔ isTag x)) (.comp .fst c) (m + 1 + 1) := h.comp fun w p => ⟨_, _, rfl, by
    have q := p.2
    cases x with
    | tag => obtain ⟨_, _, _, _, _, e, -⟩ := q; exact ⟨6, by decide, by rw [e]; rfl, by simp [isTag]⟩
    | other => exact ⟨0, by decide, q, by simp [isTag]⟩
    | commit => exact ⟨1, by decide, q, by simp [isTag]⟩
    | w => exact ⟨2, by decide, q.1, by simp [isTag]⟩
    | testValue => exact ⟨3, by decide, q.1, by simp [isTag]⟩
    | accept => exact ⟨4, by decide, q.1, by simp [isTag]⟩
    | release => exact ⟨5, by decide, q.1, by simp [isTag]⟩, le_rfl⟩
  refine (A.op .eq (k := 8) (evTag 6) ?_).le (by simp only [show Nat.size 6 = 3 from rfl]; omega)
  rintro _ _ ⟨j, l, rfl, e⟩ rfl
  have := size_le_of_lt (d := 3) l
  refine ⟨⟨by simp [Op.run, code, e], by simp only [Op.run]; split_ifs <;> decide⟩, ?_⟩
  simp only [Op.run, Val.size, code, show Nat.size 6 = 3 from rfl] at *; omega
variable (k : Kit G)
theorem sceneAt_made : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] (a : OnlineRun G) S key K i tot wa wi wt,
    a.transcript.task = .batch S key K → lateRun β a wa → upto 128 i wi → keep tot wt → Ev E (tuple [wa, wi, wt]) (sceneAt a key i tot) (scene β) g (2 ^ 18 + π) :=
  ⟨_, fun E β π l a S key K i tot wa wi wt e ha hi ht => by
    have A : Ev E (tuple [wa, wi, wt]) a (lateRun β) _ _ := evAt (placeCode 0) ha (run_place 0 _)
    have T : Ev E (tuple [wa, wi, wt]) a.transcript.task task _ _ := inferInstance
    have P := T.comp (e' := (S, key, K)) fun w p => evAt .snd (task_batch (e ▸ p)).2 rfl
    have N : Ev E (tuple [wa, wi, wt]) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
    have W := use2 (inferInstance : Ev E (tuple [wa, wi, wt]) a.transcript _ _ _) (evAt (placeCode 1) hi (run_place 1 _))
      fun u w p p' => (pastAt_made G).spec E β a.transcript i u w (lends_low l (by decide)) p p'
    have Y := P.comp (e' := key) fun u p => evAt (.comp .fst .snd) p.2.1 rfl
    have O := (inferInstance : Ev E (tuple [wa, wi, wt]) key.keyNo _ _ _).as (r' := sized (2 ^ 16)) fun _ => sized_le (by decide)
    have V := (inferInstance : Ev E (tuple [wa, wi, wt]) (a.transcript.past.getD i {}).request _ _ _)
    have V₁ := (inferInstance : Ev E (tuple [wa, wi, wt]) (a.transcript.past.getD i {}).request.1 _ _ _).as (r' := many (sized 9) 32)
      fun _ p => many_mono (fun x _ g => ⟨g.1, g.1 ▸ size_le_of_lt (d := 8) (g.2.trans_lt (by decide))⟩) p p.1
    refine (ev_pair O (ev_pair N (ev_pair V₁ (ev_pair inferInstance (ev_pair (evAt (placeCode 2) ht (run_place 2 _)) inferInstance))))).le ?_
    omega, Sized.out.trans (by decide +kernel)⟩
theorem scene_made : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] n (a : OnlineRun G) (s : State G) S key K wa ws,
    a.transcript.task = .batch S key K → lateRun β a wa → state β n s ws →
    Ev E (pair wa ws) (sceneAt a key 1 (low (secretOf S a.transcript.task.f (s.sharesOf a.own.1)))) (scene β) g (94 * 2 ^ 38 + (2 ^ 14 + 2 ^ 9) * π) :=
  ⟨_, fun E β π l n a s S key K wa ws e ha hs => by
    have A : Ev E (pair wa ws) a (lateRun β) _ _ := evAt .fst ha rfl
    have T : Ev E (pair wa ws) a.transcript.task task _ _ := inferInstance
    have P := T.comp (e' := (S, key, K)) fun w p => evAt .snd (task_batch (e ▸ p)).2 rfl
    have N : Ev E (pair wa ws) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
    have tot := use2 (ev_pair (ev_snd hs) N)
      (ev_pair (P.comp (e' := S) fun u p => evAt .fst p.1 rfl) (inferInstance : Ev E _ a.transcript.task.f (upto 63) _ _))
      (e := low (secretOf S a.transcript.task.f (s.sharesOf a.own.1))) fun u w p p' =>
      (lowTotal_made _ _).spec G k E β π u _ ⟨_, w, p'⟩ _ fun j _ => (heldAt_made k).spec E β π n s _ j u p
    refine (use3 A (evAt (r := upto 128) (x := 1) (.num 1) ⟨rfl, by decide⟩ rfl) tot fun _ _ _ =>
      (sceneAt_made k).spec E β π a S key K 1 _ _ _ _ e).le ?_
    simp only [Nat.size_one]; omega, Sized.out.trans (by decide +kernel)⟩
def beforeFee (π f : ℕ) : ℕ := 1238 * 2 ^ 38 + (2 ^ 17 + 2 ^ 14 + 2 ^ 11) * π + 32 * f
theorem before_proved : Made (2 ^ 22) fun c => ∀ E β π [Lends E G k β π] δ φ n, n < 2 ^ 299 → ∀ (a : OnlineRun G) x s wa wx ws,
    lateRun β a wa → step x wx → state β n s ws → Cost.Ex E δ (boxPort β φ) (tuple [wa, wx, ws]) (Sim.before a x s)
      (fun s' w => state β n s' w ∧ Kin s s') c (beforeFee π φ.move) := by
  apply Exists.intro; refine ⟨fun E β π l δ φ n _ a x s wa wx ws ha hx hs => ?_, ?_⟩
  · have A : Ev E (tuple [wa, wx, ws]) a (lateRun β) _ _ := evAt (placeCode 0) ha (run_place 0 _)
    have X : Ev E (tuple [wa, wx, ws]) x step _ _ := evAt (placeCode 1) hx (run_place 1 _)
    have S : Ev E (tuple [wa, wx, ws]) s (state β n) _ _ := evAt (placeCode 2) hs (run_place 2 _)
    have T : Ev E (tuple [wa, wx, ws]) (a.transcript.task.cap.1 = 1) _ _ _ := inferInstance
    have yes (e₀ : ¬ isTag x) (e : a.transcript.task.cap.1 = 1) : Cost.Ex E δ (boxPort β φ) (tuple [wa, wx, ws]) (Sim.before a x s) (fun s' w => state β n s' w ∧ Kin s s')
        (.comp (.comp (shift_made k).code (three (.comp (placeCode 2) .fst) (.comp (.comp .fst (.comp (placeCode 2) (placeCode 0))) .fst)
          (.comp spread_made.code (.pair (.comp (.comp (home_made G).code (.comp (placeCode 0) (.comp (placeCode 1) (placeCode 0)))) .fst) .snd))))
          (.pair .id (.comp tries_made.code (.pair (.comp (scene_made k).code (.pair (placeCode 0) (placeCode 2))) (placeCode 1)))))
        (391 * 2 ^ 38 + (2 ^ 17 + 2 ^ 14 + 2 ^ 11) * π + 32 * φ.move) := by
      obtain ⟨S', key, K, e'⟩ : ∃ S key K, a.transcript.task = .batch S key K := by cases h : a.transcript.task <;> simp_all [Task.cap]
      rw [before_batch e' e₀]
      have N : Ev E (tuple [wa, wx, ws]) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
      have H : Ev E (tuple [wa, wx, ws]) a.transcript.task.committee _ _ _ := inferInstance
      have := l.large
      refine ((exUse2 (use2 A S fun u w p p' => (scene_made k).spec E β π n a s S' key K u w e' p p') X fun u w p p' =>
        tries_made.spec E β φ δ ⟨_, u, p⟩ ⟨_, w, p'⟩).mapThrough' fun y => use3 S.inRound N.inRound
          (use2 H.inRound (ev_snd y.ok) fun u w p p' => spread_made.spec G k E β π ⟨(_, _), pair u w, p, p'⟩)
          fun u u' u'' => (shift_made k).spec E β π n s _ _ u u' u'').mono (fun _ _ => id) ?_
      omega
    have tag (e : isTag x) : Cost.Ex E δ (boxPort β φ) (tuple [wa, wx, ws]) (Sim.before a x s) (fun s' w => state β n s' w ∧ Kin s s')
        (retag_made k).code (retagFee π) := by
      cases x with
      | tag i of y sums => rw [before_tag]; exact (retag_made k).spec E β π δ φ n a i of y sums s wa wx ws ha hx hs
      | _ => exact e.elim
    refine (ex_either (ev_isTag X) tag fun e₀ => ex_either T (yes e₀) fun e => by
      rw [before_other e e₀]; exact Ex.pure (r := fun s' w => state β n s' w ∧ Kin s s') (h := S.as fun _ g => ⟨g, rfl, rfl⟩)).mono (fun _ _ => id) ?_
    clear tag yes T S X A
    simp only [wd_eq, Programs.sizes, Nat.size_one, beforeFee, retagFee]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Simulator
