import MoulinHelped.Counted.Proof.Programs.SimIdeal
open Cost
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
variable (k : Kit G)

theorem isSome_made : Made 30 fun g => ∀ E (z : Held (maybe vals)), Ev E z.w (z.a.isSome = true) (sized 2) g 30 :=
  ⟨_, fun E z => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem isLast_made : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] (s : State G) (a : OnlineRun G) wa wc, lateRun β a wa →
    sideCell a.transcript (sideAt s.fast a.transcript) wc → Ev E (pair wa wc) (s.Last a) (sized 2) g (2 ^ 24 + 400 * π) :=
  ⟨_, fun E β π l s a wa wc ha hc => by
    have A : Ev E (pair wa wc) a (lateRun β) _ _ := evAt .fst ha rfl
    have H : Ev E (pair wa wc) (((a.transcript.task.signers \ G.corrupt).erase a.party).sort (· ≤ ·)) _ _ _ := inferInstance
    have M (j : Held (seat (G := G))) := call1 (f := fun o : Option MoulinMajority.Vals => o.isSome = true) (isSome_made.spec E)
      (table.get (evAt (v := pair (pair wa wc) j.w) (.comp (.comp .fst .snd) (.comp .snd .fst)) hc.2.1 rfl) (ev_snd j.ok))
    refine ((inferInstance : Ev E (pair wa wc) (∀ j ∈ ((a.transcript.task.signers \ G.corrupt).erase a.party).sort (· ≤ ·),
      ((sideAt s.fast a.transcript).2.1 j).isSome = true) _ _ _).test (forall_congr' fun j => imp_congr (mem_sort _) mem_marks.symm)).le ?_
    simp only [Programs.sizes]; omega, Sized.out.trans (by decide +kernel)⟩
def totalsLow (s : State G) (a : OnlineRun G) : OutputShares := trim (secretOf a.transcript.task.parties a.transcript.task.f (s.sharesOf a.own.1)) + s.fast.extra a.own.1
theorem totalsAt_made : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] n (s : State G) (a : OnlineRun G) ws wa,
    state β n s ws → lateRun β a wa → Ev E (pair ws wa) (totalsLow s a) keep c (126 * 2 ^ 38 + (2 ^ 14 + 2 ^ 9) * π) :=
  ⟨_, fun E β π _ n s a ws wa hs ha => by
    have S : Ev E (pair ws wa) s _ _ _ := evAt .fst hs rfl
    have A : Ev E (pair ws wa) a _ _ _ := ev_snd ha
    have N : Ev E (pair ws wa) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
    refine (call2 (f := (· + ·)) (addK.spec E) (use2 (ev_pair S N) (ev_pair (x := a.transcript.task.parties) inferInstance
      (inferInstance : Ev E _ a.transcript.task.f (upto 63) _ _)) (e := trim (secretOf a.transcript.task.parties a.transcript.task.f (s.sharesOf a.own.1))) fun u w p p' =>
        (trimTotal_made _ _).spec G k E β π u _ ⟨_, w, p'⟩ _ fun j _ => (heldAt_made k).spec E β π n s _ j u p)
      (table.get (inferInstance : Ev E (pair ws wa) s.fast.extra _ _ _) N)).le ?_
    omega, Sized.out.trans (by decide +kernel)⟩
theorem padLast_made : Made (2 ^ 21 + 2 ^ 17) fun g => ∀ E β π [Lends E G k β π] δ φ n (s : State G) a (f : Outgoing G OutputShares) p i x ws wa wg wx wc wf wz,
    state β n s ws → lateRun β a wa → gated f.holds f.shown wg → vals x wx → sideCell a.transcript (sideAt s.fast a.transcript) wc →
    going β (shortKind β G) a.transcript a.party i (.send f p) wf → step f.step wz → a.transcript.task.cap.1 = 1 → f.holds (s.last a) → s.Last a →
    Cost.Ex E δ (boxPort β φ) (tuple [ws, wa, wg, wx, wc, wf, wz]) (Sim.pad a f x s) (padded β n s) g
           (1670 * 2 ^ 38 + 218450 * π + 32 * φ.move) :=
  ⟨_, fun E β π l δ φ n s a f p i x ws wa wg wx wc wf wz hs ha hg hx hc hf hz e₀ e₁ e₂ => by
    obtain ⟨S', key, K, e⟩ : ∃ S key K, a.transcript.task = .batch S key K := by cases h : a.transcript.task <;> simp_all [Task.cap]
    have at' {α} {r : Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ws, wa, wg, wx, wc, wf, wz]))) := evAt (E := E) (placeCode j) p (run_place j _)
    have C (t : Held keep) := Ex.next (k := closing s a f x t.a) (exUse2 (p := summedTries (sceneAt a key 0 t.a) f.step) (use3 (at' 1 ha).inRound (evAt (r := upto 128) (x := 0) (.num 0) ⟨rfl, by decide⟩ rfl)
      (ev_snd t.ok) fun _ _ _ => (sceneAt_made k).spec E β π a S' key K 0 _ _ _ _ e) (at' 6 hz).inRound fun u w p p' =>
        summedTries_made.spec E β φ δ ⟨_, u, p⟩ ⟨_, w, p'⟩) fun y =>
      (closing_made k).spec E β π δ φ n s a f p i x t.a y.a _ _ _ _ _ _ _ _ _ hs ha hg hx hc hf hz t.ok y.ok
    have := l.large
    have q : Close (s.secrets a) (totalsLow s a) := (close_trim _).add _
    rw [pad_last e e₁ e₂, q.tries, closing_close ha hf q]
    refine (Ex.once (fun t => summedTries (sceneAt a key 0 t) f.step >>= closing s a f x t)
      (use2 (at' 0 hs) (at' 1 ha) ((totalsAt_made k).spec E β π n s a)) C).mono (fun _ _ => id) ?_
    clear C at'
    simp only [Nat.size_zero]; omega, Sized.out.trans (by decide +kernel)⟩
theorem padEarly_made : Made (2 ^ 14) fun g => ∀ E β π [Lends E G k β π] δ φ n (s : State G) a (f : Outgoing G OutputShares) x ws wa wg wx wc wf wz,
    state β n s ws → lateRun β a wa → gated f.holds f.shown wg → vals x wx → sideCell a.transcript (sideAt s.fast a.transcript) wc →
    a.transcript.task.cap.1 = 1 → f.holds (s.last a) → ¬ s.Last a →
    Cost.Ex E δ (boxPort β φ) (tuple [ws, wa, wg, wx, wc, wf, wz]) (Sim.pad a f x s) (padded β n s) g (84 * 2 ^ 38 + 176 * π) :=
  ⟨_, fun E β π l δ φ n s a f x ws wa wg wx wc wf wz hs ha hg hx hc e₀ e₁ e₂ => by
    have at' {α} {r : Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ws, wa, wg, wx, wc, wf, wz]))) {u} :=
      (evAt (E := E) (placeCode j) p (run_place j _)).inRound (s := u)
    rw [pad_early e₀ e₁ e₂]
    refine (ex_noise.mapThrough' fun U => ((at' 0 hs).two ((at' 1 ha).two ((at' (r := fun _ => gated f.holds f.shown) (x := ()) 2 hg).two ((at' 3 hx).two
      (ev_three (at' 4 hc) (ev_snd (x := nth U.a) (r := vals) U.ok) ((at' 4 hc).comp (e' := s.fast.notes.lookup a.transcript)
        fun u p => evAt (.comp .snd .snd) p.2.2 rfl)))))).comp (by
          rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, _, rfl, p₄, p₅, p₆⟩
          exact ((markedAs_made k).spec E β π n s a f x _ _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₅ p₄ p₆ fun _ _ => rfl).as fun _ q => ⟨q, rfl, rfl⟩)).mono
      (fun _ _ => id) ?_
    omega, Sized.out.trans (by decide +kernel)⟩
def padFee (π f : ℕ) : ℕ := 1841 * 2 ^ 38 + 219350 * π + 32 * f
theorem padHook_made : Made (2 ^ 21 + 2 ^ 20) fun c => ∀ E β π [Lends E G k β π] δ φ,
    Padded β E δ (boxPort β φ) (Sim.pad (G := G)) c (padFee π φ.move) := by
  apply Exists.intro; refine ⟨fun E β π l δ φ n _ a f p i x s wa wf wx ws ha hf hx hs => ?_, ?_⟩
  · have A : Ev E (tuple [wa, wf, wx, ws]) a (lateRun β) _ _ := evAt (placeCode 0) ha (run_place 0 _)
    have T : Ev E (tuple [wa, wf, wx, ws]) (a.transcript.task.cap.1 = 1) _ _ _ := inferInstance
    have at' {α} {r : Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [wa, wf, wx, ws]))) := evAt (E := E) (placeCode j) p (run_place j _)
    have S := at' 3 hs
    have quiet {v c m} (h : Ev E v s (state β n) c m) : Cost.Ex E δ (boxPort β φ) v (pure (0, s)) (padded β n s) _ _ :=
      Ex.pure (h := (ev_pair (Ev.blank (r := vals)) h).as fun _ q => ⟨q, rfl, rfl⟩)
    have F := use3 A (at' 1 hf) (Ev.blank (x := (0 : OutputShares)) (r := keep)) fun _ _ _ => (shortSent_made k).spec E β π a f p i _ _ _ _
    have C := ev_sideAt (inferInstance : Ev E (tuple [wa, wf, wx, ws]) s.fast _ _ _) (inferInstance : Ev E _ a.transcript _ _ _)
    have go (e₀ : a.transcript.task.cap.1 = 1) (e₁ : f.holds (s.last a)) (u) (q : sent a.transcript.task 0 f u) :=
      have Y := ev_snd (E := E) (v := tuple [wa, wf, wx, ws]) q
      Ex.from (δ := δ) (J := boxPort β φ) (p := Sim.pad a f x s) (r' := padded β n s) (S.inRound.two (A.inRound.two ((ev_sentGate Y).two
        ((at' 2 hx).inRound.two (ev_three C.inRound (at' 1 hf).inRound (inferInstance : Ev E _ f.step step _ _)))))) (by
          rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, _, rfl, p₄, p₅, p₆⟩
          exact ex_either (use2 (evAt (placeCode 1) p₁ (run_place 1 _)) (evAt (placeCode 4) p₄ (run_place 4 _)) ((isLast_made k).spec E β π s a))
            ((padLast_made k).spec E β π δ φ n s a f p i x _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ p₆ e₀ e₁)
            ((padEarly_made k).spec E β π δ φ n s a f x _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ e₀ e₁))
    have test (e₀ : a.transcript.task.cap.1 = 1) (u : Held fun (_ : Unit) => sent a.transcript.task 0 f) := ex_either (use2 (ev_sentGate (ev_snd u.ok))
      (use2 S A ((lastMark_made k).spec E β π n s a)).inRound fun _ _ => gateHolds_made.spec E _ _ _ _ _) (go e₀ · u.w u.ok)
      fun e => pad_not e ▸ quiet S.inRound
    have := l.large
    refine (ex_either T (fun e => Ex.once (x := ()) (fun _ => Sim.pad a f x s) (F.as fun _ => id) (test e)) fun e => pad_other e ▸ quiet S).mono
      (fun _ _ => id) ?_
    clear test go C F quiet T S A at'
    simp only [wd_eq, Programs.sizes, padFee, keyBits]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Simulator
