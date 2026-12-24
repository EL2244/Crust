import MoulinHelped.Counted.Proof.Programs.AlgTag
import MoulinHelped.Counted.Proof.Programs.GameLists
import MoulinHelped.Counted.Proof.Programs.SimForms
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

theorem ev_zAt {k β π} [Lends E G k β π] {ρ x : ℕ} (h : Ev E v ρ (sized 257) c m) (h' : Ev E v x (upto 128) c' m') :
    Ev E v (zAt G ρ x) twin (.comp zAt_made.code (.pair c c')) (m + m' + 1 + (2 ^ 30 + 2 ^ 10 * π) + 1) :=
  call2 (f := zAt G) (zAt_made.spec G k E β π) h h'
theorem ex_either {Q : Type} {R : Q → Type} {δ} {J : Port Q R} {P : Prop} {p : Prog Q R α} {r : Cost.Rep α} {c'' n'} (h : Ev E v P (sized b) c m)
    (h' : P → Cost.Ex E δ J v p r c' n) (h'' : ¬ P → Cost.Ex E δ J v p r c'' n') : Cost.Ex E δ J v p r (.ite c c' c'') (m + max n n' + 1) :=
  ⟨Sim.test h (fun _ _ e => (h' e).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; simp only; omega⟩)
    fun _ _ e => (h'' e).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; simp only; omega⟩⟩
theorem ev_under {o : OutputShares} (x : Output) (j : ℕ) [e : InUse x] (h : Ev E v o keep c m) (q : code x = num j := by rfl) (q' : j < 16 := by decide) :
    Ev E v (o x) vals (ap .get c (.num j)) (m + 17) :=
  (h.op .get (k := 10) (⟨_, _, rfl, rfl, size_le_of_lt (d := 4) q'⟩ : Ev E v () (fun _ w => w = num j) (.num j) 5) fun _ _ p p' =>
    ⟨p' ▸ q ▸ p.2 x e, p' ▸ Nat.mul_le_mul_left 2 (size_le_of_lt (d := 4) q')⟩).le (by omega)
theorem ev_key {x y : ℕ} (h : Ev E v x cnt c m) (h' : Ev E v y (upto 5) c' m') : Ev E v (x, y) (sized 310) (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨u, w, e, p, p'⟩ => by
    have := p.2; have := size_le_of_lt (d := 3) (p'.2.trans_lt (by decide))
    rw [e, p'.1]; exact ⟨by rw [p.1]; rfl, by simp only [Val.size, code] at *; omega⟩
theorem lookup_ne {κ γ : Type} {_ : BEq κ} [LawfulBEq κ] {l : List (κ × γ)} {y z : κ} {u : γ} (e : z ≠ y) : ((y, u) :: l).lookup z = l.lookup z := by
  simp [List.lookup_cons, beq_false_of_ne e]
theorem beside_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E β n (s : State G) x ws wx, state β n s ws → sideHeld β s.runs x wx →
    Ev E (pair ws wx) { s with fast := x } (state β n) c (2 ^ 7) :=
  ⟨_, fun E β n s x ws wx h h' => by
    have S : Ev E (pair ws wx) s _ _ _ := evAt .fst h rfl
    exact (ev_state (s := { s with fast := x }) h.1.1 h.1.2 (inferInstance : Ev E _ s.runs _ _ _) (inferInstance : Ev E _ s.tags _ _ _)
      (inferInstance : Ev E _ s.stored _ _ _) (inferInstance : Ev E _ s.reports _ _ _) (inferInstance : Ev E _ s.sessions _ _ _)
      (inferInstance : Ev E _ s.attemptsSpent _ _ _) (ev_snd h')).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem drawnOn_made (G : Setup) : Made (2 ^ 9) fun c => ∀ E β n (s : State G) no k of base y ws wn wk wo wb wy, state β n s ws → cnt no wn →
    upto 5 k wk → cnt of wo → vals base wb → vals y wy → Ev E (tuple [ws, wn, wk, wo, wb, wy])
      { s with fast.drawn := drawnOn s no k of base y } (state β n) c (2 ^ 11) :=
  ⟨_, fun E β n s no k of base y ws wn wk wo wb wy hs hn hk ho hb hy => by
    have at' {α} {r : Cost.Rep α} {x : α} (i : ℕ) (p : r x (place i (tuple [ws, wn, wk, wo, wb, wy]))) := evAt (E := E) (placeCode i) p (run_place i _)
    have S := at' 0 hs; have K := at' 2 hk
    have X : Ev E (tuple [ws, wn, wk, wo, wb, wy]) s.fast _ _ _ := inferInstance
    have D := ev_sideDrawn (h := X)
    have D₁ := (inferInstance : Ev E (tuple [ws, wn, wk, wo, wb, wy]) (k < 5) _ _ _).branch (p := k < 5) (r := table (maybe vals))
      (e := fun z : ℕ × ℕ => ((if k < 5 then [] else [((of, 0), base)]) ++ s.fast.drawn).lookup z) (fun _ => test_zero)
      (fun e => by simp only [if_pos e]; exact D) fun e => by
        simp only [if_neg e]
        exact table.put D (ev_key (at' 3 ho) (evAt (r := upto 5) (x := 0) (.num 0) ⟨rfl, by decide⟩ rfl)) (at' 4 hb).some (by simp)
          fun z q => lookup_ne q
    have D₂ := table.put (f' := fun z : ℕ × ℕ => (drawnOn s no k of base y).lookup z) D₁ (ev_key (at' 1 hn) K) (at' 5 hy).some
      (by simp [drawnOn]) fun z q => lookup_ne q
    refine (use2 S (ev_sideHeld (x := { s.fast with drawn := drawnOn s no k of base y }) (inferInstance : Ev E _ s.fast.waits _ _ _)
      (inferInstance : Ev E _ (sideAt s.fast) _ _ _) D₂ (inferInstance : Ev E _ s.fast.extra _ _ _)) ((beside_made G).spec E β n s _)).le ?_
    simp only [wd_eq, Programs.sizes, Nat.size_zero, show Nat.size 5 = 3 from rfl]; omega, Sized.out.trans (by decide +kernel)⟩
variable (k : Kit G)
theorem ev_testers {β π} [Lends E G k β π] {t : Task G} (h : Ev E v t task c m) : Ev E v t.testers seatSet
    (.ite (.ite (.comp (new_made G).code c) (.num 0) (.num 1)) (.comp (old_made G).code c) (.comp (new_made G).code c)) (2 * m + 2 ^ 13 + 2 * π) :=
  ((inferInstance : Ev E v (t.receivers = ∅) _ _ _).branch (p := t.receivers = ∅) (fun _ => test_zero)
    (fun e => (inferInstance : Ev E v t.parties seatSet _ _).as fun _ p => by rwa [Task.testers, if_pos e])
    fun e => (inferInstance : Ev E v t.receivers seatSet _ _).as fun _ p => by rwa [Task.testers, if_neg e]).le (by omega)
theorem card_testers [Fair G] {t : Task G} (h : t.Ok) : #t.testers ≤ 128 := by
  unfold Task.testers; split_ifs; exacts [card_old h, card_new t]
theorem smulV : Made 400 fun g => ∀ E (z : Held (Cost.both twin vals)), Ev E z.w (z.a.1 • z.a.2) vals g (9 * 2 ^ 32) :=
  ⟨_, fun E z => (ev_into (r := vals)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem retagged_made : Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] n (s : State G) (a : OnlineRun G) i of base y ws wa wi wo wb wy,
    state β n s ws → lateRun β a wa → upto 5 i wi → cnt of wo → vals base wb → vals y wy → Ev E (tuple [ws, wa, wi, wo, wb, wy])
      (retagged s a i of base y) (fun s' w => state β n s' w ∧ Kin s s') c (23 * 2 ^ 38 + (2 ^ 17 + 2 ^ 9) * π) :=
  ⟨_, fun E β π _ n s a i of base y ws wa wi wo wb wy hs ha hi ho hb hy => by
    have at' {α} {r : Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ws, wa, wi, wo, wb, wy]))) := evAt (E := E) (placeCode j) p (run_place j _)
    have A := at' 1 ha
    have T : Ev E (tuple [ws, wa, wi, wo, wb, wy]) a.transcript.task task _ _ := inferInstance
    have N : Ev E (tuple [ws, wa, wi, wo, wb, wy]) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
    have H : Ev E (tuple [ws, wa, wi, wo, wb, wy]) (G.committee a.party) _ _ _ := inferInstance
    have S := ev_testers k T
    have C := evCells (f := fun j => vanishing (G.committee a.party) j • y) (r := vals) (S.as fun _ p => seatSet_sort p (card_testers T.ok)) fun j _ =>
      have J := ev_snd (E := E) (v := tuple [ws, wa, wi, wo, wb, wy]) j.ok
      call2 (f := (· • ·)) (smulV.spec E) (ev_zAt H.inRound (inferInstance : Ev E _ (G.point j.a) (upto 128) _ _)) (at' 5 hy).inRound
    have R := use2 ((at' 0 hs).two N) (S.two C) (e := retested s a.own.1 a.transcript.task.testers fun j => vanishing (G.committee a.party) j • y)
      (s := fun s' w => state β n s' w ∧ Kin s s') (by
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩
        exact (retest_made G).spec E β n s _ _ _ _ _ _ _ p₀ p₁ p₂ fun j e => p₃.1 j ((mem_sort _).2 e))
    refine ((ev_six R N (at' 2 hi) (at' 3 ho) (at' 4 hb) (at' 5 hy) (x := ()) (s := fun _ w => Ev E w (retagged s a i of base y)
      (fun s' w => state β n s' w ∧ Kin s s') (drawnOn_made G).code (2 ^ 11)) fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
        ((drawnOn_made G).spec E β n _ _ _ _ _ _ _ _ _ _ _ _ p₀.1 p₁ p₂ p₃ p₄ p₅).as fun _ q => ⟨q, p₀.2⟩).comp fun _ => id).le ?_
    simp only [Programs.sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem heldAt_made : Made (2 ^ 17 + 2 ^ 6) fun c => ∀ E β π [Lends E G k β π] n (s : State G) (no : ℕ) (j : Party G) u,
    Cost.both (state β n) cnt (s, no) u → Ev E (pair u (code j)) (s.sharesOf no j) keep c (46 * 2 ^ 33 + 2 ^ 14 + π) :=
  ⟨_, fun E β π _ n s no j u p => (evAfter (k := 11) (c' := three (.comp .fst .fst) .snd (.comp .snd .fst))
    ((ownAt_made k).spec E β π n s j no _ _ p.1 p.2) rfl).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem testTotals_made : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] n (s : State G) (a : OnlineRun G) ws wa,
    state β n s ws → lateRun β a wa → Ev E (pair ws wa) (testTotals s a) keep c (1213 * 2 ^ 38 + (2 ^ 14 + 2 ^ 9) * π) :=
  ⟨_, fun E β π _ n s a ws wa hs ha => by
    have A : Ev E (pair ws wa) a _ _ _ := ev_snd ha
    have N : Ev E (pair ws wa) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
    refine (ev_total (ev_pair (evAt .fst hs rfl) N) (ev_pair (ev_testers k (inferInstance : Ev E (pair ws wa) a.transcript.task task _ _))
      (inferInstance : Ev E _ (G.f (G.committee a.party)) (upto 63) _ _)) fun u p j _ => (heldAt_made k).spec E β π n s _ j u p).le ?_
    omega, Sized.out.trans (by decide +kernel)⟩
theorem cutBase_made : Made 400 fun g => ∀ E (z : Held vals), Ev E z.w (cut (2944, 1280) z.a) vals g (2 ^ 21) :=
  ⟨_, fun E z => (ev_into (r := vals)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem stays_made : Made 100 fun g => ∀ E (z : Held (Cost.both (upto 5) (maybe vals))), Ev E z.w (z.a.1 = 2 ∨ z.a.2.isSome = true) (sized 2) g 100 :=
  ⟨_, fun E z => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def retagFee (π : ℕ) : ℕ := 1237 * 2 ^ 38 + (2 ^ 17 + 2 ^ 14 + 2 ^ 11) * π
theorem retagAt_made : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] n (s : State G) (a : OnlineRun G) i of sums tot X U ws wa wi wo wt wX wc wU,
    state β n s ws → lateRun β a wa → upto 5 i wi → cnt of wo → keep tot wt → vals X wX → vals (cut (16, 32) sums) wc → table twin U wU →
    Ev E (pair (tuple [ws, wa, wi, wo, wt, wX, wc]) wU) (retagAt s a i of sums tot X U) (fun s' w => state β n s' w ∧ Kin s s') c
      (23 * 2 ^ 38 + 2 ^ 36 + (2 ^ 17 + 2 ^ 10) * π) :=
  ⟨_, fun E β π _ n s a i of sums tot X U ws wa wi wo wt wX wc wU hs ha hi ho ht hX hc hU => by
    have at' {α} {r : Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ws, wa, wi, wo, wt, wX, wc]))) :=
      (evAt (E := E) (placeCode j) p (run_place j _)).inRound (s := wU)
    have S := at' 0 hs; have A := at' 1 ha; have T := at' 4 ht; have Y := at' 5 hX
    have B := Ev.caseOption (·.getD (cut (2944, 1280) X)) (table.get (ev_sideDrawn (h := (inferInstance : Ev E _ s.fast _ _ _)))
      (ev_key (at' 3 ho) (evAt (r := upto 5) (x := 0) (.num 0) ⟨rfl, by decide⟩ rfl))) (call1 (f := cut (2944, 1280)) (cutBase_made.spec E) Y)
      fun z => ev_snd z.ok
    have H : Ev E (pair (tuple [ws, wa, wi, wo, wt, wX, wc]) wU) (¬ a.transcript.task.receivers = ∅) _ _ _ := inferInstance
    have M := ev_under .tagTest 7 T
    have K (u) (p : vals (baseOf s of X) u) := (ev_six S.inRound A.inRound (at' 2 hi).inRound (at' 3 ho).inRound (ev_snd p)
      (call1 (f := gained) (gained_made.spec E) (ev_pair (ev_pair (at' 2 hi).inRound H.inRound) (ev_pair (ev_pair (ev_pair Y.inRound (ev_snd p))
        (ev_pair (ev_cells M.inRound) (ev_cells (at' 6 hc).inRound))) (ev_snd hU).inRound))) (x := ())
      (s := fun _ w => Ev E w (retagAt s a i of sums tot X U) (fun s' w => state β n s' w ∧ Kin s s') (retagged_made k).code _)
      fun _ _ _ _ _ _ => (retagged_made k).spec E β π n s a i of _ _ _ _ _ _ _ _).comp fun _ => id
    refine (B.keep K).le ?_
    simp only [wd_eq, Programs.sizes, Nat.size_zero]; omega, Sized.out.trans (by decide +kernel)⟩
theorem retag_made : Made (2 ^ 19) fun c => ∀ E β π [Lends E G k β π] δ φ n (a : OnlineRun G) i of x sums s wa wx ws,
    lateRun β a wa → step (.tag i of x sums) wx → state β n s ws → Cost.Ex E δ (boxPort β φ) (tuple [wa, wx, ws]) (viaIdeal (s.retag a i of x sums))
      (fun s' w => state β n s' w ∧ Kin s s') c (retagFee π) := by
  have U := column_made 128 (by decide)
  apply Exists.intro; refine ⟨fun E β π l δ φ n a i of x sums s wa wx ws ha hx hs => ?_, ?_⟩
  · obtain ⟨-, hand, r, wo, wr, wc, rfl, hi, ho, rfl, hr, hc⟩ := hx
    let V := tuple [wa, tuple [num 6, num i, wo, code hand, wr, wc], ws]
    have A : Ev E V a (lateRun β) _ _ := evAt (placeCode 0) ha (run_place 0 _)
    have S : Ev E V s (state β n) _ _ := evAt (placeCode 2) hs (run_place 2 _)
    have at' {α} {r : Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [num 6, num i, wo, code hand, wr, wc]))) : Ev E V x r _ _ :=
      (evAt (E := E) (v := V) (r := same _) (x := ()) (placeCode 1) rfl (run_place 1 _)).place j fun _ q => q ▸ p
    have I := at' (r := upto 5) (x := i) 1 ⟨rfl, hi.2⟩
    have N : Ev E V a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
    have D := table.get (ev_sideDrawn (h := (inferInstance : Ev E V s.fast _ _ _))) (ev_key N I)
    have T := call2 (f := fun i (o : Option Vals) => i = 2 ∨ o.isSome = true) (stays_made.spec E) I D
    have P := (use2 S A ((testTotals_made k).spec E β π n s a)).keep fun u p => S.inRound.two (A.inRound.two (I.inRound.two ((at' 2 ho).inRound.two
      ((ev_snd p).two (((call1 (f := fun z : Bool × Vals × OutputShares => recordOn z.1 z.2.1 z.2.2) (recordOn_made.spec E) (ev_pair
        (at' (r := sized 2) (x := hand) 3 ⟨rfl, Small.out hand⟩).inRound (ev_pair (ev_cells (at' 4 hr).inRound) (ev_snd p)))).as
          (r' := vals) fun _ q => q.le (by decide)).two ((at' 5 hc).inRound.two evEnd))))))
    have yes := Ex.from (δ := δ) (J := boxPort β φ) (r' := fun s' w => state β n s' w ∧ Kin s s') P
      (p := retagAt s a i of sums (testTotals s a) (recordOn hand r (testTotals s a)) <$> sample (unif (Fin 128 → Twin))) (by
        rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, _, _, rfl, p₅, _, _, rfl, p₆, rfl⟩
        exact (U.spec E _ _ δ _ _).mapThrough' fun y => (retagAt_made k).spec E β π n s a i of sums _ _ y.a _ _ _ _ _ _ _ y.w p₀ p₁ p₂ p₃ p₄ p₅ p₆
          fun j => (y.ok.1 j).1)
    rw [retag_eq]
    refine (ex_either T (fun e => by
      rw [if_pos e]; exact Ex.pure (r := fun s' w => state β n s' w ∧ Kin s s') (h := S.as fun _ g => ⟨g, rfl, rfl⟩))
      fun e => by rw [if_neg e]; exact yes).mono (fun _ _ => id) ?_
    clear yes P T D N I at' S A
    unfold retagFee; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Simulator
