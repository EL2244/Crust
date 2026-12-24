import Cost.Proof.Nilas.Host
/-! # Nilas on the machine: the answer to each move -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (ev_up ev_sf ev_ff ev_both ev_at ev_fst)
variable {Q α : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' : Code} {b k m m' n g L U : ℕ} {σ : ℕ → ℕ}

theorem step_after {p : Prog Q R α} {r : Rep α} {u : Val} {j j' : ℕ} (h : Ex E 0 J u p r c (stepFee g j')) (e : run E c' v = pure (u, k))
    (hj : j' < j) (hk : k ≤ 100 := by decide) : Ex E 0 J v p r (.comp c c') (stepFee g j) :=
  (h.after e).mono (fun _ _ => id) (by have := toll_mono g (show j' + 2 ^ 19 ≤ j + 2 ^ 19 by omega); unfold stepFee; omega)
def playFee (g : ℕ) (σ : ℕ → ℕ) (j : ℕ) : ℕ := liftFee g j + 2 ^ 12 * j + 2 ^ 32 + σ (j + 2 ^ 16) + 2 * toll g (j + 2 ^ 19)
theorem lift_le (g : ℕ) (σ : ℕ → ℕ) (j : ℕ) : liftFee g j + 2 ^ 12 * j + 2 ^ 32 + σ (j + 2 ^ 16) + 2 * toll g (j + 2 ^ 19) ≤ playFee g σ j := le_rfl
theorem play_le (g : ℕ) (σ : ℕ → ℕ) (j : ℕ) : playFee g σ j + 200 ≤ hostFee g σ j := by unfold playFee liftFee hostFee; omega
theorem seat_iff {C : Committee α} {T i : ℕ} {x : α} : ((C.t = T ∧ 2 ≤ C.t ∧ C.t ≤ C.n ∧ C.last < 2 ^ 64 ∧ C.n ≤ 128) ∧ C.keys.length = C.n ∧
    ¬ i = 0 ∧ C.keys[i - 1]? = some x) ↔ C.Ok ∧ C.t = T ∧ C.key i = some x := by
  unfold Committee.Ok Committee.key; generalize 2 ^ 64 = N
  by_cases u : i = 0 <;> simp only [u, if_true, if_false, reduceCtorEq] <;> tauto
/-- The tests on a committee. On (committee, (place, key)). -/
theorem seat_made (P : Params) [Ok P] : Made 800 fun c => ∀ E L (C : Committee (stock L).PK) (i : ℕ) (x : (stock L).PK) j, (code C).size ≤ j → (code i).size ≤ j →
    Ev E (pair (code C) (pair (code i) (code x))) (C.Ok ∧ C.t = P.T ∧ C.key i = some x) (sized 2) c (2 ^ 20 + 1100 * j) := by
  apply Exists.intro
  refine ⟨fun E L C i x j hC hi => ?_, ?_⟩
  · have e : (code C).size = (code C.t).size + ((code C.n).size + ((code C.last).size + (code C.keys).size + 1) + 1) + 1 := rfl
    let v := pair (code C) (pair (code i) (code x))
    have a1 : Ev E v C.t (sized j) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, by change (code C.t).size ≤ _; omega⟩, le_rfl⟩
    have a2 : Ev E v C.n (sized j) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, ⟨rfl, by change (code C.n).size ≤ _; omega⟩, le_rfl⟩
    have a3 : Ev E v C.last (sized j) (.comp .fst (.comp .snd (.comp .snd .fst))) 7 := ⟨_, _, rfl, ⟨rfl, by change (code C.last).size ≤ _; omega⟩, le_rfl⟩
    have a4 : Ev E v C.keys asCode (.comp .snd (.comp .snd (.comp .snd .fst))) 7 := ⟨_, _, rfl, rfl, le_rfl⟩
    have a5 : Ev E v i (sized j) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨rfl, hi⟩, le_rfl⟩
    have a6 : Var v x (sized 262144) (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, ⟨rfl, size_instance x⟩, le_rfl⟩⟩
    have a7 := ev_T (E := E) (v := v) P
    have t1 := (Ev.want (E := E) (v := v) (e := C.t = P.T ∧ 2 ≤ C.t ∧ C.t ≤ C.n ∧ C.last < 2 ^ 64 ∧ C.n ≤ 128) (r := sized 2)).le (n := 1000 + 10 * j)
      (by norm_num [wd_eq, size_log]; omega)
    have t2 := t1.andThen fun h => (ev_length (as_many a4) (a2.tight (size_nat (k := 8) (by omega))) h.2.2.2.2).andThen fun h' => by
      have := as_bound (b := 262144) a4 (h'.le.trans h.2.2.2.2) fun y _ => size_instance y
      exact (Ev.want (e := ¬ i = 0 ∧ C.keys[i - 1]? = some x) (r := sized 2)).le (n := 600000 + 1000 * j)
        (by norm_num only; simp -implicitDefEqProofs only [← Nat.add_max_add_left, ← Nat.add_max_add_right, Nat.max_le]; omega)
    exact (t2.test seat_iff).le (by norm_num; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (P : Params) [Ok P]
/-- What the host leaves: the code of what the adversary sees, and the state. -/
abbrev leaves (U : ℕ) (x : Move P (stock L)) : Rep (x.Reply × State P (stock L)) := fun y z => sized (replyBits U x) (seen x y.1) z.fst ∧ state U y.2 z.snd
/-- The code plays the host on the moves `x`. -/
def Plays (U : ℕ) (c : Code) {L : ℕ} (x : Move P (stock L)) : Prop := ∀ g σ, Monotone σ → ∀ a (s : State P (stock L)) u w, world a u → state U s w →
  Ex lib 0 (fullPort P.b L g σ) (pair (code x) (pair u w)) ((capped U a x s).via onFull) (leaves P U x) c
    (playFee g σ (code x).size + if isCorrupt x then U * ((P.cap + 1) * 2 ^ 12) else 0)
omit [Ok P] in
theorem wide_reply [Data α] {y : Move P (stock L)} {x : α} (h : sized b x w) (hb : b ≤ 2 ^ 19 := by decide) : sized (replyBits U y) x w :=
  sized_le (hb.trans (Nat.le_add_right ..)) h
abbrev atRun : Code := .comp .fst (.comp .snd .fst)
abbrev atState : Code := .comp .snd .snd
variable (hU : U < 2 ^ 64)
include hU
theorem open_move : Made 10400 fun c => ∀ L ℓ S ds salt sum terms, Plays P U c (L := L) (.open ℓ S ds salt sum terms) :=
  ⟨_, fun L ℓ S ds salt sum terms g σ hσ a s u w q p => by
    have e : (code (.open ℓ S ds salt sum terms : Move P (stock L))).size = Nat.size 2 + 1 + ((code ℓ).size + (code (S, ds, salt, sum, terms)).size + 1) + 1 := rfl
    exact (ex_onRun (j := (code (.open ℓ S ds salt sum terms : Move P (stock L))).size) (cl := atRun) (cs := atState) hU ⟨_, _, rfl, ⟨rfl, by change (code ℓ).size ≤ _; omega⟩, by decide⟩ ⟨_, _, rfl, p, by decide⟩ (by decide)
      fun r z t => step_after ((open_made P).spec L _ r S ds salt sum terms z t) (c' := .pair (.comp .snd (.comp .snd (.comp .fst .fst))) .snd) rfl
        (by omega)).mono (fun _ _ t => ⟨wide_reply P t.1, t.2⟩) (le_trans (by omega) ((lift_le g σ _).trans (Nat.le_add_right ..))),
    Sized.out.trans (by decide +kernel)⟩
theorem answer_move : Made 40400 fun c => ∀ L ℓ n ops, Plays P U c (L := L) (.answer ℓ n ops) :=
  ⟨_, fun L ℓ n ops g σ hσ a s u w q p => by
    have e : (code (.answer ℓ n ops : Move P (stock L))).size = Nat.size 6 + 1 + ((code ℓ).size + (code (n, ops)).size + 1) + 1 := rfl
    exact (ex_onRun (j := (code (.answer ℓ n ops : Move P (stock L))).size) (cl := atRun) (cs := atState) hU ⟨_, _, rfl, ⟨rfl, by change (code ℓ).size ≤ _; omega⟩, by decide⟩ ⟨_, _, rfl, p, by decide⟩ (by decide)
      fun r z t => step_after ((answer_made P).spec L _ a r n ops u z q t)
        (c' := .pair (.comp .snd (.comp .snd (.comp .fst .fst))) (.pair (.comp .fst (.comp .snd .fst)) .snd)) rfl
        (by omega)).mono (fun _ _ t => ⟨wide_reply P t.1, t.2⟩) (le_trans (by omega) ((lift_le g σ _).trans (Nat.le_add_right ..))),
    Sized.out.trans (by decide +kernel)⟩
theorem reveal_move : Made 20400 fun c => ∀ L ℓ n salt ds sum ctx M, Plays P U c (L := L) (.reveal ℓ n salt ds sum ctx M) :=
  ⟨_, fun L ℓ n salt ds sum ctx M g σ hσ a s u w q p => by
    have e : (code (.reveal ℓ n salt ds sum ctx M : Move P (stock L))).size = Nat.size 5 + 1 + ((code ℓ).size + (code (n, salt, ds, sum, ctx, M)).size + 1) + 1 := rfl
    let v := pair (code (.reveal ℓ n salt ds sum ctx M : Move P (stock L))) (pair u w)
    have hl : Ev lib v ℓ (sized (code (.reveal ℓ n salt ds sum ctx M : Move P (stock L))).size) atRun 20 :=
      ⟨_, _, rfl, ⟨rfl, by change (code ℓ).size ≤ _; omega⟩, by decide⟩
    have hs : Ev lib v s (state U) atState 20 := ⟨_, _, rfl, p, by decide⟩
    obtain ⟨F, hF, e'⟩ : ∃ F : Except Abort Seed × State P (stock L) → State P (stock L), (∀ x w, state U x.2 w → state U (F x) w) ∧
        capped U a (.reveal ℓ n salt ds sum ctx M) s = onRun P (stock L) ℓ s (reveal P a n salt ds sum ctx M) >>= fun x => pure (x.1, F x) := by
      refine ⟨_, fun x w h => ?_, rfl⟩
      split <;> exact h
    rw [e']
    exact (via_then (ex_onRun hU hl hs (by decide) fun r z t => step_after ((reveal_made P).spec L _ a r n salt ds sum ctx M u z q t)
        (c' := .pair (.comp .snd (.comp .snd (.comp .fst .fst))) (.pair (.comp .fst (.comp .snd .fst)) .snd)) rfl (by omega))
      fun x => via_pure (x := (x.a.1, F x.a)) (r := leaves P U (.reveal ℓ n salt ds sum ctx M)) (c := .snd) ⟨x.w, 1, rfl, ⟨wide_reply P x.ok.1, hF _ _ x.ok.2⟩, le_rfl⟩).mono (fun _ _ => id)
      (le_trans (by omega) ((lift_le g σ _).trans (Nat.le_add_right ..))),
    Sized.out.trans (by decide +kernel)⟩
theorem commit_move : Made 40000 fun c => ∀ L ℓ, Plays P U c (L := L) (.commit ℓ) :=
  ⟨_, fun L ℓ g σ hσ a s u w q p => by
    have e : (code (.commit ℓ : Move P (stock L))).size = Nat.size 3 + 1 + (code ℓ).size + 1 := rfl
    exact (via_then (x := sample P.nonce) ((Ok.nonce (P := P)).spec _ _ _ _) fun y => via_then (x := sample (unif Seed)) (r := sized 386)
      (show Ex lib 0 _ _ (sample (unif Seed)) _ _ _ from Ex.mono inferInstance (fun _ _ => id) (show _ ≤ 5000 by decide +kernel)) fun z =>
      ex_onRun (j := (code (.commit ℓ : Move P (stock L))).size) (cl := .comp .snd (.comp .fst (.comp .fst .fst))) (cs := .comp .snd (.comp .snd (.comp .fst .fst))) hU
        ⟨_, _, rfl, ⟨rfl, by change (code ℓ).size ≤ _; omega⟩, by decide⟩ ⟨_, _, rfl, p, by decide⟩ (by decide)
        fun r x t => step_after ((commit_made P).spec L _ a r _ _ _ _ u x y.ok z.ok q t) (c' := .pair (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd .fst))
          (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) .snd)) rfl (by omega)).mono (fun _ _ t => ⟨wide_reply P t.1, t.2⟩)
      (le_trans (by omega) ((lift_le g σ _).trans (Nat.le_add_right ..))),
    Sized.out.trans (by decide +kernel)⟩
theorem finish_move : Made 12600 fun c => ∀ L ℓ ops, Plays P U c (L := L) (.finish ℓ ops) :=
  ⟨_, fun L ℓ ops g σ hσ a s u w q p => by
    have e : (code (.finish ℓ ops : Move P (stock L))).size = Nat.size 4 + 1 + ((code ℓ).size + (code ops).size + 1) + 1 := rfl
    let v := pair (code (.finish ℓ ops : Move P (stock L))) (pair u w)
    have hl : Ev lib v ℓ (sized (code (.finish ℓ ops : Move P (stock L))).size) atRun 20 := ⟨_, _, rfl, ⟨rfl, by change (code ℓ).size ≤ _; omega⟩, by decide⟩
    have hs : Ev lib v s (state U) atState 20 := ⟨_, _, rfl, p, by decide⟩
    have big : σ (2 ^ 15 + 34) ≤ σ ((code (.finish ℓ ops : Move P (stock L))).size + 2 ^ 16) := hσ (by omega)
    exact (via_then (ex_onRun hU hl hs (by decide) fun r z t => step_after ((finish_made P).spec L _ a r ops u z q t)
        (c' := .pair (.comp .snd (.comp .snd (.comp .fst .fst))) (.pair (.comp .fst (.comp .snd .fst)) .snd)) rfl (by omega)) fun x =>
      Ex.caseExcept (r' := leaves P U (.finish ℓ ops)) (fun o : Except Abort Bytes => (match o with
          | .ok m => signBy P (stock L) (s.runs ℓ |>.elim 0 (·.p)) m >>= fun y => pure (y.elim (.error .identity) .ok, x.a.2)
          | .error e => pure (.error e, x.a.2) : Full P (stock L) (Except Abort Sig × State P (stock L))).via onFull)
        (⟨_, _, rfl, Sub.out (r' := outcome (sized (2 ^ 15)) (sized (2 ^ 15))) _ _ x.ok.1, le_rfl⟩ : Ev lib (pair v x.w) x.a.1 _ (.comp .fst .snd) 3)
        (fun y => via_pure (c := .pair (.pair (.num 0) .snd) (.comp .snd (.comp .snd .fst)))
          ⟨_, 9, rfl, ⟨wide_reply P (b := 2 ^ 15 + 3) ⟨congrArg (pair (num 0)) y.ok.1, size_tag (by decide) y.ok.2⟩, x.ok.2⟩, le_rfl⟩)
        fun y => via_then (ex_sign hσ (k := (code (.finish ℓ ops : Move P (stock L))).size + 2 ^ 19)
          (Ev.caseOption (fun o : Option (Party P L) => o.elim 0 (·.p)) (r' := sized 33) (ev_at (ev_runs (ev_up (ev_up hs))) (ev_up (ev_up hl)))
            (ev_num 0 33) fun _ => inferInstance) (ev_snd y.ok) (by omega)) fun z => via_pure (ev_both
              (Ev.caseOption (fun o : Option Sig => (o.elim (.error .identity) .ok : Except Abort Sig)) (r' := sized (replyBits U (.finish ℓ ops : Move P (stock L))))
                ((ev_snd z.ok).as fun _ => Sub.out (r' := maybe (sized (2 ^ 16))) _ _)
                ((inferInstance : Ev lib _ Abort.identity _ _ _).tag 0 fun _ i => wide_reply P (b := 8) ⟨congrArg (pair (num 0)) i.1, size_tag (by decide) i.2⟩)
                fun t => (ev_snd t.ok).tag 1 fun _ i => wide_reply P (b := 2 ^ 16 + 3) ⟨congrArg (pair (num 1)) i.1, size_tag le_rfl i.2⟩)
              (⟨_, _, rfl, x.ok.2, le_rfl⟩ : Ev lib _ x.a.2 _ (.comp .snd (.comp .snd (.comp .fst .fst))) 7))).mono (fun _ _ => id)
      (le_trans (by simp only [Nat.size_one, Nat.size_zero]; omega) ((lift_le g σ _).trans (Nat.le_add_right ..))),
    Sized.out.trans (by decide +kernel)⟩
end Cost.Nilas
