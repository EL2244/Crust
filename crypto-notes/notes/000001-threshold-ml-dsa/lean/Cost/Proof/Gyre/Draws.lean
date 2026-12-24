import Cost.Proof.Gyre.Real
/-! # The programs of Gyre's reductions, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Gyre
open Classical Common Val Cost.Mldsa Cost.Ladder Gyre.Online
open Finset (univ)
open Data (code)
open scoped ENNReal
/-- The hash, the prices, and the calls that a program may make. -/
structure Ctx where (H : Bytes → Out) (g ζ : ℕ) (Q : Type) (R : Q → Type) (J : Port Q R)
def Ctx.E (X : Ctx) : Library := library X.H X.g X.ζ
def Ctx.hash (X : Ctx) (x : Bytes) : Prog X.Q X.R Out := pure (X.H x)
variable {X : Ctx} {v : Val} {c c' : Code} {m m' : ℕ}
instance : Dice X.E := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance : Flips X.E := ⟨fun _ => ⟨rfl, rfl⟩⟩
theorem price_mono (g : ℕ) {a b : ℕ} (h : a ≤ b) : price g a ≤ price g b :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right h) _)
instance {y : Bytes} {b : ℕ} [h : Ev X.E v y (sized b) c m] :
    Ex X.E 0 X.J v (X.hash y) out256 (.comp (.box 2) c) (m + (price X.g b + 1) + 1) :=
  Ex.pure (h := h.comp fun w p => ⟨code (X.H y), price X.g w.size + 1, by
    rw [p.1]; change (pure (code (X.H (decode (code y))), _) : Run (Val × ℕ)) = _; rw [show decode (code y) = y from Function.leftInverse_invFun Inj.out y]; rfl,
    ⟨rfl, (out_size _).le⟩, Nat.succ_le_succ (price_mono _ p.2)⟩)
theorem _root_.Cost.Ex.first {α : Type} {p : Prog X.Q X.R (Option α)} {r : Rep α} {n N k j : ℕ} (hn : Ev X.E v n (upto N) c' j)
    (h : Ex X.E 0 X.J v p (maybe r) c k) : Ex X.E 0 X.J v (firstSome p n) (maybe r)
      (roundsCode c' (.num 0) (.comp (.ite .id (.pair (.num 1) .id) (.pair (.num 0) (.num 0))) (.comp c .fst)) (.num 0))
      (N * (k + 12 + N.size + 23) + j + 16) := by
  have e : ∀ n, firstSome p n = rounds (fun _ : Unit => (fun e : Option α => e.elim (.inl ()) fun e => .inr (some e)) <$> p)
      (fun _ => none) n () := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [firstSome, rounds, ih, Law.map_bind]
      exact congrArg (Prog.bind p) (funext fun o => by cases o <;> rfl)
  rw [e]
  refine Ex.mono (Ex.rounds (S := any) (r' := maybe r) (a := 1) (b := 1) (last := fun _ => none) (n := k + 12) hn
    ⟨num 0, 1, rfl, trivial, le_rfl⟩ (fun z => ⟨?_⟩) fun z => ⟨num 0, 1, rfl, rfl, le_rfl⟩) (fun _ _ => id) (by omega)
  refine (h.after (c' := .fst) (v := pair v z.w) rfl).out.bind fun e y g ⟨h1, h2⟩ => ?_
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if y.1 = num 0 then _ else _) _) _)
  cases e with
  | none => rw [if_pos (show y.1 = num 0 from h1)]; exact .ret ⟨⟨rfl, trivial⟩, by simp only [Nat.size_zero]; omega⟩
  | some e =>
    rw [if_neg (fun e => by have := h1.1; rw [e] at this; simp [Val.fst] at this)]
    exact .ret ⟨⟨rfl, h1⟩, by simp only [Nat.size_one]; omega⟩
theorem ev_upto (E : Library) (v : Val) (n : ℕ) : Ev E v n (upto n) (.num n) (n.size + 1) := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩

/-! ## Draws -/
theorem wide_made : Made 500 fun c => ∀ (X : Ctx) w, Ex X.E 0 X.J w (sample (boxInt 5 (-524287) 1048575)) (ints 5 26) c 1500000 :=
  ⟨_, fun X w => Ex.mono (r := table (sized _)) (by unfold boxInt; infer_instance) (fun _ _ z i => sized_le (by decide +kernel) (z i))
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) : Ex X.E 0 X.J v (sample (boxInt 5 (-524287) 1048575)) (ints 5 26) wide_made.code 1500000 := wide_made.spec X v
theorem small_made : Made 500 fun c => ∀ (X : Ctx) w, Ex X.E 0 X.J w (sample (boxInt 5 0 7)) (ints 5 16) c 800000 :=
  ⟨_, fun X w => Ex.mono (r := table (sized _)) (by unfold boxInt; infer_instance) (fun _ _ z i => sized_le (by decide +kernel) (z i))
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) : Ex X.E 0 X.J v (sample (boxInt 5 0 7)) (ints 5 16) small_made.code 800000 := small_made.spec X v
theorem masks_made : Made 900 fun c => ∀ (X : Ctx) w, Ex X.E 0 X.J w (sample masks) (pairs 16) c 2000000 :=
  ⟨_, fun X w => Ex.mono (r := both (table (sized _)) (table (sized _))) (by unfold masks boxInt; infer_instance)
    (fun _ _ u => ⟨fun i => sized_le (by decide +kernel) (u.1 i), fun i => sized_le (by decide +kernel) (u.2 i)⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) : Ex X.E 0 X.J v (sample masks) (pairs 16) masks_made.code 2000000 := masks_made.spec X v
theorem uniform_made : Made 500 fun c => ∀ (X : Ctx) w, Ex X.E 0 X.J w (sample (unif Seen)) seen c 900000 :=
  ⟨_, fun X w => Ex.mono inferInstance (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) : Ex X.E 0 X.J v (sample (unif Seen)) seen uniform_made.code 900000 := uniform_made.spec X v
theorem challenge_made : Made 5100 fun c => ∀ (X : Ctx) mu w1 w, both (sized 514) w1vec (mu, w1) w →
    Ex X.E 0 X.J w (challengeOf X.hash mu w1) (both (sized 386) ball) c (5600000 + 10 * X.g) := by
  apply Exists.intro
  refine ⟨fun X mu w1 w p => ?_, ?_⟩
  · exact (Ex.once (x := (mu, w1)) (fun y => challengeOf X.hash y.1 y.2) (ev_id p) fun y => by unfold challengeOf take; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, price, q]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance {mu w1 s_} [g : Ev X.E v (mu, w1) s_ c m] [e_ : Sub s_ (both (sized 514) w1vec)] :
    Ex X.E 0 X.J v (challengeOf X.hash mu w1) (both (sized 386) ball) (.comp challenge_made.code c) (m + (5600000 + 10 * X.g) + 1) :=
  Ex.from g fun w u => challenge_made.spec X mu w1 w (e_.out _ _ u)

/-! ## Simulated passes -/
def trial (X : Ctx) (t : Vec 6 Fq) (mu : Bytes) : Prog X.Q X.R (Prop × Prop) := do
  let b ← sample (boxInt 5 (-524287) 1048575); let u ← sample (unif (Vec 6 Fq)); let y ← challengeOf X.hash mu (highBits u)
  pure (verdicts (modq b) u (scale y.2 (modq (Common.low t))))
theorem trial_made : Made 21100 fun c => ∀ (X : Ctx) t mu w, both (vec 6) (sized 514) (t, mu) w →
    Ex X.E 0 X.J w (trial X t mu) (both (sized 2) (sized 2)) c (182000000 + 10 * X.g) := by
  apply Exists.intro
  refine ⟨fun X t mu w p => ?_, ?_⟩
  · exact (Ex.once (x := (t, mu)) (fun y => trial X y.1 y.2) (ev_id p) fun y => by unfold trial; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, price, q]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance {t mu s_} [g : Ev X.E v (t, mu) s_ c m] [e_ : Sub s_ (both (vec 6) (sized 514))] :
    Ex X.E 0 X.J v (trial X t mu) (both (sized 2) (sized 2)) (.comp trial_made.code c) (m + (182000000 + 10 * X.g) + 1) :=
  Ex.from g fun w u => trial_made.spec X t mu w (e_.out _ _ u)
def onward (s : Prop) (p : Prop × Prop) : Prop ⊕ Option Prop := if p.1 then .inr none else .inl (s ∧ ¬ p.2)
theorem failures_eq (t mu) : ∀ n s, Option.map (s ∧ ·) <$> failures X.hash t mu n =
    rounds (fun s => onward s <$> trial X t mu) some n s
  | 0, s => congrArg (fun p : Prop => (Prog.ret (some p) : Prog X.Q X.R _)) (propext (and_iff_left trivial))
  | n + 1, s => by
    have e : onward s <$> trial X t mu = (LowerBounds.Exact.simulate X.hash t mu).bind fun y => .ret (onward s
        (LowerBounds.Exact.Passes y.2.2, (∀ i, y.2.2.1 i = true) ∧ ∀ k, y.2.2.2 k ≠ none)) := by
      simp only [trial, LowerBounds.Exact.simulate, Law.map_eq, bind_eq, bind_bind, verdicts_eq]; rfl
    rw [failures, rounds]
    change Prog.bind (Prog.bind (LowerBounds.Exact.simulate X.hash t mu) _) _ = Prog.bind (onward s <$> trial X t mu) _
    rw [e, bind_bind, bind_bind]
    refine congrArg _ (funext fun y => ?_)
    change Prog.bind (ite _ _ _) _ = Prog.bind (.ret (onward s (_, _))) _
    unfold onward
    split_ifs with h
    · rfl
    · refine (bind_bind _ _ _).trans (.trans ?_ (failures_eq t mu n _))
      refine congrArg (Prog.bind _) (funext fun o => congrArg Prog.ret ?_)
      cases o with
      | none => rfl
      | some x => exact congrArg some (propext (by tauto))
theorem failures_made : Made 21400 fun c => ∀ (X : Ctx) t mu n N w, both (both (vec 6) (sized 514)) (upto N) ((t, mu), n) w →
    Ex X.E 0 X.J w (failures X.hash t mu n) (maybe (sized 2)) c (N * (182000100 + 10 * X.g + N.size) + 100) := by
  apply Exists.intro
  refine ⟨fun X t mu n N w p => ?_, ?_⟩
  · have e : failures X.hash t mu n = rounds (fun s => onward s <$> trial X t mu) some n True := by
      rw [← failures_eq]; simp
    rw [e]
    have one (z : Held (sized 2 : Rep Prop)) := Ex.mapBy (f := onward z.a) (r' := either (sized 2) (maybe (sized 2)))
      ((trial_made.spec X t mu _ p.1).after (v := pair w z.w) (c' := .comp .fst .fst) (k := 3) rfl) fun y =>
        Ev.branch (p := y.a.1) inferInstance (fun _ => test_zero)
          (fun h => ⟨pair (num 1) (num 0), _, (rfl : run X.E (.pair (.num 1) (.num 0)) _ = _), by rw [onward, if_pos h]; exact ⟨rfl, rfl⟩,
            (by decide +kernel : _ ≤ 4)⟩)
          fun h => ((ev_num 0 1).two (inferInstance : Ev X.E _ (z.a ∧ ¬ y.a.2) (sized 2) _ _)).as fun _ ⟨_, _, e, u, u'⟩ => by
            rw [onward, if_neg h, e]; exact ⟨u.1, u'⟩
    refine Ex.mono (Ex.rounds (S := sized 2) (r' := maybe (sized 2)) (last := some) (⟨_, _, rfl, p.2, le_rfl⟩ : Ev X.E w n (upto N) .snd 1)
      (ev_true trivial) one fun z => inferInstance) (fun _ _ => id) ?_
    refine Nat.add_le_add (Nat.mul_le_mul_left N ?_) ?_ |>.trans' (le_of_eq (by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]))
    · norm_num; omega
    · decide
  · exact Sized.out.trans (by decide +kernel)
def asksWith (κ : PMF Prop) (X : Ctx) (L : ℕ) (t : Vec 6 Fq) (mu : Bytes) : Prog X.Q X.R Prop := do
  let first ← firstSome (do failures X.hash t mu (← sample (unif (Fin (L - 1 + 1))))) (208 * L)
  pure (first = some True ∧ (← sample κ))
/-- A coin from 512 bits. -/
def cutCoin (θ : ℕ) : PMF Prop := (unif (Fin (2 ^ 512))).map fun u => u.val < θ
theorem coin_ex {θ : ℕ} (h : θ ≤ 2 ^ 512) : Ex X.E 0 X.J v (sample (cutCoin θ)) (sized 2)
    (.comp (ap .sub (.num θ) .id |> fun d => .ite d (.num 1) (.num 0)) (.comp (.draw 1) (.pair (.num 0) (.num 512)))) 3000 := by
  have s : θ.size ≤ 513 := Nat.size_le.2 (by omega)
  have d : Ex X.E 0 X.J v (sample (unif (Fin (2 ^ 512)))) (sized 514) (.comp (.draw 1) (.pair (.num 0) (.num 512))) 600 :=
    ((Ex.coded (j := 1) (v := pair (num 0) (num 512)) (l := unif (Fin (2 ^ 512))) (r := sized 514) rfl fun x _ =>
      ⟨rfl, by change x.val.size + 1 ≤ _; have := Nat.size_le.2 x.isLt; omega⟩).after (c' := .pair (.num 0) (.num 512)) rfl).mono
      (fun _ _ => id) (show 512 + 1 + _ + 1 ≤ 600 by decide +kernel)
  refine Ex.alike (alike_map _ _) ⟨d.out.bind fun u y g ⟨h1, h2⟩ => ?_⟩
  have e : y.1 = num u.val := h1.1
  have := h1.2; rw [e] at this
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if num (θ - y.1.nat) = num 0 then _ else _) _) _)
  rw [e]
  by_cases l : u.val < θ
  · rw [if_neg (by simp [Val.nat]; omega)]
    exact .ret ⟨⟨by simp [code, l], le_rfl⟩, by simp only [Val.fst, Val.snd, Val.nat, Val.size, e, Nat.size_one] at *; omega⟩
  · rw [if_pos (by simp [Val.nat]; omega)]
    exact .ret ⟨⟨by simp [code, l], one_le_two⟩, by simp only [Val.fst, Val.snd, Val.nat, Val.size, e, Nat.size_zero] at *; omega⟩
theorem asks_made (L θ : ℕ) (hL : L < 2 ^ 16) (hθ : θ ≤ 2 ^ 512) : Made 22400 fun c => ∀ (X : Ctx) t mu w, both (vec 6) (sized 514) (t, mu) w →
    Ex X.E 0 X.J w (asksWith (cutCoin θ) X L t mu) (sized 2) c (208 * L * ((L - 1) * (182000200 + 10 * X.g) + 300) + 4000) := by
  have s₁ : (L - 1 + 1).size ≤ 17 := Nat.size_le.2 (by omega)
  have s₂ : (208 * L).size ≤ 24 := Nat.size_le.2 (by omega)
  have s₃ : (L - 1).size ≤ 16 := Nat.size_le.2 (by omega)
  have s₄ : θ.size ≤ 513 := Nat.size_le.2 (by omega)
  have : Sized (.num (L - 1 + 1)) 18 := ⟨Nat.succ_le_succ s₁⟩
  have : Sized (.num (208 * L)) 25 := ⟨Nat.succ_le_succ s₂⟩
  have : Sized (.num θ) 514 := ⟨Nat.succ_le_succ s₄⟩
  apply Exists.intro
  refine ⟨fun X t mu w p => ?_, ?_⟩
  · have d : Ex X.E 0 X.J w (sample (unif (Fin (L - 1 + 1)))) (fun i u => upto (L - 1) i.val u) _ _ :=
      Ex.below' (ev_upto _ _ _) (law_fin _) fun i => ⟨rfl, Nat.lt_succ_iff.1 i.isLt⟩
    have one := Ex.bind (f := fun _ => maybe (sized 2)) (k := fun i : Fin (L - 1 + 1) => failures X.hash t mu i) (h := d)
      (h' := fun z => failures_made.spec X t mu z.a (L - 1) (pair w z.w) ⟨p, z.ok⟩)
    have loop := Ex.first (ev_upto _ _ (208 * L)) one
    have all := Ex.bind (f := fun _ => sized 2) (k := fun first : Option Prop => sample (cutCoin θ) >>= fun b => pure (first = some True ∧ b))
      (h := loop) (h' := fun z => Ex.mapBy (f := fun b => z.a = some True ∧ b) (r' := sized 2) (coin_ex hθ) fun b => inferInstance)
    refine all.mono (fun _ _ => id) ?_
    have a := Nat.mul_le_mul_left (L - 1) (show 182000100 + 10 * X.g + (L - 1).size ≤ 182000200 + 10 * X.g by omega)
    have b := Nat.mul_le_mul_left (208 * L) (show (L - 1 + 1).size + 1 + 2 * wd (L - 1 + 1) + 11 +
      ((L - 1) * (182000100 + 10 * X.g + (L - 1).size) + 100) + 3 + 12 + (208 * L).size + 23 ≤ (L - 1) * (182000200 + 10 * X.g) + 300 by
        rw [wd_eq]; omega)
    norm_num at b ⊢; omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Gyre
