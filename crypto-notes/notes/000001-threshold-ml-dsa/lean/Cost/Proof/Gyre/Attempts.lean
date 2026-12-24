import Cost.Proof.Gyre.Draws
/-! # Simulated and real attempts, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Gyre
open Classical Common Val Cost.Mldsa Cost.Ladder Gyre.Online
open Finset (univ)
open Data (code)
variable {X : Ctx} {v : Val} {c c' : Code} {m m' : ℕ}

theorem joinSame {α : Type} {r : Rep α} : Join r r r := ⟨fun _ _ => id, fun _ _ => id⟩
def refusal (t : Vec 6 Fq) (x : Seen) (k : Fin 256 → ℤ) : Option Seen := if Passes t k x then none else some x
theorem refusal_made : Made 9200 fun c => ∀ E t x k w, both (vec 6) (both seen ball) (t, x, k) w →
    Ev E w (refusal t x k) (maybe seen) c 130000100 :=
  ⟨_, fun E t x k w p => Ev.le (Ev.once (x := (t, x, k)) (f := fun y => refusal y.1 y.2.1 y.2.2) (r' := maybe seen) (ev_id p)
    fun y => by unfold refusal; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {E : Library} {t x k s_} [g : Ev E v (t, x, k) s_ c m] [e_ : Sub s_ (both (vec 6) (both seen ball))] :
    Ev E v (refusal t x k) (maybe seen) (.comp refusal_made.code c) (m + 130000100 + 1) := g.use e_ (refusal_made.spec E t x k)
def flunk (X : Ctx) (t : Vec 6 Fq) (mu : Bytes) : Prog X.Q X.R (Option Seen) := do
  let x ← sample (unif Seen); let y ← challengeOf X.hash mu x.1
  pure (refusal t x y.2)
theorem flunk_made : Made 15000 fun c => ∀ (X : Ctx) t mu w, both (vec 6) (sized 514) (t, mu) w →
    Ex X.E 0 X.J w (flunk X t mu) (maybe seen) c (137000000 + 10 * X.g) := by
  apply Exists.intro
  refine ⟨fun X t mu w p => ?_, ?_⟩
  · exact (Ex.once (x := (t, mu)) (fun y => flunk X y.1 y.2) (ev_id p) fun y => by unfold flunk; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, price, q]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance {t mu s_} [g : Ev X.E v (t, mu) s_ c m] [e_ : Sub s_ (both (vec 6) (sized 514))] :
    Ex X.E 0 X.J v (flunk X t mu) (maybe seen) (.comp flunk_made.code c) (m + (137000000 + 10 * X.g) + 1) :=
  Ex.from g fun w u => flunk_made.spec X t mu w (e_.out _ _ u)
theorem seen_zero : seen 0 (pair (num 0) (pair (num 0) (num 0))) :=
  ⟨fun _ => by rw [Val.fst, get_zero]; exact ⟨rfl, by decide +kernel⟩, fun _ => by rw [Val.snd, Val.fst, get_zero]; exact ⟨rfl, by decide +kernel⟩,
    fun _ => by rw [Val.snd, Val.snd, get_zero]; exact ⟨rfl, by decide +kernel⟩⟩
theorem failing_made (n : ℕ) (hn : n ≤ 128) : Made 15200 fun c => ∀ (X : Ctx) t mu w, both (vec 6) (sized 514) (t, mu) w →
    Ex X.E 0 X.J w (failing X.hash t mu n) seen c (17600000000 + 1280 * X.g) := by
  have s : n.size ≤ 8 := Nat.size_le.2 (by omega)
  have : Sized (.num n) 9 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun X t mu w p => ?_, ?_⟩
  · have loop := Ex.first (⟨_, _, rfl, ⟨rfl, hn⟩, Nat.succ_le_succ s⟩ : Ev X.E w n (upto 128) (.num n) 9) (flunk_made.spec X t mu w p)
    exact (Ex.mapBy (f := fun o : Option Seen => o.getD 0) (r' := seen) loop fun z => Ev.caseOption (fun o : Option Seen => o.getD 0) (ev_snd z.ok)
      (⟨_, _, rfl, seen_zero, by decide +kernel⟩ : Ev X.E _ (0 : Seen) seen (.pair (.num 0) (.pair (.num 0) (.num 0))) 5)
      fun y => ev_snd y.ok).mono (fun _ _ => id) (by norm_num [size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
def fitting (X : Ctx) (A : Mat) (t : Vec 6 Fq) (σ : Sig) : Prog X.Q X.R (Option Shown) := do
  let o ← X.hash σ.ct; let ms ← sample masks; let l ← sample (boxInt 5 0 7); let u ← sample (unif (Vec 6 (ZMod 16)))
  pure (fitted A t (sampleInBall o) σ.z ms l u)
theorem fit_eq (A t) : fit X.hash A t = fitting X A t := by
  funext σ
  unfold fit fitting fitted opened built retained inRange spread second
  dsimp only
  congr! 9
  congr 1
theorem fitting_made : Made 29000 fun c => ∀ (X : Ctx) A t σ w, both mat (both (vec 6) (sigOf 65536)) (A, t, σ) w →
    Ex X.E 0 X.J w (fitting X A t σ) (maybe shownRep) c (604000000 + 62 * X.g) := by
  apply Exists.intro
  refine ⟨fun X A t σ w p => ?_, ?_⟩
  · exact (Ex.once (x := (A, t, σ)) (fun y => fitting X y.1 y.2.1 y.2.2) (ev_id p) fun y => by unfold fitting; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, price, q]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance {A t σ s_} [g : Ev X.E v (A, t, σ) s_ c m] [e_ : Sub s_ (both mat (both (vec 6) (sigOf 65536)))] :
    Ex X.E 0 X.J v (fitting X A t σ) (maybe shownRep) (.comp fitting_made.code c) (m + (604000000 + 62 * X.g) + 1) :=
  Ex.from g fun w u => fitting_made.spec X A t σ w (e_.out _ _ u)
/-- What is shown after the signer's answer. -/
def showing (X : Ctx) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (σ : Option Sig) : Prog X.Q X.R (Shown × Option Sig) := do
  let shown ← σ.elim (pure none) (fitting X A t)
  let x ← shown.elim ((·, none) <$> failing X.hash t mu 128) pure
  pure (x, σ)
abbrev replied : Rep (Shown × Option Sig) := both shownRep (maybe (sigOf 65536))
theorem showing_made : Made 45000 fun c => ∀ (X : Ctx) A t mu σ w, both mat (both (vec 6) (both (sized 514) (maybe (sigOf 65536)))) (A, t, mu, σ) w →
    Ex X.E 0 X.J w (showing X A t mu σ) replied c (18300000000 + 1342 * X.g) := by
  apply Exists.intro
  refine ⟨fun X A t mu σ w p => ?_, ?_⟩
  · have s₁ := Ex.caseOption (r' := maybe shownRep) (fun o : Option Sig => o.elim (pure none) (fitting X A t))
      (⟨_, _, rfl, p.2.2.2, le_rfl⟩ : Ev X.E w σ (maybe (sigOf 65536)) (.comp .snd (.comp .snd .snd)) 5)
      (Ex.pure (h := (⟨_, _, rfl, rfl, le_rfl⟩ : Ev X.E w none (maybe shownRep) (.num 0) 1))) fun z =>
        (fitting_made.spec X A t z.a (pair w.fst (pair w.snd.fst z.w)) ⟨p.1, p.2.1, z.ok⟩).after
          (c' := .pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) .snd)) (k := 11) rfl
    have s₂ (z : Held (maybe shownRep)) := Ex.caseOption (r' := shownRep)
      (fun o : Option Shown => o.elim ((·, none) <$> failing X.hash t mu 128) pure) (ev_snd (v := w) z.ok)
      (Ex.mapBy (f := fun x : Seen => ((x, none) : Shown)) (((failing_made 128 le_rfl).spec X t mu (pair w.snd.fst w.snd.snd.fst)
        ⟨p.2.1, p.2.2.1⟩).after (c' := .pair (.comp .fst (.comp .snd .fst)) (.comp .fst (.comp .snd (.comp .snd .fst)))) (k := 13) rfl)
        fun y => (⟨pair y.w (num 0), _, rfl, ⟨y.ok, rfl⟩, le_rfl⟩ : Ev X.E (pair (pair w z.w) y.w) (y.a, none) shownRep (.pair .snd (.num 0)) 3))
      fun y => Ex.pure (h := ev_snd y.ok)
    exact (Ex.bind (f := fun _ => replied) (k := fun o : Option Shown => (·, σ) <$> o.elim ((·, none) <$> failing X.hash t mu 128) pure)
      (h := s₁) (h' := fun z => Ex.mapBy (f := fun x : Shown => (x, σ)) (s₂ z) fun y => (⟨pair y.w w.snd.snd.snd, _, rfl, ⟨y.ok, p.2.2.2⟩, le_rfl⟩ :
        Ev X.E (pair (pair w z.w) y.w) (y.a, σ) replied (.pair .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 11))).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
def simulatedWith (κ : PMF Prop) (X : Ctx) (L : ℕ) (A : Mat) (t : Vec 6 Fq) (signer : Prog X.Q X.R (Option Sig)) (mu : Bytes) :
    Prog X.Q X.R (Shown × Option Sig) :=
  asksWith κ X L t mu >>= fun a => (if a then signer else pure none) >>= showing X A t mu
/-- The chance of the coin. -/
def chance (L : ℕ) : PMF Prop := Common.Ladder.coin (.ofReal (kappa / ∑ i ∈ Finset.range L, (1 - normRate) ^ i))
theorem simulated_eq (L A t signer mu) : simulated X.hash L A t signer mu = simulatedWith (chance L) X L A t signer mu :=
  congrArg (Prog.bind _) (funext fun a => by rw [fit_eq]; split_ifs <;> rfl)
theorem simulated_gap {κ κ' : PMF Prop} {ε} (h : Gap ε (sample κ : Prog X.Q X.R Prop) (sample κ')) (L A t signer mu) :
    Gap ε (simulatedWith κ X L A t signer mu) (simulatedWith κ' X L A t signer mu) :=
  Gap.left (Gap.right _ fun _ => h.left _) _
/-- On ((A, t, μ), the signer's input). -/
def simCode (L θ : ℕ) (hL : L < 2 ^ 16) (hθ : θ ≤ 2 ^ 512) (cs : Code) : Code :=
  .comp (.comp (.comp showing_made.code (.pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst))))
      (.pair (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) .snd))))
    (.pair .id (.ite .snd (.comp cs (.comp .snd .fst)) (.num 0))))
  (.pair .id (.comp (asks_made L θ hL hθ).code (.comp .snd .fst)))
instance {L θ hL hθ cs n} [Sized cs n] : Sized (simCode L θ hL hθ cs) (n + 67500) :=
  ⟨by unfold simCode; exact Sized.out.trans (by simp only [Nat.size_zero]; omega)⟩
def asking (g L : ℕ) : ℕ := 208 * L * ((L - 1) * (182000200 + 10 * g) + 300)
theorem simulated_ex {L θ hL hθ A t mu signer cs n u s} (p : both mat (both (vec 6) (sized 514)) (A, t, mu) u)
    (h : Ex X.E 0 X.J s signer (maybe (sigOf 65536)) cs n) : Ex X.E 0 X.J (pair u s) (simulatedWith (cutCoin θ) X L A t signer mu) replied
      (simCode L θ hL hθ cs) (asking X.g L + n + 18300005000 + 1342 * X.g) := by
  have a := ((asks_made L θ hL hθ).spec X t mu u.snd p.2).after (v := pair u s) (c' := .comp .snd .fst) (k := 3) rfl
  have b (z : Held (sized 2 : Rep Prop)) : Ex X.E 0 X.J (pair (pair u s) z.w) (if z.a then signer else pure none) (maybe (sigOf 65536))
      (.ite .snd (.comp cs (.comp .snd .fst)) (.num 0)) (n + 7) :=
    (Ex.ite (r₁ := maybe (sigOf 65536)) (r₂ := maybe (sigOf 65536)) (j := joinSame) (h := ev_snd z.ok)
      (h' := h.after (c' := .comp .snd .fst) (k := 3) rfl)
      (h'' := Ex.pure (h := (⟨_, _, rfl, rfl, le_rfl⟩ : Ev X.E _ none (maybe (sigOf 65536)) (.num 0) 1)))).mono (fun _ _ => id) (by omega)
  have d := Ex.bind (f := fun _ => replied) (k := fun a : Prop => (if a then signer else pure none) >>= showing X A t mu) (h := a)
    (h' := fun z => Ex.bind (f := fun _ => replied) (h := b z) (h' := fun y =>
      (showing_made.spec X A t mu y.a (pair u.fst (pair u.snd.fst (pair u.snd.snd y.w))) ⟨p.1, p.2.1, p.2.2, y.ok⟩).after (k := 29)
        (c' := .pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst))))
          (.pair (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) .snd))) rfl))
  exact d.mono (fun _ _ => id) (by unfold asking; omega)

/-! ## Real attempts -/
def stockTry (X : Ctx) (A : Mat) (s : Pair) (t : Vec 6 Fq) (mu : Bytes) : Prog X.Q X.R (Option Sig) := do
  let y ← modq <$> sample (boxInt 5 (-524287) 1048575); let w ← pure (A.app y); let k ← challengeOf X.hash mu (highBits w)
  pure (stockEnd s t y w k.1 k.2)
theorem stockTry_eq (A s mu) : Stock.attempt X.hash 55 A s mu = stockTry X A s (image A s) mu := by
  unfold Stock.attempt stockTry stockEnd hintedBy signed
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
theorem stockTry_made : Made 36500 fun c => ∀ (X : Ctx) A s t mu w, both mat (both (pairs 12) (both (vec 6) (sized 514))) (A, s, t, mu) w →
    Ex X.E 0 X.J w (stockTry X A s t mu) (maybe (sigOf 386)) c (686000000 + 10 * X.g) := by
  apply Exists.intro
  refine ⟨fun X A s t mu w p => ?_, ?_⟩
  · exact (Ex.once (x := (A, s, t, mu)) (fun y => stockTry X y.1 y.2.1 y.2.2.1 y.2.2.2) (ev_id p) fun y => by unfold stockTry; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, price, q]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance {A s t mu s_} [g : Ev X.E v (A, s, t, mu) s_ c m] [e_ : Sub s_ (both mat (both (pairs 12) (both (vec 6) (sized 514))))] :
    Ex X.E 0 X.J v (stockTry X A s t mu) (maybe (sigOf 386)) (.comp stockTry_made.code c) (m + (686000000 + 10 * X.g) + 1) :=
  Ex.from g fun w u => stockTry_made.spec X A s t mu w (e_.out _ _ u)
def viewing (X : Ctx) (A : Mat) (s : Pair) (b d : Vec 6 Fq) (mu : Bytes) : Prog X.Q X.R (Seen × Bytes × (Fin 256 → ℤ)) := do
  let xi ← sample (unif (Vec 5 Fq)); let u ← sample (unif (Vec 6 (ZMod 16)))
  let x ← pure (scaled A xi b u); let w1 ← pure (rounded d x u); let k ← challengeOf X.hash mu w1
  pure (openings s xi x w1 k.2, k.1, k.2)
theorem view_eq (A s b d mu) : view X.hash A s b d mu = viewing X A s b d mu := by
  simp only [view, viewing, openings, plus8_eq, minus16_eq]; rfl
theorem viewing_made : Made 25500 fun c => ∀ (X : Ctx) A s b d mu w, both mat (both (pairs 12) (both (vec 6) (both (vec 6) (sized 514)))) (A, s, b, d, mu) w →
    Ex X.E 0 X.J w (viewing X A s b d mu) (both seen (both (sized 386) ball)) c (569000000 + 10 * X.g) := by
  apply Exists.intro
  refine ⟨fun X A s b d mu w p => ?_, ?_⟩
  · exact (Ex.once (x := (A, s, b, d, mu)) (fun y => viewing X y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (ev_id p) fun y => by unfold viewing; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, price, q]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance {A s b d mu s_} [g : Ev X.E v (A, s, b, d, mu) s_ c m] [e_ : Sub s_ (both mat (both (pairs 12) (both (vec 6) (both (vec 6) (sized 514)))))] :
    Ex X.E 0 X.J v (viewing X A s b d mu) (both seen (both (sized 386) ball)) (.comp viewing_made.code c) (m + (569000000 + 10 * X.g) + 1) :=
  Ex.from g fun w u => viewing_made.spec X A s b d mu w (e_.out _ _ u)
def real (X : Ctx) (A : Mat) (s : Pair) (t d : Vec 6 Fq) (mu : Bytes) : Prog X.Q X.R (Shown × Option Sig) := do
  let ms ← sample masks; let y ← viewing X A s (maskImage A ms) d mu
  pure (result A t y.2.1 y.2.2 y.1 ms.1)
theorem attempt_eq (A s d mu) : Gyre.Online.attempt X.hash A s d mu = real X A s (image A s) d mu :=
  congrArg (Prog.bind _) (funext fun ms => congrArg (Prog.bind · _) (view_eq A s _ d mu))
theorem real_made : Made 57000 fun c => ∀ (X : Ctx) A s t d mu w, both mat (both (pairs 12) (both (vec 6) (both (vec 6) (sized 514)))) (A, s, t, d, mu) w →
    Ex X.E 0 X.J w (real X A s t d mu) (answered) c (1470000000 + 10 * X.g) := by
  apply Exists.intro
  refine ⟨fun X A s t d mu w p => ?_, ?_⟩
  · exact (Ex.once (x := (A, s, t, d, mu)) (fun y => real X y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (ev_id p) fun y => by unfold real; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, price, q]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance {A s t d mu s_} [g : Ev X.E v (A, s, t, d, mu) s_ c m] [e_ : Sub s_ (both mat (both (pairs 12) (both (vec 6) (both (vec 6) (sized 514)))))] :
    Ex X.E 0 X.J v (real X A s t d mu) (answered) (.comp real_made.code c) (m + (1470000000 + 10 * X.g) + 1) :=
  Ex.from g fun w u => real_made.spec X A s t d mu w (e_.out _ _ u)
def planted (X : Ctx) (A : Mat) (s : Pair) (t b d : Vec 6 Fq) (mu : Bytes) : Prog X.Q X.R (Shown × Option Sig) := do
  let y ← viewing X A s b d mu
  let x ← (if Passes t y.2.2 y.1 then failing X.hash t mu 127 else pure y.1)
  pure ((x, none), none)
theorem planted_made : Made 50500 fun c => ∀ (X : Ctx) A s t b d mu w,
    both (both mat (both (pairs 12) (both (vec 6) (both (vec 6) (sized 514))))) (vec 6) ((A, s, b, d, mu), t) w →
    Ex X.E 0 X.J w (planted X A s t b d mu) replied c (18300000000 + 1290 * X.g) := by
  apply Exists.intro
  refine ⟨fun X A s t b d mu w p => ?_, ?_⟩
  · have s₁ := (viewing_made.spec X A s b d mu w.fst p.1).after (v := w) (c' := .fst) (k := 1) rfl
    have s₂ (z : Held (both seen (both (sized 386 : Rep Bytes) ball))) : Ex X.E 0 X.J (pair w z.w)
        (if Passes t z.a.2.2 z.a.1 then failing X.hash t mu 127 else pure z.a.1) seen _ _ := Ex.ite (E := X.E) (δ := 0) (J := X.J) (v := pair w z.w) (r₁ := seen) (r₂ := seen)
      (P := Passes t z.a.2.2 z.a.1) (b := 2) (p := failing X.hash t mu 127) (p' := pure z.a.1) (j := joinSame) (h := evAfter (c' := .pair (.comp .snd .fst) (.pair (.comp .snd (.comp .snd .snd)) (.comp .fst .snd))) (k := 13)
        (passes_made.spec X.E t z.a.2.2 z.a.1 (pair w.snd (pair z.w.snd.snd z.w.fst)) ⟨p.2, z.ok.2.2, z.ok.1⟩) rfl)
      (h' := ((failing_made 127 (by decide)).spec X t mu (pair w.snd w.fst.snd.snd.snd.snd) ⟨p.2, p.1.2.2.2.2⟩).after
        (c' := .pair (.comp .snd .fst) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))))) (k := 15) rfl)
      (h'' := Ex.pure (h := (⟨z.w.fst, _, rfl, z.ok.1, le_rfl⟩ : Ev X.E (pair w z.w) z.a.1 seen (.comp .fst .snd) 3)))
    exact (Ex.bind (f := fun _ => replied) (k := fun y : Seen × Bytes × (Fin 256 → ℤ) => (fun x => ((x, none), none)) <$>
        if Passes t y.2.2 y.1 then failing X.hash t mu 127 else pure y.1) (h := s₁)
      (h' := fun z => Ex.mapBy (f := fun x : Seen => (((x, none), none) : Shown × Option Sig)) (s₂ z) fun y =>
        (⟨pair (pair y.w (num 0)) (num 0), _, rfl, ⟨⟨y.ok, rfl⟩, rfl⟩, le_rfl⟩ :
          Ev X.E (pair (pair w z.w) y.w) ((y.a, none), none) replied (.pair (.pair .snd (.num 0)) (.num 0)) 5))).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem digest_made' : Made 6000 fun c => ∀ (X : Ctx) (B : ℕ) (k : Instance) (msg : Bytes) w, both held (sized B) (k, msg) w →
    Ex X.E 0 X.J w (digest X.hash (.of k.1 k.2) msg) (sized 514) c (14000000 + 16 * X.g + 8 * B + price X.g (B + 2 ^ 14)) := by
  apply Exists.intro
  refine ⟨fun X B k msg w p => ?_, ?_⟩
  · have := price_mono X.g (show 8 * 64 + 2 + B ≤ B + 2 ^ 14 by omega)
    exact (Ex.once (x := (k, msg)) (fun z => digest X.hash (.of z.1.1 z.1.2) z.2) (ev_id p) fun z => by
      unfold digest take PK.of; infer_instance).mono (fun _ _ => id) (by
        generalize price X.g (8 * 64 + 2 + B) = a at *; generalize price X.g (B + 2 ^ 14) = b at *
        norm_num [wd_eq, size_log, price]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem accepts_made' : Made 22000 fun c => ∀ (X : Ctx) (B : ℕ) (k : PK) (msg : Bytes) (g : Sig) w,
    both pkey (both (sized B) (sigOf B)) (k, msg, g) w → Ex X.E 0 X.J w (accepts X.hash 55 k msg g)
      (sized 2) c (450000000 + 24 * X.g + 16 * B + 2 * price X.g (B + 2 ^ 14)) := by
  apply Exists.intro
  refine ⟨fun X B k msg g w p => ?_, ?_⟩
  · have := price_mono X.g (show 8 * 64 + 2 + B ≤ B + 2 ^ 14 by omega); have := price_mono X.g (show B ≤ B + 2 ^ 14 by omega)
    exact (Ex.once (x := (k, msg, g)) (fun z => accepts X.hash 55 z.1 z.2.1 z.2.2) (ev_id p) fun z => by
      unfold accepts verify recompute digest take weight; infer_instance).mono (fun _ _ => id) (by
        generalize price X.g (8 * 64 + 2 + B) = a at *; generalize price X.g (B + 2 ^ 14) = b at *; generalize price X.g B = d at *
        norm_num [wd_eq, size_log, price, Steps.appSteps]; omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Gyre
