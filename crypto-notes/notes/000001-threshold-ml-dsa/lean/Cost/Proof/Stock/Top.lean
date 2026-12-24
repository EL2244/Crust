import Cost.Proof.Stock.Runs
import Cost.Statement.Stock
/-! # The three reductions for stock ML-DSA-65, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Common.Ladder Val Cost.Mldsa
open Data (code)
variable {E : Library} {O : Oracles} {v : Val} {c c' : Code} {m m' : ℕ} {ν : (z : O.Z) → PMF (O.V z)}

/-! ## First steps -/
theorem state_blank {k : Instance} {u : Val} (h : held k u) : state (k, []) (pair (num 0) (pair (num 0) u)) :=
  ⟨_, _, _, rfl, Tbl.blank, fun _ => get_zero _, h⟩
theorem start_made : Made 700 fun c => ∀ E (i : Instance),
    Ev E (code i) (i, i, ([] : Written)) (both (sized (2 ^ 18)) fun s t => state s t ∧ s.2 = []) c 1000000 :=
  ⟨_, fun E i => by
    have h1 : Ev E (code i) i.1.1 bytes32 (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, Small.out (α := Fin 32 → Fin 256) _⟩, le_rfl⟩
    have h2 := evAfter (v := code i) (c' := .comp .snd .fst) (loadMat.spec E i.1.2) rfl
    have h3 := evAfter (v := code i) (c' := .snd) (loadSix.spec E i.2) rfl
    have h4 : Ev E (code i) (i, i, ([] : Written)) (both (sized (2 ^ 18)) fun s t => state s t ∧ s.2 = []) _ _ :=
      ((ev_id (r := sized (2 ^ 18)) ⟨rfl, size_instance i⟩).two ((ev_num 0 1).two ((ev_num 0 1).two ((h1.two h2).two h3)))).as
        fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, _, _, e₄, ⟨_, _, e₅, p₅, p₆⟩, p₄⟩ => by
          obtain rfl := p₂.1; obtain rfl := p₃.1; subst e₁ e₂ e₃ e₄ e₅
          exact ⟨p₁, state_blank ⟨⟨p₅, p₆⟩, p₄⟩, rfl⟩
    exact h4.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem stockKey_made : Made 900 fun c => ∀ (O : Oracles) w,
    Ex O.library 0 O.port w (sample Stock.key) (both (table (sized 12)) (table (sized 12))) c 2000000 :=
  ⟨_, fun O w => Ex.mono (r := both (table (sized _)) (table (sized _))) (by unfold Stock.key boxInt; infer_instance)
    (fun _ _ u => ⟨fun i => sized_le (by decide +kernel) (u.1 i), fun i => sized_le (by decide +kernel) (u.2 i)⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem image_fast : Made 5000 fun c => ∀ E (A : Mat) (s : Pair) u w, mat A u → both (table (sized 12)) (table (sized 12)) s w →
    Ev E (pair u w) (image A s) (vec 6) c 310000000 :=
  ⟨_, fun E A s u w p p' => by
    have : Has _ A u := ⟨p⟩; have : Has _ s w := ⟨p'⟩
    exact Ev.le (by unfold image; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- A key is drawn, and the run goes on as on an instance. -/
def drawn (O : Oracles) (a : Rho × Mat) : Prog O.Q O.R (Instance × Instance × Written) :=
  (fun s => ((a, image a.2 s), (a, image a.2 s), [])) <$> sample Stock.key
theorem drawn_made : Made 8000 fun c => ∀ (O : Oracles) (a : Rho × Mat), Ex O.library 0 O.port (code a) (drawn O a)
    (both (sized (2 ^ 18)) fun s t => state s t ∧ s.2 = []) c 320000000 :=
  ⟨_, fun O a => (Ex.mapBy (f := fun s => ((a, image a.2 s), (a, image a.2 s), ([] : Written))) (stockKey_made.spec O (code a)) fun z => by
    have h1 := evAfter (v := pair (code a) z.w) (c' := .comp .snd .fst) (loadMat.spec O.library a.2) rfl
    have h2 := h1.via (ev_snd z.ok) (image_fast.spec O.library a.2 z.a)
    have h3 : Ev O.library (pair (code a) z.w) a (fun x w => w = code x) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    exact (h3.two h2.store).comp fun _ ⟨_, _, e, p, p'⟩ => by
      subst e p p'; exact start_made.spec _ (a, image a.2 z.a)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem size_seed (a : Rho × Mat) : (code a).size ≤ 2 ^ 18 := by
  have := size_instance (a, 0); change (code a).size + _ + 1 ≤ _ at this; omega

/-! ## Last steps -/
/-- The arguments of the verifier, from a forgery's code and the state. -/
theorem stateArgs_made : Made 1500 fun c => ∀ E (a : Bytes × Sig) s t, state s t → Ev E (pair (code a) t) (PK.of s.1.1 s.1.2, a.1, a.2)
    (both pkey (both (sized (code a).size) (sigOf (code a).size))) c 9000000 :=
  ⟨_, fun E a s _ ⟨tbl, zs, kw, e, _, _, h⟩ => by
    subst e
    have h1 : Ev E (pair (code a) (pair tbl (pair zs kw))) s.1 held (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, h, le_rfl⟩
    have h2 : Ev E (pair (code a) (pair tbl (pair zs kw))) (PK.of s.1.1 s.1.2) pkey _ _ :=
      h1.once (f := fun k => PK.of k.1 k.2) fun _ => by unfold PK.of; infer_instance
    have h3 : Ev E (pair (code a) (pair tbl (pair zs kw))) (PK.of s.1.1 s.1.2, a.1, a.2)
      (both pkey (both (sized (code a).size) (sigOf (code a).size))) _ _ :=
      (h2.two (evAfter (c' := .fst) (forgery_made.spec E a) rfl)).as fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨p, p'⟩
    exact h3.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem recomputeOver_made : Made 17500 fun c => ∀ (O : Oracles) (B : ℕ) (k : PK) (msg : Bytes) (g : Sig) T w,
    both (both pkey (both (sized B) (sigOf B))) values ((k, msg, g), T) w → Ex O.library 0 O.port w (recompute (layered O T) k msg g)
      (both (sized 514) (both w1vec ball)) c (439000000 + 3 * O.fix + 16200 * O.slope + 20 * B + 2 * (O.slope * B)) := by
  apply Exists.intro
  refine ⟨fun O B k msg g T w p => ?_, ?_⟩
  · exact (Ex.once (x := ((k, msg, g), T)) (fun z => recompute (layered O z.2) z.1.1 z.1.2.1 z.1.2.2) (ev_id p) fun z => by
      unfold recompute digest take; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul, Steps.appSteps]; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- The difference of two responses, with its image. -/
def short (A : Mat) (z : Vec 5 Fq) (o : Option (Vec 5 Fq)) : Vec 5 Fq × Vec 6 Fq := (z - o.getD z, -A.app (z - o.getD z))
theorem short_made : Made 5500 fun c => ∀ E A z o w, both mat (both (vec 5) (maybe (vec 5))) (A, z, o) w →
    Ev E w (short A z o) (sized 71000) c 310000000 :=
  ⟨_, fun E A z o w p => by
    have h1 : Ev E w (A, z - o.getD z) (both mat (vec 5)) _ _ :=
      (ev_id p).once (f := fun y => (y.1, y.2.1 - y.2.2.getD y.2.1)) fun _ => inferInstance
    have h2 : Ev E w (z - o.getD z, -A.app (z - o.getD z)) (both (vec 5) (vec 6)) _ _ :=
      h1.once (f := fun y => (y.2, -y.1.app y.2)) fun _ => inferInstance
    have h3 : Ev E w (short A z o) (sized 71000) _ _ := h2.comp fun u q =>
      (((⟨_, _, rfl, q.1, le_rfl⟩ : Ev E u _ (vec 5) .fst 1).store.two (⟨_, _, rfl, q.2, le_rfl⟩ : Ev E u _ (vec 6) .snd 1).store).as fun _ ⟨_, _, e, a, b⟩ => by
        subst e a b
        have := size_six (-A.app (z - o.getD z)); have b : (code (z - o.getD z)).size ≤ 32001 := (Small.out _).trans (by decide +kernel)
        exact ⟨rfl, by simp only [Val.size]; omega⟩)
    exact h3.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem pick_made : Made 11000 fun c => ∀ E (r : Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ)) A z (T : Written) u₁ u₂ u₃ u₄,
    both (sized 514) (both w1vec ball) r u₁ → mat A u₂ → vec 5 z u₃ → responses T u₄ → Ev E (pair u₁ (pair u₂ (pair u₃ u₄)))
      (short A z ((T.lookup (r.1 ++ w1Encode r.2.1)).map (·.2.z))) (sized 71000) c 314000000 :=
  ⟨_, fun E r A z T u₁ u₂ u₃ u₄ p₁ p₂ p₃ p₄ => by
    have h1 : Ev E (pair u₁ (pair u₂ (pair u₃ u₄))) r.1 (sized 514) (.comp .fst .fst) 3 := ⟨_, _, rfl, p₁.1, le_rfl⟩
    have h2 : Ev E (pair u₁ (pair u₂ (pair u₃ u₄))) r.2.1 w1vec (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, p₁.2.1, le_rfl⟩
    have h3 := (inferInstance : Ev E (pair u₁ (pair u₂ (pair u₃ u₄))) (r.1 ++ w1Encode r.2.1) (sized _) _ _)
    have h4 : Ev E (pair u₁ (pair u₂ (pair u₃ u₄))) T responses (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, p₄, le_rfl⟩
    have h5 : Ev E (pair u₁ (pair u₂ (pair u₃ u₄))) ((T.lookup (r.1 ++ w1Encode r.2.1)).map (·.2.z)) (maybe (vec 5)) _ _ :=
      h4.op .get h3 fun _ _ p p' => ⟨p'.1 ▸ p _, Nat.mul_le_mul_left 2 p'.2⟩
    have h6 : Ev E (pair u₁ (pair u₂ (pair u₃ u₄))) A mat (.comp .fst .snd) 3 := ⟨_, _, rfl, p₂, le_rfl⟩
    have h7 : Ev E (pair u₁ (pair u₂ (pair u₃ u₄))) z (vec 5) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, p₃, le_rfl⟩
    exact ((h6.two (h7.two h5)).comp fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => by
      subst e e'; exact short_made.spec E A z _ _ ⟨p, p', p''⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def lastMsis (O : Oracles) (a : Bytes × Sig) (s : Instance × Written) : Prog O.Q O.R (Vec 5 Fq × Vec 6 Fq) :=
  (fun r => short s.1.1.2 a.2.z ((s.2.lookup (r.1 ++ w1Encode r.2.1)).map (·.2.z))) <$>
    recompute (layered O s.2) (.of s.1.1 s.1.2) a.1 a.2
/-- On ((forgery, state), arguments of the verifier). -/
def msisCode : Code := .comp (.comp pick_made.code (.pair .snd (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .snd .fst))))
    (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst))))))))
  (.pair .id (.comp recomputeOver_made.code (.pair .snd (.comp .fst (.comp .snd .fst)))))
instance : Sized msisCode 28600 := ⟨by unfold msisCode; exact Sized.out.trans (by decide +kernel)⟩
theorem lastMsis_ex (a : Bytes × Sig) {s t} (hs : state s t) : Ex O.library 0 O.port (pair (code a) t) (lastMsis O a s) (sized 71000)
    (.comp msisCode (.pair .id stateArgs_made.code))
    (767000000 + 4 * O.fix + 23000 * O.slope + 20 * (code a).size + 2 * (O.slope * (code a).size)) := by
  have args := stateArgs_made.spec O.library a s t hs
  obtain ⟨tbl, zs, kw, rfl, h1, h2, h3⟩ := hs
  refine Ex.mono (Ex.from (r' := sized 71000)
    (n' := 757000000 + 3 * O.fix + 16200 * O.slope + 20 * (code a).size + 2 * (O.slope * (code a).size))
    ((ev_id (r := fun _ w => w = pair (code a) (pair tbl (pair zs kw))) (x := ()) rfl).two args) fun _ ⟨_, y, e, p, q⟩ => ?_)
    (fun _ _ => id) (by omega)
  subst e p
  have := Ex.mapBy (f := fun r : Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ) =>
      short s.1.1.2 a.2.z ((s.2.lookup (r.1 ++ w1Encode r.2.1)).map (·.2.z)))
    ((recomputeOver_made.spec O (code a).size _ a.1 a.2 s.2 (pair y tbl) ⟨q, h1.1⟩).after
      (v := pair (pair (code a) (pair tbl (pair zs kw))) y) (c' := .pair .snd (.comp .fst (.comp .snd .fst))) (k := 7) rfl)
    fun r => evAfter (k := 33) (c' := .pair .snd (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .snd .fst))))
      (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))))))
      (pick_made.spec _ r.a s.1.1.2 a.2.z s.2 r.w _ _ zs r.ok q.1.2.1 q.2.2.2.1 h2) rfl
  exact this.mono (fun _ _ => id) (by omega)

/-! ## The theorem -/
theorem Oracles.steps_ge (O : Oracles) (L qs : ℕ) {k w : ℕ} (h : k ≤ w) : 320000000 + 2 ^ 18 + (qs * O.signing L w +
    (767000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k) + k + 71000)) ≤ O.steps L qs w := by
  have e : 4 * O.toll (w + 2 ^ 14) = O.g * (4 * ((w + 2 ^ 14) / 1088)) + 4 * O.fix := by unfold Oracles.toll Oracles.fix; ring
  have e' : O.toll (2 ^ 11) = O.g + O.fix := by unfold Oracles.toll Oracles.fix; norm_num; ring
  have h1 := O.slope_le (23000 + 2 * k); have h2 := O.slope_le (16200 + w); have h3 := O.slope_le 388
  have g1 : O.g * ((23000 + 2 * k) / 1088 + 1) ≤ O.g * (4 * ((w + 2 ^ 14) / 1088)) := Nat.mul_le_mul_left _ (by omega)
  have g2 : O.g * ((16200 + w) / 1088 + 1) ≤ O.g * (4 * ((w + 2 ^ 14) / 1088)) := Nat.mul_le_mul_left _ (by omega)
  have one : L * (594000100 + O.fix + 388 * O.slope) ≤ L * (2 ^ 30 + O.toll (2 ^ 11)) := Nat.mul_le_mul_left _ (by omega)
  have ans : O.signing L w ≤ (L + 2) * (2 ^ 30 + O.toll (2 ^ 11)) + 2 ^ 7 * w + 4 * O.toll (w + 2 ^ 14) := by
    unfold Oracles.signing; rw [Nat.mul_add O.slope] at h2; rw [Nat.add_mul L]; omega
  have := Nat.mul_le_mul_left qs ans
  unfold Oracles.steps
  rw [Nat.mul_add O.slope, show O.slope * (2 * k) = 2 * (O.slope * k) by ring] at h1
  rw [Nat.add_one_mul qs, Nat.add_mul L] at *
  omega
deriving instance Countable for Val
theorem stock_of (h : Common.Ladder.StockFromLatticesRules) : StockFromLattices := fun L hL => by
  refine ⟨simulating L hL start_made.code (.comp (accepts_made 55 (by decide)).code stateArgs_made.code),
    simulating L hL start_made.code (.comp target_made.code stateArgs_made.code),
    simulating L hL drawn_made.code (.comp msisCode (.pair .id stateArgs_made.code)),
    (size_simulating ..).trans ((Nat.add_le_add_right (Nat.add_le_add Sized.out Sized.out) _).trans (by decide)),
    (size_simulating ..).trans ((Nat.add_le_add_right (Nat.add_le_add Sized.out Sized.out) _).trans (by decide)),
    (size_simulating ..).trans ((Nat.add_le_add_right (Nat.add_le_add Sized.out Sized.out) _).trans (by decide)),
    fun O ν qs w B hB hw => ?_⟩
  have hq (k) : Law.Calls Sum.isRight (B k) qs := by simpa using hB k
  have : ∀ z, Countable (O.V z) := fun z => (O.answer_inj z).countable
  have first (i : Instance) := (Ex.pure (δ := 0) (J := O.port) (h := start_made.spec O.library i)).mono (n' := 320000000)
    (fun _ _ => id) (by decide)
  have one := simulates (O := O) (α' := Prop) L hL (last := fun (a : Bytes × Sig) s => accepts O.hash 55 (.of s.1.1 s.1.2) a.1 a.2)
    (b := 71000) (n' := fun k => 767000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) size_instance first
    (fun a s t u => by
      have := Ex.from (stateArgs_made.spec O.library a s t u) ((accepts_made 55 (by decide)).spec O (code a).size _ a.1 a.2)
      exact this.mono (fun _ _ => sized_le (by decide)) (by omega)) (fun k => O.steps_ge L qs) hq (fun k => (hw k).1) fun k => (hw k).2
  have two := simulates (O := O) (α' := World.Target) L hL
    (last := fun (a : Bytes × Sig) s => recompute O.hash (.of s.1.1 s.1.2) a.1 a.2 >>= fun r => pure (r.1, r.2.1, a.2.z))
    (b := 71000) (n' := fun k => 767000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) size_instance first
    (fun a s t u => by
      have := Ex.from (stateArgs_made.spec O.library a s t u) (target_made.spec O (code a).size _ a.1 a.2)
      exact this.mono (fun _ _ => sized_le (by decide)) (by omega)) (fun k => O.steps_ge L qs) hq (fun k => (hw k).1) fun k => (hw k).2
  have three := simulates (O := O) (α' := Vec 5 Fq × Vec 6 Fq) L hL (last := lastMsis O) (b := 71000)
    (n' := fun k => 767000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) size_seed (drawn_made.spec O)
    (fun a s t u => lastMsis_ex a u) (fun k => O.steps_ge L qs) hq (fun k => (hw k).1) fun k => (hw k).2
  have e₁ := mlwe_same (W := .romWith ν) (χ := Stock.key) (D' := toMlwe (.romWith ν) true 55 (toKeyOnly ν L B)) fun a t =>
    (one.2 (a, t)).trans (.of_eq ((congrArg (Prog.bind · _) (serve_simul (ν := ν) L (a, t) (B (a, t)) [])).trans
      ((Law.map_bind ..).trans (Law.map_bind Prod.fst ((B (a, t)).serve (simHost ν L (a, t)) [])
        fun r => accepts O.hash 55 (.of a t) r.1 r.2).symm)))
  have e₂ := stmsis_same (W := .romWith ν) (b₁ := 724481) (b₂ := 724481) (B' := toStmsis (.romWith ν) true (toKeyOnly ν L B)) fun a t =>
    (two.2 (a, t)).trans (.of_eq ((congrArg (Prog.bind · _) (serve_simul (ν := ν) L (a, t) (B (a, t)) [])).trans
      ((Law.map_bind ..).trans (Law.map_bind Prod.fst ((B (a, t)).serve (simHost ν L (a, t)) [])
        fun r => recompute O.hash (.of a t) r.1 r.2 >>= fun y => pure (y.1, y.2.1, r.2.z)).symm)))
  have e₃ := msis_same (W := .romWith ν) (b₁ := 1048182) (b₂ := 1047554) (B' := toMsisStrong ν Stock.key L B) fun a =>
    (three.2 a).trans (.of_eq (congrArg (Prog.draw Stock.key) (funext fun s => by
      refine (congrArg (Prog.bind · _) (serve_simul (ν := ν) L (a, image a.2 s) (B (a, image a.2 s)) [])).trans
        ((Law.map_bind ..).trans (congrArg (Prog.bind _) (funext fun r => ?_)))
      change lastMsis O r.1 ((a, image a.2 s), r.2) = Prog.bind (recompute (overlay ν r.2) _ r.1.1 r.1.2) _
      rw [overlay_layered]
      refine congrArg (Prog.bind _) (funext fun y => congrArg Prog.ret ?_)
      change short a.2 r.1.2.z ((r.2.lookup (y.1 ++ w1Encode y.2.1)).map (·.2.z)) = _
      cases r.2.lookup (y.1 ++ w1Encode y.2.1) <;> rfl)))
  refine ⟨one.1, two.1, three.1, fun v hv => ?_⟩
  have H := h O.Z O.V ν L qs B v hv hB
  have e := congrArg₂ (· + ·) e₁ e₂
  exact ⟨H.1.trans_eq (congrArg (stockBound v L qs · + 1 / 2 ^ 395) e.symm),
    H.2.trans_eq (congrArg (stockBound v L qs · + 1 / 2 ^ 395) (congrArg₂ (· + ·) e e₃).symm)⟩
theorem stockSteps : StockSteps := fun O hρ hg => by
  have a : O.toll (2 ^ 11) ≤ 3 * 2 ^ 20 := by unfold Oracles.toll; rw [hρ]; norm_num; omega
  have b : O.toll (2 ^ 20 + 2 ^ 14) ≤ 980 * 2 ^ 20 := by unfold Oracles.toll; rw [hρ]; norm_num; omega
  unfold Oracles.steps
  omega
end Cost.Ladder
