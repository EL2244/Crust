import Common.KeyOnly.Statement.Shared
import Common.KeyOnly.Proof.Wrap
import Common.KeyOnly.Proof.Varying
import Common.KeyOnly.Proof.Unguarded
/-! # Further random oracles: proof -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

/-! ## The hash kept private, so that the further oracles can be fixed -/
def veiled : PW V α → Table → Prog Z V α
  | .ret a, _ => .ret a
  | .draw p k, T => .draw p fun b => veiled (k b) T
  | .ask (.inl x) k, T => match T x with
    | some v => veiled (k v) T
    | none => .draw (unif Out) fun v => veiled (k v) (update T x (some v))
  | .ask (.inr z) k, T => .ask z fun v => veiled (k v) T
theorem fixed_veiled (g : (z : Z) → V z) (p : PW V α) (T : Table) : fixed g (veiled p T) = law (fix g p) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with x | z
    · show _ = law (.ask x fun v => fix g (k v)) T
      rw [veiled, law]
      cases T x with
      | some v => exact ih v T
      | none => exact congrArg _ (funext fun v => (ih v _).trans (by congr!))
    · exact ih (g z) T
theorem lazy_veiled (ν : (z : Z) → PMF (V z)) (μ : (c : Bytes ⊕ Z) → PMF (Two (fun _ => Out) V c)) (h1 : ∀ x, μ (.inl x) = unif Out)
    (h2 : ∀ z, μ (.inr z) = ν z) (p : PW V α) (T : Table) (T' U) (e1 : ∀ x, U (.inl x) = T x) (e2 : ∀ z, U (.inr z) = T' z) :
    lazy ν (veiled p T) T' = lazy μ p U := by
  induction p generalizing T T' U with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T T' U e1 e2)
  | ask x k ih =>
    rcases x with x | z
    · rw [veiled, lazy, e1]
      cases T x with
      | some v => exact ih v T T' U e1 e2
      | none =>
        show PMF.bind (unif Out) _ = PMF.bind (μ (.inl x)) _
        rw [h1]
        refine congrArg (PMF.bind (unif Out)) (funext fun v => ih v _ T' (@update _ _ (fun _ _ => propDecidable _) U (.inl x) (some v)) (fun y => ?_)
          fun z => (@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp) _ _).trans (e2 z))
        by_cases e : y = x
        · subst e; simp only [update_self]
        · rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa using e), update_of_ne e, e1]
    · rw [veiled, lazy, lazy, e2]
      cases T' z with
      | some v => exact ih v T T' U e1 e2
      | none =>
        show PMF.bind (ν z) _ = PMF.bind (μ (.inr z)) _
        rw [h2]
        refine congrArg (PMF.bind (ν z)) (funext fun v => ih v T _ (@update _ _ (fun _ _ => propDecidable _) U (.inr z) (some v))
          (fun y => (@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp) _ _).trans (e1 y)) fun y => ?_)
        by_cases e : y = z
        · subst e; simp only [update_self]
        · rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa using e), update_of_ne e, e2]
/-- An affine bound for each function in place of the further oracles holds beside the oracles. -/
theorem lift_side [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : PW V Prop} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ g, Pr (fix g p) ≤ a * Pr (fix g p') + b) : (World.romWith ν).Pr p ≤ a * (World.romWith ν).Pr p' + b := by
  have e (p : PW V Prop) : (World.romWith ν).Pr p = (lazy ν (veiled p fun _ => none) (fun _ => none) True).toReal :=
    congrArg (fun q : PMF Prop => (q True).toReal) ((Ladder.law_random _ p).trans
      (lazy_veiled ν _ (fun _ => rfl) (fun _ => rfl) p _ _ _ (fun _ => rfl) fun _ => rfl).symm)
  have := Whole.lift ν (veiled p fun _ => none) (veiled p' fun _ => none) (pure False) (pure False) (.ofReal a) (.ofReal b) fun g => by
    rw [fixed_veiled, fixed_veiled, show fixed g (pure False) True = 0 from (pure_true False).trans (ind_neg not_false), add_zero,
      add_zero, ← ENNReal.ofReal_toReal (law_top (fix g p)), ← ENNReal.ofReal_toReal (law_top (fix g p')),
      ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (by positivity) hb]
    exact ENNReal.ofReal_le_ofReal (h g)
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero] at this
  have := toReal_le_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) ENNReal.ofReal_ne_top this
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ← e, ← e] at this

/-! ## The games under a fixed function -/
variable (g : (z : Z) → V z) (F : Shared V) (C : Caps)
theorem fix_onHash (p : P α) : fix g (onHash p) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
def settle : (x : (Bytes ⊕ Z) ⊕ F.Call) →
    Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Two (Two (fun _ => Out) V) F.Reply x)
  | .inl (.inl x) => call (R := Two (fun _ => Out) F.Reply) (.inl x)
  | .inl (.inr z) => pure (g z)
  | .inr c => call (R := Two (fun _ => Out) F.Reply) (.inr c)
theorem fix_serve {σ : Type} (h : (x : (Bytes ⊕ Z) ⊕ F.Call) → σ → PW V (Two (Two (fun _ => Out) V) F.Reply x × σ)) (h')
    (e : ∀ x s, fix g (h x s) = (settle g F x).serve h' s) (A : F.Forger) (s : σ) :
    fix g (A.serve h s) = (A.via (settle g F)).serve h' s := by
  rw [fix, via_serve, serve_via]; exact congrArg (A.serve · s) (funext₂ e)
theorem fix_game (A : F.Forger) : fix g (F.game C A) = game (F.at g) C (A.via (settle g F)) := by
  have e (k : Key) := fix_serve g F (F.host C k) (host (F.at g) C k) (by
    rintro ((x | z) | c) s
    · rfl
    · rfl
    · refine Eq.trans ?_ (bind_ret _).symm
      rw [Shared.host, host]
      simp only [fix]
      rw [via_map, via_serve, serve_via]
      refine congrArg (_ <$> Prog.serve · _ s.2) (funext₂ ?_)
      rintro (y | z) l
      · exact (fix_onHash g _).trans (bind_ret _).symm
      · rfl) A
  have e' {α} (p : P α) := fix_onHash g p
  unfold fix at e e' ⊢
  simp only [Shared.game, game, via_bind, via_sample, via_pure, e, e']
theorem fix_gameAll (A : F.Forger) : fix g (F.gameAll C A) = gameAll (F.at g) C (A.via (settle g F)) := by
  have e (k : Key) := fix_serve g F (F.hostAll C k) (hostAll (F.at g) C k) (by
    rintro ((x | z) | c) s
    · rfl
    · rfl
    · refine Eq.trans ?_ (bind_ret _).symm
      rw [Shared.hostAll, hostAll]
      simp only [fix]
      rw [via_map, via_serve, serve_via]
      refine congrArg (_ <$> Prog.serve · _ s.2) (funext₂ ?_)
      rintro (y | z) l
      · exact (fix_onHash g _).trans (bind_ret _).symm
      · rfl) A
  have e' {α} (p : P α) := fix_onHash g p
  unfold fix at e e' ⊢
  simp only [Shared.gameAll, gameAll, via_bind, via_sample, via_pure, e, e']
theorem fix_toNma (A : F.Forger) (k : Public) : fix g (F.toNma A k) = toNma (F.at g) (A.via (settle g F)) k := by
  have e' {α} (p : P α) := fix_onHash g p
  rw [Shared.toNma, toNma, ← fix_serve g F (F.simHost k) (simHost (F.at g) k), fix, via_map, fix]
  rintro ((x | z) | c) s
  · refine Eq.trans ?_ (bind_ret _).symm
    rw [Shared.simHost, simHost, fix, via_map]; exact congrArg _ (e' _)
  · rfl
  · refine Eq.trans ?_ (bind_ret _).symm
    unfold fix at e' ⊢
    simp only [Shared.simHost, simHost, via_bind, via_pure, e', via_via, fix]
    congr 2; funext y; cases y <;> rfl
def forgingWith (χ : PMF Pair) (A : F.Forger) : PW V Prop := do
  let k ← sample (ideal χ); let a ← F.toNma A k.pub
  onHash (accepts call 55 k.pub.pk a.1 a.2)
theorem fix_forging (χ) (A : F.Forger) : fix g (forgingWith F χ A) = forging (F.at g) χ (A.via (settle g F)) := by
  have e := fix_toNma g F A
  have e' {α} (p : P α) := fix_onHash g p
  unfold fix at e e' ⊢
  simp only [forgingWith, forging, via_bind, via_sample, e, e']
theorem forgingWith_eq (ν : (z : Z) → PMF (V z)) (χ) (A : F.Forger) :
    (World.romWith ν).Pr (forgingWith F χ A) = (World.romWith ν).nma true χ 55 (F.toNma A) := by
  refine Eq.trans ?_ (Ladder.nma_eq (W := World.romWith ν) true χ 55 (F.toNma A)).symm
  simp only [forgingWith, onHash, via_accepts', via_call]
  refine Ladder.Same.pr ?_ _
  refine Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun a => ?_)
  exact Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun s => Ladder.Same.sample_pure _ _)
theorem settled {A : F.Forger} {N : ℕ} {v : Gains} (sends : Sends Sum.isLeft (fun _ : Unit => A) N)
    (bounds : v.Bounds Sum.isLeft fun _ : Unit => A) : Sends Sum.isLeft (fun _ : Unit => A.via (settle g F)) N ∧
    v.Bounds Sum.isLeft fun _ : Unit => A.via (settle g F) := by
  have e : A.via (settle g F) = wrapped (pure ()) (fun x s => (·, s) <$> settle g F x) (fun a _ => pure a) A := by
    rw [wrapped, pure_bind, serve_still, bind_map_left, bind_pure]
  have profile : (wrap (α' := Bytes × Sig) (pure ()) (fun x s => (·, s) <$> settle g F x) fun a _ => pure a).Profile
      Sum.isLeft Sum.isLeft fun k => k := by
    rintro ((x | z) | c) s h
    · exact ⟨.ask (.inl (.inl x)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    · exact ⟨.ret (g z), rfl, fun _ => trivial⟩
    · cases h
  have pass := Pass.passes _ _ _ _ _ _ _ _ _ _ _ _ profile
  have under : v.under (fun k => k) (0 * N + 0) = v := by cases v; simp [Gains.under]
  rw [e, ← run_wrap]
  refine ⟨?_, under ▸ pass.1 ⟨()⟩ _ v _ (own_wrap trivial sends ?_ fun _ _ => trivial) bounds⟩
  · refine (show 1 * N + 0 = N by omega) ▸ pass.2.1 _ _ (own_wrap trivial sends ?_ fun _ _ => trivial)
    rintro (x | c) s h
    exacts [absurd rfl h, ⟨le_rfl, fun _ => trivial⟩]
  · rintro (x | c) s h
    exacts [absurd rfl h, ⟨le_rfl, fun _ => trivial⟩]
/-- The root form lies under a line that touches it at `b`. -/
theorem near_line {a t b x : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hb : 0 < b) (hx : 0 ≤ x) (h : √a ≤ √t + x) :
    a ≤ (1 + x / √b) * t + (x * √b + x ^ 2) := by
  have r := Real.sqrt_pos.2 hb
  have h1 : a ≤ (√t + x) ^ 2 := by rw [← Real.sq_sqrt ha]; exact pow_le_pow_left₀ (Real.sqrt_nonneg a) h 2
  have h2 : 2 * √t ≤ t / √b + √b := by
    rw [div_add' _ _ _ r.ne', le_div_iff₀ r]; nlinarith [sq_nonneg (√t - √b), Real.sq_sqrt ht]
  have h3 := mul_le_mul_of_nonneg_left h2 hx
  have h4 : x * (t / √b) = x / √b * t := by ring
  nlinarith [Real.sq_sqrt ht]
theorem ordinaryShared : OrdinaryShared := by
  intro Z V _ ν F C χ good l κ y A v N w ok prem hκ ratio hε sends bounds hy bound n hX hE
  obtain ⟨pos, -, c, d, hc, hd, line, touch⟩ := tangent ok hy
  set bad := (F.key.toOuterMeasure {k | ¬ good k}).toReal
  have hbad : 0 ≤ bad := ENNReal.toReal_nonneg
  set X := v.freshX 1 n C.Q C.ε
  set E := v.freshE 1 n C.Q C.ε
  set u := v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 with hu
  set b := chain l y + bad + E
  have hb : 0 < b := by positivity
  have r := Real.sqrt_pos.2 hb
  have clash (g) := clash_le (F := F.at g) (A.via (settle g F)) χ (F.simStart, [], fun _ => none) (simHost (F.at g)) (·.2.1) (·.2.2)
    (fun _ _ _ => rfl) rfl (spends_simHost (prem g).2.sim) (settled g F sends bounds).1 (settled g F sends bounds).2
  have hu0 : 0 ≤ u := by
    obtain ⟨g⟩ : Nonempty ((z : Z) → V z) := ⟨fun z => (ν z).support_nonempty.some⟩
    exact add_nonneg (le_trans ENNReal.toReal_nonneg (clash g)) (by positivity)
  have all := lift_side ν (p := F.game C A) (p' := forgingWith F χ A) (a := (1 + X / √b) * (c * κ))
    (b := (1 + X / √b) * (c * (κ * u) + d + bad + E) + (X * √b + X ^ 2)) (by positivity) (by positivity) fun g => by
      rw [fix_game, fix_forging]
      have near := near_bare (F := F.at g) C (A.via (settle g F))
        (p := fun b => if b then written (F.at g) C (A.via (settle g F)) else game (F.at g) C (A.via (settle g F))) false
        (fun b g => by cases b; exacts [played_false .., played_true ..]) (some_key.map (·, F.start, []))
        (profile_relaying C (toRedraw (F.at g) C).last) (steps_relaying C (prem g).2.step _ fun a s =>
          (Prog.Calls.accepts calls_look ..).map.mono (by omega)) hε (settled g F sends bounds).1 (settled g F sends bounds).2
      have w1 := lift_real (key := F.key) (good := good) hc hκ hd fun H =>
        fixed_swap (F := F.at g) (A.via (settle g F)) H (prem g).1 ratio hc hd line
      have w2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (clash g) (looping_le (χ := χ))) hκ) hc
      have w3 := near_line ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg hE) hb hX near
      have w4 : Pr (written (F.at g) C (A.via (settle g F))) + E ≤
          c * κ * Pr (forging (F.at g) χ (A.via (settle g F))) + (c * (κ * u) + d + bad + E) := by
        change c * (κ * (Pr (clashing (F.at g) χ (A.via (settle g F))) + _)) ≤ c * (κ * u) at w2
        linarith
      refine le_trans w3 ((add_le_add_left (mul_le_mul_of_nonneg_left w4 (by positivity)) _).trans (le_of_eq (by ring)))
  rw [forgingWith_eq] at all
  have w5 : c * κ * (World.romWith ν).nma true χ 55 (F.toNma A) + (c * (κ * u) + d + bad + E) ≤ b := by
    have := mul_le_mul_of_nonneg_left bound hc
    rw [add_assoc, ← hu] at this
    simp only [b]; linarith
  have w6 := mul_le_mul_of_nonneg_left w5 (show 0 ≤ 1 + X / √b by positivity)
  have w7 : (1 + X / √b) * b + (X * √b + X ^ 2) = (√b + X) ^ 2 := by
    have := Real.sq_sqrt hb.le
    field_simp; nlinarith
  exact Real.sqrt_le_iff.2 ⟨by positivity, by rw [← w7]; linarith⟩
theorem unguardedShared : UnguardedShared := fun Z V _ ν F C good A fresh => by
  simpa only [one_mul] using lift_side ν (p := F.gameAll C A) (p' := F.game C A) zero_le_one ENNReal.toReal_nonneg fun g => by
    rw [fix_gameAll, fix_game, one_mul]; exact (unguarded (F.at g) C good _ (fresh g)).1
end Common.KeyOnly
