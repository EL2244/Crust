import Common.Ladder.Proof.RulesHid
/-! # The simulator's game, collisions of `μ`, and the runs of the real game and of the reductions -/
noncomputable section
namespace Common.Ladder.Rules
open Classical Function Sim Hop
open scoped ENNReal
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (μ : PMF (Rho × Mat)) (χ : PMF Pair) (L : ℕ) {γ : Type} (test : Test γ)

abbrev WP (V : Z → Type) := Prog (Bytes ⊕ Z) (WR V)
def hashW (x : Bytes) : WP V Out := .ask (.inl x) .ret
def seen (T : Written) (x : Bytes) : WP V Out := overlay ν T x
def attempts (p : Pub) (mu : Bytes) (T : Written) (j : ℕ) : WP V (Option Sig × Written) := simAttempts ν p.1.2 p.2 mu T j
abbrev SS := Pub × Bytes × Written × Log
def simFirst : WP V (Pub × SS) := sample (keys μ χ) >>= fun k => hashW (pkOf (pub k)).encode >>= fun tr =>
  pure (pub k, pub k, take 64 tr, [], [])
def simStep : (x : Ask Z) → SS → WP V (Reply V x × SS)
  | .inl (.inl y), s => (·, s) <$> seen ν s.2.2.1 y
  | .inl (.inr z), s => (·, s) <$> .ask (.inr z) .ret
  | .inr m, s => digest (seen ν s.2.2.1) (pkOf s.1) m >>= fun mu =>
      (fun r => (r.1, s.1, s.2.1, r.2, (m, r.1) :: s.2.2.2)) <$> attempts ν s.1 mu s.2.2.1 L
def simLast (f : Bytes × γ) (s : SS) : WP V Bool :=
  (· && decide (s.2.1 ≠ (pkOf s.1).encode.take 64)) <$> verdict (seen ν s.2.2.1) test s.1 f s.2.2.2
abbrev simGame : Game Pub (Reply V) (Bytes × γ) := .on (νW ν) (simFirst μ χ) (simStep ν L) (simLast ν test)
def mark : (z : Bytes ⊕ Z) → WR V z → Bytes | .inl _, y => take 64 y | .inr _, _ => []
def points (f : Bytes × γ) (s : SS) : List (Bytes ⊕ Z) := (inputs s.2.1 (pkOf s.1) f s.2.2.2).map .inl

/-! ## Counts, and the rule on collisions -/
theorem law_lower {c : Bytes ⊕ Z → Bool} {p : WP V α} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls (onSide c) (lower p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_lower {c : Bytes ⊕ Z → Bool} {p : WP V α} {n : ℕ} {P} (h : Law.Spends c p n P) :
    Law.Spends (onSide c) (lower p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem law_over (T x) : Law.Calls Sum.isLeft (seen ν T x) 1 := law_calls_of_calls (calls_overlay T x)
theorem law_reads (l : List (Bytes ⊕ Z)) : Law.Calls Sum.isLeft (reads (V := WR V) l) l.length := by
  induction l with
  | nil => trivial
  | cons z l ih => exact ⟨(Bool.toNat_le _).trans (by simp), fun _ => Law.calls_map.2 (Law.calls_mono ih (by
      have := Bool.toNat_le z.isLeft; simp only [List.length_cons]; omega))⟩
theorem sim_profile : (simGame ν μ χ L test).Profile Sum.isLeft (fun _ => false) fun _ => 1 := by
  rintro ((y | z) | m) s h
  · refine ⟨lower (seen ν s.2.2.1 y), Hop.via_map .., fun k => weigh_plain ?_⟩
    unfold seen overlay
    cases s.2.2.1.lookup y
    exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
  · exact ⟨.ask (.inr (.inr z)) .ret, rfl, fun k => ⟨le_rfl, fun _ => trivial⟩⟩
  · cases h
theorem sim_own {B : Asker V γ} {qs : ℕ} (hB : Sends Sum.isLeft B qs) (fin) :
    ((simGame ν μ χ L test).ending Sum.isLeft points fin).Own Sum.isLeft (onSide Sum.isLeft) B ((2 * L + 3) * qs + 7) := by
  obtain ⟨-, b, u⟩ := Pass.owns _ _ _ _ _ _ _ _ ((simGame ν μ χ L test).ending Sum.isLeft points fin) Sum.isLeft
    (onSide Sum.isLeft) B qs hB
  refine b (fun s j => (L + 3) * j + 6 + s.2.2.2.length) _ ⟨fun _ k _ => ⟨Nat.le_add_left 1 (_ + 6), fun _ => ?_⟩, ?_, fun a s j => ?_⟩
  · show (L + 3) * qs + 6 + 0 ≤ (2 * L + 3) * qs + 7 - 1
    have : (L + 3) * qs ≤ (2 * L + 3) * qs := Nat.mul_le_mul_right _ (by omega)
    omega
  · rintro ((y | z) | m) s j h
    · exact absurd rfl h
    · exact absurd rfl h
    · refine spends_lower (Law.spends_bind.2 (Law.spends_of_calls (law_digest (law_over ν _) _ _) (by omega) fun mu r l => ?_))
      refine Law.spends_map.2 (Law.spends_of_calls (law_calls_of_calls (calls_simAttempts _ _ _ _ L))
        (by rw [Nat.mul_succ] at l; omega) fun _ _ l' => ?_)
      rw [Nat.mul_succ] at l
      show (L + 3) * j + 6 + (s.2.2.2.length + 1) ≤ _
      omega
  · refine calls_le (law_lower (Law.calls_map.2 (law_verdict test (law_over ν _) _ _ _))) (fun _ =>
      Law.calls_map.2 (law_lower (Law.calls_mono (m := s.2.2.2.length + 2) (law_reads _)
        ((List.length_filter_le _ _).trans (by simp [points, inputs]))))) (by omega)
theorem take_mass (b : Bytes) : mean (unif Out) (fun y => ind (take 64 y = b)) ≤ .ofReal (1 / 2 ^ 512) := by
  refine (mean_take_set 64 (by omega) {b} 1 (by simp)).trans_eq ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Nat.cast_one, one_div]
abbrev endGame := (simGame ν μ χ L test).ending Sum.isLeft points fun b l => b ∧ Apart mark l
theorem sim_collide {B : Asker V γ} {qs : ℕ} {v : Gains} (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B qs) :
    (simGame ν μ χ L test).chance B ≤ (endGame ν μ χ L test).chance B + v.collide 1 ((2 * L + 3) * qs + 7) (1 / 2 ^ 512) := by
  refine ((((Rule.collides plays fixes splits _ _ _ _ (simGame ν μ χ L test) Sum.isLeft Sum.isLeft B).2 v 1 _
    (sim_profile ν μ χ L test) hv).1 _ mark _ (by positivity) ?_).2 points (sim_own ν μ χ L test hB _)).2
  rintro (x | z) (x' | z') y' h h' -
  · rw [← mean_ind]; exact take_mass _
  · cases h'
  all_goals cases h

/-! ## Values at fixed oracles -/
variable {g : (x : Bytes ⊕ Z) → WR V x}
theorem fx_hashW (x F) : fx g (hashW x) F = F (g (.inl x)) := fx_ret (g := g) _ F
theorem fx_over (T x F) : fx g (seen ν T x) F = F (rdL (fun x => g (.inl x)) T x) := by
  unfold seen overlay rdL
  cases T.lookup x <;> exact fx_ret (g := g) _ F
theorem fx_attempts (p mu T F) (j : ℕ) :
    fx g (attempts ν p mu T j) F = simLoop (fun x => g (.inl x)) p mu T (fun r T => F (r, T)) j := by
  induction j with
  | zero => exact fx_ret _ _
  | succ j ih =>
    refine (fx_draw _ _ _).trans (mean_congr _ fun o _ => (fx_bind (seen ν T _) _ _).trans ?_)
    rw [fx_over]
    refine (fx_draw _ _ _).trans (mean_congr _ fun z _ => ?_)
    show fx g (if Sim.Passes _ _ _ _ then _ else _) _ = _
    by_cases c : Sim.Passes p.1.2 p.2 (rdL (fun x => g (.inl x)) T (take 48 o)) z
    · rw [if_pos c]; exact (congrArg (fx g · F) (if_pos c)).trans (fx_ret _ F)
    · rw [if_neg c]; exact (congrArg (fx g · F) (if_neg c)).trans ih
/-- The value of a run under the simulator. -/
def simValue (g : (x : Bytes ⊕ Z) → WR V x) (B : Asker V γ) (p : Pub) (fin : Bytes × γ → Written → Log → ℝ≥0∞) : ℝ≥0∞ :=
  value (semSim (fun x => g (.inl x)) p L) (fun z => g (.inr z)) (pkOf p) fin (B p) [] []
theorem fx_simPlay (B : Asker V γ) (last : Bytes × γ → SS → WP V Bool) :
    fx g (play (simFirst μ χ) (simStep ν L) last B) indB = mean (keys μ χ) fun k => simValue L g B (pub k)
      fun f T l => fx g (last f (pub k, take 64 (g (.inl (pkOf (pub k)).encode)), T, l)) indB := by
  rw [play, fx_bind]
  refine (fx_draw _ _ _).trans (mean_congr _ fun k _ => (fx_ret (g := g) _ _).trans ?_)
  rw [fx_bind]
  refine bridge (semSim (fun x => g (.inl x)) (pub k) L) (fun z => g (.inr z)) (pkOf (pub k)) _
    (fun T l => (pub k, take 64 (g (.inl (pkOf (pub k)).encode)), T, l)) (fun y s l F => ?_) (fun z s l F => ?_)
    (fun msg s l F => ?_) _ _ _ _
  · rw [simStep, fx_map, fx_over]; rfl
  · exact fx_ret (g := g) _ F
  · rw [simStep, fx_bind, fx_digest (fx_over ν s), fx_map, fx_attempts]; rfl
theorem fx_simLast (f s F) : fx g (simLast ν test f s) F =
    F (decide (wins test (rdL (fun x => g (.inl x)) s.2.2.1) s.1 f s.2.2.2 ∧ s.2.1 ≠ (pkOf s.1).encode.take 64)) := by
  rw [simLast, fx_map, fx_verdict (fx_over ν _), Bool.decide_and]
theorem fx_reads (l : List (Bytes ⊕ Z)) (F) : fx g (reads l) F = F (l.map fun z => ⟨z, g z⟩) := by
  induction l generalizing F with
  | nil => exact fx_ret _ _
  | cons z l ih => rw [reads, fx_ask, fx_map, ih]; rfl
theorem ending_on {I Q Z' σ : Type} {R : Q → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (f : Prog Z' V' (I × σ))
    (h : (x : Q) → σ → Prog Z' V' (R x × σ)) (l : α → σ → Prog Z' V' Bool) (watch pts) (fin : Bool → Seen V' → Prop) (A) :
    ((Game.on ν f h l).ending watch pts fin).chance A = (lazy ν (play f h (fun a s => l a s >>= fun b =>
      (fun l => decide (fin b l)) <$> reads ((pts a s).filter watch)) A) (fun _ => none) true).toReal := by
  rw [Hop.chance_eq]
  congr 3
  unfold Game.play
  congr 1
  · exact raise_lower _
  · funext x s; exact raise_lower _
  · funext a s
    exact (raise_bind ..).trans (congrArg₂ _ (raise_lower _) (funext fun b => (raise_map ..).trans (congrArg _ (raise_lower _))))
theorem end_chance (B : Asker V γ) : ∃ p, (endGame ν μ χ L test).chance B = (ch ν p).toReal ∧
    ∀ g, fx g p indB ≤ mean (keys μ χ) fun k => simValue L g B (pub k) fun f T l =>
      ind (wins test (rdL (fun x => g (.inl x)) T) (pub k) f l ∧ Clear (fun x => g (.inl x)) (pkOf (pub k)) f l) := by
  refine ⟨play (simFirst μ χ) (simStep ν L) (fun f s => simLast ν test f s >>= fun b =>
    (fun l => @decide (b ∧ Apart mark l) (propDecidable _)) <$> reads ((points f s).filter Sum.isLeft)) B, ?_, fun g => ?_⟩
  · exact ending_on ..
  · rw [fx_simPlay]
    refine (mean_congr _ fun k _ => congrArg _ ?_).le
    funext f T l
    rw [fx_bind, fx_simLast, fx_map, fx_reads, indB_decide]
    refine ind_congr ?_
    simp only [decide_eq_true_eq, Clear, and_assoc, Apart, points, List.filter_map, List.map_map, List.forall_mem_map,
      comp_def, Sum.isLeft_inl, List.filter_true, mark, Sum.inl.injEq]
/-- A run of the forger under the simulator, as in the reductions. -/
theorem fx_simHost (B : Asker V γ) (p : Pub) (Φ) : fx g ((B p).serve (simHost ν L p) []) Φ =
    simValue L g B p fun f T _ => Φ (f, T) := by
  refine bridge (semSim (fun x => g (.inl x)) p L) (fun z => g (.inr z)) (pkOf p) _ (fun T _ => T) (fun y s l F => ?_)
    (fun z s l F => ?_) (fun msg s l F => ?_) _ _ _ []
  · exact (fx_map _ (seen ν s y) F).trans (fx_over ν ..)
  · exact fx_ret (g := g) _ F
  · exact (fx_bind (digest (seen ν s) (pkOf p) msg) _ F).trans ((fx_digest (fx_over ν s) ..).trans (fx_attempts ν ..))
theorem fx_firstSome (k : Key) (mu F) (j : ℕ) : fx g (firstSome (Stock.attempt (hashW (V := V)) 55 k.1.2 k.2 mu) j) F =
    realLoop (fun x => g (.inl x)) k mu (fun r _ => F r) j := by
  induction j with
  | zero => exact fx_ret _ _
  | succ j ih =>
    simp only [firstSome, realLoop, Stock.attempt, challengeOf_eq, fx_bind, fx_sample, fx_hashW,
      fx_pure, nonce, mean_map', result, Sim.Passes, sigOf, rest_eq, Accepted, pt]
    refine mean_congr _ fun y _ => ?_
    split_ifs
    exacts [fx_ret _ _, ih]
def realStep (k : Key) : (x : Ask Z) → Log → WP V (Reply V x × Log)
  | .inl y, l => (·, l) <$> .ask y .ret
  | .inr m, l => (fun s => (s, (m, s) :: l)) <$> Stock.sign hashW 55 L k.1 k.2 m
theorem fx_real (B : Asker V γ) (k : Key) (Φ) : fx g ((B (pub k)).serve (realStep L k) []) Φ =
    value (semReal (fun x => g (.inl x)) k L) (fun z => g (.inr z)) (pkOf (pub k)) (fun f _ l => Φ (f, l)) (B (pub k)) () [] := by
  refine bridge (semReal (fun x => g (.inl x)) k L) (fun z => g (.inr z)) (pkOf (pub k)) _ (fun _ l => l) (fun y s l F => ?_)
    (fun z s l F => ?_) (fun msg s l F => ?_) _ _ () []
  · exact fx_ret (g := g) _ F
  · exact fx_ret (g := g) _ F
  · rw [realStep, fx_map, Stock.sign, fx_bind, fx_digest fx_hashW, fx_firstSome]; rfl
/-- The key begins with its own hash. -/
def prefixed : WP V Bool := sample (keys μ χ) >>= fun k =>
  (fun o => decide (take 64 o = (pkOf (pub k)).encode.take 64)) <$> hashW (pkOf (pub k)).encode
theorem ch_prefixed : ch ν (prefixed μ χ) ≤ .ofReal (1 / 2 ^ 512) := by
  rw [ch, ← avg_true, avg_eq_mean]
  refine (mean_bind _ _ _).le.trans (mean_le _ fun k _ => ?_)
  refine (mean_bind _ _ _).le.trans (le_trans (mean_mono _ fun o _ => ?_) (take_mass ((pkOf (pub k)).encode.take 64)))
  exact (mean_pure _ _).le.trans (indB_decide _).le

/-! ## Bounds on values -/
theorem value_le_const {σ : Type} {G : Sem σ} {S : (z : Z) → V z} {k : PK} {fin : α → σ → Log → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a s l, fin a s l ≤ c) (loop : ∀ mu s φ, (∀ r s, φ r s ≤ c) → G.loop mu s φ ≤ c) (p : Prog (Ask Z) (Reply V) α) (s l) :
    value G S k fin p s l ≤ c := by
  induction p generalizing s l with
  | ret a => exact h _ _ _
  | draw p f ih => exact mean_le _ fun b _ => ih b s l
  | ask x f ih =>
    obtain (y | z) | m := x
    exacts [ih _ _ _, ih _ _ _, loop _ _ _ fun _ _ => ih _ _ _]
variable {H : Bytes → Out} {k : Key} {c : ℝ≥0∞}
theorem realLoop_le {mu φ} (h : ∀ r s, φ r s ≤ c) (j : ℕ) : realLoop H k mu φ j ≤ c := by
  induction j with
  | zero => exact h _ _
  | succ j ih => exact mean_le _ fun y _ => by cases result k _ _ y; exacts [ih, h _ _]
theorem hidLoop_le {m b mu φ} (h : ∀ r s, φ r s ≤ c) (j : ℕ) (s) : hidLoop H k m b mu φ j s ≤ c := by
  induction j generalizing s with
  | zero => exact h _ _
  | succ j ih =>
    refine mean_le _ fun o _ => ?_
    split_ifs
    · exact mean_le _ fun y _ => by cases result k _ _ y; exacts [ih _, h _ _]
    · exact h _ _
theorem simLoop_le {p mu T φ} (h : ∀ r s, φ r s ≤ c) (j : ℕ) : simLoop H p mu T φ j ≤ c := by
  induction j with
  | zero => exact h _ _
  | succ j ih => exact mean_le _ fun o _ => mean_le _ fun z _ => by split_ifs; exacts [h _ _, ih]
end Common.Ladder.Rules
