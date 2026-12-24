import Fips204.Statement.LatticesQuantum
import Fips204.Proof.Derived.TopQuantum
import Quantum.Lift.Proof.Ladder
/-! # The join of the steps, for quantum forgers -/
noncomputable section
namespace Fips204.Solver
open Common Common.Ladder Quantum Quantum.Lifting Function

section General
variable {I J Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {o : Q → Bool} {a : G → Bool}
/-- The gains of an adversary whose routines make j calls. -/
theorem bounds_under {A : Attacker I Q R α} {j q d h : ℕ} (c : A.Caps o j q d (j * h)) :
    ((sharp q d h).under (j * ·) 0).Bounds o A.shadow := by
  intro k n
  obtain ⟨⟨-, -, -, -, fr, -⟩, -, ⟨hide, -, -, -, -, search, -⟩, ⟨-, fresh, factor, -⟩, -⟩ := Quantum.allClaims
  obtain ⟨e, caps⟩ := fr _ _ _ _ A o j q d (j * h)
  replace caps := caps c
  rw [← e]
  have m : (k : ℝ) * (j * h) = j * k * h := by ring
  have m' : (2 : ℝ) * j * k = 2 * (j * k) := by ring
  refine ⟨fun μ hμ => ⟨?_, ?_, ?_, fun l => ?_⟩, fun M hM => ?_⟩
  · simpa only [Gains.under, sharp, Gains.quantum, mul_zero, add_zero, Nat.cast_mul, m] using hide _ _ _ _ _ j q d _ caps k n μ
  · simpa only [Gains.under, sharp, Gains.quantum, mul_zero, add_zero, Nat.cast_mul, m] using search _ _ _ _ _ j q d _ caps k n μ
  · have u := looks_rules.1 _ _ _ _ _ j q d _ caps k n μ hμ
    have v := Common.Walk.collideHybrid _ _ _ _ _ j q d _ caps k n μ hμ
    simp only [Nat.cast_mul, m, m'] at u v
    simp only [Gains.under, sharp, mul_zero, add_zero, Nat.cast_mul]
    exact fun W X T Y ω ν f H s fits => le_min (u W X T Y ω ν f H s fits) (v W X T Y ω ν f H s fits)
  · simpa only [Gains.under, sharp, Gains.quantum, mul_zero, add_zero, Nat.cast_mul, m] using fresh _ _ _ _ j q d _ caps k n l μ hμ
  · simpa only [Gains.under, sharp, Gains.quantum, mul_zero, add_zero, Nat.cast_mul, m, m'] using factor _ _ _ _ j q d _ caps k n M hM
/-- Pointwise code around an adversary whose routines make j calls. -/
theorem served_any (A : Attacker I Q R α) (c : Code I R α J RG β) {j k q d h n₁ n₂ n₃}
    (pw : Law.Pointwise o a k c.host) (u : A.Caps o j q d h)
    (hf : ∀ j, Law.Spends a (c.first j) n₁ fun y _ => Law.Own o a c.host (A.shadow y.1) y.2 n₂)
    (hl : ∀ r s, Law.Calls a (c.last r s) n₃) : (A.inside c).Within a (Law.Plain a · (j * k)) q d (n₁ + n₂ + n₃ + k * h) ∧
      ∀ i, Quantum.Same (c.run A.shadow i) ((A.inside c).shadow i) := by
  refine ⟨⟨⟨u.1, fun i => caps_after_none fun y => Quantum.caps_serve _ (u.2 y.1) (fun f s v => plain_served pw v s) _⟩,
    fun i => ?_⟩, fun i => same_of_alike ?_⟩
  · have : (after (c.first i) fun y => (A.tree y.1).serve c.host c.last y.2).Live a A.start (n₁ + (n₂ + (n₃ + k * h))) :=
      live_after ((hf i).imp fun y _ v => (live_serve pw hl (u.2 y.1) v).mono (Nat.le_add_left ..))
    exact this.mono (by omega)
  · refine (congrArg (Alike _) (Quantum.shadow_after (c.first i) _ A.start)).mpr ?_
    exact Alike.bind_right _ fun y => Quantum.shadow_serve c.last (u.2 y.1) (fun f v => stays_plain pw v) _ _
end General

variable {J β : Type} {L q d h N : ℕ}
theorem coded_inj (x : Bytes ⊕ Bytes) : Injective (coded x) := by
  rcases x with y | y
  exacts [fun _ _ e => congrArg Prod.fst e, fun _ _ e => congrArg Prod.snd e]
/-- The simulator's code runs the forger under simHost. -/
theorem run_simulating (first : J → Prog _ Halves Key) (last : Bytes × Sig → Key × Written → Prog _ Halves β)
    (F : Chosen (V := fun _ : Bytes => Tail)) (j : J) : (simulating L first last).run F j =
      first j >>= fun k => (F k).serve (simHost tails L k) [] >>= fun r => last r.1 (k, r.2) :=
  (Law.map_bind (fun k => (k, k, ([] : Written))) (first j) _).trans
    (congrArg (first j).bind (funext fun k => (carried (simHost tails L) k (F k) [] last).symm))
/-- The counts of a solver's circuit, and its behaviour on tables. -/
theorem circuit_runs {full : Bool} {𝒜 : RealAttacker} (u : Counts (toIdealQ full 𝒜) 2 q d (2 * h) N)
    (first : J → Prog _ Halves Key) (last : Bytes × Sig → Key × Written → Prog _ Halves β) (stop : β) (m : ℕ)
    (hf : ∀ j, Law.Calls (fun _ => true) (first j) 0) (hl : ∀ r s, Law.Calls (fun _ => true) (last r s) m) :
    Runs (simulating L first last) stop ((L + 2) * N + 2 * h + m) full 𝒜 (4 * q) (4 * d) := by
  have pw : Law.Pointwise Sum.isLeft (fun _ => true) 1 (simulating L first last).host := by
    rintro ((x | z) | m) s hx
    · cases e : s.2.lookup x with
      | none => exact ⟨.ask (.inl x) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, by
          simp only [simulating, simHost, Ladder.overlay, e]; rfl⟩
      | some y => exact ⟨.ret y.1, trivial, by simp only [simulating, simHost, Ladder.overlay, e]; rfl⟩
    · exact ⟨.ask (.inr z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · simp at hx
  have own (k : Key) : Law.Own Sum.isLeft (fun _ => true) (simulating L first last).host ((toIdealQ full 𝒜).shadow k) (k, [])
      ((L + 2) * N) := by
    refine own_of_calls (m := (!·.isLeft)) (fun x hx => by simpa using hx) ?_ (u.2 k) _
    rintro (x | m) s hx
    · simp at hx
    · exact Law.calls_map.2 (Nat.add_comm 2 L ▸ calls_bind_add
        (law_calls (calls_digest (c := 1) _ _ (calls_overlay tails s.2))) fun _ => calls_attempts ..)
  obtain ⟨w, s₀⟩ := served_any (toIdealQ full 𝒜) (simulating L first last) (n₁ := 0) pw u.1
    (fun j => Law.spends_map.2 (Law.spends_of_calls (hf j) le_rfl fun k _ _ => own k)) hl
  rw [show 0 + (L + 2) * N + m + 1 * (2 * h) = (L + 2) * N + 2 * h + m by omega] at w
  obtain ⟨c₁, s₁⟩ := trims _ _ _ _ _ _ _ _ _ _ stop w
  obtain ⟨c₂, s₂⟩ := unrolls _ _ _ _ _ _ (fun _ => true) _ coded 2 q d _ (fun y _ => coded_inj y) c₁
  exact ⟨c₂, fun j => same_trans (fun τ g t _ => (s₀ j τ g t).trans (s₁ j τ g t)) (s₂ j)⟩

/-- The forger that is shown t₀ and hides it from 𝒜. -/
def blind (𝒜 : RealAttacker) : RealAttacker :=
  ⟨𝒜.S, 𝒜.start, fun k => 𝒜.tree (k.1, Vector.replicate 6 (Vector.replicate 256 0))⟩
theorem games_map {Q PK SK S : Type} {R : Q → Type} (key : Prog Q R (PK × SK)) (sign : SK → Bytes → Prog Q R (Option S))
    (verify : PK → Bytes → S → Prog Q R Prop) (f : PK → PK) (hf : ∀ k, verify (f k) = verify k) (E : Env Q R)
    (B : PK → Prog (Q ⊕ Bytes) (Two R fun _ => Option S) (Bytes × S)) :
    let Γ : SigScheme Q R := ⟨PK, SK, S, (fun k => (f k.1, k.2)) <$> key, sign, verify⟩
    let Γ' : SigScheme Q R := ⟨PK, SK, S, key, sign, verify⟩
    Γ.euf E B = Γ'.euf E (fun k => B (f k)) ∧ Γ.suf E B = Γ'.suf E fun k => B (f k) := by
  intro Γ Γ'
  have e (sk : SK) : Γ.oracle sk = Γ'.oracle sk := by funext x l; cases x <;> rfl
  constructor
  · simp only [SigScheme.euf, e]; simp only [Γ, Γ', bind_map_left, hf]
  · simp only [SigScheme.suf, e]; simp only [Γ, Γ', bind_map_left, hf]
theorem chance_blind (strong G b) (𝒜 : RealAttacker) :
    realChance strong false G b 𝒜.shadow = realChance strong true G b (blind 𝒜).shadow := by
  refine congrArg (fun f => (∫⁻ T, ENNReal.ofReal (f T) ∂tables).toReal) (funext fun T => ?_)
  obtain ⟨e, s⟩ := games_map (standard true G b T).keygen (standard true G b T).sign (standard true G b T).verify
    (fun k : Bytes × Vector R 6 => (k.1, Vector.replicate 6 (Vector.replicate 256 0))) (fun _ => rfl) (Env.fixed T) 𝒜.shadow
  have m (F : (Γ : SigScheme Bytes fun _ => Long) → Γ.Forger (Bytes × Γ.Sig) → ℝ) (k k') (h : k = k') :
      F ⟨Bytes × Vector R 6, Bytes, Bytes, k, (standard true G b T).sign, (standard true G b T).verify⟩ 𝒜.shadow =
      F ⟨Bytes × Vector R 6, Bytes, Bytes, k', (standard true G b T).sign, (standard true G b T).verify⟩ 𝒜.shadow := by rw [h]
  have k : (standard false G b T).keygen =
      (fun k => ((k.1.1, Vector.replicate 6 (Vector.replicate 256 0)), k.2)) <$> (standard true G b T).keygen :=
    congrArg (Prog.draw _) (funext fun _ => congrArg (fun v => Prog.ret ((_, v), _)) (if_neg Bool.false_ne_true))
  cases strong
  · exact (m (fun Γ => Γ.euf (Env.fixed T)) _ _ k).trans e
  · exact (m (fun Γ => Γ.suf (Env.fixed T)) _ _ k).trans s
theorem ideal_blind (𝒜 : RealAttacker) : toIdealQ true (blind 𝒜) = toIdealQ false 𝒜 := by
  have e : (fun k => ((pkOf true k).1, Vector.replicate 6 (Vector.replicate 256 0))) = pkOf false :=
    funext fun k => congrArg (Prod.mk _) (if_neg Bool.false_ne_true).symm
  unfold toIdealQ
  rw [← e]
  simp only [around, blind]
/-- DerivedBackQuantum, into the ideal game that shows t₀. -/
theorem back (strong full G b) {𝒜 : RealAttacker} (hb : b.ball ≤ 256) (hs : b.bounded ≤ 1024) (ht : b.tries ≤ 13107)
    (u : Counts 𝒜 1 q d h N) : Counts (toIdealQ full 𝒜) 2 q d (2 * h) N ∧ √(realChance strong full G b 𝒜.shadow) ≤
      √(idealChance strong true G b (toIdealQ full 𝒜) + inner G b q d h N) + outer q d N := by
  cases full with
  | true => exact (derivedBackQuantum strong true G b q d h N 𝒜 hb hs ht u).2
  | false =>
    rw [← ideal_blind, chance_blind]
    exact (derivedBackQuantum strong true G b q d h N (blind 𝒜) hb hs ht ⟨⟨u.1.1, fun _ => u.1.2 _⟩, fun _ => u.2 _⟩).2
theorem le_grow {r y y' e e' x : ℝ} (r0 : 0 ≤ r) (h : √r ≤ √(y + e) + x) (h' : y ≤ y' + e') : r ≤ grow x (e + e') y' :=
  chains.2.2.2 _ _ _ _ r0 (h.trans (add_le_add_left (Real.sqrt_le_sqrt (by linarith)) _))

/-- W is the world of the ideal games at any distribution of the matrix. -/
theorem own_code (μ : PMF (Rho × Mat)) (F : Chosen (V := fun _ : Bytes => Tail)) :
    let W : World := ⟨Bytes ⊕ Bytes, Halves, (World.romWith tails).env, (World.romWith tails).hash, sample μ⟩
    (mlwe L).run F = uncurry (toMlwe W true 55 (toKeyOnly tails L F)) ∧
    (stmsis L).run F = uncurry (toStmsis W true (toKeyOnly tails L F)) ∧ (msis L).run F = toMsisStrong tails Stock.key L F :=
  ⟨funext fun j => (run_simulating ..).trans (Law.map_bind Prod.fst ((F j).serve (simHost tails L j) []) fun r =>
      Common.accepts (World.romWith tails).hash 55 (.of j.1 j.2) r.1 r.2).symm,
    funext fun j => (run_simulating ..).trans (Law.map_bind Prod.fst ((F j).serve (simHost tails L j) []) fun r => do
      let (mu, w1, _) ← recompute (World.romWith tails).hash (.of j.1 j.2) r.1 r.2
      pure (mu, w1, r.2.z)).symm,
    funext fun _ => (run_simulating ..).trans rfl⟩
theorem ideal_le (μ : PMF (Rho × Mat)) {full : Bool} {𝒜 : RealAttacker} (c : Counts (toIdealQ full 𝒜) 2 q d (2 * h) N) :
    let W : World := ⟨Bytes ⊕ Bytes, Halves, (World.romWith tails).env, (World.romWith tails).hash, sample μ⟩
    let n := (L + 2) * N + 2 * h
    let B₁ := circuit (mlwe L) False (n + 4) full 𝒜
    let B₂ := circuit (stmsis L) ([], 0, 0) (n + 3) full 𝒜
    let B₃ := circuit (msis L) 0 (n + 3) full 𝒜
    (Runs (mlwe L) False (n + 4) full 𝒜 (4 * q) (4 * d) ∧ Runs (stmsis L) ([], 0, 0) (n + 3) full 𝒜 (4 * q) (4 * d) ∧
      Runs (msis L) 0 (n + 3) full 𝒜 (4 * q) (4 * d)) ∧
    let p := W.mlwe65 (curry B₁.shadow) + W.stmsis65 (curry B₂.shadow)
    let e := (μ.toOuterMeasure {a | 1 < Regularity.fine a.2}).toReal
    0 ≤ p ∧ W.euf65 true L (toIdealQ full 𝒜).shadow ≤ stockBound ((sharp q d h).under (2 * ·) 0) L N p + e ∧
    W.suf65 true L (toIdealQ full 𝒜).shadow ≤ stockBound ((sharp q d h).under (2 * ·) 0) L N (p + W.msis65 B₃.shadow) + e := by
  intro W n B₁ B₂ B₃
  have hk (y) : ((World.romWith tails).hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  obtain ⟨c₁, s₁⟩ := circuit_runs (L := L) c pure
    (fun r s => Common.accepts (World.romWith tails).hash 55 (.of s.1.1 s.1.2) r.1 r.2) False 4 (fun _ => trivial)
    fun _ _ => law_calls (calls_accepts (c := 1) _ _ _ hk _)
  obtain ⟨c₂, s₂⟩ := circuit_runs (L := L) c pure (fun r s => do
      let (mu, w1, _) ← recompute (World.romWith tails).hash (.of s.1.1 s.1.2) r.1 r.2
      pure (mu, w1, r.2.z)) (([], 0, 0) : World.Target) 3 (fun _ => trivial)
    fun _ _ => law_calls (calls_bind (m := 0) (calls_recompute (c := 1) _ _ _ hk) fun _ => trivial)
  obtain ⟨c₃, s₃⟩ := circuit_runs (L := L) c (fun a : Rho × Mat => do pure (a, image a.2 (← sample Stock.key))) (fun r s => do
      let (mu, w1, _) ← recompute (overlay tails s.2) (.of s.1.1 s.1.2) r.1 r.2
      let x := r.2.z - ((s.2.lookup (mu ++ Common.w1Encode w1)).elim r.2.z fun e => e.2.z)
      pure (x, -s.1.1.2.app x)) (0 : Vec 5 Fq × Vec 6 Fq) 3 (fun _ _ _ => trivial)
    fun _ s => law_calls (calls_bind (m := 0) (calls_recompute (c := 1) _ _ _ (calls_overlay tails s.2)) fun _ => trivial)
  refine ⟨⟨⟨c₁, s₁⟩, ⟨c₂, s₂⟩, c₃, s₃⟩, ?_⟩
  intro p e
  obtain ⟨e₁, e₂, e₃⟩ := own_code (L := L) μ (toIdealQ full 𝒜).shadow
  obtain ⟨a₁, a₂, a₃, -⟩ := advantages.2.2.2 W (fun _ => true) (tabled_random _ _)
  have t₁ (a t) : SameOnTables (fun _ => true) (toMlwe W true 55 (toKeyOnly tails L (toIdealQ full 𝒜).shadow) a t)
      (curry B₁.shadow a t) := fun τ g s hs => (congrArg (lawWith g · s) (congrFun e₁ (a, t))).symm.trans (s₁ (a, t) τ g s hs)
  have t₂ (a t) : SameOnTables (fun _ => true) (toStmsis W true (toKeyOnly tails L (toIdealQ full 𝒜).shadow) a t)
      (curry B₂.shadow a t) := fun τ g s hs => (congrArg (lawWith g · s) (congrFun e₂ (a, t))).symm.trans (s₂ (a, t) τ g s hs)
  have t₃ (a) : SameOnTables (fun _ => true) (toMsisStrong tails Stock.key L (toIdealQ full 𝒜).shadow a) (B₃.shadow a) :=
    fun τ g s hs => (congrArg (lawWith g · s) (congrFun e₃ a)).symm.trans (s₃ a τ g s hs)
  have k : W.nma true Stock.key 55 (toKeyOnly tails L (toIdealQ full 𝒜).shadow) ≤ p :=
    ((keyOnlyForgery W true Stock.key 55 _).1 fun x b s r hr => (worlds.2.1 _ _ tails).1 x b s r hr).trans_eq
      (congrArg₂ (· + ·) (a₁ _ _ _ t₁) (a₂ _ _ _ _ t₂))
  obtain ⟨x, y⟩ := chosen_rules tails μ Stock.key L N (toIdealQ full 𝒜).shadow _ key_short (bounds_under c.1) c.2 p k
  rw [mean_ind] at x y
  exact ⟨le_trans ENNReal.toReal_nonneg k, x, y.trans_eq (congrArg (fun z => stockBound _ L N (p + z) + e) (a₃ _ _ _ _ t₃))⟩

theorem fromLatticesQuantum : FromLatticesQuantum := fun full G b _ _ _ _ _ hb hs ht u =>
  have ⟨c, e⟩ := back false full G b hb hs ht u
  have ⟨_, s⟩ := back true full G b hb hs ht u
  have ⟨counts, z, x, y⟩ := ideal_le (L := b.tries) (matrixLaw G b) c
  ⟨counts, own_code (unif _), z, le_grow ENNReal.toReal_nonneg e x, le_grow ENNReal.toReal_nonneg s y⟩
end Fips204.Solver
