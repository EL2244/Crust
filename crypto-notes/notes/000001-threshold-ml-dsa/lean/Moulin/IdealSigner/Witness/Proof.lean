import Moulin.IdealSigner.Witness.Statement
import Moulin.IdealSigner.Proof.Lattices
import Moulin.Proof.Chain.WitLive
/-! # The witness and the control -/
noncomputable section
namespace Moulin.IdealSigner.Witness
open Common Classical Function
open Moulin.Witness (key challenge)
open Common.Hop (fixed_bind fixed_eval noDraw_each noDraw_map noDraw_call eval_each chance_on leaves_bind calls_add calls_each calls_via)
open Shared.Gauss.Core (leaves_ite leaves_any' support_fixed)
open Shared.Gauss.Four (Ends ends_bind ends_then ends_pure)
attribute [local irreducible] ranked offsetBy

theorem lazy_mem {Z β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (hg : ∀ z, g z ∈ (ν z).support)
    (p : Prog Z V β) (T : (z : Z) → Option (V z)) (hT : ∀ z v, T z = some v → v = g z) {b} (h : b ∈ (fixed g p).support) :
    b ∈ (lazy ν p T).support := by
  induction p generalizing T with
  | ret a => exact h
  | draw q k ih =>
    obtain ⟨x, hx, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (PMF.mem_support_bind_iff ..).2 ⟨x, hx, ih x T hT h⟩
  | ask z k ih =>
    rw [lazy.eq_def]; dsimp only
    cases e : T z with
    | some v => exact ih v T hT ((hT z v e).symm ▸ h)
    | none =>
      refine (PMF.mem_support_bind_iff ..).2 ⟨g z, hg z, ih _ _ (fun y v hv => ?_) h⟩
      by_cases c : y = z
      · subst c; rw [update_self] at hv; exact (Option.some.inj hv).symm
      · rw [update_of_ne c] at hv; exact hT y v hv
def table : (z : Oracle) → z.Answer | .hash _ => Moulin.Witness.answer | .expandA _ => 0 | .weights .. => 0
theorem mem_bind {β γ : Type} {p : Prog Oracle Oracle.Answer β} {f : β → Prog Oracle Oracle.Answer γ} (a : β) {b}
    (h : a ∈ (fixed table p).support) (h' : b ∈ (fixed table (f a)).support) : b ∈ (fixed table (p >>= f)).support := by
  rw [fixed_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem mem_draw {β γ : Type} {q : PMF β} {f : β → Prog Oracle Oracle.Answer γ} (a : β) {b}
    (h : a ∈ q.support) (h' : b ∈ (fixed table (f a)).support) : b ∈ (fixed table (sample q >>= f)).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem here {β : Type} (a : β) : a ∈ (fixed table (pure a : Prog Oracle Oracle.Answer β)).support := (PMF.mem_support_pure_iff ..).2 rfl
theorem step {C x σ} {k : x.Reply → Prog Call Call.Reply Output} {l : Output × Pair × State → Prog Oracle Oracle.Answer Bool}
    (r : x.Reply × State) (h : r ∈ (fixed table (answer C key x σ)).support)
    (h' : true ∈ (fixed table ((k r.1).serve (host C) (key, r.2) >>= l)).support) :
    true ∈ (fixed table ((Prog.ask x k).serve (host C) (key, σ) >>= l)).support := by
  change true ∈ (fixed table ((host C x (key, σ) >>= fun y => (k y.1).serve (host C) y.2) >>= l)).support
  rw [LawfulMonad.bind_assoc, host, bind_map_left]
  exact mem_bind r h h'
attribute [local irreducible] sampleInBall in
theorem pick_full (A mu w) : fixed table (pick (call <| Oracle.hash ·) A mu w) =
    .pure (some ⟨ranked A w 0, take 48 Moulin.Witness.answer, challenge.1⟩) := by
  have e {β : Type} (f : Out → β) (x : Fin 16 → Bytes) : fixed table (each 16 fun j =>
      f <$> (call (Oracle.hash (x j)) : Prog Oracle Oracle.Answer Out)) = .pure fun _ => f Moulin.Witness.answer :=
    (fixed_eval table (noDraw_each fun _ => noDraw_map _ (noDraw_call _))).trans (congrArg _ (eval_each ..))
  have first : firstPassing (fun _ => challenge.1) = some 0 := by
    rw [firstPassing, List.finRange_succ, List.find?_cons, decide_eq_true challenge.2.2]
  simp only [pick, fixed_bind, e, PMF.pure_bind, show sampleInBall Moulin.Witness.answer = challenge.1 from rfl, first]
  rfl
theorem get_set {σ : State} {no j τ} (h : σ.attempt no j = some τ) (τ') : (σ.setAttempt no j τ').attempt no j = some τ' := by
  obtain ⟨r, p, k, l, g⟩ := σ
  simp only [State.attempt, State.setAttempt] at h ⊢
  induction l with
  | nil => cases h
  | cons b l ih =>
    by_cases e : b.1 = no
    · simp [List.lookup, e]
    · have : (no == b.1) = false := by simpa using Ne.symm e
      simp only [List.map_cons, if_neg e, List.lookup, this] at h ⊢; exact ih h
theorem asking_serve {β : Type} (C) (p : Prog Oracle Oracle.Answer β) (σ) : (asking p).serve (host C) σ = (·, σ) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
/-! ## The key is kept -/
theorem small_val {a : ℤ} {n : ℕ} (h0 : 0 ≤ a) (h : a ≤ n) (hn : n < P) : (a : Fp).val ≤ n := by
  have : ((a : Fp).val : ℤ) = a := by rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 (h.trans_lt (by exact_mod_cast hn))
  omega
theorem key_bits : testBits key = (true, true) := by
  obtain ⟨a, b⟩ := Moulin.Witness.key_passes
  have a0 : 0 ≤ paired 1 16 key key 0 := by
    have : 0 ≤ Moulin.Witness.keyGram 0 := by decide +kernel
    exact this.trans_eq (Moulin.Witness.paired_eq _ _ 0).symm
  have b0 : 0 ≤ sides (paired 1 16 key key · ^ 2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have x := small_val (n := 181888) a0 a (by norm_num [P])
  have y := small_val (n := 3184000000) b0 b (by norm_num [P])
  rw [testBits, decide_eq_true x, decide_eq_true y]
def opened : Vec 6 Fp := maskedImage 0 key fun _ => 1
theorem opened_val (c) : ((opened c).val : ℤ) = key.2 c + q := by
  have e : opened c = (key.2 c + q : ℤ) := by simp [opened, maskedImage, ringMul]
  have := abs_le.1 (Moulin.Witness.key_range.2 c)
  rw [e, ZMod.val_intCast]; exact Int.emod_eq_of_lt (by simp only [q]; omega) (by simp only [q, P]; omega)
theorem kept : Kept (testBits key) opened := ⟨key_bits, fun c => by
  have := opened_val c; have := abs_le.1 (Moulin.Witness.key_range.2 c); simp only [q] at *; omega⟩
theorem valid : ValidKey 0 (reduceQ opened) key := by
  refine ⟨⟨Finset.sup_le fun i _ => ?_, Finset.sup_le fun i _ => ?_⟩, funext fun c => ?_⟩
  · have := abs_le.1 (Moulin.Witness.key_range.1 i); omega
  · have := abs_le.1 (Moulin.Witness.key_range.2 i); omega
  · have : reduceQ opened c = ((opened c).val : ℤ) := (Int.cast_natCast _).symm
    rw [this, opened_val]; simp [image, Mat.app, ringMul, modq]; rfl
theorem key_mem : key ∈ Stock.key.support := by
  rw [key_eq]
  have one (a : ℤ) (h : |a| ≤ 4) : ∃ d : Fin 9, (d.val : ℤ) - 4 = a := ⟨⟨(a + 4).toNat, by have := abs_le.1 h; omega⟩, by
    have := abs_le.1 h; dsimp only; omega⟩
  choose f hf using fun i => one _ (Moulin.Witness.key_range.1 i)
  choose f' hf' using fun i => one _ (Moulin.Witness.key_range.2 i)
  exact (PMF.mem_support_map_iff ..).2 ⟨(f, f'), PMF.mem_support_uniformOfFintype _, Prod.ext (funext hf) (funext hf')⟩
abbrev pub : PK × Vec 6 Fq := (.of (LateSeed.rho 0, 0) (reduceQ opened), reduceQ opened)
abbrev made : State := ⟨[(0, ⟨0, some 0, false⟩)], true, some pub, [], []⟩
/-- The key generation can end with that key kept. -/
theorem keyed {C : Caps} {new} (χ : PMF Pair) (hχ : key ∈ χ.support) {k : Option LateSeed → Option ((Bool × Bool) × Vec 6 Fp) → Prog Call Call.Reply Output}
    (h : true ∈ (fixed table ((k (some 0) (some (testBits key, opened))).serve (host C) (key, made) >>= fun r =>
      wins (call <| Oracle.hash ·) new r.1 r.2.2)).support) :
    0 < (Game.on Oracle.law ((fun s => ((), s, State.empty)) <$> sample χ) (host C) fun o σ => wins (call <| Oracle.hash ·) new o σ.2).chance
      fun _ => .ask (.mask 0 0) fun _ => .ask (.seed 0) fun sd => .ask .publish (k sd) := by
  rw [chance_on]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (lazy_mem _ table
    (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_)) (PMF.apply_ne_top _ _)
  obtain ⟨m, hm⟩ := (wide (5 * 256)).support_nonempty
  refine mem_draw key hχ (step (_, ⟨[(0, ⟨0, none, false⟩)], false, none, [], []⟩)
    (by rw [answer, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]; exact mem_draw m hm (here _)) ?_)
  refine step (_, ⟨[(0, ⟨0, some 0, false⟩)], false, none, [], []⟩) (mem_draw 0 (PMF.mem_support_uniformOfFintype _) (here _)) ?_
  refine step (some (testBits key, opened), made) (mem_draw (fun _ => 1) (PMF.mem_support_uniformOfFintype _) ?_) h
  simp only [table, show maskedImage 0 key (fun _ => 1) = opened from rfl, if_pos kept]; exact here _
/-! ## The hidden test can accept -/
def calm : Source := (fun i => i.val ∈ [0, 1, 2, 3, 7, 8, 10], fun i => i.val < 3)
theorem calm_value : calm.value = 0 := by decide +kernel
def still : Block := (fun _ => false, fun _ => calm)
theorem still_nonce (j) : still.nonce j = 0 := by
  have : still.mixed = 0 := funext fun g => by simp only [Block.mixed, still, calm_value, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
  rw [Block.nonce, this]; rfl
def noise : Coin := (fun i => if i = 10 ∨ i = 8 then 0 else ⟨2 ^ 46 - 1, by decide⟩, fun _ => false)
theorem noise_E : noise.E = 2 ^ 41 + 2 ^ 39 := by decide +kernel
theorem form_small (k : Size) : -2 ^ 39 < linearForm challenge.1 (cross k.row 0 key) (gram k.row key) ∧
    linearForm challenge.1 (cross k.row 0 key) (gram k.row key) ≤ 0 := by
  have pass : Proof.Passes (cls k).row key := by
    have := Moulin.Witness.key_passes
    simp only [Proof.Passes, Proof.Rows.gram'_eq]; cases k <;> exact this
  have b := Proof.Test.shift_le (cls k).row 4 (by cases k <;> decide) (by cases k <;> rfl) pass (c := challenge.1) challenge.2
  have r : √(1250 * (((cls k).row.sc1 : ℝ) ^ 4 * (cls k).row.cap1)) ≤ 10 ^ 8 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by cases k <;> norm_num [cls, Proof.Class.row]⟩
  have s : 49 * (((cls k).row.sc1 : ℝ) ^ 2 * (cls k).row.cap0) ≤ 10 ^ 9 := by cases k <;> norm_num [cls, Proof.Class.row]
  rw [tilt_eq, Proof.Test.tilt_eq]
  have z : ∀ i, Proof.Test.flat 0 i = 0 := fun i => by cases i <;> rfl
  simp only [z, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub]
  generalize hS : ∑ i, (Proof.Test.kappa (cls k).row i * Proof.Test.cs challenge.1 key i) ^ 2 = S at b
  have : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : (S : ℝ) ≤ 10 ^ 10 := by linarith
  have : S ≤ 10 ^ 10 := by exact_mod_cast this
  omega
theorem accepts_at (k : Size) {y : ℕ} (h : 2 ^ 41 ≤ y) (h' : y ≤ 2 ^ 41 + 2 ^ 39) : Accepts k.row y 0 := by
  have v (n : ℕ) (hn : n ≤ y) : (n : Fp).val = n := ZMod.val_cast_of_lt (by simp only [P]; omega)
  have u : ((y : Fp) - ((2 ^ 37 - 1 : ℕ) : Fp)).val = y - (2 ^ 37 - 1) := by rw [← Nat.cast_sub (by omega), v _ (by omega)]
  have m : min (2 ^ 37) P - 1 = 2 ^ 37 - 1 := by decide
  simp only [Accepts, Admitted, ZMod.val_zero, Nat.zero_div, mul_zero, zero_add, m, u, Nat.cast_zero, sub_zero, v y le_rfl]
  refine ⟨?_, by omega, ?_⟩ <;> cases k <;> simp only [Size.row, Row.small, Row.large] <;> omega
theorem calls_asking (c : Call → Bool) (n : ℕ) (h : ∀ z, (c (.oracle z)).toNat ≤ n) (rho t w) : Law.Calls c (asking (picking rho t w)) (n * 35) := by
  have one (y) : Law.Calls (fun _ => true) (call (Oracle.hash y) : Prog Oracle Oracle.Answer Out) 1 := Hop.calls_one _
  refine calls_via (c := fun _ => true) (calls_add (n := 1) (m := 34) (Hop.calls_one _) fun _ => calls_add (n := 2) (m := 32)
    (Proof.Chain.calls_digest one ..) fun _ => ?_) fun z => ⟨(h z).trans (by simp), fun _ => trivial⟩
  rw [pick_eq _ .c32]; exact Shared.Gauss.Core.calls_map _ (Proof.Chain.calls_steer one ..)
theorem picking_full (t w) : some ⟨ranked 0 (rounded w 0 0) 0, take 48 Moulin.Witness.answer, challenge.1⟩ ∈
    (fixed table (picking (LateSeed.rho 0) t w)).support :=
  mem_bind (0 : Mat) (here _) (mem_bind (take 64 Moulin.Witness.answer) (here _)
    ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl))
attribute [local irreducible] asking picking challenge
theorem signs : Signs := fun k => by
  suffices h : _ ∧ _ ∧ true ∈ (fixed table (_ >>= _)).support from
    ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, h.1, h.2.1, key_mem,
      (keyed (.pure key) ((PMF.mem_support_pure_iff ..).2 rfl) h.2.2).trans_eq (by
        rw [started, chance_on, chance_on]; exact congrArg (fun p : PMF Bool => (p true).toReal) (PMF.pure_bind ..)),
      keyed _ key_mem h.2.2⟩
  refine ⟨fun _ => ?_, fun _ => ?_, ?_⟩
  · iterate 5 refine ⟨Nat.zero_le _, fun _ => ?_⟩
    change Law.Calls _ (asking _ >>= _) 35
    exact calls_add (n := 1 * 35) (m := 0) (calls_asking _ 1 (fun _ => le_rfl) _ _ _) fun _ =>
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · iterate 5 refine ⟨by simp [Call.isOracle], fun _ => ?_⟩
    change Law.Calls _ (asking _ >>= _) 2
    exact calls_add (n := 0 * 35) (m := 2) (calls_asking _ 0 (fun _ => le_rfl) _ _ _) fun _ =>
      ⟨by simp [Call.isOracle], fun _ => ⟨by simp [Call.isOracle], fun _ => trivial⟩⟩
  obtain ⟨d, hd⟩ := (each 4 fun _ => k.dither).support_nonempty
  obtain ⟨lo, hi⟩ := form_small k
  generalize hL : linearForm challenge.1 (cross k.row 0 key) (gram k.row key) = L at lo hi
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = L + (2 ^ 41 + 2 ^ 39 : ℕ) := ⟨(L + (2 ^ 41 + 2 ^ 39 : ℕ)).toNat, by omega⟩
  let τ (j : Fin 4) := Attempt.make k (still.nonce j) noise.E 0 0 (d j)
  let σ : State := { made with blocks := [((0, k), τ)] }
  have g0 : σ.attempt (0, k) 0 = some (τ 0) := by simp [σ, State.attempt]
  let w := (0 : Mat).app (τ 0).y.1 + (τ 0).y.2
  let p : Pick := ⟨ranked 0 (rounded w 0 0) 0, take 48 Moulin.Witness.answer, challenge.1⟩
  let σ₁ : State := { σ.setAttempt (0, k) 0 { τ 0 with stage := .opened (some p) } with log := [([], take 64 Moulin.Witness.answer)] }
  have g1 : σ₁.attempt (0, k) 0 = some { τ 0 with stage := .opened (some p) } := get_set g0 _
  let v : Fp := (linearForm p.c (cross k.row (τ 0).x key) (gram k.row key) : ℤ) + (τ 0).E + (τ 0).r
  have hv : v = y := by
    simp only [v, τ, p, Attempt.make, still_nonce, hL, noise_E, add_zero]
    rw [← Int.cast_natCast y, hy, Int.cast_add, Int.cast_natCast]
  let σ₂ := σ₁.setAttempt (0, k) 0 { τ 0 with stage := .tested (some p) p.c v }
  have g2 : σ₂.attempt (0, k) 0 = some { τ 0 with stage := .tested (some p) p.c v } := get_set g1 _
  refine step (_, σ) (by
    rw [answer, if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]
    exact mem_draw (still, fun _ => (noise, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))) ?_
  refine step (some w, σ₁) (by
    rw [answer, g0]
    exact mem_bind (take 64 Moulin.Witness.answer) (here _) (mem_bind (some p)
      ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
  change true ∈ (fixed table ((asking (picking (LateSeed.rho 0) (reduceQ opened) w) >>= _).serve (host _) (key, σ₁) >>= _)).support
  rw [Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine mem_bind (some p) (picking_full _ _) ?_
  refine step (some v, σ₂) (by rw [answer, g1]; exact here _) ?_
  refine step (some (some ((τ 0).y.1 + scale p.c (modq key.1))), σ₂.setAttempt (0, k) 0 { τ 0 with stage := .spent }) (by
    have : Accepts k.row v (τ 0).r := hv ▸ accepts_at k (by omega) (by omega)
    rw [answer, g2]; dsimp only; rw [if_pos rfl, if_pos this]
    exact here _) ?_
  change true ∈ (fixed table (wins (call <| Oracle.hash ·) .message ⟨none, if true = true ∧ ∑ i, challenge.1 i ^ 2 = 49 then [key] else []⟩
    (σ₂.setAttempt (0, k) 0 { τ 0 with stage := .spent }))).support
  rw [if_pos ⟨rfl, Moulin.Witness.challenge_weight⟩, fixed_wins (H := fun _ => Moulin.Witness.answer) fun _ => rfl, decide_eq_true]
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  · exact ⟨pub, rfl, .inr ⟨key, List.mem_singleton_self _, valid⟩⟩
theorem probes : Probes :=
  ⟨⟨by simp [Quantum.mass, probing, Pi.single_apply, apply_ite]; exact Finset.mem_univ _, fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩,
  fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩

/-! ## Controls -/
/-- No attempt holds a pick whose challenge it was tested on. -/
def Stuck (ok : Stage → Prop) (σ : State) : Prop := ∀ b ∈ σ.blocks, ∀ j, ok (b.2 j).stage
theorem Stuck.get {ok} {σ : State} (h : Stuck ok σ) {no j τ} (e : σ.attempt no j = some τ) : ok τ.stage := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hf
  exact h (no, f) (by simp [e]) j
theorem Stuck.set {ok} {σ : State} (h : Stuck ok σ) (no j) {τ : Attempt} (e : ok τ.stage) : Stuck ok (σ.setAttempt no j τ) := by
  intro b hb i
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  split_ifs
  · by_cases c : i = j
    · subst c; simpa only [update_self] using e
    · simpa only [update_of_ne c] using h a ha i
  · exact h a ha i
def Unanswered : (x : Call) → x.Reply → Prop | .release .., r => r = none | _, _ => True
/-- Picks pass the filter, and tests were on polynomials that fail it, or no attempt is allowed. -/
def Off (n : ℕ) : Stage → Prop
  | .made => True | .opened p => 0 < n ∧ ∀ x ∈ p, Filter x.c | .tested p c _ => (∀ x ∈ p, Filter x.c) ∧ ¬ Filter c | .spent => False
attribute [local irreducible] each hashPoint in
theorem pick_passes (A mu w) : Leaves (fun p => ∀ x ∈ p, Filter x.c) (pick (call <| Oracle.hash ·) A mu w : Prog Oracle Oracle.Answer _) := by
  unfold pick
  refine leaves_any' _ fun ct => ?_
  refine leaves_any' _ fun c x hx => ?_
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact of_decide_eq_true (List.find?_some (p := fun j => decide (Filter (c j))) hj)
attribute [local irreducible] pick digest in
theorem stuck (n s) (x : Call) (hx : ∀ no j c, x = .test no j c → 0 < n → ¬ Filter c) (σ) (h : Stuck (Off n) σ) :
    Leaves (fun y => Stuck (Off n) y.2 ∧ Unanswered x y.1) (answer ⟨0, 1, n⟩ s x σ) := by
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [answer]
  · exact fun _ => ⟨h, trivial⟩
  · exact leaves_ite (fun _ _ => ⟨h, trivial⟩) fun _ => ⟨h, trivial⟩
  · split; exacts [fun _ => ⟨h, trivial⟩, ⟨h, trivial⟩]
  · split; exacts [fun _ _ => ⟨h, trivial⟩, ⟨h, trivial⟩]
  · split; exacts [fun _ _ => ⟨h, trivial⟩, ⟨h, trivial⟩]
  · refine leaves_ite (fun _ _ _ => ⟨fun b hb j => ?_, trivial⟩) fun _ => ⟨h, trivial⟩
    rcases List.mem_append.1 hb with hb | hb
    exacts [h b hb j, List.mem_singleton.1 hb ▸ trivial]
  · split
    · refine leaves_ite (fun c => leaves_any' _ fun _ => ?_) fun _ => ⟨h, trivial⟩
      exact leaves_bind (pick_passes _ _ _) fun p hp => ⟨h.set _ _ ⟨Nat.zero_lt_of_lt c, hp⟩, trivial⟩
    · exact ⟨h, trivial⟩
  · split
    · have := h.get ‹_›
      exact ⟨h.set _ _ ⟨this.2, hx _ _ _ rfl this.1⟩, trivial⟩
    · exact ⟨h, trivial⟩
  · split
    · have := h.get ‹_›
      split_ifs with e
      · exact (this.2 (e ▸ this.1 _ rfl)).elim
      · exact (this.2 (e ▸ this.1 _ rfl)).elim
      · exact ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
theorem never (k n other) (ho : 0 < n → ∃ c, other = some c ∧ ¬ Filter c) : (game ⟨0, 1, n⟩ .message).chance (signer k other) = 0 := by
  rw [game, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_mul Oracle.law (p' := pure false) 0 fun g => ?_).trans (by simp)) zero_le)
  rw [zero_mul, nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
  have go {x k l} {σ : Pair × State} (hx : ∀ no j c, x = .test no j c → 0 < n → ¬ Filter c) (h : Stuck (Off n) σ.2)
      (next : ∀ y : x.Reply × State, Stuck (Off n) y.2 ∧ Unanswered x y.1 →
        Ends g ((k y.1).serve (host ⟨0, 1, n⟩) (σ.1, y.2) >>= l) (· = false)) :
      Ends g ((Prog.ask x k : Prog Call Call.Reply Output).serve (host ⟨0, 1, n⟩) σ >>= l) (· = false) := by
    change Ends g ((host _ x σ >>= fun y => (k y.1).serve (host _) y.2) >>= l) _
    rw [LawfulMonad.bind_assoc, host, bind_map_left]
    exact ends_bind (support_fixed g (stuck n σ.1 x hx σ.2 h)) next
  suffices e : ∀ s, Ends g ((signer k other ()).serve (host ⟨0, 1, n⟩) (s, State.empty) >>= fun r =>
      wins (call <| Oracle.hash ·) .message r.1 r.2.2) (· = false) from
    fun h => Bool.noConfusion (ends_then (g := g) (p := sample Stock.key) e true h)
  intro s
  refine go (σ := (s, State.empty)) nofun nofun fun _ h => ?_
  iterate 4 refine go nofun h.1 fun _ h => ?_
  change Ends g ((asking _ >>= _).serve (host _) _ >>= _) _
  rw [Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine ends_then fun p => go (fun _ _ c e pos => ?_) h.1 fun _ h => go nofun h.1 fun y h => ?_
  · obtain ⟨c', rfl, bad⟩ := ho pos
    cases e; exact bad
  obtain ⟨r, σ⟩ := y
  obtain rfl : r = none := h.2
  change Ends g (wins (call <| Oracle.hash ·) .message ⟨none, if false = true ∧ _ then _ else []⟩ σ) _
  intro b hb
  rw [if_neg (by simp), fixed_wins (H := fun x => g (.hash x)) fun _ => rfl, decide_eq_false] at hb
  · exact (PMF.mem_support_pure_iff ..).1 hb
  · rintro ⟨_, -, ⟨_, h, -⟩ | ⟨_, h, -⟩⟩ <;> cases h
theorem refused : Refused := fun k => ⟨never k 0 _ nofun, never k 1 _ fun _ => ⟨_, rfl, by
  unfold Filter
  simp only [Moulin.Witness.auto_eq fun i => if i < 49 then 1 else 0,
    Moulin.Witness.sides_eq fun i => Moulin.Witness.auto (fun i => if i < 49 then 1 else 0) i ^ 2]
  decide +kernel⟩⟩
theorem next {C g x k l} {σ : Pair × State} {E : x.Reply × State → Prop} (h : Ends g (answer C σ.1 x σ.2) E)
    (n : ∀ y, E y → Ends g ((k y.1).serve (host C) (σ.1, y.2) >>= l) (· = false)) :
    Ends g ((Prog.ask x k : Prog Call Call.Reply Output).serve (host C) σ >>= l) (· = false) := by
  change Ends g ((host _ x σ >>= fun y => (k y.1).serve (host _) y.2) >>= l) _
  rw [LawfulMonad.bind_assoc, host, bind_map_left]
  exact ends_bind h n
attribute [local irreducible] pick digest in
theorem forges : Forges := by
  refine ⟨keyed _ key_mem ?_, keyed _ key_mem ?_, fun new => ?_⟩
  · obtain ⟨d, hd⟩ := (each 4 fun _ => Size.small.dither).support_nonempty
    let τ (j : Fin 4) := Attempt.make .small (still.nonce j) noise.E 0 0 (d j)
    let σ : State := { made with blocks := [((0, .small), τ)] }
    have g0 : σ.attempt (0, .small) 0 = some (τ 0) := by simp [σ, State.attempt]
    refine step (_, σ) (by
      rw [answer, if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]
      exact mem_draw (still, fun _ => (noise, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))) ?_
    obtain ⟨mu, hmu⟩ := (fixed table (digest (call <| Oracle.hash ·) pub.1 [0])).support_nonempty
    refine step (_, { σ.setAttempt (0, .small) 0 _ with log := [([0], mu)] }) (by
      rw [answer, g0]
      exact mem_bind mu hmu (mem_bind _ ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
    change true ∈ (fixed table (wins (call <| Oracle.hash ·) .message
      ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ ⟨_, _, some pub, _, [([0], mu)]⟩)).support
    rw [fixed_wins (H := fun _ => Moulin.Witness.answer) fun _ => rfl, decide_eq_true]
    · exact (PMF.mem_support_pure_iff ..).2 rfl
    · exact ⟨pub, rfl, .inl ⟨_, rfl, ⟨(ok_iff ..).2 ⟨by simp [size, centred], rfl⟩, by simp [weight]⟩, by simp [Fresh.Holds]⟩⟩
  · refine step (none, made) (by rw [answer, if_neg fun h => Nat.not_lt_zero _ h.2.2]; exact here _) (step (none, made) (here _) ?_)
    change true ∈ (fixed table (wins (call <| Oracle.hash ·) .mu
      ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ made)).support
    rw [fixed_wins (H := fun _ => Moulin.Witness.answer) fun _ => rfl, decide_eq_true]
    · exact (PMF.mem_support_pure_iff ..).2 rfl
    · exact ⟨pub, rfl, .inl ⟨_, rfl, ⟨(ok_iff ..).2 ⟨by simp [size, centred], rfl⟩, by simp [weight]⟩, nofun⟩⟩
  rw [game, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_mul Oracle.law (p' := pure false) 0 fun g => ?_).trans (by simp)) zero_le)
  rw [zero_mul, nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
  suffices e : ∀ s, Ends g ((forger [] ()).serve (host ⟨0, 1, 1⟩) (s, State.empty) >>= fun r =>
      wins (call <| Oracle.hash ·) new r.1 r.2.2) (· = false) from
    fun h => Bool.noConfusion (ends_then (g := g) (p := sample Stock.key) e true h)
  intro s
  refine next (σ := (s, State.empty)) (E := fun y => y.2.blocks = [] ∧ y.2.log = [])
    (support_fixed g (leaves_ite (fun _ _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩)) fun y h => ?_
  refine next (E := fun y => y.2.blocks = [] ∧ y.2.log = []) (support_fixed g (by simp only [answer]; split; exacts [fun _ => h, h])) fun y h => ?_
  refine next (E := fun y => y.2.blocks = [] ∧ y.2.log = []) (support_fixed g (by simp only [answer]; split; exacts [fun _ _ => h, h])) fun y h => ?_
  refine next (E := fun z => z.2.log = [] ∧ (z.2.key = none ∨ ∃ τ, z.2.attempt (0, .small) 0 = some τ ∧ τ.stage = .made)) (support_fixed g (by
    refine leaves_ite (fun _ _ _ => ⟨h.2, .inr ⟨_, by simp [State.attempt, h.1]; rfl, rfl⟩⟩) fun c => ⟨h.2, .inl ?_⟩
    by_contra e
    exact c ⟨Option.isSome_iff_ne_none.2 e, by rw [h.1]; rfl, by rw [h.1]; exact Nat.zero_lt_one⟩)) fun y h => ?_
  refine next (E := fun z => ∀ k ∈ z.2.key, ([], muAt (fun x => g (.hash x)) k.1 []) ∈ z.2.log) (by
    rcases hk : y.2.key with _ | ⟨pk, t⟩
    · simp only [answer, hk]; exact ends_pure fun k e => nomatch hk.symm.trans e
    obtain ⟨⟨x, E, r, a, e, w, st⟩, at', rfl⟩ := h.2.resolve_left (by rw [hk]; nofun)
    simp only [answer, hk, at', h.1, List.length_nil, Nat.zero_lt_one, if_true]
    refine ends_bind (P := (· = muAt (fun x => g (.hash x)) pk [])) (fun b hb => ?_) fun mu e => ends_then fun _ => ends_pure ?_
    · rw [fixed_digest (H := fun x => g (.hash x)) fun _ => rfl, fixed_mu] at hb; exact (PMF.mem_support_pure_iff ..).1 hb
    · intro k hk'; obtain rfl := Option.some.inj (hk.symm.trans hk'); exact e ▸ List.mem_cons_self) fun y h => ?_
  change Ends g (wins (call <| Oracle.hash ·) new ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ y.2) _
  intro b hb
  rw [fixed_wins (H := fun x => g (.hash x)) fun _ => rfl, decide_eq_false] at hb
  · exact (PMF.mem_support_pure_iff ..).1 hb
  · rintro ⟨k, hk, ⟨_, ⟨⟩, -, fresh⟩ | ⟨_, e, -⟩⟩
    · cases new <;> exact fresh (List.mem_map_of_mem (h k hk))
    · cases e
end Moulin.IdealSigner.Witness
