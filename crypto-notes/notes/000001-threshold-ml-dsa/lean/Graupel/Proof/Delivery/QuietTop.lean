import Graupel.Proof.Delivery.QuietRun
import Graupel.Proof.Delivery.QuietTail
open Common.Hop
/-! # Graupel: a plain attempt is lucky except in the tails of the rounded noise -/
noncomputable section
namespace Graupel.Luck.Quiet
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out Graupel.Control Graupel.Live
open Common (avg avg_pure)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes) (a : Attempt)

theorem fixed_each {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (u : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (funext (·.elim0))
  | succ n ih =>
    rw [each, fixed_bind, u, PMF.pure_bind, fixed_bind, ih (v := Fin.tail v) fun i => u i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
/-- The coins of signer j under its own key. -/
def own (h : Table') (j : Party) (σ : Seed) (u : Use) (x : Context) : u.Coins := h (.inl ((j, j), .coins j σ u x))
def scene (d : Left E) (w : Rounded) (k : Fin 8192) (c : Challenge) (kept : Party → Kept E) (α : Streams) (view view' : Digest)
    (v' : Fin P4) (B : Fin 5 → LockMatrix) : Scene E :=
  ⟨d.κ, t.signers, fun j => (d.state j).secrets, kept, α, d.rid, view, view', a, w, k, c, v', B⟩
/-- The witnesses of an attempt: its pick, the values that the signers keep, the block's streams and the view. -/
structure Found (E : Evaluator) where
  (w : Rounded) (k : Fin 8192) (ct : Seed) (c : Challenge) (kept : Party → Kept E) (α : Streams) (view : Digest)
/-- All signers hold the attempt, the test accepts and the response fits. -/
structure Plain (h : Table') (d : Left E) (x : Found E) : Prop where
  picked : d.picks a = some (x.w, x.k, x.ct, x.c)
  valued : d.valued a
  held : ∀ j ∈ t.signers, (x.kept j).block = E.eval d.κ.table x.α ∧
    ∃ live, (d.state j).run 1 = .told t d.rid x.view live ∧ live a = some (x.kept j, x.ct, x.c)
  accepted : (scene t a d x.w x.k x.c x.kept x.α x.view 0 0 0).Accepted
  fits : (scene t a d x.w x.k x.c x.kept x.α x.view 0 0 0).Fits
    (withCoins F fun j => { (default : Got) with narrow := own h j (x.kept j).string .narrowNoise ⟨d.rid, a, 0⟩ })
def ctv (d : Left E) (x : Found E) : Ciphertext := E.ctValue d.κ.table (E.eval d.κ.table x.α) a.position x.c
/-- The sum of what the signers add to v is inside its margin. -/
def ValueQuiet (h : Table') (d : Left E) (x : Found E) : Prop :=
  |∑ j ∈ t.signers, extra .flood (E.scaled Noise.flood.bits (2 ^ 8 * P4)
    (coefficients (phaseShare (d.state j).secrets t.signers (ctv a d x)) 0))
    (own h j (x.kept j).string .valueNoise ⟨x.view, a, F.hash (.ciphertext (ctv a d x))⟩ 0)| ≤ 2 ^ 7 - 1
variable {F T N C t I msg a}
theorem fits_congr {s : Scene E} {F₁ : Primitives E} (h : s.Fits F₁) (got : Party → Got) (view' v' B)
    (e : ∀ j ∈ s.S, s.coins F₁ j .narrowNoise s.rid 0 = (got j).narrow) : let F₂ := withCoins F got
    ({ s with view' := view', v' := v', B := B } : Scene E).Fits F₂ := by
  intro F₂
  have : ∑ j ∈ s.S, s.narrow F₁ j = ∑ j ∈ s.S, ({ s with view' := view', v' := v', B := B } : Scene E).narrow F₂ j :=
    sum_congr rfl fun j m => by unfold Scene.narrow; rw [e j m]; unfold Scene.block; dsimp only; rfl
  unfold Scene.Fits at h ⊢
  dsimp only at h ⊢
  rwa [this] at h

/-! ## The two probes at fixed answers -/
theorem plain_found (h : Table') (y : Record × Held F T N) :
    fixed h (plainProbe F T N y.2.2 t y.1 y.2.1.1 a) true ≤ if ∃ x, Plain F t a h (left F T N y) x then 1 else 0 := by
  split_ifs with no
  · exact PMF.coe_le_one ..
  obtain ⟨r, ⟨g, ⟨⟩⟩, κ⟩ := y
  refine le_of_eq ?_
  unfold plainProbe
  dsimp only
  split
  swap; · exact PMF.pure_apply_of_ne _ _ (by simp)
  rename_i w k ct c v' hp hv
  rw [fixed_bind, fixed_each (v := fun j => h (.inr (.lockMatrix r.rid a ct (lockTag j v')))) fun _ => rfl, PMF.pure_bind, fixed_bind,
    fixed_each (v := fun j => match (g.state j : State E).run 1 with
      | .told _ _ _ live => match live a with
        | some (kept, _) => some (own h j kept.string .narrowNoise ⟨r.rid, a, 0⟩)
        | none => none
      | _ => none) fun j => ?_, PMF.pure_bind]
  · refine PMF.pure_apply_of_ne _ _ fun e => no ?_
    obtain ⟨-, kept, α, view, held, acc, fits⟩ := of_decide_eq_true e.symm
    have fits' := fits_congr (F := F) fits (fun j => { (default : Got) with narrow := own h j (kept j).string .narrowNoise ⟨r.rid, a, 0⟩ })
      0 0 0 fun j m => by
        obtain ⟨-, live, run, at'⟩ := held j m
        show Option.getD _ _ = _
        simp only [run, at']
        rfl
    exact ⟨⟨w, k, ct, c, kept, α, view⟩, hp, Option.isSome_of_eq_some hv, held, acc, fits'⟩
  · rcases (g.state j : State E).run 1 with _ | _ | _ | _ | _ | ⟨_, _, view, live⟩ <;> try rfl
    dsimp only
    rcases live a with _ | ⟨kept, _⟩ <;> rfl
theorem probe_found (h : Table') (y : Record × Held F T N) (x : Found E) {v'} (hv : y.1.values a = some v')
    (plain : Plain F t a h (left F T N y) x) (value : ValueQuiet F t a h (left F T N y) x) {B : Fin 5 → LockMatrix}
    (hB : ∀ j, h (.inr (.lockMatrix y.1.rid a x.ct (lockTag j v'))) = B j) :
    let d := left F T N y; let view' := F.hash (.values x.view y.1.values)
    let s := scene t a d x.w x.k x.c x.kept x.α x.view view' v' B
    (∀ p : LockPlace, p.val < lockPlaces #t.signers → |∑ j ∈ t.signers, extra .lock (E.scaled Noise.lock.bits (2 ^ 11)
      (lockValues (s.p j) t.signers B s.ct p)) (own h j (x.kept j).string .lockNoise ⟨view', a, s.lockHash F⟩ p)| ≤
      2 ^ (10 - symbolBits #t.signers) - 1) →
    (∀ i : Fin (5 * 256), |∑ j ∈ t.signers, extra .flood (E.scaled Noise.flood.bits (2 ^ 8 * q)
      (coefficients (phaseShare (s.p j) t.signers s.ctz) (i.castLE (by decide))))
      (own h j (x.kept j).string .responseNoise ⟨view', a, F.hash (.ciphertext s.ctz)⟩ i)| ≤ 2 ^ 7 - 1) →
    fixed h (probe F T N y.2.2 t y.1 y.2.1.1 a) true = 1 := by
  intro d view' s lock resp
  obtain ⟨r, ⟨g, ⟨⟩⟩, κ⟩ := y
  have hp : r.picks a = _ := plain.picked
  let got (j : Party) : Option Got := match (g.state j : State E).run 1 with
    | .told _ _ view live => match live a with
      | some (kept, _) =>
        let e := F.hash (.ciphertext (E.ctValue κ.table kept.block a.position x.c))
        let e' := F.hash (.ciphertext (κ.table.ctResponse x.c))
        some ⟨own h j kept.string .narrowNoise ⟨r.rid, a, 0⟩, own h j kept.string .valueNoise ⟨view, a, e⟩,
          own h j kept.string .lockNoise
            ⟨F.hash (.values view r.values), a, lockHash F κ.table kept.block a x.c ((r.values a).getD 0)⟩,
          own h j kept.string .responseNoise ⟨F.hash (.values view r.values), a, e'⟩⟩
      | none => none
    | _ => none
  have known (j) (m : j ∈ t.signers) : (got j).getD default = ⟨own h j (x.kept j).string .narrowNoise ⟨r.rid, a, 0⟩,
      own h j (x.kept j).string .valueNoise ⟨x.view, a, F.hash (.ciphertext s.ctv)⟩,
      own h j (x.kept j).string .lockNoise ⟨view', a, s.lockHash F⟩,
      own h j (x.kept j).string .responseNoise ⟨view', a, F.hash (.ciphertext s.ctz)⟩⟩ := by
    obtain ⟨block, live, run, at'⟩ := plain.held j m
    have run' : (g.state j : State E).run 1 = .told t r.rid x.view live := run
    have hv' : r.values a = some v' := hv
    simp only [got, run', at', block, hv', Option.getD_some]
    rfl
  unfold probe
  dsimp only
  rw [hp]
  dsimp only
  rw [fixed_bind, fixed_each (v := got) fun j => ?_, PMF.pure_bind, fixed_map, fixed_via (g' := fun z => h (.inr z)) fun _ => rfl]
  · unfold lucky
    have hv' : r.values a = some v' := hv
    rw [hp, hv']
    dsimp only
    rw [fixed_bind, fixed_each (v := B) fun j => by exact congrArg PMF.pure (hB j), PMF.pure_bind]
    refine (congrArg (fun p : PMF Bool => p true) (PMF.pure_map ..)).trans ?_
    rw [decide_eq_true, PMF.pure_apply_self]
    have fits := fits_congr (F := F) plain.fits (fun j => (got j).getD default) view' v' B fun j m => by rw [known j m]; rfl
    refine ⟨x.kept, x.α, x.view, plain.held, plain.accepted, ⟨?_, fun p hp => ?_, fun i => ?_⟩, fits⟩
    · refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun j m => ?_)) value
      show added E _ _ _ (((got j).getD default).value 0) = _
      rw [known j m]; rfl
    · refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun j m => ?_)) (lock p hp)
      show added E _ _ _ (((got j).getD default).lock p) = _
      rw [known j m]; rfl
    · refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun j m => ?_)) (resp i)
      show added E _ _ _ (((got j).getD default).response i) = _
      rw [known j m]; rfl
  · simp only [got]
    rcases (g.state j : State E).run 1 with _ | _ | _ | _ | _ | ⟨_, _, view, live⟩ <;> try rfl
    dsimp only
    rcases live a with _ | ⟨kept, _⟩ <;> rfl

/-! ## The tails -/
theorem own_keep {P : Use → Prop} {u} (no : ¬ P u) (G G' : Coins) (g j σ x) :
    own (coined (mix P G G') g) j σ u x = own (coined G g) j σ u x := if_neg no
theorem own_new {P : Use → Prop} {u} (yes : P u) (G G' : Coins) (g j σ x) :
    own (coined (mix P G G') g) j σ u x = G' (spot (j, j) j σ u x) := if_pos yes
theorem agree_mix {P : Use → Prop} {n : ℕ} (late : ∀ u, P u → n < stageOf u) (G G' : Coins) (g) :
    Agree n (coined (mix P G G') g) (coined G g) := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro c (_ | _ | ⟨j, σ, u, x⟩) early
  exacts [rfl, rfl, if_neg fun p => (late u p).not_ge (early _ rfl)]
theorem independent (u : Use) (S : Finset Party) (σ : Party → Seed) (x : Context) (φ : Party → u.Coins → ℝ≥0∞) :
    mean (unif Coins) (fun G => ∏ j ∈ S, φ j (G (spot (j, j) j (σ j) u x))) = ∏ j ∈ S, mean (unif u.Coins) (φ j) :=
  avg_prod u (fun j => ((j, j), j, σ j, x.view, x.attempt, x.ciphertexts)) (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1) S φ
theorem avg_add {α : Type} (p : PMF α) (f f' : α → ℝ≥0∞) : avg p (fun b => f b + f' b) = avg p f + avg p f' := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem avg_mul {α : Type} (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : avg p (fun b => c * f b) = c * avg p f := by
  simp only [avg, mul_left_comm _ c, ENNReal.tsum_mul_left]
theorem Plain.mix {P : Use → Prop} (no : ¬ P .narrowNoise) {G : Coins} (G') {g d x} (h : Plain F t a (coined G g) d x) :
    Plain F t a (coined (Quiet.mix P G G') g) d x := by
  have e (j σ y) := own_keep no G G' g j σ y
  refine ⟨h.picked, h.valued, h.held, h.accepted, ?_⟩
  simp only [e]
  exact h.fits
theorem late_tail (G : Coins) (g) (y : Record × Held F T N) :
    (1 - .ofReal 0.0342) * (if ∃ x, Plain F t a (coined G g) (left F T N y) x ∧ ValueQuiet F t a (coined G g) (left F T N y) x then 1 else 0) ≤
    avg (unif Coins) fun G' => fixed (coined (mix (fun u => u = .lockNoise ∨ u = .responseNoise) G G') g)
      (probe F T N y.2.2 t y.1 y.2.1.1 a) true := by
  split_ifs with yes
  swap; · rw [mul_zero]; exact zero_le
  obtain ⟨x, plain, value⟩ := yes
  obtain ⟨v', hv⟩ := Option.isSome_iff_exists.1 plain.valued
  let d := left F T N y; let view' := F.hash (.values x.view y.1.values)
  let B (j : Fin 5) : LockMatrix := g (.inr (.lockMatrix d.rid a x.ct (lockTag j v')))
  let s := scene t a d x.w x.k x.c x.kept x.α x.view view' v' B
  have lock := lock_tail (P := unif Coins) (S := t.signers) (X := fun j G' => G' (spot (j, j) j (x.kept j).string .lockNoise
    ⟨view', a, s.lockHash F⟩)) (independent .lockNoise _ _ _)
    fun j p => E.scaled Noise.lock.bits (2 ^ 11) (lockValues (s.p j) t.signers B s.ct p)
  have resp := response_tail (P := unif Coins) (S := t.signers) (X := fun j G' => G' (spot (j, j) j (x.kept j).string .responseNoise
    ⟨view', a, F.hash (.ciphertext s.ctz)⟩)) (independent .responseNoise _ _ _)
    fun j i => E.scaled Noise.flood.bits (2 ^ 8 * q) (coefficients (phaseShare (s.p j) t.signers s.ctz) (i.castLE (by decide)))
  rw [mul_one, tsub_le_iff_right, show ENNReal.ofReal 0.0342 = .ofReal 0.033 + .ofReal 0.0012 by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add lock resp))
  refine le_of_eq_of_le (avg_const (unif Coins) 1).symm (le_of_le_of_eq (avg_le_avg fun G' _ => ?_)
    ((avg_add ..).trans (congrArg _ (avg_add ..))))
  split_ifs with l r
  · refine le_of_eq_of_le (probe_found _ y x hv (plain.mix (by simp) G') ?_ (B := B) (fun _ => rfl) (fun p hp => ?_)
      fun i => ?_).symm le_self_add
    · exact le_of_eq_of_le (congrArg _ (sum_congr rfl fun j _ => by rw [own_keep (by simp)])) value
    · exact le_of_eq_of_le (congrArg _ (sum_congr rfl fun j _ => by rw [own_new (.inl rfl)])) (l p hp)
    · exact le_of_eq_of_le (congrArg _ (sum_congr rfl fun j _ => by rw [own_new (.inr rfl)])) (r i)
  · exact le_add_left le_add_self
  · exact le_add_left le_self_add
  · exact le_add_left le_self_add
theorem value_part (G : Coins) (g) (d : Left E) :
    (1 - .ofReal (1 / 10 ^ 6)) * (if ∃ x, Plain F t a (coined G g) d x then 1 else 0) ≤
    avg (unif Coins) fun G' => if ∃ x, Plain F t a (coined (mix (· = .valueNoise) G G') g) d x ∧
      ValueQuiet F t a (coined (mix (· = .valueNoise) G G') g) d x then 1 else 0 := by
  split_ifs with yes
  swap; · rw [mul_zero]; exact zero_le
  obtain ⟨x, plain⟩ := yes
  have value := value_tail (P := unif Coins) (S := t.signers) (X := fun j G' => G' (spot (j, j) j (x.kept j).string .valueNoise
    ⟨x.view, a, F.hash (.ciphertext (ctv a d x))⟩)) (independent .valueNoise _ _ _)
    fun j => E.scaled Noise.flood.bits (2 ^ 8 * P4) (coefficients (phaseShare (d.state j).secrets t.signers (ctv a d x)) 0)
  rw [mul_one, tsub_le_iff_right]
  refine le_trans ?_ (add_le_add le_rfl value)
  refine le_of_eq_of_le (avg_const (unif Coins) 1).symm (le_of_le_of_eq (avg_le_avg fun G' _ => ?_) (avg_add ..))
  by_cases v : ValueQuiet F t a (coined (mix (· = .valueNoise) G G') g) d x
  · rw [if_pos ⟨x, plain.mix (by simp) G', v⟩]; exact le_self_add
  · refine le_of_eq_of_le (if_neg fun u => v ?_).symm le_add_self
    exact le_of_eq_of_le (congrArg _ (sum_congr rfl fun j _ => by rw [own_new (P := (· = .valueNoise)) rfl])) u

/-! ## The hop -/
theorem at_table (g : Table') : (1 - .ofReal 0.0342) * (1 - .ofReal (1 / 10 ^ 6)) *
    avg (unif Coins) (fun G => fixed (coined G g) (stage F T N C t I msg a >>= fun y => plainProbe F T N y.2.2 t y.1 y.2.1.1 a) true) ≤
    avg (unif Coins) fun G => fixed (coined G g) (stage F T N C t I msg a >>= fun y => probe F T N y.2.2 t y.1 y.2.1.1 a) true := by
  simp only [fixed_bind, bind_true]
  let μ (G : Coins) := fixed (coined G g) (stage F T N C t I msg a)
  let mid (G : Coins) (d : Left E) : ℝ≥0∞ := if ∃ x, Plain F t a (coined G g) d x ∧ ValueQuiet F t a (coined G g) d x then 1 else 0
  have second : (1 - .ofReal (1 / 10 ^ 6)) * avg (unif Coins) (fun G => avg (μ G) fun y =>
      fixed (coined G g) (plainProbe F T N y.2.2 t y.1 y.2.1.1 a) true) ≤ avg (unif Coins) fun G => avg ((μ G).map (left F T N)) (mid G) := by
    rw [avg_mixed (· = .valueNoise) fun G => avg ((μ G).map (left F T N)) (mid G), ← avg_mul]
    refine avg_le_avg fun G _ => ?_
    have same (G') : (μ (mix (· = .valueNoise) G G')).map (left F T N) = (μ G).map (left F T N) :=
      stage_left (agree_mix (by rintro _ rfl; decide) G G' g)
    simp only [same]
    rw [Hyb.avg_comm, avg_map, ← avg_mul]
    exact avg_le_avg fun y _ => (mul_le_mul_right (plain_found _ y) _).trans (value_part G g _)
  rw [mul_assoc]
  refine (mul_le_mul_right second _).trans ?_
  rw [avg_mixed (fun u => u = .lockNoise ∨ u = .responseNoise) fun G => avg (μ G) fun y =>
    fixed (coined G g) (probe F T N y.2.2 t y.1 y.2.1.1 a) true, ← avg_mul]
  refine avg_le_avg fun G _ => ?_
  have same (G') : μ (mix (fun u => u = .lockNoise ∨ u = .responseNoise) G G') = μ G :=
    stage_late (agree_mix (by rintro _ (rfl | rfl) <;> decide) G G' g)
  simp only [same]
  rw [Hyb.avg_comm, avg_map, ← avg_mul]
  exact avg_le_avg fun y _ => late_tail G g y
theorem product : (1 - 0.035) * rfPlain F T N C t I msg a ≤ rfLuck F T N C t I msg a := by
  have key := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (eager (mul_le_one' tsub_le_self tsub_le_self)
    (at_table (F := F) (T := T) (N := N) (C := C) (t := t) (I := I) (msg := msg) (a := a)))
  have one (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1) : (1 - ENNReal.ofReal x).toReal = 1 - x := by
    rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 h') ENNReal.one_ne_top, ENNReal.toReal_ofReal h, ENNReal.toReal_one]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, one _ (by norm_num) (by norm_num), one _ (by norm_num) (by norm_num)] at key
  have e := chance_eq (F := F) (T := T) (N := N) (C := C) (t := t) (I := I) (msg := msg) (a := a)
  refine le_trans ?_ (key.trans_eq (e fun r s => probe F T N s.2 t r s.1.1 a).symm)
  rw [show rfPlain F T N C t I msg a = _ from e fun r s => plainProbe F T N s.2 t r s.1.1 a]
  exact mul_le_mul_of_nonneg_right (by norm_num) ENNReal.toReal_nonneg
theorem soundX : SoundX 128 0.035 0 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
  rw [sub_zero]; exact product
end Graupel.Luck.Quiet
