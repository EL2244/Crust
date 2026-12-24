import OutsideTables.Witness.Controls.SumsForms

/-! # Controls: screens, factors and lock keys

Each claim is on the sums that a coordinator reads at one or several positions under fixed oracles. None is played in a whole game. -/
noncomputable section
namespace OutsideTables.Wire.Controls.Sums
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item Position Fp)
variable {p : Profile} {R : Rings p} {s : Scene R} {g : Tables R} {ε ε' : ℝ} {l : Listing p} {i : ℕ} {π : Pick} {v : Fp}

/-- The oracles with other screens and factors for the kit `κ`, or other lock keys. -/
def guarded (g : Tables R) (κ : Name) (y : GuardP R × Guard2 R) : Tables R := update g (.guards κ) y
def locked (g : Tables R) (y : R.L × R.K) : Tables R := update g .locks y
theorem guarded_guards (κ y) : guarded g κ y (.guards κ) = y := update_self ..
theorem guarded_locks (κ y) : guarded g κ y .locks = g .locks := update_of_ne (by simp) ..
theorem guarded_parts (κ y n) : guarded g κ y (.parts n) = g (.parts n) := update_of_ne (by simp) ..
theorem locked_locks (y) : locked g y .locks = y := update_self ..
theorem locked_guards (y κ) : locked g y (.guards κ) = g (.guards κ) := update_of_ne (by simp) ..
theorem locked_parts (y n) : locked g y (.parts n) = g (.parts n) := update_of_ne (by simp) ..
theorem same_parts {g' : Tables R} {n} (e : g' (.parts n) = g (.parts n)) (S) : s.hidden g' S n = s.hidden g S n ∧ s.wraps g' S n = s.wraps g S n := by
  simp only [Scene.hidden, Scene.wraps, Scene.parts, e, and_self]
theorem corrupt_hidden {S n t} (h : p.keeper (.attempt n) t ∈ s.C) : s.hidden g S n t = 0 := if_pos h
theorem smul_eq_zero_of (h : R.Ok ε ε') {d : Fp} (hd : d ≠ 0) {x : R.L} (e : d • x = 0) : x = 0 := by
  rw [Algebra.smul_def] at e
  exact (mul_eq_zero.1 e).resolve_left fun z => hd (h.up (z.trans (map_zero _).symm))
/-- What the told values lack, modulo `P` and for each token in `K`. -/
def lackP (s : Scene R) (g : Tables R) (x : Position) (π : Pick) (v : Fp) (σ : R.L) : R.L := (s.number x π.chal - v) • (g .locks).1 + σ
def lack2 (s : Scene R) (g : Tables R) (x : Position) (v : Fp) (σ : R.K) (b : Bool) : R.K := (if b = s.verdict x.kit v then 0 else (g .locks).2) + σ

variable (h : Fine s.C s.C' s.Cs R ε ε') (k : s.Has (l.at i).kit)
include h k
/-! ## With all rules kept -/
/-- **The sums under Open are uniform,** for uniform screens. -/
theorem open_uniform : (unif (GuardP R × Guard2 R)).map (fun y => s.read (guarded g (l.at i).kit y) (.open l i π v)) = unif (R.L × R.K) :=
  unif_affine (AddMonoidHom.mk' (fun y : GuardP R × Guard2 R => (-y.1.1, -y.2.1)) fun a b => by ext <;> simp <;> abel)
    (fun x => ⟨((-x.1, 0), (-x.2, 0)), by simp⟩) ((s.number (l.at i) π.chal - v) • (g .locks).1,
      (g .locks).2 * (1 + if s.verdict (l.at i).kit v then 1 else 0)) fun y => by
      rw [read_open h k, guarded_guards, guarded_locks]
      exact Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
/-- **A sum under Answer is uniform if the told values lack something,** for uniform factors: all sums modulo `P`, all sums for one token in `K`, and all sums together. -/
theorem answer_uniform (σ : R.L × R.K) : let a (y) := s.answered (guarded g (l.at i).kit y) l i π v σ
    (lackP s g (l.at i) π v σ.1 ≠ 0 → (unif (GuardP R × Guard2 R)).map (fun y t => (a y t).1) = unif (p.Place → R.Tok)) ∧
    (∀ b, lack2 s g (l.at i) v σ.2 b ≠ 0 → (unif (GuardP R × Guard2 R)).map (fun y t => (a y t).2 b) = unif (p.Place → R.K)) ∧
    (lackP s g (l.at i) π v σ.1 ≠ 0 → (∀ b, lack2 s g (l.at i) v σ.2 b ≠ 0) → (unif (GuardP R × Guard2 R)).map a = unif _) := by
  intro a
  have e (y t) : a y t = ((s.hidden g l.signers (l.at i).attempt t).1 + R.circ (y.1.2 t) (lackP s g (l.at i) π v σ.1), fun b =>
      (s.hidden g l.signers (l.at i).attempt t).2 b + s.wraps g l.signers (l.at i).attempt t b + y.2.2 t b * lack2 s g (l.at i) v σ.2 b) := by
    simp only [a, answered_eq h k, guarded_guards, guarded_locks, same_parts (guarded_parts ..), lackP, lack2, add_right_comm]
  generalize lackP s g (l.at i) π v σ.1 = x at e
  generalize lack2 s g (l.at i) v σ.2 = x' at e
  refine ⟨fun hx => ?_, fun b hb => ?_, fun hx hb => ?_⟩
  · choose f hf using h.rings.circ x hx
    exact unif_affine (AddMonoidHom.mk' (fun (y : GuardP R × Guard2 R) t => R.circ (y.1.2 t) x) fun a b => by ext; simp)
      (fun w => ⟨((0, fun t => f (w t)), 0), funext fun t => hf (w t)⟩) (fun t => (s.hidden g l.signers (l.at i).attempt t).1) fun y => funext fun t => by rw [e]; rfl
  · exact unif_affine (AddMonoidHom.mk' (fun (y : GuardP R × Guard2 R) t => y.2.2 t b * x' b) fun a b => by ext; simp [add_mul])
      (fun w => ⟨(0, (0, fun t _ => w t / x' b)), funext fun t => div_mul_cancel₀ _ hb⟩)
      (fun t => (s.hidden g l.signers (l.at i).attempt t).2 b + s.wraps g l.signers (l.at i).attempt t b) fun y => funext fun t => by rw [e]; rfl
  · choose f hf using h.rings.circ x hx
    exact unif_affine (AddMonoidHom.mk' (fun (y : GuardP R × Guard2 R) t => (R.circ (y.1.2 t) x, fun b => y.2.2 t b * x' b)) fun a b => by ext <;> simp [add_mul])
      (fun w => ⟨((0, fun t => f (w t).1), (0, fun t b => (w t).2 b / x' b)), funext fun t => Prod.ext (hf (w t).1) (funext fun b => div_mul_cancel₀ _ (hb b))⟩)
      (fun t => ((s.hidden g l.signers (l.at i).attempt t).1, fun b => (s.hidden g l.signers (l.at i).attempt t).2 b + s.wraps g l.signers (l.at i).attempt t b))
      fun y => funext fun t => by rw [e]; rfl

/-! ## Screens -/
/-- Control, on the sums under Open. With no screen in `K` and `λ' ≠ 0` the sum is zero exactly if the kit passes at the told number, be it true or false. With no screen
modulo `P` a false number shows `λ`. With both screens the sums are uniform. -/
theorem screens_needed : ((g .locks).2 ≠ 0 → ((s.read (bent (some .screen2) g) (.open l i π v)).2 = 0 ↔ s.verdict (l.at i).kit v)) ∧
    (let g' := bent (some .screenP) g; let d : Fp := s.read g' (.mask l i π)
      v ≠ d → (algebraMap Fp R.L (d - v))⁻¹ * (s.read g' (.open l i π v)).1 = (g .locks).1) ∧
    (unif (GuardP R × Guard2 R)).map (fun y => s.read (guarded g (l.at i).kit y) (.open l i π v)) = unif (R.L × R.K) := by
  refine ⟨fun ne => ?_, fun ne => ?_, open_uniform h k⟩
  · rw [read_open h k]
    cases s.verdict (l.at i).kit v <;> simp [bent, ne, CharTwo.add_self_eq_zero]
  · rw [read_mask h k] at ne ⊢
    rw [read_open h k]
    simp only [bent, if_true]
    rw [sub_zero, Algebra.smul_def, inv_mul_cancel_left₀ fun z => ne (sub_eq_zero.1 (h.rings.up (z.trans (map_zero _).symm))).symm]

/-! ## Lock keys -/
/-- Control, on the sums under Answer at a false number. If the told `e^P` holds a right guess of `λ`, all tokens `κ^P` show. A guess that is fixed before is right with
chance exactly `1/|L|`, so this term of `layer` is needed. At a wrong guess the sums are uniform. -/
theorem guess_lock (ne : v ≠ s.number (l.at i) π.chal) (σ : R.L × R.K) :
    (lackP s g (l.at i) π v σ.1 = 0 → ∀ t, (s.answered g l i π v σ t).1 = (s.hidden g l.signers (l.at i).attempt t).1) ∧
    mean (unif (R.L × R.K)) (fun y => ind (lackP s (locked g y) (l.at i) π v σ.1 = 0)) = (Fintype.card R.L : ENNReal)⁻¹ ∧
    (lackP s g (l.at i) π v σ.1 ≠ 0 →
      (unif (GuardP R × Guard2 R)).map (fun y t => (s.answered (guarded g (l.at i).kit y) l i π v σ t).1) = unif (p.Place → R.Tok)) := by
  refine ⟨fun z t => ?_, unif_meets (unif_affine (AddMonoidHom.mk' (fun y : R.L × R.K => (s.number (l.at i) π.chal - v) • y.1) fun a b => smul_add ..)
    (fun x => ?_) σ.1 fun y => by rw [lackP, locked_locks, add_comm]; rfl) 0, (answer_uniform h k σ).1⟩
  · rw [answered_eq h k]; rw [lackP] at z; simp only [z, map_zero, add_zero]
  · have : Injective fun y : R.L => (s.number (l.at i) π.chal - v) • y := fun a b e =>
      sub_eq_zero.1 (smul_eq_zero_of h.rings (sub_ne_zero.2 ne.symm) (by rw [smul_sub]; exact sub_eq_zero.2 e))
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective this x
    exact ⟨(y, 0), hy⟩
/-- Control, on the sums under Answer. If the told `e²` is the true one plus `x` and `λ' = x`, the token against the verdict shows under the wraps. This covers a right guess
(`x ≠ 0`) and `λ' = 0` on true values (`x = 0`, where both tokens show). Each has chance exactly `1/|K|`, so these terms of `layer` are needed. If `λ' ≠ x`, the sums for this
token are uniform. -/
theorem guess_lock2 (σ : R.L × R.K) : let b := s.verdict (l.at i).kit v; let n := (l.at i).attempt
    ((g .locks).2 = σ.2 → ∀ t, (s.answered g l i π v σ t).2 (!b) - s.wraps g l.signers n t (!b) = (s.hidden g l.signers n t).2 (!b)) ∧
    (σ.2 = 0 → ∀ t, (s.answered g l i π v σ t).2 b - s.wraps g l.signers n t b = (s.hidden g l.signers n t).2 b) ∧
    mean (unif (R.L × R.K)) (fun y => ind ((locked g y .locks).2 = σ.2)) = (Fintype.card R.K : ENNReal)⁻¹ ∧
    ((g .locks).2 ≠ σ.2 →
      (unif (GuardP R × Guard2 R)).map (fun y t => (s.answered (guarded g (l.at i).kit y) l i π v σ t).2 (!b)) = unif (p.Place → R.K)) := by
  refine ⟨fun z t => ?_, fun z t => ?_, unif_meets (unif_affine (AddMonoidHom.snd _ _) Prod.snd_surjective 0 fun y => by rw [locked_locks, zero_add]; rfl) _,
    fun ne => (answer_uniform h k σ).2.1 _ fun z => ne ?_⟩
  · rw [answered_eq h k]; simp [z, CharTwo.add_self_eq_zero]
  · rw [answered_eq h k]; simp [z]
  · simpa [lack2, CharTwo.add_eq_zero] using z

/-! ## Factors -/
/-- Control, on the sums under Answer. Let all places read one factor, and let the keeper at the place `t` be corrupt. For all told values the sums at a place `t'`, less
those at `t`, give all three tokens of `t'`, the two in `K` under the wraps. With a factor for each place the sums are uniform if the told values lack something. -/
theorem places_needed {t : p.Place} (ht : p.keeper (.attempt (l.at i).attempt) t ∈ s.C) (σ : R.L × R.K) :
    let n := (l.at i).attempt; let a := s.answered (bent (some .places) g) l i π v σ; let w := s.wraps g l.signers n
    (∀ t', (a t').1 - (a t).1 = (s.hidden g l.signers n t').1 ∧ ∀ b, (a t').2 b - w t' b - ((a t).2 b - w t b) = (s.hidden g l.signers n t').2 b) ∧
    (lackP s g (l.at i) π v σ.1 ≠ 0 → (∀ b, lack2 s g (l.at i) v σ.2 b ≠ 0) →
      (unif (GuardP R × Guard2 R)).map (fun y => s.answered (guarded g (l.at i).kit y) l i π v σ) = unif _) := by
  refine ⟨fun t' => ?_, (answer_uniform h k σ).2.2⟩
  have e := same_parts (s := s) (g := g) (g' := bent (some .places) g) (n := (l.at i).attempt) (by simp [bent]) l.signers
  simp only [answered_eq h k, e, corrupt_hidden ht]
  exact ⟨by simp [bent], fun b => by simp [bent]⟩
theorem pair_joint (σ : R.L × R.K) (hb : ∀ b, lack2 s g (l.at i) v σ.2 b ≠ 0) :
    (unif (GuardP R × Guard2 R)).map (fun y t => (s.answered (guarded g (l.at i).kit y) l i π v σ t).2) = unif (p.Place → Bool → R.K) := by
  refine unif_affine (AddMonoidHom.mk' (fun (y : GuardP R × Guard2 R) t b => y.2.2 t b * lack2 s g (l.at i) v σ.2 b) fun a b => by ext; simp [add_mul])
      (fun w => ⟨(0, (0, fun t b => w t b / lack2 s g (l.at i) v σ.2 b)), funext fun t => funext fun b => div_mul_cancel₀ _ (hb b)⟩)
      (fun t b => (s.hidden g l.signers (l.at i).attempt t).2 b + s.wraps g l.signers (l.at i).attempt t b) fun y => funext fun t => funext fun b => ?_
  simp only [answered_eq h k, guarded_guards, guarded_locks, same_parts (guarded_parts ..), lack2, add_right_comm]
  rfl
/-- Control, on the sums under Answer. Let both tokens in `K` read one factor `f ≠ 0` at the place `t` of a corrupt keeper. The number and `e^P` are true, so the tokens `κ^P` show and
the wraps come off. If `e²` is false by a known `x ≠ 0`, the two sums at `t` fix `λ'` up to the verdict. With a factor for each token the sums for both tokens are uniform together, unless `λ' = x`. -/
theorem pair_needed {t : p.Place} (ht : p.keeper (.attempt (l.at i).attempt) t ∈ s.C) {x : R.K} (hx : x ≠ 0) (hf : (g (.guards (l.at i).kit)).2.2 t true ≠ 0) :
    let n := (l.at i).attempt; let v := s.number (l.at i) π.chal; let a := s.answered (bent (some .pair) g) l i π v (0, x)
    let u (b) := (a t).2 b - s.wraps g l.signers n t b
    (∀ t', (a t').1 = (s.hidden g l.signers n t').1) ∧ (g .locks).2 = x * (u false + u true) / u (s.verdict (l.at i).kit v) ∧
    ((g .locks).2 ≠ x → (unif (GuardP R × Guard2 R)).map (fun y t => (s.answered (guarded g (l.at i).kit y) l i π v (0, x) t).2) = unif (p.Place → Bool → R.K)) := by
  have e := same_parts (s := s) (g := g) (g' := bent (some .pair) g) (n := (l.at i).attempt) (by simp [bent]) l.signers
  have two : (2 : R.K) = 0 := CharTwo.two_eq_zero
  refine ⟨fun t' => by simp [answered_eq h k, e], ?_, fun ne => pair_joint h k _ fun b => ?_⟩
  · simp only [answered_eq h k, e, corrupt_hidden ht]
    cases s.verdict (l.at i).kit _ <;> simp [bent] <;> field_simp <;> linear_combination (-x) * two
  · unfold lack2; split_ifs
    · simpa using hx
    · simpa [CharTwo.add_eq_zero] using ne
omit k in
/-- Control, on the sums under Answer at several positions. Let all kits read the same factors, and let the keeper at the place `t` be corrupt in all attempts.
Positions with true numbers and `e^P` false by known values `y_j`, and one with a false number, test each guess of `λ` among the sums `∑ c_j y_j` with no further message,
if `f ∘ ·` is one to one. With factors for each kit each of these sums is uniform (`answer_uniform`). -/
theorem kits_show_lock {ι : Type} [Fintype ι] {t : p.Place} (L : ι → Listing p × ℕ × Pick) (y : ι → R.L) (k : s.Has (l.at i).kit)
    (k' : ∀ j, s.Has ((L j).1.at (L j).2.1).kit) (ht : p.keeper (.attempt (l.at i).attempt) t ∈ s.C)
    (ht' : ∀ j, p.keeper (.attempt ((L j).1.at (L j).2.1).attempt) t ∈ s.C) (ne : v ≠ s.number (l.at i) π.chal)
    (one : Injective (R.circ ((g (.guards 0)).1.2 t))) (c : ι → Fp) : let g' := bent (some .kits) g
    let a (j) := (s.answered g' (L j).1 (L j).2.1 (L j).2.2 (s.number ((L j).1.at (L j).2.1) (L j).2.2.chal) (y j, 0) t).1
    (s.answered g' l i π v 0 t).1 = (s.number (l.at i) π.chal - v) • ∑ j, c j • a j ↔ (g .locks).1 = ∑ j, c j • y j := by
  intro g' a
  have e (j) : a j = R.circ ((g (.guards 0)).1.2 t) (y j) := by simp [a, answered_eq h (k' j), corrupt_hidden (ht' j), g', bent]
  have e₀ : (s.answered g' l i π v 0 t).1 = R.circ ((g (.guards 0)).1.2 t) ((s.number (l.at i) π.chal - v) • (g .locks).1) := by
    simp [answered_eq h k, corrupt_hidden ht, g', bent]
  simp only [e, e₀, ← map_smul, ← map_sum, one.eq_iff]
  exact ⟨fun z => sub_eq_zero.1 (smul_eq_zero_of h.rings (sub_ne_zero.2 ne.symm) (by rw [smul_sub]; exact sub_eq_zero.2 z)), fun z => by rw [z]⟩
omit k in
/-- Control, in `K`, under the same change. Two positions have true numbers and true `e^P` and are refused. In the first `e²` is false by a known `x ≠ 0`. The two sums for the
accept token at `t` give `λ'`, if the factor is not zero. -/
theorem kits_show_lock2 {l' : Listing p} {i' : ℕ} {π' : Pick} {t : p.Place} (k : s.Has (l.at i).kit) (k' : s.Has (l'.at i').kit)
    (ht : p.keeper (.attempt (l.at i).attempt) t ∈ s.C) (ht' : p.keeper (.attempt (l'.at i').attempt) t ∈ s.C) {x : R.K} (hx : x ≠ 0)
    (hf : (g (.guards 0)).2.2 t true ≠ 0) : let g' := bent (some .kits) g; let v := s.number (l.at i) π.chal; let v' := s.number (l'.at i') π'.chal
    let u := (s.answered g' l i π v (0, x) t).2 true - s.wraps g l.signers (l.at i).attempt t true
    let u' := (s.answered g' l' i' π' v' 0 t).2 true - s.wraps g l'.signers (l'.at i').attempt t true
    s.verdict (l.at i).kit v = false → s.verdict (l'.at i').kit v' = false → (g .locks).2 = x * u' / (u - u') := by
  intro g' v v' u u' b b'
  have e (n S) := same_parts (s := s) (g := g) (g' := g') (n := n) (by simp [g', bent]) S
  have e₁ : u = (g (.guards 0)).2.2 t true * ((g .locks).2 + x) := by simp [u, answered_eq h k, e, corrupt_hidden ht, b, g', bent]
  have e₂ : u' = (g (.guards 0)).2.2 t true * (g .locks).2 := by simp [u', answered_eq h k', e, corrupt_hidden ht', b', g', bent]
  rw [e₁, e₂, mul_add, add_sub_cancel_left]; field_simp

end OutsideTables.Wire.Controls.Sums
