import Faest.QProof.IcmInflRep
/-! Total influence (`lem:infl`): powers of `𝓛` grow at most like `(tN)^j` on functions of degree `t`. -/
namespace Faest.QI.Infl
open Prog hiding pure bind
open Ideal
variable {κ n d : Nat} {t : Nat}

def Deg (t : Nat) (f : Cipher κ n → Rat) : Prop := ∀ D, 1 ≤ D → ∃ W, Rep D t f W

def ip (f g : Cipher κ n → Rat) : Rat := icm fun E => f E * g E

theorem ip_Bop (f g : Cipher κ n → Rat) :
    ip f (Bop g) = lsum Enum.elems fun T : Triple κ n => ip f g - icm fun E => f E * g (E.swapIn T) := by
  unfold ip Bop
  simp only [← lsum_mul_left, icm_lsum]
  refine lsum_congr fun T _ => ?_
  have := expect_add (idealCipher κ n) (fun E => f E * (g E - g (E.swapIn T))) fun E => f E * g (E.swapIn T)
  rw [show (fun E => f E * (g E - g (E.swapIn T)) + f E * g (E.swapIn T)) = fun E => f E * g E from
    funext fun _ => by grind] at this
  unfold icm; grind

theorem ip_comm (f g : Cipher κ n → Rat) : ip f g = ip g f := by simp only [ip, Rat.mul_comm]

theorem Bop_symm (f g : Cipher κ n → Rat) : ip f (Bop g) = ip (Bop f) g := by
  rw [ip_comm (Bop f), ip_Bop, ip_Bop, ip_comm g]
  refine lsum_congr fun T _ => ?_
  rw [← icm_swapIn T fun E => g E * f (E.swapIn T)]
  simp only [swapIn_swapIn, Rat.mul_comm]

theorem ip_nonneg (f : Cipher κ n → Rat) : 0 ≤ ip f f := expect_nonneg _ fun _ => sq_pos _

theorem ip_cs (f g : Cipher κ n → Rat) : ip f g ^ 2 ≤ ip g g * ip f f := cauchy_aux (ip_nonneg g) fun s => by
  unfold ip icm
  rw [← expect_mul_left, ← expect_mul_left, ← expect_add]
  exact expect_mono _ fun E => by have := sq_pos (f E - s * g E); grind

def iter (f : Cipher κ n → Rat) : Nat → Cipher κ n → Rat
  | 0 => f
  | j + 1 => Bop (iter f j)

theorem bernoulli {e : Rat} (he : 0 ≤ e) (j : Nat) : 1 + j * e ≤ (1 + e) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + e by grind)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) (sq_pos e)
    rw [Rat.pow_succ]; push_cast; grind

theorem exists_nat_gt (x : Rat) : ∃ j : Nat, x < j := by
  refine ⟨(x.floor + 1).toNat, Std.lt_of_lt_of_le (Rat.lt_floor_add_one x) ?_⟩
  rw [← Rat.intCast_natCast]
  exact Rat.intCast_le_intCast.2 (Int.self_le_toNat _)

/-- A log-convex sequence below `W a^j` starts with a ratio of at most `a`. -/
theorem ratio {u : Nat → Rat} {a W : Rat} (ha : 0 < a) (h0 : ∀ j, 0 ≤ u j) (hc : ∀ j, u (j + 1) ^ 2 ≤ u (j + 2) * u j)
    (hb : ∀ j, u j ≤ W * a ^ j) : u 1 ≤ a * u 0 := by
  refine Rat.not_lt.1 fun lt => ?_
  have p0 : 0 < u 0 := by
    refine Rat.lt_of_le_of_ne (h0 0) fun e => ?_
    have := hc 0
    rw [← e] at this lt
    have := Rat.mul_pos (show 0 < u 1 by grind) (show 0 < u 1 by grind)
    grind
  have pa := Rat.mul_pos ha p0
  obtain ⟨e, he, e1⟩ : ∃ e, 0 < e ∧ u 1 = (1 + e) * a * u 0 :=
    ⟨(u 1 - a * u 0) / (a * u 0), div_pos' (by grind) pa, by grind⟩
  have pr : 0 < (1 + e) * a := Rat.mul_pos (by grind) ha
  have step (j) : 0 < u j ∧ (1 + e) * a * u j ≤ u (j + 1) := by
    induction j with
    | zero => exact ⟨p0, Std.le_of_eq e1.symm⟩
    | succ j ih =>
      have p := Std.lt_of_lt_of_le (Rat.mul_pos pr ih.1) ih.2
      have := Rat.mul_le_mul_of_nonneg_left ih.2 (Rat.le_of_lt p)
      have := hc j
      exact ⟨p, Rat.le_of_mul_le_mul_right (c := u j) (by grind) ih.1⟩
  have grow (j) : (1 + e) ^ j * u 0 * a ^ j ≤ u j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := Rat.mul_le_mul_of_nonneg_left ih (Rat.le_of_lt pr)
      have := (step j).2
      rw [Rat.pow_succ, Rat.pow_succ]; grind
  obtain ⟨j, hj⟩ := exists_nat_gt (W / (e * u 0))
  have a1 := Rat.le_of_mul_le_mul_right (Rat.le_trans (grow j) (hb j)) (Rat.pow_pos ha)
  have a2 := Rat.mul_le_mul_of_nonneg_right (bernoulli (Rat.le_of_lt he) j) (h0 0)
  have pe := Rat.mul_pos he p0
  have a3 := Rat.mul_lt_mul_of_pos_right hj pe
  rw [Rat.div_mul_cancel (by grind)] at a3
  grind

theorem form_le_of {f : Cipher κ n → Rat} {D W : Rat} (hD : 1 ≤ D) (h : Rep D t f W) {a : Rat} (ha : 0 < a)
    (hl : 2 * t * (2 ^ n + 1 / D) ≤ a) : ip f (Bop f) ≤ a * ip f f := by
  have rep (j) : Rep D t (iter f j) (a ^ j * W) := by
    induction j with
    | zero => exact .congr h (fun _ _ => rfl) (by simp)
    | succ j ih =>
      refine .congr (ih.Bop hD) (fun _ _ => rfl) ?_
      have := Rat.mul_le_mul_of_nonneg_right hl ih.nonneg
      rw [Rat.pow_succ]; grind
  have r := ratio (u := fun j => ip (iter f j) (iter f j)) (W := W * W) (Rat.mul_pos ha ha) (fun _ => ip_nonneg _)
    (fun j => by
      have := ip_cs (iter f j) (iter f (j + 2))
      rwa [show iter f (j + 2) = Bop (iter f (j + 1)) from rfl, Bop_symm] at this)
    fun j => by
      refine Rat.le_trans (icm_mono (g := fun _ => a ^ j * W * (a ^ j * W)) fun E hE => ?_) ?_
      · have b := (rep j).bound hD hE
        have := Rat.mul_nonneg (show 0 ≤ a ^ j * W - iter f j E by grind) (show 0 ≤ a ^ j * W + iter f j E by grind)
        grind
      · unfold icm
        have (j : Nat) : (a * a) ^ j = a ^ j * a ^ j := by
          induction j with
          | zero => simp
          | succ j ih => simp only [Rat.pow_succ, ih]; grind
        rw [expect_const, this]; grind
  have c := ip_cs f (Bop f)
  have z := ip_nonneg f
  have := Rat.mul_le_mul_of_nonneg_right r z
  simp only [iter] at this
  refine Rat.not_lt.1 fun lt => ?_
  have q := Rat.mul_nonneg (Rat.le_of_lt ha) z
  have := Rat.mul_pos (show 0 < ip f (Bop f) - a * ip f f by grind) (show 0 < ip f (Bop f) + a * ip f f by grind)
  grind

theorem form_le {f : Cipher κ n → Rat} (h : Deg t f) : ip f (Bop f) ≤ 2 * t * 2 ^ n * ip f f := by
  refine Rat.not_lt.1 fun lt => ?_
  have z := ip_nonneg f
  have ht : (0 : Rat) ≤ t := Rat.natCast_nonneg
  have pN : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  generalize hx : ip f (Bop f) - 2 * t * 2 ^ n * ip f f = x
  have px : 0 < x := by grind
  have tz := Rat.mul_nonneg (show 0 ≤ 2 * (t : Rat) + 1 by grind) z
  have q : 0 ≤ (2 * t + 1) * ip f f / x := by
    rw [Rat.div_def]; exact Rat.mul_nonneg tz (Rat.le_of_lt (Rat.inv_pos.2 px))
  generalize hD : 1 + (2 * t + 1) * ip f f / x = D
  have D1 : 1 ≤ D := by grind
  have eD : D * x = x + (2 * t + 1) * ip f f := by grind
  obtain ⟨W, r⟩ := h D D1
  have pI := one_div_pos (show 0 < D by grind)
  have tN := Rat.mul_nonneg ht (Rat.le_of_lt pN)
  have tI := Rat.mul_nonneg ht (Rat.le_of_lt pI)
  have := form_le_of D1 r (a := 2 * t * (2 ^ n + 1 / D) + 1 / D) (by grind) (by grind)
  have k : x ≤ 1 / D * ((2 * t + 1) * ip f f) := by grind
  have := Rat.mul_le_mul_of_nonneg_left k (show 0 ≤ D by grind)
  have e : D * (1 / D * ((2 * t + 1) * ip f f)) = (2 * t + 1) * ip f f := by grind
  grind

/-! ### States -/

def DegS (t : Nat) (Ψ : CState κ n d) : Prop := ∀ w, Deg t fun E => Ψ E w

theorem pot_le {Ψ : CState κ n d} (h : DegS t Ψ) : pot [] Ψ ≤ 4 * t / (2 ^ κ * 2 ^ n) * nn Ψ := by
  have pN : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have pK : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have one (f : Cipher κ n → Rat) : avg (fun T : Triple κ n => icm fun E =>
      (f (E.swapIn T) - f E) * (f (E.swapIn T) - f E)) = 2 * ip f (Bop f) / (2 ^ κ * 2 ^ n * 2 ^ n) := by
    rw [ip_Bop, avg, card_triple, ← lsum_mul_left]
    congr 1
    refine lsum_congr fun T _ => ?_
    have s := icm_swapIn T fun E => f E * f E
    rw [show (fun E => (f (E.swapIn T) - f E) * (f (E.swapIn T) - f E)) = fun E =>
      f (E.swapIn T) * f (E.swapIn T) + f E * f E + -2 * (f E * f (E.swapIn T)) from funext fun _ => by grind]
    unfold ip icm at *
    rw [expect_add, expect_add, expect_mul_left]
    grind
  have e : pot [] Ψ = lsum (List.finRange d) fun w => avg fun T : Triple κ n => icm fun E =>
      (Ψ (E.swapIn T) w - Ψ E w) * (Ψ (E.swapIn T) w - Ψ E w) := by
    unfold pot moved dist
    rw [← avg_lsum]
    refine avg_congr fun T => ?_
    rw [ind_true (by simp [Miss]), Rat.one_mul, ← icm_lsum]
    simp only [H3.qn_eq, qsub]
  have e' : nn Ψ = lsum (List.finRange d) fun w => ip (fun E => Ψ E w) fun E => Ψ E w := by
    unfold nn ip
    rw [← icm_lsum]; simp only [H3.qn_eq]
  rw [e, e', ← lsum_mul_left]
  refine lsum_mono fun w _ => ?_
  rw [one fun E => Ψ E w]
  have := div_le_div_right' (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos pK pN) pN))
    (Rat.mul_le_mul_of_nonneg_left (form_le (h w)) (show (0 : Rat) ≤ 2 by decide))
  refine Rat.le_trans this (Std.le_of_eq ?_)
  grind

theorem Deg.congr {f g : Cipher κ n → Rat} (h : Deg t f) (e : ∀ E, Valid E → g E = f E) : Deg t g := fun D hD =>
  let ⟨W, r⟩ := h D hD
  ⟨W, .congr r e Rat.le_refl⟩

theorem Deg.smul {f : Cipher κ n → Rat} (h : Deg t f) (c : Rat) : Deg t fun E => c * f E := fun D hD =>
  let ⟨_, r⟩ := h D hD
  ⟨_, r.smul (c' := c * c + 1) (by have := sq_pos (c - 1 / 2); grind) (by have := sq_pos (c + 1 / 2); grind)⟩

theorem Deg.lsum {α : Type} {l : List α} {f : α → Cipher κ n → Rat} (h : ∀ a, Deg t (f a)) :
    Deg t fun E => lsum l fun a => f a E := fun D hD =>
  ⟨_, Rep.lsum (W := fun a => Classical.choose (h a D hD)) fun a _ => Classical.choose_spec (h a D hD)⟩

theorem deg_const (c : Rat) : Deg (κ := κ) (n := n) t fun _ => c := fun _ _ =>
  ⟨c * c + 1, .congr (.mono [] c _ (Nat.zero_le _) (by have := sq_pos (c - 1 / 2); simp; grind)
    (by have := sq_pos (c + 1 / 2); simp; grind)) (fun _ _ => by rw [ind_true (by simp [Ag]), Rat.mul_one]) Rat.le_refl⟩

theorem Rep.times {D W : Rat} (hD : 1 ≤ D) {f : Cipher κ n → Rat} (h : Rep D t f W) (e : Triple κ n) :
    Rep D (t + 1) (fun E => ind (E.enc e.1 e.2.1 = e.2.2) * f E) (D * W) := by
  induction h with
  | mono tb a W hl p q =>
    have p' := Rat.mul_le_mul_of_nonneg_left p (show 0 ≤ D by grind)
    have q' := Rat.mul_le_mul_of_nonneg_left q (show 0 ≤ D by grind)
    refine .congr (.mono (e :: tb) a (D * W) (by simpa using hl) ?_ ?_) (fun E _ => ?_) Rat.le_refl
    · rw [List.length_cons, Rat.pow_succ]; grind
    · rw [List.length_cons, Rat.pow_succ]; grind
    · rw [show ind (Ag E (e :: tb)) = _ from (ind_congr List.forall_mem_cons).trans (ind_and _ _)]
      unfold Ag; grind
  | add _ _ i j => exact .congr (.add i j) (fun _ _ => by grind) (by grind)
  | congr _ s l i => exact .congr i (fun E v => by rw [s E v]) (Rat.mul_le_mul_of_nonneg_left l (by grind))

theorem Deg.answer {f : Cipher κ n → Rat} (h : Deg t f) (c : CipherQ κ n) (r : BitVec n) :
    Deg (t + 1) fun E => ind (E.answer c = r) * f E := fun D hD => by
  obtain ⟨W, p⟩ := h D hD
  refine ⟨_, .congr (p.times hD ((mk c r).k, (mk c r).x, (mk c r).y)) (fun E v => ?_) Rat.le_refl⟩
  rw [ind_congr (enc_mk v c r)]

variable {Ψ : CState κ n d}
theorem degS_const (ψ : QState d) : DegS (κ := κ) (n := n) t fun _ => ψ := fun _ => deg_const _
theorem DegS.sup (h : DegS t Ψ) (u : SuperQ κ n d) : DegS (t + 1) fun E => sup u E.answer (Ψ E) := fun w =>
  (Deg.lsum (l := Enum.elems) fun r => (h (u.put r w)).answer (u.c w) r).congr fun E _ =>
    (lsum_pick (E.answer (u.c w)) fun r => Ψ E (u.put r w)).symm
theorem DegS.gate (h : DegS t Ψ) (U) : DegS t fun E => applyGate U (Ψ E) := fun i =>
  (Deg.lsum (l := List.finRange d) fun w => (h w).smul (U i w)).congr fun _ _ => sumFin_eq _ _
theorem DegS.cut (h : DegS t Ψ) (b v) : DegS t fun E => cut b v (Ψ E) := fun w => by
  show Deg t fun E => if b w = v then Ψ E w else 0
  split
  · exact h w
  · exact deg_const 0
theorem DegS.perm (h : DegS t Ψ) (π : Fin d → Fin d) : DegS t fun E w => Ψ E (π w) := fun w => h (π w)

end Faest.QI.Infl
