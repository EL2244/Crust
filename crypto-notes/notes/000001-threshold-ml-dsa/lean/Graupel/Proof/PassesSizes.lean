import Graupel.Proof.PassesCalls
import Graupel.Proof.PassesReadTp
noncomputable section
namespace Graupel.Proof.Passes
open Function Graupel.Proof.Noise Graupel.Proof.Noise.Slots
open Graupel.Proof.Noise.Shapes (Stage)
open Graupel.Proof.Rows hiding Name
variable {r : Stage} {A B E W : ℝ}

def small : ℝ := 744500000
theorem small_pos : 0 ≤ small := by norm_num [small]
theorem small_le (σ : Emb) : 760 * ‖σ Rows.tp‖ ^ 4 ≤ small :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (tp_le σ) 4) (by norm_num)).trans (by norm_num [small])
def Under (r : Stage) (A : ℝ) (c : Ct) : Prop :=
  c.level = 7 ∧ c.e = 4 ∧ Exact (r.ws c.wire) ∧ ∀ σ : Emb, ‖(r.ws c.wire).claim.a σ‖ ≤ A
theorem Under.mono {c : Ct} (h : Under r A c) (le : A ≤ B) : Under r B c := ⟨h.1, h.2.1, h.2.2.1, fun σ => (h.2.2.2 σ).trans le⟩
theorem Low.under {c : Ct} (h : Low 4 (r.ws c.wire)) (l : c.level = 7) (e : c.e = 4) : Under r small c :=
  ⟨l, e, h.1, fun σ => (h.2 σ).trans (small_le σ)⟩
theorem sum_size (ws : ℕ → Wire) (σ : Emb) : ∀ t : List (ℕ × RingSk),
    ‖(t.foldr (fun j k => ((ws j.1).claim.scale fun σ => σ j.2).add k) (.known (fun σ => σ 0) 0)).a σ‖ ≤
      (t.map fun j => ‖σ j.2‖ * ‖(ws j.1).claim.a σ‖).sum
  | [] => by simp [Claim.known]
  | j :: t => (norm_add_le ..).trans (add_le_add (norm_mul_le ..) (sum_size ws σ t))
theorem under_ptdot {a : Ct} (l : a.level = 7) (e : a.e = 4) {t : List (Ct × Slots.Const)} (exact : ∀ x ∈ t, Exact (r.ws x.1.wire))
    (size : ∀ σ : Emb, (t.map fun x => ‖σ (x.2 r.E)‖ * ‖(r.ws x.1.wire).claim.a σ‖).sum ≤ B) : Ends r (ptdot a t) (Under r B) :=
  (ends_ptdot a t 0).mono fun _ ⟨l', e', _, same, k⟩ => ⟨l'.trans l, e'.trans e,
    same ▸ k.2 (List.forall_mem_map.2 (List.forall_mem_map.2 fun x hx => .inr (exact x hx))), fun σ => by
      rw [same, k.1.2.2.2.2.1]
      exact (sum_size _ σ _).trans (by simpa only [List.map_map, comp_def] using size σ)⟩
theorem under_add {a b : Ct} (ha : Under r A a) (hb : Under r B b) : Ends r (add a b) (Under r (A + B)) :=
  under_ptdot (a := { a with level := min a.level b.level }) (t := [(a, 1), (b, 1)]) (by simp only [ha.1, hb.1, min_self]) ha.2.1
    (List.forall_mem_cons.2 ⟨ha.2.2.1, List.forall_mem_singleton.2 hb.2.2.1⟩) fun σ => by
      simpa using add_le_add (ha.2.2.2 σ) (hb.2.2.2 σ)
theorem under_apply {a : Ct} (ha : Under r A a) (n) : Ends r (apply a n) (Under r small) :=
  (ends_apply ha.2.2.1 n).mono fun _ h => (ha.2.1 ▸ h.2.2).under (h.1.trans ha.1) (h.2.1.trans ha.2.1)
theorem under_raise {a : Ct} (h : Low 1 (r.ws a.wire)) (l : a.level = 7) : Ends r (raise a) (Under r small) :=
  (ends_write _).bind fun _ k => (ends_cover ⟨_, _, _, _⟩ k).mono fun _ ⟨l', e, _, same, t⟩ => ⟨l'.trans l, e, same ▸ t.2 h.1, fun σ => by
    rw [same, t.1.2]
    refine ((norm_mul_le ..).trans ?_).trans (small_le σ)
    rw [norm_pow]
    exact (mul_le_mul_of_nonneg_left (h.2 σ) (by positivity)).trans_eq (by ring)⟩

def Near (x : Wire) (A B E : ℝ) : Prop := x.key = 0 ∧ x.sub = false ∧ Sized x.claim A B E
theorem Sized.mono {k : Claim} {A' B' E'} (h : Sized k A B E) (a : A ≤ A') (b : B ≤ B') (e : E ≤ E') : Sized k A' B' E' := fun σ =>
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h σ
  ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3, h4, h5.trans (by gcongr), h6⟩
theorem near_sbar {w i} (t : Tight r w (.sbar i)) : Near (r.ws w) 0 0 (10 ^ 8) := by
  rw [show r.ws w = _ from t.1]
  refine ⟨rfl, rfl, fun σ => ⟨by simp [Claim.known], by simp [Claim.known], rfl, by unfold Claim.known one; positivity, ?_, rfl⟩⟩
  have := pow_le_pow_left₀ (by norm_num) (le_tp σ) 4
  simp only [Claim.known, norm_pow, one]
  linarith
theorem near_fold {w j} (t : Tight r w (.fold j)) (h : Near (r.ws j) A B E) : Near (r.ws w) A B E := by
  rw [show r.ws w = _ from t.1]
  refine ⟨h.1, h.2.1, fun σ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.2.2 σ
  exact ⟨h1, h2, h3, by simpa [Claim.fold, h6] using h4, by simpa [Claim.fold, h6] using h5, rfl⟩
theorem near_down {w j l d} (t : Tight r w (.down j 4 l d)) (h : Near (r.ws j) A B E) : let m : ℝ := (dropped l d).prod
    Near (r.ws w) (A / m + 760) (B / m + 760) (E / m) := by
  obtain ⟨⟨-, -, -, q, c, -, -, same⟩, bound, -⟩ := t
  refine ⟨by rw [same], by rw [same]; exact h.2.1, fun σ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.2.2 σ
  have e : (r.ws w).claim.e σ = (r.ws j).claim.e σ / (dropped l d).prod := by
    simp only [same, Claim.down, Claim.scale, h.1, h.2.1, Pi.zero_apply, zero_div, Bool.false_eq_true, if_false, add_zero, mul_zero,
      norm_inv, Complex.norm_natCast, one_div, inv_mul_eq_div]
  refine ⟨(bound σ).1.trans ?_, (bound σ).2.trans ?_, by simp [same, Claim.down, Claim.scale, h3], e ▸ by positivity, e ▸ ?_,
    by simp [same, Claim.down, Claim.scale, h6]⟩
  · rw [add_mul, div_mul_eq_mul_div]; gcongr
  · rw [add_mul, div_mul_eq_mul_div]; gcongr
  · rw [div_mul_eq_mul_div]; gcongr
theorem sized_products (ws : ℕ → Wire) (pos : 0 ≤ W) : ∀ t : List (ℕ × ℕ), (∀ j ∈ t, (Exact (ws j.1) ∧
    ∀ σ : Emb, ‖(ws j.1).claim.a σ‖ ≤ W) ∧ Sized (ws j.2).claim A B E) →
    Sized (t.foldr (fun j k => ((ws j.1).claim.mul (ws j.2).claim).add k) (.known 0 0))
      (t.length * (W * A)) (t.length * (W * B)) (t.length * (W * E))
  | [], _ => fun σ => by simp [Claim.known]
  | j :: t, h => fun σ => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sized_products ws pos t (fun i hi => h i (List.mem_cons_of_mem _ hi)) σ
    obtain ⟨⟨⟨-, -, -, v, sharp, -⟩, size⟩, near⟩ := h j List.mem_cons_self
    obtain ⟨k1, k2, k3, k4, k5, -⟩ := near σ
    have a := mul_le_mul (size σ) k1 (norm_nonneg _) pos
    have b := mul_le_mul (size σ) k2 (norm_nonneg _) pos
    have e := mul_le_mul (size σ) k5 k4 pos
    have z := mul_nonneg (norm_nonneg ((ws j.1).claim.a σ)) k4
    simp only [List.foldr_cons, List.length_cons, Claim.add, Claim.mul, Claim.own, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, sharp.b,
      sharp.g, sharp.e, k3, norm_zero, mul_zero, zero_mul, add_zero, zero_add, Nat.cast_add, Nat.cast_one] at *
    refine ⟨(norm_add_le ..).trans ?_, (norm_add_le ..).trans ?_, h3, by linarith, by linarith, h6⟩ <;> rw [norm_mul] <;> linarith
theorem ends_folds (p q : Wire → Prop) (hp : ∀ w j, Tight r w (.fold j) → p (r.ws j) → p (r.ws w))
    (hq : ∀ w j, Tight r w (.fold j) → q (r.ws j) → q (r.ws w)) : ∀ t : List (Ct × Ct),
    (∀ x ∈ t, p (r.ws x.1.wire) ∧ q (r.ws x.2.wire)) →
    Ends r (folds t) fun l => l.length = t.length ∧ ∀ j ∈ l, p (r.ws j.1) ∧ q (r.ws j.2)
  | [], _ => .pure ⟨rfl, nofun⟩
  | x :: t, h => (ends_flat x.1).bind fun _ a => (ends_flat x.2).bind fun _ b =>
    (ends_folds p q hp hq t fun y hy => h y (List.mem_cons_of_mem _ hy)).bind fun _ k => .pure ⟨congrArg (· + 1) k.1,
      List.forall_mem_cons.2 ⟨⟨hp _ _ a.2.2 (h x List.mem_cons_self).1, hq _ _ b.2.2 (h x List.mem_cons_self).2⟩, k.2⟩⟩
theorem sized_mulSum {t : List (Ct × Ct)} (h : ∀ x ∈ t, Under r (161 * 10 ^ 17) x.1 ∧ Near (r.ws x.2.wire) 760 760 1)
    (two : t.length ≤ 2) {l e} (hl : l = 7) (he : e = 4) (f) :
    Ends r (mulSum t none l f e mid 1) fun c => Sized (r.ws c.wire).claim (11 * 10 ^ 13) (11 * 10 ^ 13) (10 ^ 12) := by
  subst hl he
  refine (ends_folds (fun x => Exact x ∧ ∀ σ : Emb, ‖x.claim.a σ‖ ≤ 161 * 10 ^ 17) (Near · 760 760 1)
    (fun w j k h => ⟨k.2 h.1, by rw [show r.ws w = _ from k.1]; exact h.2⟩) (fun _ _ => near_fold) t
    fun x hx => ⟨(h x hx).1.2.2, (h x hx).2⟩).bind fun s ⟨len, all⟩ => (ends_write _).bind fun p k =>
      (ends_down ⟨p, 7, f, 4⟩ 1).mono fun c ⟨_, _, w, same, d⟩ => ?_
  have near : Near (r.ws p) _ _ _ := ⟨k.2.1 fun j hj => (all j hj).1.1.2.1, k.1.2.1,
    k.1.2.2.2.1 ▸ sized_products r.ws (by norm_num) s fun j hj => ⟨(all j hj).1, (all j hj).2.2.2⟩⟩
  have two : (s.length : ℝ) ≤ 2 := by exact_mod_cast len ▸ two
  have := (near_down d near).2.2
  rw [show (dropped 7 1).prod = 230039041 by decide +kernel] at this
  rw [same]
  refine this.mono ?_ ?_ ?_ <;> push_cast <;> linarith
end Graupel.Proof.Passes
