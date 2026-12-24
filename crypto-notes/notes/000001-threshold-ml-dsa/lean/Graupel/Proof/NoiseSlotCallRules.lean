import Graupel.Proof.NoiseSlotRules
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Finset Function Graupel.Proof.Rows

variable {r : Run} {a b : Ct} {l l' e : ℕ} {f f' : U} {v v' : Values}
theorem gives_cover (a : Ct) : Gives r (cover a) fun c => ∃ w, c = { a with wire := w } ∧ r.vs w = r.vs a.wire :=
  (gives_emit _).bind fun w h => .pure ⟨w, rfl, h⟩
theorem gives_flat (a : Ct) : Gives r (flat a) fun c => ∃ w, c = { a with wire := w } ∧ r.vs w = r.vs a.wire :=
  (gives_emit _).bind fun w h => .pure ⟨w, rfl, h⟩
theorem Has.wire (h : Has r a l f e v) {w} (k : r.vs w = r.vs a.wire) : Has r { a with wire := w } l f e v :=
  ⟨h.level, h.factor, h.power, by simpa only [Run.val, k] using h.near⟩
theorem gives_widen (h : Has r a l 1 1 v) : Gives r (widen a) fun c => ∃ y, Near 1 y v ∧ Has r c l 1 4 y :=
  (gives_emit _).bind fun w k => .pure ⟨_, h.near, h.level, rfl, rfl, .of_eq (by
    simp only [Run.val, h.factor, show r.vs w = _ from k])⟩
variable [hF : Fact First]
theorem gives_down (h : Has r a l f e v) (he : e ≤ 4) (d) : Gives r (down a d) (Has r · (l - d) (f / gone l d) e v) := by
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  refine (gives_emit _).bind fun w k => (gives_cover _).mono ?_
  rintro _ ⟨x, rfl, kx⟩
  refine ⟨rfl, rfl, rfl, .trans ?_ h⟩
  have := (near_of_dvd he k).smul (a.factor⁻¹ : U)
  simp only [slots_eq, map_mul, map_natCast] at this
  simpa only [Run.val, kx, slots_eq, inv_div, div_eq_mul_inv, mul_comm (gone _ _), Units.smul_def, Units.val_mul, mul_smul,
    gone_coe, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_inv, inv_inv] using this
theorem gives_rescale (h : Has r a l f e v) (he : e ≤ 4) (d) : Gives r (rescale a d) (Has r · (l - d) (f / gone l d) e v) :=
  (gives_flat _).bind fun _ ⟨_, k, kw⟩ => k ▸ gives_down (h.wire kw) he d

theorem gives_apply (h : Has r a l f e v) (he : e ≤ 4) (n : Name) {v'} (k : ∀ y, Near e (f⁻¹ • slots y) v →
    Near e (f⁻¹ • slots (if n.sub then y else n.map y)) v') : Gives r (apply a n) (Has r · l f e v') :=
  (gives_emit _).bind fun w kw => (gives_down (a := { a with wire := w }) (v := v') ⟨h.level, h.factor, h.power, by
    have := k (r.vs a.wire) (h.factor ▸ (h.near : Near e (a.factor⁻¹ • _) v))
    simp only [Step.Clear] at kw
    rwa [← kw, ← h.factor] at this⟩ he 0).mono fun _ x => x.cast rfl (by simp) rfl
theorem gives_move (h : Has r a l f e v) (he : e ≤ 4) {n : Name} (hn : n.sub = false) (p : Slot → Slot)
    (k : ∀ y s, slots (n.map y) s = slots y (p s)) : Gives r (apply a n) (Has r · l f e (v ∘ p)) :=
  gives_apply h he n fun y x => by
    rw [hn, if_neg (by simp), show slots (n.map y) = slots y ∘ p from funext (k y)]; exact x.comp p
theorem moves : Moves := hF.out.1.2.2.2.2.2
theorem gives_rs (h : Has r a l f e v) (he : e ≤ 4) {k : ℕ} (hk : k < 9) :
    Gives r (apply a (.rs k)) (Has r · l f e fun s => v (s.1, partner ⟨k, hk⟩ s.2)) :=
  gives_move h he ((by decide : ∀ k < 9, (Name.rs k).sub = false) k hk) _ fun y s => (moves y s.1 s.2).1 ⟨k, hk⟩
theorem gives_gol5 (h : Has r a l f e v) (he : e ≤ 4) : Gives r (apply a (.gol 5)) (Has r · l f e fun s => v (s.1, shiftRow 5 s.2)) :=
  gives_move h he rfl _ fun y s => (moves y s.1 s.2).2.1 5 (by decide) (by decide)
theorem gives_z2 (h : Has r a l f e v) (he : e ≤ 4) : Gives r (apply a .z2) (Has r · l f e fun s => v (s.1 + 1, s.2)) :=
  gives_move h he rfl _ fun y s => (moves y s.1 s.2).2.2.1
theorem gives_z4 (h : Has r a l f e v) (he : e ≤ 4) : Gives r (apply a .z4) (Has r · l f e fun s => v (s.1 + 2, s.2)) :=
  gives_move h he rfl _ fun y s => (moves y s.1 s.2).2.2.2.1
theorem gives_gen (h : Has r a l f e v) (he : e ≤ 4) :
    Gives r (apply a (.dealt 2)) (Has r · l f e fun s => v (s.1, s.2.1, rotate s.2.2 16)) :=
  gives_move h he rfl _ fun y s => (moves y s.1 s.2).2.2.2.2.1
theorem gives_k96 (h : Has r a l f e v) (he : e ≤ 4) :
    Gives r (apply a (.made 1)) (Has r · l f e fun s => v (s.1, s.2.1, rotate s.2.2 96)) :=
  gives_move h he rfl _ fun y s => (moves y s.1 s.2).2.2.2.2.2.1
theorem gives_frob (h : Has r a l f e v) (he : e ≤ 4) : Gives r (apply a .frob) (Has r · l f e (star v)) :=
  gives_apply h he _ fun y x => by
    have : f⁻¹ • slots (Name.frob.map y) = star (f⁻¹ • slots y) := funext fun s => by
      rw [Pi.smul_apply, show slots _ s = _ from (moves y s.1 s.2).2.2.2.2.2.2.1]; ext <;> simp [Units.smul_def]
    rw [if_neg (by decide), this]; exact x.star
theorem gives_ks1 (h : Has r a l f e v) (he : e ≤ 4) : Gives r (apply a .ks1) (Has r · l f e v) :=
  gives_apply h he _ fun y x => by rwa [if_pos (by decide)]

theorem gives_ptdot (a : Ct) (t k0) : Gives r (ptdot a t k0) fun c => Has r c a.level a.factor a.e
    (a.factor⁻¹ • ((t.map fun x => slots (x.2 r.E) * slots (r.vs x.1.wire)).sum + slots (k0 r.E))) ∧
    r.vs c.wire = (t.map fun x => x.2 r.E * r.vs x.1.wire).sum + k0 r.E := by
  refine (gives_combine _ _).bind fun w k => (gives_cover _).mono ?_
  rintro _ ⟨x, rfl, kx⟩
  rw [List.map_map] at k
  exact ⟨⟨rfl, rfl, rfl, .of_eq (by simp [Run.val, kx, k, slots_eq, map_list_sum, comp_def])⟩, kx.trans k⟩
theorem gives_ptmul (h : Has r a l f e v) {p q : Const} {u c} (hp : Near e (slots (p r.E)) u)
    (hq : Near e (slots (q r.E)) (f • c)) : Gives r (ptdot a [(a, p)] q) (Has r · l f e (u * v + c)) := by
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  refine (gives_ptdot _ _ _).mono fun _ x => x.1.congr ?_
  have := (hp.mul h).add (hq.smul (a.factor⁻¹ : U))
  rw [← Units.smul_def, ← Units.smul_def, inv_smul_smul] at this
  simpa [Run.val, Units.smul_def] using this
theorem near_zero : Near e (slots ((0 : Const) r.E)) (f • 0) := .of_eq (by simp [slots_eq])
theorem gives_truncate (h : Has r a l f e v) (n) : Gives r (truncate a n) (Has r · n f e v) := by
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  exact (gives_ptdot _ _ _).mono fun _ x => x.1.congr (by simpa [slots_eq, Run.val] using h)
theorem gives_add (ha : Has r a l f e v) (hb : Has r b l' f e v') : Gives r (add a b) (Has r · (min l l') f e (v + v')) := by
  obtain ⟨rfl, rfl, rfl, ha⟩ := ha
  obtain ⟨rfl, k, -, hb⟩ := hb
  exact (gives_ptdot _ _ _).mono fun _ x => x.1.congr (by simpa [slots_eq, Run.val, k] using ha.add hb)
theorem gives_sub (ha : Has r a l f e v) (hb : Has r b l' f e v') : Gives r (sub a b) (Has r · (min l l') f e (v - v')) := by
  obtain ⟨rfl, rfl, rfl, ha⟩ := ha
  obtain ⟨rfl, k, -, hb⟩ := hb
  exact (gives_ptdot _ _ _).mono fun _ x => x.1.congr (by simpa [slots_eq, Run.val, k, sub_eq_add_neg] using ha.sub hb)
theorem gives_lincomb_mod (t k0 l f e) {n} (hn : n ≤ 4) : Gives r (lincomb t k0 l f e n) fun c => c.level = l ∧ c.factor = f ∧
    c.e = e ∧ Near n (r.val c) ((t.map fun x => x.2 • r.val x.1).sum + algebraMap _ _ k0) := by
  refine (gives_ptdot _ _ _).mono fun c ⟨x, k⟩ => ⟨x.level, x.factor, x.power, ?_⟩
  have one (k : ZMod P4) (y : Values) : Near n (f⁻¹ • (slots (r.E.C.scalar n k) * y)) ((k * (f⁻¹ : U)) • y) := by
    have := ((near_scalar (r := r) hn k).mul (.refl n y)).smul (f⁻¹ : U)
    rwa [← Algebra.smul_def, ← mul_smul, mul_comm _ k] at this
  rw [Run.val, x.factor, k, slots_eq, map_add, map_list_sum, smul_add, List.smul_sum, List.map_map, List.map_map, List.map_map]
  refine .add (.list fun y _ => ?_) (by
    simpa [slots_eq, mul_assoc, Algebra.algebraMap_eq_smul_one] using one (k0 * f) 1)
  have := one (y.2 * (f / y.1.factor : U)) (slots (r.vs y.1.wire))
  rw [mul_assoc, ← Units.val_mul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel, one_mul, mul_smul] at this
  simpa [slots_eq, Run.val, Units.smul_def, div_eq_mul_inv] using this
theorem gives_lincomb (t k0 l f) (he : e ≤ 4) : Gives r (lincomb t k0 l f e e)
    (Has r · l f e ((t.map fun x => x.2 • r.val x.1).sum + algebraMap _ _ k0)) :=
  (gives_lincomb_mod t k0 l f e he).mono fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩

omit hF in
theorem gives_folds : ∀ t : List (Ct × Ct), Gives r (folds t) fun x =>
    x.map (fun j => r.vs j.1 * r.vs j.2) = t.map fun j => r.vs j.1.wire * r.vs j.2.wire
  | [] => .pure rfl
  | _ :: t => (gives_flat _).bind fun _ ⟨_, h, k⟩ => (gives_flat _).bind fun _ ⟨_, h', k'⟩ =>
    (gives_folds t).bind fun _ x => .pure (by simp [h, h', k, k', x])
theorem gives_mulSum (t : List (Ct × Ct)) (rest : Option Ct) (l f n d) (he : e ≤ 4)
    (ht : ∀ x ∈ t, x.1.factor * x.2.factor = f) (hr : ∀ y ∈ rest, y.factor = f) : Gives r (mulSum t rest l f e n d)
    (Has r · (l - d) (f / gone l d) e ((t.map fun x => r.val x.1 * r.val x.2).sum + rest.elim 0 r.val)) := by
  refine (gives_folds _).bind fun x hx => (gives_emit _).bind fun p hp => ?_
  have sum : f⁻¹ • slots (r.vs p) = (t.map fun x => r.val x.1 * r.val x.2).sum := by
    rw [show r.vs p = _ from hp, hx, slots_eq, map_list_sum, List.smul_sum, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x hx => by
      simp [Run.val, slots_eq, ← ht x hx, smul_mul_smul_comm, mul_comm])
  cases rest with
  | none => exact gives_down ⟨rfl, rfl, rfl, .of_eq (by simpa [Run.val] using sum)⟩ he d
  | some y =>
    refine (gives_flat _).bind fun _ ⟨_, h, k⟩ => (gives_emit _).bind fun w hw => (gives_combine _ _).bind fun z hz =>
      gives_down ⟨rfl, rfl, rfl, .of_eq ?_⟩ he d
    rw [← sum]
    simp [Run.val, hz, show r.vs w = _ from hw, h, k, slots_eq, hr y rfl]
theorem gives_mul (ha : Has r a l f e v) (hb : Has r b l' f' e v') (he : e ≤ 4) (d n) :
    Gives r (mul a b d n) (Has r · (min l l' - d) (f * f' / gone (min l l') d) e (v * v')) := by
  obtain ⟨rfl, rfl, rfl, ha⟩ := ha
  obtain ⟨rfl, rfl, -, hb⟩ := hb
  exact (gives_mulSum _ _ _ _ n d he (by simp) (by simp)).mono fun _ x => x.congr (by simpa using ha.mul hb)
theorem gives_raise (a : Ct) : Gives r (raise a) (Has r · a.level a.factor 4 (slots Rows.tp ^ 3 * r.val a)) := by
  refine (gives_emit _).bind fun w k => (gives_cover _).mono ?_
  rintro _ ⟨x, rfl, kx⟩
  exact ⟨rfl, rfl, rfl, .of_eq (by simp [Run.val, kx, show r.vs w = _ from k, slots_eq, Units.smul_def])⟩
end Graupel.Proof.Noise.Slots
