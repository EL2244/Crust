import Sylvanite.Spec.Lemmas.Math.Quantum.Rt
/-!
Rules for `wp` on quantum programs: unfolding, monotonicity, linearity and `rt` triangle bounds; `Always` invariants,
`Sub` programs, and closure of `Eff` under `wp`.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {B : Type} [Fintype B] {α β X σ : Type} {RX : X → Type}

section
omit [Fintype B]

@[simp] theorem wp_pure (a : α) (f) (ψ : Vec B) : wp (.pure a) f ψ = f a ψ := rfl
theorem wp_query (i : Ins B) (k : InsR i → KProg B α) (f ψ) :
    wp (.query i k) f ψ = ∑ j, wp (k j) f (i.2 j ψ) := rfl
theorem wp_sample (p : PMF β) (k : β → KProg B α) (f ψ) :
    wp (.sample p k) f ψ = Ex p fun b => wp (k b) f ψ := rfl

theorem wp_bind (m : KProg B α) (k : α → KProg B β) (f ψ) :
    wp (m >>= k) f ψ = wp m (fun a φ => wp (k a) f φ) ψ := by
  induction m generalizing ψ with
  | pure a => rfl
  | query i k' ih => simp only [Comp.query_bind, wp_query, ih]
  | sample p k' ih => simp only [Comp.sample_bind, wp_sample, ih]
theorem wp_map (m : KProg B α) (g : α → β) (f ψ) :
    wp (g <$> m) f ψ = wp m (fun a => f (g a)) ψ := by rw [Comp.map_def, wp_bind]; rfl
theorem wp_apply (K : Lin B) (f ψ) : wp (apply K) f ψ = f () (K ψ) := by
  simp [apply, wp_query]
theorem wp_measure [Fintype β] (K : β → Lin B) (f ψ) :
    wp (measure K) f ψ = ∑ b, f b (K b ψ) :=
  Equiv.sum_comp (Fintype.equivFin β).symm fun b => f b (K b ψ)
theorem wp_coin (p : PMF α) (f) (ψ : Vec B) : wp (Comp.coin p) f ψ = Ex p fun a => f a ψ := rfl

theorem wp_sim_query (h : ∀ x, σ → KProg B (RX x × σ)) (x : X) (k : RX x → Comp X RX α) (s f ψ) :
    wp ((Comp.query x k).sim h s) f ψ =
      wp (h x s) (fun o φ => wp ((k o.1).sim h o.2) f φ) ψ := by rw [Comp.sim_query, wp_bind]
theorem wp_sim_sample (h : ∀ x, σ → KProg B (RX x × σ)) (p : PMF β) (k : β → Comp X RX α) (s f ψ) :
    wp ((Comp.sample p k).sim h s) f ψ = Ex p fun b => wp ((k b).sim h s) f ψ := rfl
theorem wp_sim_bind (h : ∀ x, σ → KProg B (RX x × σ)) (c : Comp X RX α) (k : α → Comp X RX β)
    (s f ψ) : wp ((c >>= k).sim h s) f ψ =
      wp (c.sim h s) (fun o φ => wp ((k o.1).sim h o.2) f φ) ψ := by rw [Comp.sim_bind, wp_bind]
theorem wp_sim_map (h : ∀ x, σ → KProg B (RX x × σ)) (c : Comp X RX α) (g : α → β) (s f ψ) :
    wp ((g <$> c).sim h s) f ψ = wp (c.sim h s) (fun o => f (g o.1, o.2)) ψ := by
  rw [Comp.sim_map, wp_map]

theorem Always.mono {m : KProg B α} {P P' : α → Vec B → Prop} {ψ} (h : Always m P ψ)
    (hP : ∀ a φ, P a φ → P' a φ) : Always m P' ψ := by
  induction m generalizing ψ with
  | pure a => exact hP _ _ h
  | query i k ih => exact fun j => ih j (h j)
  | sample p k ih => exact fun b hb => ih b (h b hb)
theorem Always.of_forall (m : KProg B α) {P : α → Vec B → Prop} (h : ∀ a φ, P a φ) (ψ) :
    Always m P ψ := by
  induction m generalizing ψ with
  | pure a => exact h _ _
  | query i k ih => exact fun j => ih j _
  | sample p k ih => exact fun b _ => ih b _
theorem always_bind (m : KProg B α) (k : α → KProg B β) (P ψ) :
    Always (m >>= k) P ψ ↔ Always m (fun a φ => Always (k a) P φ) ψ := by
  induction m generalizing ψ with
  | pure a => rfl
  | query i k' ih => exact forall_congr' fun j => ih j _
  | sample p k' ih => exact forall₂_congr fun b _ => ih b _
theorem always_map (m : KProg B α) (g : α → β) (P ψ) :
    Always (g <$> m) P ψ ↔ Always m (fun a => P (g a)) ψ := by rw [Comp.map_def, always_bind]; rfl
theorem always_apply (K : Lin B) (P ψ) : Always (apply K) P ψ ↔ P () (K ψ) := by
  simp [apply, Always]
theorem always_measure [Fintype β] (K : β → Lin B) (P ψ) :
    Always (measure K) P ψ ↔ ∀ b, P b (K b ψ) :=
  (Fintype.equivFin β).symm.forall_congr_right (q := fun b => P b (K b ψ))
/-- An invariant of the handler holds at the end. -/
theorem Always.sim {h : ∀ x, σ → KProg B (RX x × σ)} {Inv : σ → Vec B → Prop}
    (inv : ∀ x s ψ, Inv s ψ → Always (h x s) (fun o => Inv o.2) ψ) (c : Comp X RX α) {s ψ}
    (h0 : Inv s ψ) : Always (c.sim h s) (fun o => Inv o.2) ψ := by
  induction c generalizing s ψ with
  | pure a => exact h0
  | query x k ih => exact (always_bind ..).2 ((inv x s ψ h0).mono fun o φ ho => ih _ ho)
  | sample p k ih => exact fun b _ => ih b h0
/-! ### Order and linearity -/

theorem wp_mono_always {m : KProg B α} {f g : α → Vec B → ℝ≥0∞} {ψ}
    (h : Always m (fun a φ => f a φ ≤ g a φ) ψ) : wp m f ψ ≤ wp m g ψ := by
  induction m generalizing ψ with
  | pure a => exact h
  | query i k ih => exact Finset.sum_le_sum fun j _ => ih j (h j)
  | sample p k ih => exact ex_mono p fun b hb => ih b (h b hb)
theorem wp_mono (m : KProg B α) {f g : α → Vec B → ℝ≥0∞} (h : ∀ a φ, f a φ ≤ g a φ) (ψ) :
    wp m f ψ ≤ wp m g ψ := wp_mono_always (.of_forall m h ψ)
theorem wp_congr_always {m : KProg B α} {f g : α → Vec B → ℝ≥0∞} {ψ}
    (h : Always m (fun a φ => f a φ = g a φ) ψ) : wp m f ψ = wp m g ψ :=
  le_antisymm (wp_mono_always (h.mono fun _ _ e => e.le)) (wp_mono_always (h.mono fun _ _ e => e.ge))
theorem wp_add (m : KProg B α) (f g : α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => f a φ + g a φ) ψ = wp m f ψ + wp m g ψ := by
  induction m generalizing ψ with
  | pure a => rfl
  | query i k ih => simp only [wp_query, ih, Finset.sum_add_distrib]
  | sample p k ih => simp only [wp_sample, ih, ex_add]
theorem ex_const_mul (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    Ex p (fun a => c * f a) = c * Ex p f := by simp only [mul_comm c, ex_mul_const]
theorem wp_const_mul (m : KProg B α) (c : ℝ≥0∞) (f : α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => c * f a φ) ψ = c * wp m f ψ := by
  induction m generalizing ψ with
  | pure a => rfl
  | query i k ih => simp only [wp_query, ih, Finset.mul_sum]
  | sample p k ih => simp only [wp_sample, ih, ex_const_mul]
@[simp] theorem wp_zero (m : KProg B α) (ψ) : wp m (fun _ _ => 0) ψ = 0 := by
  simpa using wp_const_mul m 0 (fun _ _ => 0) ψ
/-- Minkowski's inequality for `wp`. -/
theorem rt_wp_le {m : KProg B α} {f g e : α → Vec B → ℝ≥0∞} {ψ}
    (h : Always m (fun a φ => rt (f a φ) ≤ rt (g a φ) + rt (e a φ)) ψ) :
    rt (wp m f ψ) ≤ rt (wp m g ψ) + rt (wp m e ψ) := by
  induction m generalizing ψ with
  | pure a => exact h
  | query i k ih => exact rt_sum_le _ fun j _ => ih j (h j)
  | sample p k ih => exact rt_Ex_le p fun b hb => ih b (h b hb)
/-- `f (c ψ) = |c|² f ψ`. -/
def Homog (f : Vec B → ℝ≥0∞) : Prop := ∀ (c : ℂ) ψ, f (c • ψ) = ‖c‖ₑ ^ 2 * f ψ

theorem Homog.zero {f : Vec B → ℝ≥0∞} (h : Homog f) : f 0 = 0 := by simpa using h 0 0
theorem Homog.wp (m : KProg B α) {f : α → Vec B → ℝ≥0∞} (hf : ∀ a, Homog (f a)) :
    Homog (wp m f) := fun c ψ => by
  induction m generalizing ψ with
  | pure a => exact hf a c ψ
  | query i k ih => simp only [wp_query, map_smul, ih, Finset.mul_sum]
  | sample p k ih => simp only [wp_sample, ih, ex_const_mul]
end

theorem Homog.out (g : α → ℝ≥0∞) (a) : Homog (out (B := B) g a) := fun c ψ => by
  simp only [Quantum.out, nsq_smul, mul_left_comm]

/-! ### `Sub` -/

theorem wp_nsq_le {m : KProg B α} (h : Sub m) (ψ) : wp m (fun _ => nsq) ψ ≤ nsq ψ := by
  induction h generalizing ψ with
  | pure a => exact le_rfl
  | query i k hi _ ih => exact (Finset.sum_le_sum fun j _ => ih j _).trans (hi ψ)
  | sample p k _ ih => exact ex_le_of_le p fun b _ => ih b ψ
theorem wp_mul_nsq_le {m : KProg B α} (h : Sub m) (c : ℝ≥0∞) (ψ) :
    wp m (fun _ φ => c * nsq φ) ψ ≤ c * nsq ψ := by
  rw [wp_const_mul]; gcongr; exact wp_nsq_le h ψ
theorem Sub.bind {m : KProg B α} {k : α → KProg B β} (h : Sub m) (hk : ∀ a, Sub (k a)) :
    Sub (m >>= k) := by
  induction h with
  | pure a => exact hk a
  | query i k' hi _ ih => exact .query _ _ hi ih
  | sample p k' _ ih => exact .sample _ _ ih
theorem Sub.map {m : KProg B α} (h : Sub m) (g : α → β) : Sub (g <$> m) := h.bind fun _ => .pure _
theorem Sub.sim {h : ∀ x, σ → KProg B (RX x × σ)} (hh : ∀ x s, Sub (h x s)) (c : Comp X RX α) (s) :
    Sub (c.sim h s) := by
  induction c generalizing s with
  | pure a => exact .pure _
  | query x k ih => exact (hh x s).bind fun o => ih _ _
  | sample p k ih => exact .sample _ _ fun b => ih b s
theorem Sub.coin (p : PMF α) : Sub (Comp.coin p : KProg B α) := .sample _ _ fun _ => .pure _
theorem Sub.apply {K : Lin B} (h : ∀ ψ, nsq (K ψ) ≤ nsq ψ) : Sub (apply K) :=
  .query _ _ (fun ψ => by simpa using h ψ) fun _ => .pure _
theorem Sub.measure [Fintype β] {K : β → Lin B} (h : ∀ ψ, ∑ b, nsq (K b ψ) ≤ nsq ψ) :
    Sub (measure K) :=
  .query _ _ (fun ψ => (Equiv.sum_comp (Fintype.equivFin β).symm fun b => nsq (K b ψ)).trans_le
    (h ψ)) fun _ => .pure _

/-- An error proportional to the length passes through a program. -/
theorem rt_wp_le_mul {m : KProg B α} (hm : Sub m) {f g : α → Vec B → ℝ≥0∞} {d : ℝ≥0∞} {ψ}
    (h : Always m (fun a φ => rt (f a φ) ≤ rt (g a φ) + d * rt (nsq φ)) ψ) :
    rt (wp m f ψ) ≤ rt (wp m g ψ) + d * rt (nsq ψ) := by
  refine (rt_wp_le (g := g) (e := fun _ φ => d ^ 2 * nsq φ)
    (h.mono fun a φ h => by rwa [rt_sq_mul])).trans ?_
  rw [← rt_sq_mul]; gcongr; exact rt_mono (wp_mul_nsq_le hm _ ψ)

/-! ### `Eff` -/

theorem Eff.homog {f : Vec B → ℝ≥0∞} (h : Eff f) : Homog f := h.smul
theorem Eff.zero {f : Vec B → ℝ≥0∞} (h : Eff f) : f 0 = 0 := h.homog.zero
theorem Eff.neg {f : Vec B → ℝ≥0∞} (h : Eff f) (ψ) : f (-ψ) = f ψ := by
  simpa using h.smul (-1) ψ
theorem Eff.nsq : Eff (nsq (B := B)) := ⟨fun _ => le_rfl, nsq_smul, rt_nsq_add, nsq_par⟩
theorem Eff.const_mul {f : Vec B → ℝ≥0∞} (h : Eff f) {c : ℝ≥0∞} (hc : c ≤ 1) :
    Eff fun ψ => c * f ψ where
  le ψ := (mul_le_of_le_one_left' hc).trans (h.le ψ)
  smul a ψ := by rw [h.smul, mul_left_comm]
  tri ψ φ := by simp only [rt_mul, ← mul_add]; gcongr; exact h.tri ψ φ
  par ψ φ := by rw [← mul_add, h.par]; ring
theorem Eff.out {g : α → ℝ≥0∞} (h : ∀ a, g a ≤ 1) (a) : Eff (out (B := B) g a) :=
  Eff.nsq.const_mul (h a)
theorem Eff.comp {f : Vec B → ℝ≥0∞} (h : Eff f) {B' : Type} [Fintype B'] {K : Vec B' →ₗ[ℂ] Vec B}
    (hK : ∀ ψ, Quantum.nsq (K ψ) ≤ Quantum.nsq ψ) : Eff fun ψ => f (K ψ) where
  le ψ := (h.le _).trans (hK ψ)
  smul a ψ := by rw [map_smul, h.smul]
  tri ψ φ := by rw [map_add]; exact h.tri _ _
  par ψ φ := by rw [map_add, map_sub, h.par]
theorem Eff.proj (p : B → Prop) : Eff fun ψ => Quantum.nsq (proj p ψ) := Eff.nsq.comp (nsq_proj_le p)
theorem Eff.Ex (p : PMF α) {f : α → Vec B → ℝ≥0∞} (h : ∀ a, Eff (f a)) :
    Eff fun ψ => Ex p fun a => f a ψ where
  le ψ := ex_le_of_le p fun a _ => (h a).le ψ
  smul c ψ := by simp only [(h _).smul, ex_const_mul]
  tri ψ φ := rt_Ex_le p fun a _ => (h a).tri ψ φ
  par ψ φ := by simp only [← ex_add, (h _).par, ← ex_const_mul]
/-- A sum of effects after the operators of an instrument. -/
theorem Eff.sum [Fintype β] {K : β → Lin B} (hK : ∀ ψ, ∑ b, Quantum.nsq (K b ψ) ≤ Quantum.nsq ψ)
    {f : β → Vec B → ℝ≥0∞} (h : ∀ b, Eff (f b)) : Eff fun ψ => ∑ b, f b (K b ψ) where
  le ψ := (Finset.sum_le_sum fun b _ => (h b).le _).trans (hK ψ)
  smul c ψ := by simp only [map_smul, (h _).smul, Finset.mul_sum]
  tri ψ φ := rt_sum_le _ fun b _ => by rw [map_add]; exact (h b).tri _ _
  par ψ φ := by
    simp only [map_add, map_sub, ← Finset.sum_add_distrib, (h _).par, Finset.mul_sum]
theorem Eff.wp {m : KProg B α} (h : Sub m) {f : α → Vec B → ℝ≥0∞} (hf : ∀ a, Eff (f a)) :
    Eff (wp m f) := by
  induction h with
  | pure a => exact hf a
  | query i k hi _ ih => exact Eff.sum hi ih
  | sample p k _ ih => exact Eff.Ex p ih
theorem Eff.lip {f : Vec B → ℝ≥0∞} (h : Eff f) (ψ φ) :
    rt (f (ψ + φ)) ≤ rt (f ψ) + rt (Quantum.nsq φ) :=
  (h.tri ψ φ).trans (by gcongr; exact rt_mono (h.le φ))
theorem Eff.lip_sub {f : Vec B → ℝ≥0∞} (h : Eff f) (ψ φ) :
    rt (f ψ) ≤ rt (f φ) + rt (Quantum.nsq (ψ - φ)) := by simpa using h.lip φ (ψ - φ)

end Sylvanite.Quantum
