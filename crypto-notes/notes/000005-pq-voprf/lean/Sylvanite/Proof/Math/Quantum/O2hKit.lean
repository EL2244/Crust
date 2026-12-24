import Sylvanite.Proof.Math.Quantum.Equiv
import Sylvanite.Proof.Math.Quantum.Block
import Sylvanite.Proof.Math.Quantum.FreshDefs
/-! Lemmas for one-way to hiding: related runs, and one step with and without the hidden table. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.O2h
open Sylvanite.Comp

section Core
variable {B : Type} [Fintype B] {α β X σ τ : Type} {RX : X → Type}

theorem always_of_forall (m : KProg B α) {P : α → Vec B → Prop} (h : ∀ a φ, P a φ) (ψ) :
    Always m P ψ := by
  induction m generalizing ψ with
  | pure a => exact h ..
  | query i k ih => exact fun j => ih j _
  | sample p k ih => exact fun b _ => ih b _

theorem always_map (m : KProg B α) (g : α → β) {P : β → Vec B → Prop} (h : ∀ a φ, P (g a) φ) (ψ) :
    Always (g <$> m) P ψ := by
  induction m generalizing ψ with
  | pure a => exact h ..
  | query i k ih => exact fun j => ih j _
  | sample p k ih => exact fun b _ => ih b _

theorem wp_le (m : KProg B α) {f g : α → Vec B → ℝ≥0∞} (h : ∀ a φ, f a φ ≤ g a φ) (ψ) :
    wp m f ψ ≤ wp m g ψ := wp_mono_always (always_of_forall m h ψ)

theorem wp_tsum {ι : Type} (m : KProg B α) (c : ι → ℝ≥0∞) (F : ι → α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => ∑' l, c l * F l a φ) ψ = ∑' l, c l * wp m (F l) ψ := by
  induction m generalizing ψ with
  | pure a => rfl
  | query i k ih =>
    simp only [wp, ih, Finset.mul_sum]
    exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
  | sample p k ih =>
    simp only [wp, ih, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]; simp only [mul_left_comm]

theorem wp_mul (m : KProg B α) (c : ℝ≥0∞) (F : α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => c * F a φ) ψ = c * wp m F ψ := by
  simpa using wp_tsum (ι := Unit) m (fun _ => c) (fun _ => F) ψ

theorem sub_map {m : KProg B α} (h : Sub m) (g : α → β) : Sub (g <$> m) :=
  h.bind fun _ => .pure _

theorem sub_coin (p : PMF α) : Sub (Comp.coin p : KProg B α) := .sample _ _ fun _ => .pure _

theorem sub_apply {K : Lin B} (h : ∀ ψ, nsq (K ψ) ≤ nsq ψ) : Sub (apply K) :=
  .query _ _ (fun ψ => by simpa using h ψ) fun _ => .pure _

theorem sub_measure [Fintype β] {K : β → Lin B} (h : ∀ ψ, ∑ b, nsq (K b ψ) ≤ nsq ψ) :
    Sub (measure K) :=
  .query _ _ (fun ψ => (Equiv.sum_comp (Fintype.equivFin β).symm fun i => nsq (K i ψ)).trans_le
    (h ψ)) fun _ => .pure _

theorem dev_refl (m : KProg B α) (ψ d) : Dev m m ψ d := fun _ _ => le_self_add

theorem dev_any {m : KProg B α} (h : Sub m) (m' : KProg B α) (ψ) {d} (hd : rt (nsq ψ) ≤ d) :
    Dev m m' ψ d := fun _ hf => ((rt_mono ((Eff.wp h hf).le ψ)).trans hd).trans le_add_self

theorem rt_four (a : ℝ≥0∞) : rt (4 * a) = 2 * rt a := by
  rw [rt_mul, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, rt_of_sq]

/-- Two runs whose steps agree on related states. -/
theorem wp_sim_rel {h : ∀ x, σ → KProg B (RX x × σ)} {h' : ∀ x, τ → KProg B (RX x × τ)}
    (Φ : σ → τ → Prop) (bad : X → ℕ)
    (step : ∀ x s t, bad x = 0 → Φ s t → ∀ F G ψ,
      (∀ r s' t', Φ s' t' → F (r, s') = G (r, t')) → wp (h x s) F ψ = wp (h' x t) G ψ)
    {c : Comp X RX α} (hc : c.Cost bad 0) (f : α → Vec B → ℝ≥0∞) {s t} (h0 : Φ s t) (ψ) :
    wp (c.sim h s) (fun o => f o.1) ψ = wp (c.sim h' t) (fun o => f o.1) ψ := by
  induction c generalizing s t ψ with
  | pure a => rfl
  | query x k ih =>
    obtain ⟨h₁, h₂⟩ := hc.of_query
    rw [sim_query, sim_query, wp_bind, wp_bind]
    exact step x s t (by omega) h0 _ _ ψ fun r s' t' e =>
      funext fun φ => ih r (by simpa using h₂ r) e φ
  | sample p k ih => simp only [sim_sample, wp, fun b => ih b (hc.of_sample b) h0]

theorem tot_mono {h : ∀ x, σ → KProg B (RX x × σ)} {e e' : X → σ → Vec B → ℝ≥0∞}
    (he : ∀ x s ψ, e x s ψ ≤ e' x s ψ) (c : Comp X RX α) (s ψ) :
    tot h e c s ψ ≤ tot h e' c s ψ := by
  induction c generalizing s ψ with
  | pure a => exact le_rfl
  | query x k ih => exact add_le_add (he ..) (wp_le _ (fun o φ => ih _ _ _) _)
  | sample p k ih => exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih ..) _

theorem tot_tsum {ι : Type} {h : ∀ x, σ → KProg B (RX x × σ)} (a : ι → ℝ≥0∞)
    (e : ι → X → σ → Vec B → ℝ≥0∞) (c : Comp X RX α) (s ψ) :
    tot h (fun x s φ => ∑' l, a l * e l x s φ) c s ψ = ∑' l, a l * tot h (e l) c s ψ := by
  induction c generalizing s ψ with
  | pure a => simp [tot]
  | query x k ih => simp only [tot, ih, wp_tsum, mul_add, ENNReal.tsum_add]
  | sample p k ih =>
    simp only [tot, ih, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]; simp only [mul_left_comm]

theorem tot_mul {h : ∀ x, σ → KProg B (RX x × σ)} (a : ℝ≥0∞) (e : X → σ → Vec B → ℝ≥0∞)
    (c : Comp X RX α) (s ψ) : tot h (fun x s φ => a * e x s φ) c s ψ = a * tot h e c s ψ := by
  simpa using tot_tsum (ι := Unit) (h := h) (fun _ => a) (fun _ => e) c s ψ

theorem tot_add {h : ∀ x, σ → KProg B (RX x × σ)} (e e' : X → σ → Vec B → ℝ≥0∞)
    (c : Comp X RX α) (s ψ) :
    tot h (fun x s φ => e x s φ + e' x s φ) c s ψ = tot h e c s ψ + tot h e' c s ψ := by
  induction c generalizing s ψ with
  | pure a => simp [tot]
  | query x k ih => simp only [tot, ih, wp_add]; ring
  | sample p k ih => simp only [tot, ih, mul_add, ENNReal.tsum_add]

theorem nsq_neg (ψ : Vec B) : nsq (-ψ) = nsq ψ := by simp [nsq]

end Core

variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β X : Type} {RX : X → Type} {L L' Lh : Log Q R}

theorem get_append (L L' : Log Q R) (q : Q) : Log.get (L ++ L') q = (L.get q).or (L'.get q) := by
  simp only [Log.get, List.dlookup_append]

theorem get_filter (L : Log Q R) (q x : Q) :
    Log.get (L.filter (·.1 ≠ q)) x = if x = q then none else L.get x := by
  induction L with
  | nil => simp [Log.get]
  | cons e L ih =>
    obtain ⟨y, r⟩ := e
    by_cases hy : y = q
    · subst hy
      rw [List.filter_cons_of_neg (by simp), ih]
      split_ifs with h
      · rfl
      · rw [Log.get_cons_ne h]
    · rw [List.filter_cons_of_pos (by simpa using hy)]
      by_cases hx : x = y
      · subst hx; simp [hy]
      · rw [Log.get_cons_ne hx, Log.get_cons_ne hx, ih]

theorem cmeas_congr {g : Part R → β} (h : ∀ db : Db R M, g (view L db) = g (view L' db)) :
    cmeas (M := M) g L = cmeas g L' := by
  let cm (u : Db R M → β) : KProg (Bas R M) β := open Classical in
    Subtype.val <$> measure fun i : (Finset.univ.image fun db : Db R M => u db) =>
      proj fun b => u b.2 = i.1
  exact congrArg cm (funext h : (fun db => g (view L db)) = fun db => g (view L' db))

theorem cmeas_sub (g : Part R → β) (L : Log Q R) : Sub (cmeas (M := M) g L) := by
  classical
  refine sub_map (sub_measure fun ψ => ?_) _
  simp only [nsq_proj]
  simp only [wsq, nsq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.sum_mul, Finset.sum_eq_single ⟨g (view L b.2), by simp⟩]
  · simp
  · exact fun i _ hi => if_neg fun e => hi (Subtype.ext e.symm)
  · simp

theorem coX_sub (x : SigX R M β) (L : Log Q R) : Sub (coX x L) := by
  rcases x with x | g
  · exact co_sub x L
  · exact sub_map (cmeas_sub g L) _

theorem cquery_agree_at {q : Query R M} {b : Bas R M}
    (h : ∀ c, q.at' b.1 = some c → L.get c = L'.get c) (ψ : Vec (Bas R M)) :
    cquery L q ψ b = cquery L' q ψ b := by
  have ht : target L q b.1 = target L' q b.1 := target_congr rfl h
  have hc : ∀ (φ : Vec (Bas R M)) (b' : Bas R M), b'.1 = b.1 → ctrl L q φ b' = ctrl L' q φ b' :=
    fun φ b' e => by
      rw [ctrl_apply, ctrl_apply, src_congr (L' := L') (b' := b') rfl fun c e' => by
        simp [view, h c (e ▸ e')]]
  cases e : target L q b.1 with
  | none => rw [cquery_of_none e, cquery_of_none (ht ▸ e), hc _ _ rfl]
  | some x =>
    rw [cquery_of_some e, cquery_of_some (ht ▸ e)]
    exact swap_congr fun o => hc _ _ rfl

/-- Under tables that agree outside `S`, a query differs by at most twice the amplitude on `S`. -/
theorem dev_cquery {q : Query R M} {S : Set Q} (h : ∀ c ∉ S, L.get c = L'.get c) (g : Unit → α)
    (ψ : Vec (Bas R M)) : Dev (g <$> apply (cquery L q)) (g <$> apply (cquery L' q)) ψ
      (2 * rt (nsq (proj (fun b => ∃ c ∈ S, q.at' b.1 = some c) ψ))) := by
  classical
  intro f hf
  set p : Bas R M → Prop := fun b => ∃ c ∈ S, q.at' b.1 = some c
  have hn : ∀ L, nsq (proj p (cquery L q ψ)) = nsq (proj p ψ) := fun L => by
    rw [nsq_proj, nsq_proj]
    exact wsq_cquery (fun w w' db e => by simp only [p, e]) (fun _ _ _ _ => rfl) ψ
  have e : cquery L q ψ = cquery L' q ψ + proj p (cquery L q ψ) + -proj p (cquery L' q ψ) := by
    funext b
    simp only [Pi.add_apply, Pi.neg_apply, proj_apply]
    split_ifs with hb
    · ring
    · rw [cquery_agree_at fun c hc => h c fun hS => hb ⟨c, hS, hc⟩]; ring
  rw [wp_map, wp_map, wp_apply, wp_apply, e]
  refine ((hf _).lip _ _).trans ?_
  rw [nsq_neg, hn, two_mul, ← add_assoc]
  gcongr
  exact ((hf _).lip _ _).trans (by rw [hn])

theorem wp_cread_rel {q : Q} (h : L.get q = L'.get q) {F G : R q × Log Q R → Vec (Bas R M) → ℝ≥0∞}
    (h₁ : ∀ r, F (r, L) = G (r, L'))
    (h₂ : L.get q = none → ∀ r, F (r, ⟨q, r⟩ :: L) = G (r, ⟨q, r⟩ :: L')) (ψ) :
    wp (cread q L) F ψ = wp (cread q L') G ψ := by
  unfold cread
  rw [← h]
  cases e : L.get q with
  | some r => exact congrFun (h₁ r) ψ
  | none => simp only [wp_map, h₂ e]

end Sylvanite.Quantum.O2h
