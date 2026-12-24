import Cost.Proof.JoinLaw
/-! # The reduction of the class has the law of the layer

The layer's own oracles are read in the reduction's own oracle, at points e z and through maps m z that keep the laws. -/
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost
open Classical Common Val Function
open Data (code)
open scoped ENNReal
variable {I Q α β I' Q' α' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {δ : ℝ≥0∞} {E : Library}

/-- The host h, with a table for the own oracles. -/
def kept (ν : (z : Z) → PMF (V z)) (h : (x : Q') → σ → PMF (R' x × σ)) (x : Q' ⊕ Z) (u : Tab V × σ) :
    PMF (Two R' V x × Tab V × σ) := (lawWith h (keeps ν x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem avg_aside (ν : (z : Z) → PMF (V z)) (h : (x : Q') → σ → PMF (R' x × σ)) (p : Prog (Q' ⊕ Z) (Two R' V) β) (s : σ)
    (φ : β × σ → ℝ≥0∞) : avg (lawWith h (aside ν p) s) φ =
    avg (lawWith (kept ν h) p (fun _ => none, s)) fun r => φ (r.1, r.2.2) := by
  rw [aside, lawWith_map, lawWith_serve, avg_map, avg_map]; rfl
theorem avg_below (ν : (z : Z) → PMF (V z)) (h : (x : Q') → σ → PMF (R' x × σ)) (x : Q') (T : Tab V) (s : σ)
    (φ : R' x × Tab V × σ → ℝ≥0∞) : avg (kept ν h (.inl x) (T, s)) φ = avg (h x s) fun r => φ (r.1, T, r.2) := by
  rw [kept, avg_map]
  exact (avg_bind' _ _ _).trans (congrArg _ (funext fun r => avg_pure _ _))
theorem avg_own (ν : (z : Z) → PMF (V z)) (h : (x : Q') → σ → PMF (R' x × σ)) (z : Z) (T : Tab V) (s : σ)
    (φ : V z × Tab V × σ → ℝ≥0∞) : avg (kept ν h (.inr z) (T, s)) φ =
    (T z).elim (avg (ν z) fun a => φ (a, update T z (some a), s)) fun a => φ (a, T, s) := by
  rw [kept, avg_map, keeps]
  dsimp only
  cases T z with
  | none => exact (avg_bind' _ _ _).trans (congrArg _ (funext fun r => avg_pure _ _))
  | some a => exact avg_pure _ _
variable [Data Q'] [∀ x, Data (R' x)]
/-- Calls below go by their codes, and own oracles by e and m. A call is charged its toll. -/
def Port.low (E : Library) (R' : Q' → Type) [∀ x, Data (R' x)] (ρ : ℕ) (e : Z → ℕ × Val) (m : (z : Z) → Val → V z) :
    Port (Q' ⊕ Z) (Two R' V) where
  call | .inl x, u => u = .inl (code x) | .inr z, u => u = .inr (e z)
  reply | .inl x, r, w => w = code (α := R' x) r ∧ w.size ≤ ρ | .inr z, a, w => a = m z w ∧ w ∈ (E.law (e z).1 (e z).2).support
  fee | .inl x => E.toll (.inl (code x)) | .inr z => E.toll (.inr (e z))
variable {ρ : ℕ} {e : Z → ℕ × Val} {m : (z : Z) → Val → V z}
theorem low_grounded : Grounded E R' ρ (Port.low E R' ρ e m)
  | .inl x, _, h => ⟨h ▸ le_rfl, .inl ⟨x, h, fun r hr => ⟨r, rfl, hr⟩⟩⟩
  | .inr z, _, h => ⟨h ▸ le_rfl, .inr ⟨e z, h, fun w hw => ⟨m z w, rfl, hw⟩⟩⟩
/-- The two tables agree, and the hosts' states are equal. -/
def Agree (E : Library) (e : Z → ℕ × Val) (m : (z : Z) → Val → V z) (u : Tab V × σ) (v : Tab (fun _ : ℕ × Val => Val) × σ) : Prop :=
  u.2 = v.2 ∧ ∀ z, u.1 z = (v.1 (e z)).map (m z) ∧ ∀ w ∈ v.1 (e z), w ∈ (E.law (e z).1 (e z).2).support
theorem low_couples [Inj Q'] (he : Injective e) {ν : (z : Z) → PMF (V z)}
    (hm : ∀ z, (E.law (e z).1 (e z).2).map (m z) = ν z) {h : (x : Q') → σ → PMF (R' x × σ)}
    (hρ : ∀ x s, ∀ r ∈ (h x s).support, (code r.1).size ≤ ρ) : Couples (Port.low E R' ρ e m) (kept ν h)
    (fun u t => lawWith (kept (fun z : ℕ × Val => E.law z.1 z.2) h) (down R' u) t) (Agree E e m) := by
  rintro (x | z) u ⟨T, s⟩ ⟨T', _⟩ F G rfl ⟨rfl, hT⟩ H
  · simp only [down_code, lawWith, avg_bind', avg_pure]
    rw [avg_below, avg_below]
    exact avg_mono _ fun r hr => H r.1 _ _ _ ⟨rfl, hρ x s r hr⟩ ⟨rfl, hT⟩
  · simp only [down, call, lawWith, avg_bind', avg_pure]
    rw [avg_own, avg_own, show T z = _ from (hT z).1]
    dsimp only
    cases hw : T' (e z) with
    | some w => exact H _ w _ _ ⟨rfl, (hT z).2 w hw⟩ ⟨rfl, hT⟩
    | none =>
      simp only [Option.map_none, Option.elim_none]
      rw [← hm z, avg_map]
      refine avg_mono _ fun w hw' => H _ w _ _ ⟨rfl, hw'⟩ ⟨rfl, fun y => ?_⟩
      by_cases hy : y = z
      · subst hy; simpa using hw'
      · dsimp only
        rw [update_of_ne hy, @update_of_ne _ _ (_) _ _ (he.ne hy)]; exact hT y
variable [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data α'] [Nonempty α']
theorem avg_flip {p p' : PMF β} {ε : ℝ≥0∞} (h : ∀ φ : β → ℝ≥0∞, (∀ a, φ a ≤ 1) → avg p φ ≤ avg p' φ + ε)
    (φ : β → ℝ≥0∞) (hφ : ∀ a, φ a ≤ 1) : avg p' φ ≤ avg p φ + ε := by
  have sum : ∀ q : PMF β, avg q (fun a => 1 - φ a) + avg q φ = 1 := fun q => by
    rw [avg, avg, ← ENNReal.tsum_add]
    exact (tsum_congr fun a => by rw [← mul_add, tsub_add_cancel_of_le (hφ a), mul_one]).trans q.tsum_coe
  have fin : avg p' (fun a => 1 - φ a) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ fun _ => tsub_le_self)
  refine (ENNReal.add_le_add_iff_left fin).1 ?_
  rw [sum p', add_comm (avg p φ), ← add_assoc]
  exact (sum p).ge.trans (add_le_add_left (h _ fun _ => tsub_le_self) _)
/-- Each call of J is a call of the port at the bottom, and each reply there is a reply of J, which charges no less. -/
def Lands (J J₀ : Port (Q' ⊕ Z) (Two R' V)) : Prop := ∀ x u, J.call x u →
  J₀.call x u ∧ (∀ r w, J₀.reply x r w → J.reply x r w) ∧ J₀.fee x ≤ J.fee x
theorem Lands.rfl {J : Port (Q' ⊕ Z) (Two R' V)} : Lands J J := fun _ _ h => ⟨h, fun _ _ => id, le_rfl⟩
theorem Lands.grounded {J : Port (Q' ⊕ Z) (Two R' V)} (h : Lands J (Port.low E R' ρ e m)) : Grounded E R' ρ J := fun x u hc =>
  (low_grounded x u (h x u hc).1).imp (·.trans (h x u hc).2.2) (Or.imp
    (fun ⟨y, e, H⟩ => ⟨y, e, fun r hr => (H r hr).imp fun _ => (h x u hc).2.1 _ _⟩)
    fun ⟨z, e, H⟩ => ⟨z, e, fun w hw => (H w hw).imp fun _ => (h x u hc).2.1 _ _⟩)
/-- Two programs whose laws lie within ε under each host whose replies have at most ρ bits. -/
def Close (ρ : ℕ) (ε : ℝ≥0∞) (p p' : Prog Q' R' β) : Prop := ∀ (σ : Type) (h : (x : Q') → σ → PMF (R' x × σ)) s,
  (∀ x s, ∀ r ∈ (h x s).support, (code r.1).size ≤ ρ) → ∀ φ : β × σ → ℝ≥0∞, (∀ a, φ a ≤ 1) →
  avg (lawWith h p s) φ ≤ avg (lawWith h p' s) φ + ε
theorem Close.symm {ε : ℝ≥0∞} {p p' : Prog Q' R' β} (H : Close ρ ε p p') : Close ρ ε p' p :=
  fun σ h s hρ => avg_flip (H σ h s hρ)
/-- A certified reduction lies in the class at the cost start + N, and its law lies within δ (start + N) of the layer's. -/
theorem Certified.sound [Inj I] [∀ x, Inj (R x)] [Inj Q'] [Inj α'] {M : Reduction} {o : Q → Bool}
    {L : Layer I R α I' R' α'} {e : L.Z → ℕ × Val} {m : (z : L.Z) → Val → L.V z} {J : Port (Q' ⊕ L.Z) (Two R' L.V)}
    {S : ℕ → Rep L.σ} {ι start b N : ℕ} {τ fee : Q → ℕ} {out : α → ℕ} (C : Certified E δ M o L J S ι start b τ fee out)
    (hJ : Lands J (Port.low E R' ρ e m)) (he : Injective e) (hm : ∀ z, (E.law (e z).1 (e z).2).map (m z) = L.ν z)
    {A : I → Prog Q R α} (hA : ∀ i, Charged o fee out (A i) N) :
    (∀ ok : Val → Prop, (∀ k s t, S k s t → M.Quick R R' E o ρ b τ t → ok t) →
      M.Costs I' α' R' E o ρ b A ι (start + N) ok) ∧
    ∀ i : I', (code i).size ≤ ι → Close ρ (δ * (start + N : ℕ)) (L.run A i) ((M.layer E o).run A i) := by
  refine ⟨fun ok hok => C.costs hJ.grounded (fun k s t hS => hok k s t hS (C.quick hJ.grounded hS)) hA, fun i hi σ h s hρ φ hφ => ?_⟩
  rw [Layer.run, Layer.run, avg_aside, avg_aside]
  exact C.whole (fun x u s t F G hc hr H => low_couples he hm hρ x u s t F G (hJ x u hc).1 hr fun y w s' t' hy =>
    H y w s' t' ((hJ x u hc).2.1 y w hy)) (fun _ => hφ _) (fun a s t hr => by rw [hr.1]) hA hi
    ⟨rfl, fun z => ⟨rfl, fun w hw => by cases hw⟩⟩
end Cost
