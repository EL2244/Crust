import Cost.Proof.Join
import Common.Laws
/-! # From certificates to the law of the reduction

Under hosts that answer alike, a run that plays a program has its law, up to δ for each draw that is charged. -/
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {I Q α β γ I' Q' α' Q₀ σ₁ σ₂ : Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type} {δ : ℝ≥0∞} {E : Library}

theorem avg_add (p : PMF β) (f : β → ℝ≥0∞) (c : ℝ≥0∞) : avg p (fun a => f a + c) = avg p f + c := by
  simp only [avg, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem avg_mono (p : PMF β) {f g : β → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) : avg p f ≤ avg p g :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases ha : a ∈ p.support
    · exact mul_le_mul_right (h a ha) _
    · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]
theorem avg_le_one (p : PMF β) {f : β → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : avg p f ≤ 1 :=
  (avg_mono p fun a _ => h a).trans (by simp [avg, p.tsum_coe])
theorem avg_map (p : PMF β) (e : β → γ) (f : γ → ℝ≥0∞) : avg (p.map e) f = avg p fun a => f (e a) := tsum_map_mul p e f
theorem avg_bind' (p : PMF β) (e : β → PMF γ) (f : γ → ℝ≥0∞) : avg (p.bind e) f = avg p fun a => avg (e a) f :=
  avg_bind p e f
theorem avg_near {l l' : PMF β} (h : ∀ s, l.toOuterMeasure s ≤ l'.toOuterMeasure s + δ) {f : β → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    avg l f ≤ avg l' f + δ := by
  let s := {b | l' b < l b}
  have gap : ∑' b, (l b - l' b) ≤ δ := by
    have e : ∑' b, (l b - l' b) + l'.toOuterMeasure s = l.toOuterMeasure s := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
      refine tsum_congr fun b => ?_
      by_cases hb : b ∈ s
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, tsub_add_cancel_of_le (le_of_lt hb)]
      · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, tsub_eq_zero_of_le (not_lt.1 hb), add_zero]
    have fin : l'.toOuterMeasure s ≠ ⊤ := by
      rw [PMF.toOuterMeasure_apply]
      exact ne_top_of_le_ne_top l'.tsum_coe_ne_top (ENNReal.tsum_le_tsum fun b => Set.indicator_le_self _ _ b)
    have := h s
    rw [← e, add_comm (l'.toOuterMeasure s)] at this
    exact (ENNReal.add_le_add_iff_right fin).1 this
  refine le_trans ?_ (add_le_add_right gap _)
  rw [avg, avg, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => (mul_le_mul_left (le_add_tsub (a := l b) (b := l' b)) _).trans ?_
  rw [add_mul]
  exact add_le_add_right (mul_le_of_le_one_right' (hf b)) _
/-- The host g answers the port's calls as g' answers the run's calls, on states that Rel joins. -/
def Couples (J : Port Q₀ R₀) (g : (x : Q₀) → σ₁ → PMF (R₀ x × σ₁)) (g' : Val ⊕ ℕ × Val → σ₂ → PMF (Val × σ₂))
    (Rel : σ₁ → σ₂ → Prop) : Prop := ∀ x u s t (F : R₀ x × σ₁ → ℝ≥0∞) (G : Val × σ₂ → ℝ≥0∞), J.call x u → Rel s t →
  (∀ y w s' t', J.reply x y w → Rel s' t' → F (y, s') ≤ G (w, t')) → avg (g x s) F ≤ avg (g' u t) G
theorem Sim.law {J : Port Q₀ R₀} {g : (x : Q₀) → σ₁ → PMF (R₀ x × σ₁)} {g' : Val ⊕ ℕ × Val → σ₂ → PMF (Val × σ₂)}
    {Rel : σ₁ → σ₂ → Prop} (hc : Couples J g g' Rel) {P : β → γ → ℕ → Prop} {p : Prog Q₀ R₀ β} {m : Run γ}
    (h : Sim δ J P p m) {F : β × σ₁ → ℝ≥0∞} {G : γ × σ₂ → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) : ∀ c s t, Rel s t →
    (∀ a y n s' t', P a y n → Rel s' t' → F (a, s') + c + δ * n ≤ G (y, t')) →
    avg (lawWith g p s) F + c ≤ avg (lawWith g' m t) G := by
  induction h with
  | ret h => intro c s t hr H; simpa [lawWith, avg_pure] using H _ _ _ s t h hr
  | @ask P x u k k' hx _ ih =>
    intro c s t hr H
    rw [lawWith, lawWith, avg_bind', avg_bind', ← avg_add]
    refine hc x u s t _ _ hx hr fun y w s' t' hy hr' => ih y w hy c s' t' hr' fun a z n s₂ t₂ hP hr₂ => ?_
    refine le_trans ?_ (H a z _ s₂ t₂ hP hr₂)
    gcongr; exact_mod_cast Nat.le_add_right _ _
  | @draw P β₁ β₂ l k k' C j hC _ ih =>
    intro c s t hr H
    rw [lawWith, lawWith, avg_bind', avg_bind', avg_map]
    refine (add_le_add_left (avg_near hC fun b => avg_le_one _ hF) c).trans ?_
    rw [avg_map, add_assoc, ← avg_add]
    refine avg_mono _ fun z hz => ih z hz _ s t hr fun a y n s₂ t₂ hP hr₂ => (le_of_eq ?_).trans (H a y _ s₂ t₂ hP hr₂)
    push_cast; ring
  | alike h h' _ ih => intro c s t hr H; rw [h.1.lawWith_eq, h'.lawWith_eq]; exact ih c s t hr H
theorem lawWith_via {g : (y : Q') → σ₁ → PMF (R' y × σ₁)} (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β) (s : σ₁) :
    lawWith g (p.via h) s = lawWith (fun x t => lawWith g (h x) t) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (lawWith_bind (h x) _ s).trans (congrArg _ (funext fun r => ih r.1 r.2))

variable [Data Q'] [∀ x, Data (R' x)]
/-- The handler of link. -/
def down (R' : Q' → Type) [∀ x, Data (R' x)] : Val ⊕ ℕ × Val → Low R' Val
  | .inl v => if h : Codes Q' v then code <$> call (R := Two R' fun _ => Val) (Sum.inl h.choose) else pure (num 0)
  | .inr z => call (R := Two R' fun _ => Val) (Sum.inr z)
theorem link_eq (c : Code) (v : Val) : link (R' := R') E c v = (run E c v).via (down R') := by
  unfold link; congr 1
theorem down_code [i : Inj Q'] (x : Q') : down R' (.inl (code x)) = .ask (.inl x) fun r => .ret (code (α := R' x) r) := by
  have h : Codes Q' (code x) := ⟨x, rfl⟩
  have e : h.choose = x := i.out h.choose_spec
  rw [down, dif_pos h]
  generalize h.choose = y at e
  subst e; rfl
variable [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α]
  [Data I'] [Data α'] [Nonempty α'] {M : Reduction} {o : Q → Bool} {L : Layer I R α I' R' α'}
  {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ} {ι start b : ℕ} {τ fee : Q → ℕ} {out : α → ℕ}
  {g : (x : Q' ⊕ L.Z) → σ₁ → PMF (Two R' L.V x × σ₁)}
  {g' : (x : Q' ⊕ ℕ × Val) → σ₂ → PMF (Two R' (fun _ => Val) x × σ₂)} {Rel : σ₁ → σ₂ → Prop}
theorem decode_code {α : Type} [Data α] [Nonempty α] [i : Inj α] (a : α) : decode (code a) = a :=
  Function.leftInverse_invFun i.out a
/-- One step of a layer: a certified step, and then a bound on what follows. -/
theorem step (hc : Couples J g (fun u t => lawWith g' (down R' u) t) Rel) {P : β → Val × ℕ → ℕ → Prop}
    {a : Prog (Q' ⊕ L.Z) (Two R' L.V) β} {c : Code} {v : Val} (h : Sim δ J P a (run E c v)) (e : Val × ℕ → γ)
    {F : β × σ₁ → ℝ≥0∞} {G : γ × σ₂ → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) {n : ℕ} {s t} (hr : Rel s t)
    (H : ∀ a y j s' t', P a y j → Rel s' t' → F (a, s') + δ * j ≤ G (e y, t') + δ * n) :
    avg (lawWith g a s) F ≤ avg (lawWith g' (e <$> link E c v) t) G + δ * n := by
  rw [lawWith_map, avg_map, link_eq, lawWith_via, ← avg_add]
  simpa using h.law hc hF 0 s t hr fun a y j s' t' hP hr' => by simpa using H a y j s' t' hP hr'
/-- The host and the last step of the reduction's layer. -/
def answer (E : Library) (M : Reduction) (o : Q → Bool) (x : Q) (s : Val) : Low R' (R x × Val) :=
  if o x then (fun r => (decode r.1, s)) <$> link E M.ans (pair (code x) s)
  else (fun r => (decode r.1.fst, r.1.snd)) <$> link E M.host (pair (code x) s)
def finish (E : Library) (M : Reduction) (r : α × Val) : Low R' α' := (fun r => decode r.1) <$> link E M.last (pair (code r.1) r.2)
theorem avg_two {Q β γ ε σ : Type} {R : Q → Type} (g : (x : Q) → σ → PMF (R x × σ)) (a : Prog Q R β) (b : β → Prog Q R γ)
    (c : γ → Prog Q R ε) (u : σ) (F : ε × σ → ℝ≥0∞) : avg (lawWith g ((a.bind b).bind c) u) F =
    avg (lawWith g a u) fun r => avg (lawWith g ((b r.1).bind c) r.2) F := by simp only [lawWith_bind, avg_bind']
theorem Certified.served (C : Certified E δ M o L J S ι start b τ fee out)
    (hc : Couples J g (fun u t => lawWith g' (down R' u) t) Rel) [∀ x, Inj (R x)] [Inj α'] {F : α' × σ₁ → ℝ≥0∞} {G : α' × σ₂ → ℝ≥0∞} (hF : ∀ a, F a ≤ 1)
    (H : ∀ a s t, Rel s t → F (a, s) ≤ G (a, t)) (a : Prog Q R α) : ∀ s t k N u v, S k s t → Charged o fee out a N → Rel u v →
    avg (lawWith g ((a.serve L.host s).bind fun r => L.last r.1 r.2) u) F ≤
      avg (lawWith g' ((a.serve (answer E M o) t).bind (finish E M)) v) G + δ * (N + k : ℕ) := by
  induction a with
  | ret a =>
    intro s t k N u v hS hN hr
    refine step hc (C.last a s t k hS) _ hF hr ?_
    rintro b y j s' t' ⟨h1, h2⟩ hr'
    rw [h1, decode_code]
    change out a ≤ N at hN
    gcongr
    · exact H _ _ _ hr'
    · omega
  | draw l f ih =>
    intro s t k N u v hS hN hr
    change avg (l.bind _) _ ≤ avg (l.bind _) _ + _
    rw [avg_bind', avg_bind', ← avg_add]
    exact avg_mono _ fun b hb => ih b s t k N u v hS (hN b hb) hr
  | ask x f ih =>
    intro s t k N u v hS hN hr
    rw [Prog.serve, Prog.serve, avg_two, avg_two, answer]
    change ite _ _ _ at hN
    by_cases hx : o x
    · rw [if_pos hx] at hN ⊢
      rw [← avg_add]
      refine (step (n := 0) hc (C.ans x s t k hx hS) _ (fun _ => avg_le_one _ hF) hr ?_).trans (by rw [zero_mul, add_zero])
      rintro y z j s' t' ⟨⟨h1, -⟩, h2, -⟩ hr'
      rw [h1, decode_code, zero_mul, zero_mul, add_zero, add_zero]
      exact ih y.1 y.2 t k N s' t' (h2 ▸ hS) (hN _) hr'
    · rw [if_neg hx] at hN ⊢
      refine step hc (C.host x s t k hx hS) _ (fun _ => avg_le_one _ hF) hr ?_
      rintro y z j s' t' ⟨⟨h1, -⟩, k', h2, h3⟩ hr'
      rw [h1, decode_code]
      refine (add_le_add_left (ih y.1 y.2 _ k' _ s' t' h2 (hN.2 _) hr') _).trans ?_
      rw [add_assoc, ← mul_add, ← Nat.cast_add]
      exact add_le_add_right (mul_le_mul_right (Nat.cast_le.2 (by have := hN.1; omega)) _) _
/-- The run before its own oracles are drawn aside. -/
theorem Certified.whole (C : Certified E δ M o L J S ι start b τ fee out)
    (hc : Couples J g (fun u t => lawWith g' (down R' u) t) Rel) [Inj I] [∀ x, Inj (R x)] [Inj α']
    {F : α' × σ₁ → ℝ≥0∞} {G : α' × σ₂ → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (H : ∀ a s t, Rel s t → F (a, s) ≤ G (a, t))
    {A : I → Prog Q R α} {N : ℕ} (hA : ∀ i, Charged o fee out (A i) N) {i : I'} (hi : (code i).size ≤ ι) {u v} (hr : Rel u v) :
    avg (lawWith g ((L.first i).bind fun y => ((A y.1).serve L.host y.2).bind fun r => L.last r.1 r.2) u) F ≤
      avg (lawWith g' (((fun r => (decode r.1.fst, r.1.snd)) <$> link E M.first (code i)).bind fun y =>
        ((A y.1).serve (answer E M o) y.2).bind (finish E M)) v) G + δ * (start + N : ℕ) := by
  rw [lawWith_bind, lawWith_bind, avg_bind', avg_bind']
  refine step hc (C.first i hi) _ (fun _ => avg_le_one _ hF) hr ?_
  rintro y z j s' t' ⟨⟨h1, -⟩, k, h2, h3⟩ hr'
  rw [h1, decode_code]
  refine (add_le_add_left (C.served hc hF H _ y.2 _ k N s' t' h2 (hA _) hr') _).trans ?_
  rw [add_assoc, ← mul_add, ← Nat.cast_add]
  exact add_le_add_right (mul_le_mul_right (Nat.cast_le.2 (by omega)) _) _
end Cost
