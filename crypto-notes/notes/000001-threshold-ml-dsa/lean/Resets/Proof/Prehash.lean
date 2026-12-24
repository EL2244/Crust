import Resets.Statement.Digests
import Resets.Proof.Guessing
/-! # A hash at a digest is a hash at the transcript, up to a birthday term

One host answers calls at transcripts, calls at digests and calls for digests. It draws the digest of a transcript at
the first call there, or only when the digest is asked for. The first rule fits the real oracles until digests meet, and
the second is the reduction's. -/
noncomputable section
namespace Resets.Prehash
open Classical Function Common Finset
open scoped ENNReal
attribute [local instance 2000] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {O Z N D σ α : Type} {RO : O → Type} {W : Z → Type} [Fintype D] [Nonempty D]

theorem ro_early' {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z y : Z} {t : Tab V} (c : t z = none) (G : V y → Tab V → ℝ≥0∞)
    (hG : y ≠ z → ∀ a t, t z = none → mean (ν z) (fun v => G a (update t z (some v))) = G a t) :
    mean (ν z) (fun v => mean (ro ν y (update t z (some v))) fun r => G r.1 r.2) = mean (ro ν y t) fun r => G r.1 r.2 := by
  by_cases d : y = z
  · subst d
    simp only [ro_none _ c, mean_map]
    exact mean_congr _ fun v _ => by rw [ro_some _ (update_self ..), mean_pure]
  rcases e : t y with _ | w
  · have : ∀ v, update t z (some v) y = none := fun v => (update_of_ne d ..).trans e
    simp only [ro_none _ e, ro_none _ (this _), mean_map]
    rw [mean_comm]
    refine mean_congr _ fun w _ => ?_
    simp only [update_comm (Ne.symm d)]
    exact hG d w _ ((update_of_ne (Ne.symm d) ..).trans c)
  · have : ∀ v, update t z (some v) y = some w := fun v => (update_of_ne d ..).trans e
    simp only [ro_some _ e, ro_some _ (this _), mean_pure]
    exact hG d w t c
theorem ro_keeps {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z y : Z} {t : Tab V} {r} (hr : r ∈ (ro ν z t).support) {v}
    (e : t y = some v) : r.2 y = some v := by
  obtain ⟨e1, e2⟩ := mem_ro _ hr
  rw [e1]; by_cases d : y = z
  · subst d; simp [e2 v e]
  · rw [update_of_ne d, e]

abbrev X (O Z N D : Type) := O ⊕ (Z × N ⊕ (Z × D ⊕ N))
abbrev RX (RO : O → Type) (W : Z → Type) (N D : Type) : X O Z N D → Type := Two RO (Two (At W N) (Short W N D))
abbrev Digs (N D : Type) := Tab fun _ : N => D
abbrev dig (n : N) (γ : Digs N D) : PMF (D × Digs N D) := ro (fun _ => unif D) n γ
structure St (W : Z → Type) (N D σ : Type) where
  (shown : Digs N D) (table : Tab (At W D)) (drawn : Digs N D) (met : Finset N) (far : Tab (At W N)) (base : σ)
variable (h : (x : O) → σ → PMF (RO x × σ)) (μ : (z : Z) → PMF (W z))
def direct (g : Digs N D) (z : Z) (d : D) (f : Tab (At W N)) (t : Tab (At W D)) : PMF (W z × Tab (At W N) × Tab (At W D)) :=
  if e : ∃ n, g n = some d then (ro (V := At W N) (fun p => μ p.1) (z, e.choose) f).map fun r => (r.1, r.2, t)
  else (ro (V := At W D) (fun p => μ p.1) (z, d) t).map fun r => (r.1, f, r.2)
def mix (eager : Bool) : (x : X O Z N D) → St W N D σ → PMF (RX RO W N D x × St W N D σ)
  | .inl o, u => (h o u.base).map fun r => (r.1, { u with base := r.2 })
  | .inr (.inl (z, n)), u => (bif eager then (dig n u.drawn).map (·.2) else .pure u.drawn).bind fun γ =>
      (ro (V := At W N) (fun p => μ p.1) (z, n) u.far).map fun r =>
        (r.1, { u with drawn := γ, met := insert n u.met, far := r.2 })
  | .inr (.inr (.inr n)), u => match u.shown n with
    | some d => .pure (d, u)
    | none => (dig n u.drawn).map fun r => (r.1, { u with shown := update u.shown n (some r.1), drawn := r.2 })
  | .inr (.inr (.inl (z, d))), u =>
      (direct μ u.shown z d u.far u.table).map fun r => (r.1, { u with far := r.2.1, table := r.2.2 })
/-- Two transcripts have one digest, or a digest was named at a time when it was not shown. -/
def Bad (γ : Digs N D) (t : Tab (At W D)) : Prop :=
  (∃ n n' d, n ≠ n' ∧ γ n = some d ∧ γ n' = some d) ∨ ∃ n d z, γ n = some d ∧ t (z, d) ≠ none
theorem Bad.mono {γ γ' : Digs N D} {t t' : Tab (At W D)} (b : Bad γ t) (e : ∀ n d, γ n = some d → γ' n = some d)
    (e' : ∀ p v, t p = some v → t' p = some v) : Bad γ' t' :=
  b.imp (fun ⟨n, n', d, a, b, c⟩ => ⟨n, n', d, a, e _ _ b, e _ _ c⟩) fun ⟨n, d, z, a, b⟩ => ⟨n, d, z, e _ _ a, by
    obtain ⟨v, b⟩ := Option.ne_none_iff_exists'.1 b; rw [e' _ _ b]; simp⟩
def fill : List N → Digs N D → PMF (Digs N D)
  | [], γ => .pure γ
  | n :: l, γ => (dig n γ).bind fun r => fill l r.2
/-- The chance of the bad event once all digests of transcripts that were met are drawn. -/
def risk (u : St W N D σ) : ℝ≥0∞ := mean (fill u.met.toList u.drawn) fun γ => ind (Bad γ u.table)
def val (e : Bool) (ψ : α → σ → ℝ≥0∞) (p : Prog (X O Z N D) (RX RO W N D) α) (u : St W N D σ) : ℝ≥0∞ :=
  mean (lawWith (mix h μ e) p u) fun r => ψ r.1 r.2.base + risk r.2

theorem fill_early {n : N} {l : List N} (hn : n ∈ l) {γ : Digs N D} (c : γ n = none) (φ : Digs N D → ℝ≥0∞) :
    mean (unif D) (fun v => mean (fill l (update γ n (some v))) φ) = mean (fill l γ) φ := by
  induction l generalizing γ with
  | nil => cases hn
  | cons m l ih =>
    simp only [fill, mean_bind]
    exact ro_early' (fun _ => unif D) c (fun _ γ => mean (fill l γ) φ) fun d _ t =>
      ih ((List.mem_cons.1 hn).resolve_left (Ne.symm d))
theorem early (e ψ) (p : Prog (X O Z N D) (RX RO W N D) α) {n g t} {γ : Digs N D} {L f s} (hn : n ∈ L) (c : γ n = none) :
    mean (unif D) (fun v => val h μ e ψ p ⟨g, t, update γ n (some v), L, f, s⟩) = val h μ e ψ p ⟨g, t, γ, L, f, s⟩ := by
  unfold val
  induction p generalizing g t γ L f s with
  | ret a => simp only [lawWith, mean_pure, mean_add, mean_const, risk, fill_early (mem_toList.2 hn) c]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b hn c
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases x with o | ⟨z, m⟩ | ⟨z, d⟩ | m <;> simp only [mix]
    · simp only [mean_map]; rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 hn c
    · cases e <;> simp only [cond_true, cond_false, mean_bind, mean_map, mean_pure]
      · rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 (mem_insert_of_mem hn) c
      · exact ro_early' (fun _ => unif D) c (fun _ γ => mean (ro (V := At W N) (fun p => μ p.1) (z, m) f) fun r =>
          mean (lawWith (mix h μ true) (k r.1) ⟨g, t, γ, insert m L, r.2, s⟩) fun r => ψ r.1 r.2.base + risk r.2)
          fun _ _ γ c => by rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 (mem_insert_of_mem hn) c
    · simp only [mean_map]; rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 hn c
    · rcases b : g m with _ | d <;> simp only [mean_map, mean_pure]
      · exact ro_early' (fun _ => unif D) c (fun a γ => mean (lawWith (mix h μ e) (k a)
          ⟨update g m (some a), t, γ, L, f, s⟩) fun r => ψ r.1 r.2.base + risk r.2) fun _ a γ c => ih a hn c
      · exact ih d hn c
theorem eager_eq (ψ) (p : Prog (X O Z N D) (RX RO W N D) α) (u) : val h μ true ψ p u = val h μ false ψ p u := by
  induction p generalizing u with
  | ret a => rfl
  | draw l k ih => simp only [val, lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b u
  | ask x k ih =>
    have step : ∀ e, val h μ e ψ (.ask x k) u = mean (mix h μ e x u) fun r => val h μ e ψ (k r.1) r.2 := fun e => mean_bind ..
    simp only [step, ih]
    rcases x with o | ⟨z, m⟩ | ⟨z, d⟩ | m
    rotate_left
    · obtain ⟨g, t, γ, L, f, s⟩ := u
      simp only [mix, cond_true, cond_false, mean_bind, mean_map, mean_pure]
      rcases c : γ m with _ | d
      · rw [dig, ro_none _ c, mean_map, mean_comm]
        exact mean_congr _ fun r _ => early h μ false ψ _ (mem_insert_self ..) c
      · rw [dig, ro_some _ c, mean_pure]
    all_goals rfl
theorem bad_le_risk (u : St W N D σ) : ind (Bad u.drawn u.table) ≤ risk u := by
  unfold risk
  generalize u.met.toList = l, u.drawn = γ
  induction l generalizing γ with
  | nil => simp [fill]
  | cons n l ih =>
    simp only [fill, mean_bind]
    exact le_mean _ fun r hr => (ind_mono fun b => b.mono (fun _ _ => ro_keeps hr) fun _ _ y => y).trans (ih r.2)

/-! ## The birthday term -/
theorem draw_le (n : N) {γ : Digs N D} {t : Tab (At W D)} {k : ℕ} (hk : Tab.size γ + Tab.size t ≤ k) :
    mean (dig n γ) (fun r => ind (Bad r.2 t)) ≤ ind (Bad γ t) + k * (Fintype.card D : ℝ≥0∞)⁻¹ := by
  rcases c : γ n with _ | d
  swap
  · rw [dig, ro_some _ c, mean_pure]; exact le_self_add
  let A : Set D := (fun n => (γ n).getD (Classical.arbitrary D)) '' Tab.dom γ ∪ Prod.snd '' Tab.dom t
  have hA : A.encard ≤ k := (Set.encard_union_le ..).trans
    ((add_le_add (Set.encard_image_le ..) (Set.encard_image_le ..)).trans hk)
  have old : ∀ m d, γ m = some d → d ∈ A := fun m d e => .inl ⟨m, by simp [Tab.dom, e], by simp [e]⟩
  rw [dig, ro_none _ c, mean_map]
  refine (mean_mono _ fun v _ => (ind_mono fun b => ?_).trans (ind_or_le (Bad γ t) (v ∈ A))).trans ?_
  · have up : ∀ m d, update γ n (some v) m = some d → m = n ∧ d = v ∨ m ≠ n ∧ γ m = some d := fun m d e => by
      by_cases a : m = n
      · subst a; exact .inl ⟨rfl, by simpa using e.symm⟩
      · exact .inr ⟨a, (update_of_ne a ..).symm.trans e⟩
    rcases b with ⟨m, m', d, a, b, b'⟩ | ⟨m, d, z, a, b⟩
    · rcases up _ _ b with ⟨e1, e2⟩ | ⟨-, e1⟩ <;> rcases up _ _ b' with ⟨e3, e4⟩ | ⟨-, e3⟩
      exacts [(a (e1.trans e3.symm)).elim, .inr (e2 ▸ old _ _ e3), .inr (e4 ▸ old _ _ e1), .inl (.inl ⟨m, m', d, a, e1, e3⟩)]
    · rcases up _ _ a with ⟨-, e⟩ | ⟨-, e⟩
      exacts [.inr (.inr ⟨(z, d), b, e⟩), .inl (.inr ⟨m, d, z, e, b⟩)]
  · rw [mean_add, mean_const]
    exact add_le_add le_rfl (mean_ind_mem_le _ (fun a => (unif_apply a).le) A k hA)
theorem fill_le (l : List N) {γ : Digs N D} {t : Tab (At W D)} {k : ℕ} (hk : Tab.size γ + Tab.size t + l.length ≤ k) :
    mean (fill l γ) (fun γ => ind (Bad γ t)) ≤ ind (Bad γ t) + l.length * (k * (Fintype.card D : ℝ≥0∞)⁻¹) := by
  induction l generalizing γ with
  | nil => simp [fill]
  | cons n l ih =>
    simp only [fill, mean_bind, List.length_cons, Nat.cast_add, Nat.cast_one] at hk ⊢
    refine (mean_mono _ fun r hr => ih (le_trans ?_ hk)).trans ?_
    · calc _ ≤ Tab.size γ + 1 + Tab.size t + l.length := by gcongr; exact ro_size _ hr
        _ = _ := by ring
    · rw [mean_add_const, add_mul, one_mul, add_comm (_ * _) (_ * _), ← add_assoc]
      exact add_le_add (draw_le n (le_self_add.trans hk)) le_rfl

/-! ## The real oracles against early draws -/
/-- The calls, answered by the real oracles. -/
def real : (x : X O Z N D) → Prog (O ⊕ (Z × D ⊕ N)) (Two RO (Short W N D)) (RX RO W N D x)
  | .inl o => call (R := Two RO (Short W N D)) (.inl o)
  | .inr (.inl p) => shorten D (.inr p)
  | .inr (.inr y) => call (R := Two RO (Short W N D)) (.inr y)
theorem keeps_inl {Y : Type} {V : Y → Type} (ν : (y : Y) → PMF (V y)) (o t s) :
    under h (keeps (V := RO) ν) (.inl o) (t, s) = (h o s).map fun r => (r.1, t, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem keeps_inr {Y : Type} {V : Y → Type} (ν : (y : Y) → PMF (V y)) (y t s) :
    under h (keeps (V := RO) ν) (.inr y) (t, s) = (ro ν y t).map fun r => (r.1, r.2, s) := by
  rcases c : t y with _ | v
  · simp only [under, keeps, c, ro_none _ c, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [under, keeps, c, ro_some _ c, lawWith_pure, PMF.pure_map]
theorem keeps_law {Y : Type} {V : Y → Type} (ν : (y : Y) → PMF (V y)) (p : Prog O RO α) (t s) :
    lawWith (under h (keeps (V := RO) ν)) (Threshold.onOracles p) (t, s) = (lawWith h p s).map fun r => (r.1, t, r.2) := by
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]; rfl
  | draw l k ih =>
    simp only [Threshold.onOracles, Prog.via, lawWith, PMF.map_bind] at ih ⊢; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    change (under h (keeps (V := RO) ν) (.inl x) (t, s)).bind _ = PMF.map _ ((h x s).bind _)
    rw [keeps_inl, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
structure Fits (T : Tab (Short W N D)) (g γ : Digs N D) (t : Tab (At W D)) (f : Tab (At W N)) : Prop where
  drawn : ∀ n, T (.inr n) = γ n
  shown : ∀ n d, g n = some d → γ n = some d
  near : ∀ z d n, γ n = some d → T (.inl (z, d)) = f (z, n)
  own : ∀ z d, (∀ n, γ n ≠ some d) → T (.inl (z, d)) = t (z, d)
  none : ∀ z n, γ n = none → f (z, n) = none
variable {T : Tab (Short W N D)} {g γ : Digs N D} {t : Tab (At W D)} {f : Tab (At W N)}
theorem Fits.draw (F : Fits T g γ t f) (n : N) : Coupled (fun r r' => r.1 = r'.1 ∧ r'.2 n = some r'.1 ∧
    (Fits r.2 g r'.2 t f ∨ Bad r'.2 t)) 1 0 (ro (short μ) (.inr n) T) (dig n γ) := by
  rcases c : γ n with _ | d
  swap
  · rw [dig, ro_some _ c, ro_some _ ((F.drawn n).trans c)]; exact Coupled.pure ⟨rfl, c, .inl F⟩
  rw [dig, ro_none _ c, ro_none _ ((F.drawn n).trans c)]
  refine coupled_maps (unif D) _ _ fun d _ => ⟨rfl, update_self .., or_iff_not_imp_right.2 fun B => ?_⟩
  have old : ∀ m e, γ m = some e → update γ n (some d) m = some e := fun m e y =>
    (update_of_ne (by rintro rfl; rw [c] at y; cases y) ..).trans y
  have left : ∀ p, update T (.inr n) (some d) (.inl p) = T (.inl p) := fun p => update_of_ne Sum.inl_ne_inr ..
  refine ⟨fun m => ?_, fun m e y => old _ _ (F.shown m e y), fun z e m y => (left _).trans ?_,
    fun z e y => (left _).trans (F.own z e fun m a => y m (old _ _ a)), fun z m y => F.none z m ?_⟩
  · by_cases a : m = n
    · subst a; simp
    · exact (update_of_ne (fun y => a (Sum.inr.inj y)) ..).trans ((F.drawn m).trans (update_of_ne a ..).symm)
  · by_cases a : m = n
    · subst a
      rw [F.none z m c, F.own z e fun m' b => B (.inl ⟨m', m, e, fun a => (by rw [a, c] at b; cases b), old _ _ b, y⟩)]
      exact not_not.1 fun b => B (.inr ⟨m, e, z, y, b⟩)
    · exact F.near z e m ((update_of_ne a ..).symm.trans y)
  · by_cases a : m = n
    · exact a ▸ c
    · exact (update_of_ne a ..).symm.trans y
theorem Fits.read (F : Fits T g γ t f) (B : ¬ Bad γ t) (z : Z) {n d} (c : γ n = some d) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Fits r.2 g γ t r'.2) 1 0 (ro (short μ) (.inl (z, d)) T)
      (ro (V := At W N) (fun p => μ p.1) (z, n) f) := by
  rcases e : f (z, n) with _ | v
  swap
  · rw [ro_some _ e, ro_some _ ((F.near z d n c).trans e)]; exact Coupled.pure ⟨rfl, F⟩
  rw [ro_none _ e, ro_none _ ((F.near z d n c).trans e)]
  refine coupled_maps (μ z) _ _ fun v _ => ⟨rfl, fun m => (update_of_ne Sum.inr_ne_inl ..).trans (F.drawn m), F.shown,
    fun z' d' m y => ?_, fun z' d' y => (update_of_ne ?_ ..).trans (F.own z' d' y), fun z' m y =>
    (update_of_ne ?_ ..).trans (F.none z' m y)⟩
  · by_cases a : (z', d') = (z, d)
    · cases a
      obtain rfl : m = n := not_not.1 fun a => B (.inl ⟨m, n, d, a, y, c⟩)
      simp
    · refine (update_of_ne (fun y => a (Sum.inl.inj y)) ..).trans ((F.near z' d' m y).trans (update_of_ne ?_ ..).symm)
      rintro ⟨⟩; cases c.symm.trans y; exact a rfl
  · rintro ⟨⟩; exact y n c
  · rintro ⟨⟩; cases c.symm.trans y
theorem mix_bad (e) (x : X O Z N D) (u : St W N D σ) (b : Bad u.drawn u.table) :
    ∀ r ∈ (mix h μ e x u).support, Bad r.2.drawn r.2.table := by
  intro r hr
  rcases x with o | ⟨z, m⟩ | ⟨z, d⟩ | m <;> simp only [mix] at hr
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact b
  · obtain ⟨γ, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    cases e
    · cases (PMF.mem_support_pure_iff ..).1 h1; exact b
    · obtain ⟨_, a, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      exact b.mono (fun _ _ => ro_keeps a) fun _ _ y => y
  · simp only [direct] at hr
    split_ifs at hr <;> rw [PMF.map_comp] at hr <;> obtain ⟨_, a, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exacts [b, b.mono (fun _ _ y => y) fun _ _ => ro_keeps a]
  · split at hr
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact b
    · obtain ⟨_, a, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact b.mono (fun _ _ => ro_keeps a) fun _ _ y => y
def Tie (v : Tab (Short W N D) × σ) (u : St W N D σ) : Prop := v.2 = u.base ∧ Fits v.1 u.shown u.drawn u.table u.far
theorem real_mix (x : X O Z N D) (v) (u : St W N D σ) (y : Tie v u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tie r.2 r'.2 ∨ Bad r'.2.drawn r'.2.table) 1 0
      (lawWith (under h (keeps (short μ))) (real x) v) (mix h μ true x u) := by
  by_cases B : Bad u.drawn u.table
  · exact Coupled.of_forall _ fun r hr _ => .inr (mix_bad h μ true x u B r hr)
  obtain ⟨T, s⟩ := v
  obtain ⟨g, t, γ, L, f, s'⟩ := u
  obtain ⟨rfl, F⟩ : s = s' ∧ Fits T g γ t f := y
  rcases x with o | ⟨z, m⟩ | ⟨z, d⟩ | m <;>
    simp only [real, shorten, mix, lawWith_seq, lawWith_call, keeps_inl, keeps_inr, cond_true, PMF.bind_map, comp_def]
  · exact coupled_maps _ _ _ fun _ _ => .inl ⟨rfl, rfl, F⟩
  · refine ((F.draw μ m).bind (k₂ := 1) (ε₂ := 0) fun r r' ⟨y1, y2, y3⟩ => ?_).mono (fun _ _ y => y) (by simp) (by simp)
    by_cases B' : Bad r'.2 t
    · exact Coupled.of_forall _ fun a ha _ => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha; exact .inr B'
    · rw [y1]
      exact Coupled.map (((y3.resolve_right B').read μ B' z y2).mono (fun _ _ y => .inl ⟨y.1, rfl, y.2⟩) le_rfl le_rfl)
  · simp only [direct]
    split_ifs with e <;> rw [PMF.map_comp]
    · exact Coupled.map ((F.read μ B z (F.shown _ _ e.choose_spec)).mono (fun _ _ y => .inl ⟨y.1, rfl, y.2⟩) le_rfl le_rfl)
    by_cases a : ∃ n, γ n = some d
    · refine Coupled.of_forall _ fun r hr _ => .inr (.inr ?_)
      obtain ⟨r', b, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact a.imp fun n a => ⟨d, z, a, by simp [(mem_ro _ b).1]⟩
    have e1 := F.own z d fun n b => a ⟨n, b⟩
    refine Coupled.map ?_
    rcases c : t (z, d) with _ | v
    swap
    · rw [ro_some _ c, ro_some _ (e1.trans c)]; exact Coupled.pure (.inl ⟨rfl, rfl, F⟩)
    rw [ro_none _ c, ro_none _ (e1.trans c)]
    refine coupled_maps (μ z) _ _ fun v _ => .inl ⟨rfl, rfl, fun m => (update_of_ne Sum.inr_ne_inl ..).trans (F.drawn m),
      F.shown, fun z' d' m y => (update_of_ne ?_ ..).trans (F.near z' d' m y), fun z' d' y => ?_, F.none⟩
    · rintro ⟨⟩; exact a ⟨m, y⟩
    · by_cases b : (z', d') = (z, d)
      · cases b; simp
      · exact (update_of_ne (fun y => b (Sum.inl.inj y)) ..).trans ((F.own z' d' y).trans (update_of_ne b ..).symm)
  · rcases c : g m with _ | d
    · refine Coupled.map ((F.draw μ m).mono (fun r r' ⟨y1, y2, y3⟩ => y3.imp_left fun y => ⟨y1, rfl,
        { y with shown := fun n d e => ?_ }⟩) le_rfl le_rfl)
      by_cases a : n = m
      · subst a; exact y2.trans (by simpa using e)
      · exact y.shown n d ((update_of_ne a ..).symm.trans e)
    · rw [ro_some _ ((F.drawn m).trans (F.shown m d c)), PMF.pure_map]; exact Coupled.pure (.inl ⟨rfl, rfl, F⟩)
theorem real_le (ψ : α → σ → ℝ≥0∞) (h1 : ∀ a s, ψ a s ≤ 1) (p : Prog (X O Z N D) (RX RO W N D) α) (s : σ) :
    mean (lawWith (under h (keeps (short μ))) (p.via real) (fun _ => none, s)) (fun r => ψ r.1 r.2.2) ≤
      val h μ false ψ p ⟨fun _ => none, fun _ => none, fun _ => none, ∅, fun _ => none, s⟩ := by
  rw [← eager_eq, lawWith_via]
  refine (coupled_run' (real_mix h μ) (mix_bad h μ true) p (s := (fun _ => none, s))
    ⟨rfl, by constructor <;> simp⟩ _ _ (fun _ => h1 ..) ?_).trans (by rw [one_mul, add_zero]; rfl)
  rintro a b (⟨y1, y2, -⟩ | y)
  · rw [y1, y2]; exact le_self_add
  · exact (h1 ..).trans (((ind_pos y).ge.trans (bad_le_risk _)).trans le_add_self)
end Resets.Prehash
