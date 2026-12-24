import Flurry.Proof.GridGame
import Flurry.Proof.Keep
import Common.Tools.GaussPair
/-! # The solver's run keeps the margin of precision -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Matrix Clock Bridged
open scoped ENNReal
variable {G : Setting} {M : Machine} {μ : ℝ} {Q σ τ α β : Type} {R : Q → Type}

/-- The precision is under the margin. -/
abbrev Short (μ : ℝ) (b : Precision) : Prop := ¬ (b - μ • (1 : Precision)).PosSemidef
/-- After a refusal the precision counts as short. -/
def spoilt (μ : ℝ) (_ : Precision) : Precision := (μ - 1) • 1
theorem short_spoilt (b : Precision) : Short μ (spoilt μ b) := fun h => by
  have := form_nonneg h fun _ => 1
  rw [spoilt, ← sub_smul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at this
  have e : (fun _ : Place => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = 2816 := by
    rw [dotProduct, sum_const, card_univ, card_place]; norm_num
  rw [e] at this; linarith
theorem short_less (F : M.Fits) {x : Ask} {b : Precision} (hx : 0 < x.k) (h : Short μ b) : Short μ (M.less x b) := fun k => h <| by
  have p : ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹ * (times₂ x.c)ᵀᵀ).PosSemidef :=
    psd_conj _ (PosDef.diagonal fun i => inv_pos.2 (noise_pos M F.1 hx i)).posSemidef
  rw [transpose_transpose] at p
  refine (congrArg PosSemidef ?_).mp (k.add p)
  rw [Machine.less]; abel

/-! ## At fixed oracles -/
section
variable {g : (z : Bytes ⊕ Own G) → Plain G z} {A : Mat} {τ₀ : ℕ} {s : Pair} {t : Vec 6 Fq} {a1 a2 : ℝ} {rf : Precision → Precision}
theorem worth_zero {h : Kernel R τ} {fin : α → τ → ℝ≥0∞} (J : τ → Prop) (last : ∀ a t, J t → fin a t = 0)
    (step : ∀ x t (F : R x × τ → ℝ≥0∞), J t → (∀ r t', J t' → F (r, t') = 0) → mean (h x t) F = 0) (p : Prog Q R α) :
    ∀ t, J t → worth h fin p t = 0 := by
  induction p with
  | ret a => intro t j; rw [worth_ret]; exact last a t j
  | draw q k ih => intro t j; rw [worth_draw]; exact mean_zero fun b _ => ih b t j
  | ask x k ih => intro t j; rw [worth_ask]; exact step x t _ j fun r t' j' => ih r t' j'
theorem first_spare (keeps : G.Keeps a1 a2) (sp : G.Spares a1 a2 μ) : ¬ Short μ (G.machine a1 a2).first := not_not.2 <| by
  rw [first_eq]
  exact (form_start (G.machine a1 a2) _ _ 0).spare (keeps.1.1 0).1 (keeps.1.1 0).2 (sp 0).1 (sp 0).2 fun _ => Nat.cast_nonneg _
theorem never_short (keeps : G.Keeps a1 a2) (sp : G.Spares a1 a2 μ) (few : #G.C < G.T) {I : Mem G → Prop} (hI : Lasting I)
    (rho : Rho) {fin : α → (Mem G × Kept G) × Precision → ℝ≥0∞} (last : ∀ f m K w, ¬ Short μ w → fin f ((m, wipe τ₀ K), w) = 0)
    (p : Prog (Call G) Call.Reply α) :
    worth (atUnder g (hintOr (G.machine a1 a2) rf s) (held A τ₀ t) rho A) fin p ((.empty, .empty), (G.machine a1 a2).first) = 0 := by
  refine worth_zero (fun v => ∃ K, v.1.2 = wipe τ₀ K ∧ I v.1.1 ∧ Tied τ₀ s K ∧ Tally (G.machine a1 a2) τ₀ v.1.1 K v.2 ∧ ¬ Short μ v.2)
    ?_ ?_ p _ ⟨.empty, wipe_empty.symm, hI.start, tied_empty, ?_, first_spare keeps sp⟩
  · rintro f ⟨⟨m, _⟩, w⟩ ⟨K, rfl, -, -, -, n⟩; exact last f m K w n
  · rintro x ⟨⟨m, _⟩, w⟩ F' ⟨K, rfl, i, u, y, n⟩ hF
    have fit {r m1 K1 w1} (h : Tied τ₀ s K1 ∧ Tally (G.machine a1 a2) τ₀ m1 K1 w1 ∧ ¬ Short μ w1) :
        (if I m1 then 0 else ⊤) ≥ F' (r, (m1, wipe τ₀ K1), w1) := by
      split_ifs with c; exacts [(hF r _ ⟨K1, rfl, c, h⟩).le, le_top]
    have v := hI.inv m i
    refine le_antisymm (le_trans (step_le (g := g) (A := A) (t := t) (rf := rf) mix_ge rfl rho x m K w
      (fun r => if I r.2.1 then 0 else ⊤) F'
      (fun r m1 K1 c f => fit ⟨u.fix f, y.fix f c.1 (c.2.1 ▸ fun _ h => h) c.2.2, n⟩)
      (fun r o k => ⟨fun K1 f => fit ⟨u.fix f, y.fix f rfl (fun _ => List.mem_cons_of_mem _) fun _ => .inl, n⟩,
        fun s' K2 c pl => fit ⟨u.planted c pl, y.planted u pl o, n⟩⟩) fun κ τ k d a msg ct ask => ⟨?_, ?_⟩)
      (mean_zero fun r hr => if_pos (fx_leaves g (hI.step _ _ _ _ rho A x (m, K) i) r hr)).le) zero_le
    · exact fun _ r K2 mv => fit ⟨u.moved mv, y.early ask v mv, n⟩
    · refine fun fin na p hp o => ⟨fun _ => ⟨u.at hp, fun r K2 mv => fit ⟨u.moved mv, y.final u ask v fin na hp o mv, ?_⟩⟩,
        fun e no => (no (y.takes keeps few ask v (hI.inv _ (ask.after hI msg i)) fin na hp o e)).elim⟩
      split_ifs with e
      · obtain ⟨S, b, l⟩ := y.loads few ask v (hI.inv _ (ask.after hI msg i)) fin na hp o e
        exact not_not.2 (b.spare (keeps.1.1 _).1 (keeps.1.1 _).2 (sp _).1 (sp _).2 l)
      · exact n
  · exact ⟨fun _ _ _ _ h => (nomatch h), fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h),
      fun ct T _ => by simp [binders, Mem.empty, Kept.empty]⟩
theorem reading_still (h : Kernel Leak Precision) (E : Event G) (rho : Rho) (f : Forgery G) (K : Kept G) (w : Precision)
    (F : Precision → ℝ≥0∞) : mean (run (under g h) (reading (sim A (leaking A τ₀ t)) A (wonAt E τ₀) rho f (wipe τ₀ K)) w)
      (fun r => F r.2) = F w := by
  have e : ∀ y, _ := same_f (g := g) (A := A) (τ₀ := τ₀) (s := (0 : Pair)) (t := t) h
  have q : Quiet τ₀ g h (liftM (reading (own' A τ₀ 0 t) A (wonAt E τ₀) rho f))
      (liftM (reading (held A τ₀ t) A (wonAt E τ₀) rho f)) := by
    simp only [reading_eq, lift_bind]
    exact .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ =>
      .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ =>
      .bind (quiet_fips e _) fun _ => .pure _
  have l := congrArg (mean · fun r => F r.2) ((q.all K).law w)
  simp only [lift_run, run_map, fx_map, mean_map, mean_const] at l
  exact l
end
theorem serve_aside (h : Kernel R τ) (φ : α × τ → β) (p : Prog ((Bytes ⊕ Q) ⊕ Own G) (Three G R) α) (T) (t : τ) :
    (((p.serve (keeps Own.law) T).bind fun r => .ret r.1).serve (passing h) t).bind (fun r => .ret (φ r)) =
      (((p.serve (passOwn h) t).bind fun r => .ret (φ r)).serve (keeps Own.law) T).bind fun r => .ret r.1 := by
  induction p generalizing T t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b T t)
  | ask c k ih =>
    rcases c with (y | x) | o
    · exact congrArg (Prog.ask y) (funext fun b => ih b T t)
    · exact congrArg (Prog.draw (h x t)) (funext fun b => ih b.1 T b.2)
    · cases e : T o with
      | some v =>
        have e1 : keeps (V := Two (fun _ : Bytes => Out) R) Own.law (.inr o) T = pure (v, T) := by rw [keeps, e]
        have e2 : keeps (V := fun _ : Bytes => Out) Own.law (.inr o) T = pure (v, T) := by rw [keeps, e]
        rw [Prog.serve, e1]
        show _ = ((keeps (V := fun _ : Bytes => Out) Own.law (.inr o) T).bind _).bind _
        rw [e2]; exact ih v T t
      | none =>
        have e1 : keeps (V := Two (fun _ : Bytes => Out) R) Own.law (.inr o) T =
          (fun v => (v, update T o (some v))) <$> sample (Own.law o) := by rw [keeps, e]
        have e2 : keeps (V := fun _ : Bytes => Out) Own.law (.inr o) T =
          (fun v => (v, update T o (some v))) <$> sample (Own.law o) := by rw [keeps, e]
        rw [Prog.serve, e1]
        show _ = ((keeps (V := fun _ : Bytes => Out) Own.law (.inr o) T).bind _).bind _
        rw [e2]; exact congrArg (Prog.draw (Own.law o)) (funext fun v => ih v _ t)
theorem law_state (h : Kernel R τ) (P : τ → Prop) (p : Beside R α) (t : τ) (T) :
    law ((fun r => P r.2) <$> p.serve (passing h) t) T True = worth (both h) (fun _ s => ind (P s.2)) p (T, t) := by
  rw [law_eq_run, run_map, run_passing, PMF.map_comp, PMF.map_comp, ← mean_ind_true, mean_map]; rfl
theorem worth_aside (h : Kernel R τ) (P : τ → Prop) (p : Prog ((Bytes ⊕ Q) ⊕ Own G) (Three G R) α) (t : τ)
    (z : ∀ g, worth (under g h) (fun _ w => ind (P w)) p t = 0) :
    worth (both h) (fun _ s => ind (P s.2)) (aside Own.law p) (fun _ => none, t) = 0 := by
  have e : (fun r => P r.2) <$> (aside Own.law p).serve (passing h) t =
      aside Own.law ((fun r => P r.2) <$> p.serve (passOwn h) t) := serve_aside h _ p _ _
  rw [← law_state, e, law_aside]
  refine le_antisymm ((chance_le (p' := pure True) 0 0 fun g => le_of_eq ?_).trans_eq (by simp)) zero_le
  simp only [zero_mul, add_zero, fx_map, mean_map, fixed_serve]
  exact z g
theorem worth_play {σ φ : Type} {R' : Q → Type} (h : Kernel R' τ) (F : τ → ℝ≥0∞) (c : Code G σ R') (A : Mat) (s : σ) (𝒜 : Player G φ)
    (last : Last G φ σ R' α) (t : τ) : worth h (fun _ w => F w) (play c A s 𝒜 last) t = mean (unif Rho) fun rho =>
      worth (served h fun x => (step c rho A x).run) (fun f u => mean (run h (last rho f u.1.2) u.2) fun y => F y.2) (𝒜 rho A)
        ((.empty, s), t) := by
  simp only [worth, play, run_bind, run_sample, mean_bind, mean_map, run_pure, mean_pure]
  exact congrArg _ (funext fun rho => worth_serve h _ (fun (r : φ × Mem G × σ) w => mean (run h (last rho r.1 r.2.2) w) fun y => F y.2) (𝒜 rho A) _ _)
/-- Beside the machine's hints, the solver's player never ends on a short precision. -/
theorem leak_zero {a1 a2 : ℝ} (keeps : G.Keeps a1 a2) (sp : G.Spares a1 a2 μ) (few : #G.C < G.T) (hP : 0 < G.P) (E : Event G)
    (𝒜 : Player G (Forgery G)) (τ₀ : ℕ) (A : Mat) (t : Vec 6 Fq) :
    worth (both (hintOr (G.machine a1 a2) (spoilt μ) 0)) (fun _ s => ind (Short μ s.2)) (toLeak E 𝒜 τ₀ A t)
      (fun _ => none, (G.machine a1 a2).first) = 0 := by
  obtain ⟨I, hI⟩ := keeping G few hP
  refine worth_aside _ (Short μ) (play (held A τ₀ t) A .empty 𝒜 (reading (sim A (leaking A τ₀ t)) A (wonAt E τ₀))) _ fun g => ?_
  rw [worth_play _ fun w => ind (Short μ w)]
  exact mean_zero fun rho _ => never_short keeps sp few hI rho
    (fun f m K w n => (reading_still _ E rho f K w fun w => ind (Short μ w)).trans (if_neg n)) _

/-! ## From the machine's hints to any answers -/
variable (M μ) in
/-- On each path, whatever hints come back, each call is taken and leaves the margin. -/
def Roomy : Pl → Tab → Precision → Prop
  | .ret _, _, _ => True
  | .draw q k, T, b => ∀ x ∈ q.support, Roomy (k x) T b
  | .ask (.inl y) k, T, b => ∀ r ∈ (hashing y T).support, Roomy (k r.1) r.2 b
  | .ask (.inr x) k, T, b => M.Takes x b ∧ ¬ Short μ (M.less x b) ∧ ∀ z, Roomy (k (some z)) T (M.less x b)
theorem zero_at {p : PMF α} {F : α → ℝ≥0∞} (h : mean p F = 0) (a : α) (ha : a ∈ p.support) : F a = 0 :=
  (mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 h a)).resolve_left ha
theorem full_gauss {s1 s2 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (z : Pair) : z ∈ (gauss₂ s1 s2).support := by
  have := (Common.Gauss.gauss₂_shift_pos h1.ne' h2.ne' 0 z).ne'
  rwa [show (fun x : Pair => x + 0) = id from funext add_zero, PMF.map_id] at this
theorem stays_short (F : M.Fits) (p : Pl) : ∀ T b, Short μ b →
    worth (both (hintOr M (spoilt μ) 0)) (fun _ s => ind (Short μ s.2)) p (T, b) = 1 := by
  induction p with
  | ret a => intro T b h; rw [worth_ret]; exact if_pos h
  | draw q k ih => intro T b h; rw [worth_draw]; exact (mean_congr _ fun x _ => ih x T b h).trans (mean_const ..)
  | ask x k ih =>
    intro T b h
    rcases x with y | x <;> simp only [worth_ask, both, mean_map]
    · exact (mean_congr _ fun r _ => ih _ _ b h).trans (mean_const ..)
    · rw [hintOr]
      split_ifs with hx
      · rw [mean_map']; exact (mean_congr _ fun r _ => ih _ _ _ (short_less F hx.1 h)).trans (mean_const ..)
      · rw [mean_pure']; exact ih _ _ _ (short_spoilt b)
theorem roomy_of (F : M.Fits) (p : Pl) : ∀ T b,
    worth (both (hintOr M (spoilt μ) 0)) (fun _ s => ind (Short μ s.2)) p (T, b) = 0 → Roomy M μ p T b := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => intro T b h; rw [worth_draw] at h; exact fun x hx => ih x T b (zero_at h x hx)
  | ask x k ih =>
    intro T b h
    rcases x with y | x <;> simp only [worth_ask, both, mean_map] at h
    · exact fun r hr => ih _ _ b (zero_at h r hr)
    · rw [hintOr] at h
      split_ifs at h with hx
      · rw [mean_map'] at h
        have k1 := root_pos hx.1
        have all (z : Pair) := zero_at h (z - scale₂ x.c 0)
          (full_gauss (s1 := (M.row x.T).σ1 * √x.k) (s2 := (M.row x.T).σ2 * √x.k) (by nlinarith [F.1 x.T]) (by nlinarith [F.1 x.T]) _)
        simp only [add_sub_cancel] at all
        exact ⟨hx, fun n => one_ne_zero ((stays_short F _ _ _ n).symm.trans (all 0)), fun z => ih _ _ _ (all z)⟩
      · rw [mean_pure'] at h
        exact (one_ne_zero ((stays_short F _ _ _ (short_spoilt b)).symm.trans h)).elim
variable {Γ : Grid}
theorem flag_zero (p : Pl) : ∀ T (s : Walk), Roomy M μ p T s.b →
    worth (both (M.watched Γ μ)) (fun _ s => ind s.2.2) p (T, s, False) = 0 := by
  induction p with
  | ret a => intro T s _; rw [worth_ret]; exact if_neg id
  | draw q k ih => intro T s h; rw [worth_draw]; exact mean_zero fun x hx => ih x T s (h x hx)
  | ask x k ih =>
    intro T s h
    rcases x with y | x <;> simp only [worth_ask, both, mean_map]
    · exact mean_zero fun r hr => ih _ _ s (h r hr)
    · have f : (False ∨ ¬ (M.Takes x s.b ∧ (M.less x s.b - μ • (1 : Precision)).PosSemidef)) = False :=
        eq_false fun c => c.elim id fun n => n ⟨h.1, not_not.1 h.2.1⟩
      simp only [Machine.watched, f]
      simp only [Machine.walk, if_pos h.1, mean_map', mean_bind', mean_pure']
      exact mean_zero fun g _ => mean_zero fun z _ => ih _ _ _ (h.2.2 z)
theorem walked_above (p : Pl) : ∀ T (s : Walk), Roomy M μ p T s.b → walked M Γ p T s = walked M (Γ.above μ) p T s := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw q k ih => exact fun T s h => mean_congr _ fun x hx => ih x T s (h x hx)
  | ask x k ih =>
    intro T s h
    rcases x with y | x
    · simp only [Roomy, hashing] at h
      simp only [walked]
      cases hT : T y with
      | some o => rw [hT] at h; exact ih o T s (h (o, T) (by simp))
      | none => rw [hT] at h; exact mean_congr _ fun o ho => ih o _ s (h (o, _) ((PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩))
    · simp only [walked, Machine.walk, if_pos h.1, mean_bind', mean_pure', Grid.above, if_pos (not_not.1 h.2.1)]
      exact mean_congr _ fun g _ => mean_congr _ fun z _ => ih _ _ _ (h.2.2 z)
theorem stays : Stays := by
  intro G a1 a2 μ few hP keeps sp M
  have fs := not_not.1 (first_spare keeps sp)
  refine ⟨fs, fun Γ E 𝒜 τ => ?_⟩
  have room (A t) := roomy_of keeps.1 _ _ _ (leak_zero keeps sp few hP E 𝒜 τ A t)
  refine ⟨fun A t s hs => ?_, ?_⟩
  · have e := (law_state (M.watched Γ μ) (·.2) (toLeak E 𝒜 τ A t) (s, False) fun _ => none).trans (flag_zero _ _ s (hs ▸ room A t))
    refine (congrArg ENNReal.toReal (Eq.trans ?_ e)).trans ENNReal.toReal_zero
    congr 4; funext c s; cases c <;> rfl
  · rw [toKeyGrid, toKeyGrid, mlwe_of _ _ (win_onGrid _ Γ _), mlwe_of _ _ (win_onGrid _ (Γ.above μ) _)]
    have e : drawnAccepts M Γ (toLeak E 𝒜 τ) = drawnAccepts M (Γ.above μ) (toLeak E 𝒜 τ) := by
      funext A b
      refine mean_congr _ fun g _ => mean_congr _ fun ν _ => mean_congr _ fun j _ => (walked_above _ _ _ (room A _)).trans ?_
      simp only [Grid.above, M, if_pos fs]
    rw [e]
set_option exponentiation.threshold 600 in
theorem Setup.lattice_serves {N T U : ℕ} {C : Finset (Fin N)} (few : #C < T) {Γ : Grid} (ok : Γ.Serves) {I K w qS qD v}
    {S : Setup.Strings (Rows.setting true N T U C) K} {𝒜 : Setup.Adversary _ I K w} (sis : Setup.SisSolver)
    (s : Sends (Setup.toIdeal S 𝒜) qS qD v) (hU : U + v ≤ 2 ^ 64) :
    Setup.lattice (toKey 25 6) sis S 𝒜 ≤ Setup.lattice (toKeyGrid Γ 25 6) sis S 𝒜 + 1 / 2 ^ 266 := by
  rcases ok.2 with h | h
  · exact Setup.lattice_le h ok.1 sis s hU
  · refine (Setup.lattice_le (rowsMargin.2 Γ h) ok.1 sis s hU).trans_eq (congrArg (· + _) ?_)
    exact sum_congr rfl fun τ _ => congrArg (|·| + _) ((stays _ 25 6 _ few (show 0 < 640 by norm_num) (Rows.keeps true N T U C)
      (rowsMargin.1 true N T U C)).2 Γ _ _ τ).2.symm
set_option exponentiation.threshold 600 in
theorem Setup.gridFigures_of (h : Setup.Figures) : Setup.GridFigures := by
  intro Γ ok N T U C h1 h2 h3 G I _ K S qI ap bd w q qS qD v 𝒜 mv c hq hS hD hU
  have l := Setup.lattice_serves h1 ok Strong.toSis (Setup.counts G I K S qI w 𝒜 qS qD v _ (show 0 < N by omega) bd mv
    ((Hop.rulesMeet _ _ _ _ _).1 𝒜 q c)).1 hU
  linarith [h N T U C h1 h2 h3 I K S qI ap bd w q qS qD v 𝒜 mv c hq hS hD hU]
set_option exponentiation.threshold 600 in
theorem Setup.gridQuantumFigures_of (H : Setup.Adversaries) : Setup.GridQuantumFigures := by
  intro Γ ok N T U C h1 h2 h3 G I _ K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU
  have l := Setup.lattice_serves h1 ok Strong.toSis (Setup.counts G I K S qI w _ qS qD v _ (show 0 < N by omega) bd mv
    ((Hop.rulesMeet _ _ _ _ _).2 𝒜 q d h caps)).1 hU
  have k : Setup.chance S 𝒜.shadow ≤ Setup.outer S 𝒜.shadow 1.01 + 1.64 * Setup.lattice (toKey 25 6) Strong.toSis S 𝒜.shadow +
      c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 245 + 3 / 2 ^ 157 :=
    Setup.quantum_of H N T U C h1 h2 h3 I K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU _ fun _ => le_rfl
  linarith
end Flurry
