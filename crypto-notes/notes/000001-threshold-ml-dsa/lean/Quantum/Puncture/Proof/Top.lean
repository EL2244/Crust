import Quantum.Puncture.Proof.More
/-! # The claims -/
noncomputable section
namespace Quantum.Puncture
open Classical Common Matrix Reset
open Textbook (M pr ind ind_le avg_le_one pr_nonneg Close Leaf leaf_root leaf_add limit Pair Alg Queries)
open scoped ENNReal

/-! ## Real numbers -/
theorem pr_le_one {α : Type} (p : PMF α) (P : α → Prop) : pr p P ≤ 1 := by
  rw [Textbook.pr_eq]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using avg_le_one p (ind_le P))
theorem close_real (S : Regs) (P : Bool → ℝ) (hP : ∀ s, 0 ≤ P s) {W e : ℝ} (hW : 0 ≤ W) (he : 0 ≤ e) (d : ℕ)
    (key : ∀ K L a b a' b' : ℝ≥0∞, Leaf S K L a b a' b' → Lost S K L a b a' b' → ∀ s, ∀ x : ℝ, 0 < x → .ofReal (P s) + (a + b) ≤
      K * .ofReal (P !s) + K * .ofReal e + L * .ofReal (4 * (x + d)) * .ofReal W + (a' + b')) :
    Close (P true) (P false) (2 * √(d * W)) e := by
  have real {K L a b a' b' : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
      (leaf : Leaf S (.ofReal K) (.ofReal L) (.ofReal a) (.ofReal b) (.ofReal a') (.ofReal b'))
      (lost : Lost S (.ofReal K) (.ofReal L) (.ofReal a) (.ofReal b) (.ofReal a') (.ofReal b')) (s : Bool) :
      P s + (a + b) ≤ K * (P (!s) + e) + (a' + b') + d * (4 * L * W) := by
    refine limit (by positivity) fun x hx => ?_
    have all := key _ _ _ _ _ _ leaf lost s x hx
    have p0 := hP s; have p1 := hP (!s)
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at all
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 all).trans (le_of_eq (by ring))
  have r : √(4 * (d * W)) = 2 * √(d * W) := by
    rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have root (s : Bool) : √(P s) ≤ √(P (!s) + e) + 2 * √(d * W) := by
    rw [← r]
    refine sqrt_le_of_linear (add_nonneg (hP _) he) (by positivity) fun t ht => ?_
    have := real (K := 1 + t) (L := 1 + 1 / t) (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl
      (by simpa only [ENNReal.ofReal_zero] using leaf_root ht) (by simpa only [ENNReal.ofReal_zero] using lost_root ht) s
    linarith
  have add (s : Bool) : P s - P (!s) ≤ 2 * √(d * W) + e := by
    have := le_of_all_t (a := P s - P (!s) - e) (u := 1) (v := d * W) zero_le_one (by positivity) fun t ht => by
      have := real (K := 1) (L := 1 / (4 * t)) (b := 1 / 2) (a' := 1 / 2 + t / 2) (b' := t / 2) zero_le_one (by positivity) le_rfl
        (by norm_num) (by positivity) (by positivity) (by simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_one] using leaf_add ht)
        (by simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_one] using lost_add ht) s
      have e : d * (4 * (1 / (4 * t)) * W) = d * W / t := by field_simp
      linarith
    rw [one_mul] at this; linarith
  exact ⟨abs_sub_le_iff.2 ⟨add true, add false⟩, root true, root false⟩
theorem sq_real {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (key : ∀ t : ℝ, 0 < t → ENNReal.ofReal x ≤
    .ofReal (1 + t) * (.ofReal u + .ofReal v) + .ofReal (1 + 1 / t) * .ofReal u) : x ≤ (√(u + v) + √u) ^ 2 := by
  have := sqrt_le_of_linear (x := x) (add_nonneg hu hv) hu fun t ht => by
    have all := key t ht
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at all
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 all
  rw [← Real.sq_sqrt hx]; exact pow_le_pow_left₀ (Real.sqrt_nonneg x) this 2
theorem joined_bound {p p' u v : ℝ} (d : ℕ) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : v ≤ 1)
    (c : Close p p' (2 * √(d * u)) v) : |p - p'| ≤ √((4 * d + 1) * (u + v)) ∧ |√p - √p'| ≤ √((4 * d + 1) * (u + v)) := by
  have cs : 2 * √(d * u) + √v ≤ √((4 * d + 1) * (u + v)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e1 := Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity); have e2 := Real.sq_sqrt hu; have e3 := Real.sq_sqrt hv
    rw [Real.sqrt_mul (by positivity)]
    set D := √(d : ℝ); set U := √u; set W := √v
    rw [← e1, ← e2, ← e3]; nlinarith [sq_nonneg (U - 2 * D * W)]
  have le : v ≤ √v := Real.le_sqrt_of_sq_le (by nlinarith)
  have sub (x : ℝ) (hx : 0 ≤ x) : √(x + v) ≤ √x + √v := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hv, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg v)]⟩
  exact ⟨by linarith [c.1], abs_sub_le_iff.2 ⟨by linarith [c.2.1, sub p' hp'], by linarith [c.2.2, sub p hp]⟩⟩
theorem draw_sum (n : ℕ) (F : ℕ → ℝ≥0∞) : n * ∑' j : Fin (n - 1 + 1), unif (Fin (n - 1 + 1)) j * F j = ∑ j ∈ Finset.range n, F j := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.add_sub_cancel, ← Finset.mul_sum]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, Finset.sum_range]; rfl

/-! ## Terms of a game -/
variable {I Q α I' Q' α' β : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'}
  {A : Attacker I Q R α} {o c : Q → Bool} {a : Q' → Bool} {k q d n : ℕ}
/-- Fits, in an environment that holds whole tables. -/
structure Sits (L : Layer I R α I' R' α') (E : Env Q' R') (A : Attacker I Q R α) (o c : Q → Bool) (a : Q' → Bool) (k q d n : ℕ) : Prop where
  counts : A.Meets c (Law.Plain o · 1) q d n
  pointwise : Law.Pointwise o (Sum.elim a fun _ => true) k L.host
  still : Still a E.answer
theorem Sits.fits (F : Sits L E A o c a k q d n) : Fits L E A o c a k q d n := ⟨F.counts, F.pointwise, tabled_still F.still⟩
theorem Fits.lift (F : Fits L E A o c a k q d n) {ι : Type} (s : Finset ι) (t₀ : Term R' L.V) (t : ι → Term R' L.V) (w : ι → ℝ≥0∞)
    (c₀ c₁ : ℝ≥0∞) (h : ∀ E, Sits L E A o c a k q d n → ∀ g e, t₀.at E g e + c₀ ≤ ∑ j ∈ s, w j * (t j).at E g e + c₁) :
    t₀.val E L.ν + c₀ ≤ ∑ j ∈ s, w j * (t j).val E L.ν + c₁ :=
  liftMix F.tabled L.ν s t₀ t w c₀ c₁ fun E hs => h E ⟨F.counts, F.pointwise, hs⟩
theorem Fits.lift3 (F : Fits L E A o c a k q d n) (t₀ t₁ t₂ t₃ : Term R' L.V) (c₁ c₂ c₃ c₀ c' : ℝ≥0∞)
    (h : ∀ E, Sits L E A o c a k q d n → ∀ g e,
      t₀.at E g e + c₀ ≤ c₁ * t₁.at E g e + c₂ * t₂.at E g e + c₃ * t₃.at E g e + c') :
    t₀.val E L.ν + c₀ ≤ c₁ * t₁.val E L.ν + c₂ * t₂.val E L.ν + c₃ * t₃.val E L.ν + c' := by
  have := F.lift Finset.univ t₀ ![t₁, t₂, t₃] ![c₁, c₂, c₃] c₀ c' fun E F g e => by rw [Fin.sum_univ_three]; exact h E F g e
  rwa [Fin.sum_univ_three] at this
theorem Fits.same (F : Fits L E A o c a k q d n) (t t' : Term R' L.V)
    (h : ∀ E, Sits L E A o c a k q d n → ∀ g e, t.at E g e = t'.at E g e) : t.val E L.ν = t'.val E L.ν := by
  have le (t t' : Term R' L.V) (h : ∀ E, Sits L E A o c a k q d n → ∀ g e, t.at E g e = t'.at E g e) : t.val E L.ν ≤ t'.val E L.ν := by
    simpa using F.lift3 t t' t' t' 1 0 0 0 0 fun E F g e => by simp [h E F]
  exact le_antisymm (le _ _ h) (le _ _ fun E F g e => (h E F g e).symm)
theorem served {h : Host L} (hp : Law.Pointwise o (Sum.elim a fun _ => true) k h) (f : Prog Q R β) (s) (u : Law.Plain o f 1) :
    Law.Plain (Sum.elim a fun _ => true) (Prod.fst <$> f.serve h s) k := by simpa using plain_served hp u s
/-- The law of the first step on fixed tables. -/
abbrev first (L : Layer I R α I' R' α') (E : Env Q' R') (i : I') (g e) := lawWith (tab E g) (L.first i) e
theorem at_after (F : Sits L E A o c a k q d n) {K : I × L.σ → Tree A.S (Q' ⊕ L.Z) (Two R' L.V) β}
    (hK : ∀ y, (K y).Caps (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · k) q d 0) (φ g e) :
    Term.at E ⟨(after (L.first i) K).shadow A.start, φ⟩ g e = ∑' r, first L E i g e r * fm (tab E g) (sure E g) (K r.1) φ A.start r.2 := by
  rw [at_shadow E F.still (caps_after_none hK) F.counts.1, fm_after]
theorem M_start (F : Sits L E A o c a k q d n) : M A.start = 1 := by rw [M, F.counts.1, ENNReal.ofReal_one]
/-- The game under the host h, a watched run, and an extractor. -/
def full (A : Attacker I Q R α) (i : I') (h : Host L) (P : α' → Prop) : Term R' L.V :=
  ⟨(after (L.first i) fun y => (A.tree y.1).serve h L.last y.2).shadow A.start, ind P⟩
def seen (A : Attacker I Q R α) (i : I') (h : Host L) (mine rest : L.σ → Q → Prop) (φ : Verdict α' → ℝ≥0∞) : Term R' L.V :=
  ⟨(watched (withHost L h) A mine rest).shadow i, φ⟩
def taken (A : Attacker I Q R α) (i : I') (mine rest : L.σ → Q → Prop) (c : Q → Bool) (b : Bool) (m : ℕ) : Term R' L.V :=
  ⟨(extractor L A rest c b m).shadow i, met mine⟩
theorem val_full (F : Fits L E A o c a k q d n) {h : Host L} (hp : Law.Pointwise o (Sum.elim a fun _ => true) k h) (P) : (full A i h P).val E L.ν = .ofReal (pr (E.law ((withHost L h).run A.shadow i)) P) := by
  have : Alike ((withHost L h).run A.shadow i) (aside L.ν (full A i h P).p) := by
    refine Alike.aside L.ν ((congrArg (Alike _) (shadow_after (L.first i) (fun y => (A.tree y.1).serve h L.last y.2) A.start)).mpr ?_)
    exact Alike.bind_right _ fun y => shadow_serve L.last (F.counts.2 y.1) (fun _ => stays_plain hp) _ _
  rw [full, val_pr, Env.law, Env.law]
  exact congrArg (fun f => ENNReal.ofReal (pr (E.start.bind f) P)) (funext fun e => by rw [this.lawWith_eq]; rfl)
section
variable (F : Sits L E A o c a k q d n) {h : Host L} (hp : Law.Pointwise o (Sum.elim a fun _ => true) k h)
include F hp
theorem at_full (P g e) : (full A i h P).at E g e =
    ∑' r, first L E i g e r * fm (tab E g) (sure E g) ((A.tree r.1.1).serve h L.last r.1.2) (ind P) A.start r.2 :=
  at_after F (fun y => caps_serve _ (F.counts.2 y.1) (served hp) _) _ g e
theorem at_seen (mine rest φ g e) : (seen A i h mine rest φ).at E g e =
    ∑' r, first L E i g e r * fm (tab E g) (sure E g) (watch h L.last mine rest (A.tree r.1.1) r.1.2) φ A.start r.2 :=
  at_after F (fun y => caps_watch h L.last mine rest (F.counts.2 y.1) (served hp) _) _ g e
omit hp
theorem at_taken (mine rest b m g e) : m * (taken A i mine rest c b m).at E g e = ∑' r, first L E i g e r *
    ∑ j ∈ Finset.range m, fm (tab E g) (sure E g) (extract L.host rest c b (A.tree r.1.1) r.1.2 j) (met mine) A.start r.2 := by
  rw [Textbook.wsum_sum, ← draw_sum]
  refine congrArg _ ((mean_draw _ _ _ _ _).trans (tsum_congr fun j => congrArg _ ?_))
  exact at_after F (fun y => caps_extract L.host rest c b (F.counts.2 y.1) (served F.pointwise) _ _) _ g e
theorem taken_ge (mine rest) (hm : ∀ s x, mine s x → c x) (b g e) :
    ∑' r, first L E i g e r * weight (tab E g) (sure E g) L.host mine rest b (A.tree r.1.1) A.start r.1.2 r.2 ≤
      (cond b d n : ℕ) * (taken A i mine rest c b (cond b d n)).at E g e := by
  rw [at_taken F]
  cases b
  · exact wsum_le fun r _ => weight_le_calls _ _ _ hm (F.counts.2 _) _ _ _
  · exact wsum_le fun r _ => weight_le_layers _ _ _ (F.counts.2 _) _ _ _
end
theorem val_any (mine rest) : (seen A i L.host mine rest anyFound).val E L.ν =
    .ofReal (finds L E i A mine rest true + finds L E i A mine rest false) := by
  rw [finds, finds, chance, chance, ENNReal.ofReal_add (pr_nonneg _ _) (pr_nonneg _ _), ← val_pr, ← val_pr]
  simp only [Term.val, seen, avg, anyFound_eq, mul_add, ENNReal.tsum_add]; rfl
/-- Finds against any two terms that bound the weights. -/
theorem finds_le (F : Fits L E A o c a k q d n) (mine rest) (U : Bool → Term R' L.V) (N : Bool → ℕ) (x : Bool → ℝ) (hx : ∀ b, 0 ≤ x b)
    (hU : ∀ b, (U b).val E L.ν ≤ .ofReal (x b)) (hw : ∀ b E, Sits L E A o c a k q d n → ∀ g e, ∑' r, first L E i g e r *
      weight (tab E g) (sure E g) L.host mine rest b (A.tree r.1.1) A.start r.1.2 r.2 ≤ N b * (U b).at E g e) :
    finds L E i A mine rest true + finds L E i A mine rest false ≤
      (√(N true * x true + N false * x false) + √(N true * x true)) ^ 2 := by
  refine sq_real (add_nonneg (pr_nonneg _ _) (pr_nonneg _ _)) (by have := hx true; positivity) (by have := hx false; positivity)
    fun t ht => ?_
  have := F.lift3 (seen A i L.host mine rest anyFound) (U true) (U false) (U true) (.ofReal (1 + t) * N true)
    (.ofReal (1 + t) * N false) (.ofReal (1 + 1 / t) * N true) 0 0 fun E F g e => by
      rw [at_seen F F.pointwise, add_zero, add_zero, mul_assoc, mul_assoc, mul_assoc, ← mul_add]
      refine (wsum_le fun r _ => find_le _ _ _ _ ht (F.counts.2 _) A.start A.start _ _).trans ?_
      simp only [sub_self, M, mass_zero, ENNReal.ofReal_zero, add_zero, wsum_add, wsum_mul]
      exact add_le_add (mul_le_mul_right (add_le_add (hw true E F g e) (hw false E F g e)) _) (mul_le_mul_right (hw true E F g e) _)
  rw [val_any, add_zero, add_zero, mul_assoc, mul_assoc, mul_assoc, ← mul_add] at this
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact this.trans (by gcongr <;> exact hU _)

theorem counts : Counts := fun _ _ _ _ _ _ _ _ L _ i A _ c _ _ _ _ _ F mine rest b m =>
  ⟨⟨⟨F.counts.1, fun _ => caps_after_none fun y => caps_watch _ _ mine rest (F.counts.2 y.1) (served F.pointwise) _⟩, fun _ _ hN => by
      simp only [watched, skel_after]
      exact Law.calls_bind.2 ((Law.calls_bind.1 hN).imp fun y _ u => calls_watch _ _ mine rest _ _ u)⟩,
    ⟨⟨F.counts.1, fun _ => caps_after_none fun y => caps_report _ mine rest (F.counts.2 y.1) (served F.pointwise) _⟩, fun _ _ hN => by
      simp only [reporter, skel_after]
      exact Law.calls_bind.2 ((Law.calls_bind.1 hN).imp fun y _ u => calls_report _ _ mine rest _ _ u)⟩,
    ⟨F.counts.1, fun _ _ _ => caps_after_none fun y => caps_extract _ rest c b (F.counts.2 y.1) (served F.pointwise) _ _⟩,
    fun _ _ hN j _ => by
      refine (congrArg (Law.Calls _ · _) (skel_after _ _)).mpr ?_
      exact Law.calls_bind.2 ((Law.calls_bind.1 hN).imp fun y _ u => calls_extract _ _ rest c b _ _ _ u)⟩
theorem blinded : Blind := by
  intro _ _ _ _ _ _ _ _ L E i A o c a k q d n F h mine rest P hp ag
  have := F.same (seen A i h mine rest (ind P)) (seen A i L.host mine rest (ind P)) fun E F g e => by
    rw [at_seen F hp, at_seen F F.pointwise]
    exact tsum_congr fun r => by rw [blind _ _ _ _ ag (F.counts.2 _)]
  rw [seen, seen, val_pr, val_pr] at this
  exact (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (pr_nonneg _ _)).1 this
theorem stops : Stops := by
  intro _ _ _ _ _ _ _ _ L E i A o c a k q d n F mine rest stop dead b hd keep ns
  have := F.same (seen A i L.host mine rest (isFound b)) (seen A i L.host mine (fun s x => rest s x ∨ stop s x) (isFound b))
    fun E F g e => by
      rw [at_seen F F.pointwise, at_seen F F.pointwise]
      exact tsum_congr fun r => by rw [stops_tree _ _ _ _ hd keep ns b (F.counts.2 _)]
  rw [seen, seen, isFound, val_pr, val_pr] at this
  exact (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (pr_nonneg _ _)).1 this
theorem reports : Reports := by
  intro _ _ _ _ _ _ _ _ L E i A o c a k q d n F mine rest
  have := F.same ⟨(reporter L A mine rest).shadow i, met mine⟩ (seen A i L.host mine rest anyFound) fun E F g e => by
    rw [at_seen F F.pointwise]
    exact (at_after F (fun y => caps_report L.host mine rest (F.counts.2 y.1) (served F.pointwise) _) _ g e).trans
      (tsum_congr fun r => by rw [report_eq _ _ _ L.last])
  rw [val_any, met, val_pr] at this
  exact (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (add_nonneg (pr_nonneg _ _) (pr_nonneg _ _))).1 this
theorem unfound : Unfound := by
  intro _ _ _ _ _ _ _ _ L E i A o c a k q d n F hit P p Fd p₀
  have done : onDone (ind P) = ind fun v => ∃ b, v = Verdict.done b ∧ P b := funext fun v => by
    rcases v with _ | _ | b <;> simp [onDone, ind]
  have V₀ : (seen A i L.host hit none' (onDone (ind P))).val E L.ν = .ofReal p₀ := by rw [done, seen, val_pr]; rfl
  have V (b) : (seen A i L.host hit none' (isFound b)).val E L.ν = .ofReal (Fd b) := by rw [seen, isFound, val_pr]; rfl
  have hp : 0 ≤ p := pr_nonneg _ _
  have hp₀ : 0 ≤ p₀ := pr_nonneg _ _
  have hq : 0 ≤ Fd true := pr_nonneg _ _
  have hc : 0 ≤ Fd false := pr_nonneg _ _
  have go {K L' y x' y' : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L') (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
      (leaf : Leaf A.S (.ofReal K) (.ofReal L') 0 (.ofReal y) (.ofReal x') (.ofReal y')) :
      p + y ≤ K * (p₀ + Fd false) + y * Fd true + (x' + y') + d * (L' * Fd true) ∧ p₀ + y ≤ K * p + (x' + y') + d * (L' * Fd true) := by
    refine ⟨limit (by positivity) fun x hx => ?_, limit (by positivity) fun x hx => ?_⟩
    · have := F.lift3 (full A i L.host P) (seen A i L.host hit none' (onDone (ind P))) (seen A i L.host hit none' (isFound false))
        (seen A i L.host hit none' (isFound true)) (.ofReal K) (.ofReal K) (.ofReal L' * .ofReal (x + d) + .ofReal y) (.ofReal y)
        (.ofReal x' + .ofReal y') fun E F g e => by
          rw [at_full F F.pointwise, at_seen F F.pointwise, at_seen F F.pointwise, at_seen F F.pointwise,
            ← psum_const (first L E i g e) (.ofReal y), ← psum_const (first L E i g e) (.ofReal x' + .ofReal y')]
          simp only [← wsum_mul, ← wsum_add]
          refine wsum_le fun r _ => ?_
          have := toward (tab E g) (sure E g) L.host L.last (hit := hit) leaf (ind_le P) (A.tree r.1.1) A.start A.start r.1.2 r.2 x hx
            (F.counts.2 _)
          simp only [sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add, M_start F, mul_one] at this
          simp only [psum_const]
          exact this.trans (le_of_eq (by ring))
      rw [val_full F F.pointwise, V₀, V, V] at this
      simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at this
      exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this).trans (le_of_eq (by ring))
    · have := F.lift3 (seen A i L.host hit none' (onDone (ind P))) (full A i L.host P) (seen A i L.host hit none' (isFound true))
        (seen A i L.host hit none' (isFound true)) (.ofReal K) (.ofReal L' * .ofReal (x + d)) 0 (.ofReal y)
        (.ofReal x' + .ofReal y') fun E F g e => by
          rw [at_full F F.pointwise, at_seen F F.pointwise, at_seen F F.pointwise, zero_mul, add_zero,
            ← psum_const (first L E i g e) (.ofReal y), ← psum_const (first L E i g e) (.ofReal x' + .ofReal y')]
          simp only [← wsum_mul, ← wsum_add]
          refine wsum_le fun r _ => ?_
          have := back (tab E g) (sure E g) L.host L.last (hit := hit) leaf (ind_le P) (A.tree r.1.1) A.start A.start r.1.2 r.2 x hx
            (F.counts.2 _)
          simp only [sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add, M_start F, mul_one] at this
          exact this.trans (le_of_eq (by ring))
      rw [val_full F F.pointwise, V₀, V, zero_mul, add_zero] at this
      simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at this
      exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this).trans (le_of_eq (by ring))
  have root (t) (ht : 0 < t) := go (K := 1 + t) (L' := 1 + 1 / t) (by positivity) (by positivity) le_rfl le_rfl le_rfl
    (by simpa only [ENNReal.ofReal_zero] using leaf_root ht)
  have add (t) (ht : 0 < t) := go (K := 1) (L' := 1 / (4 * t)) (y := 1 / 2) (x' := 1 / 2 + t / 2) (y' := t / 2) zero_le_one
    (by positivity) (by norm_num) (by positivity) (by positivity) (by simpa only [ENNReal.ofReal_one] using leaf_add ht)
  have half : 2 * √(1 * (d * Fd true / 4)) = √(d * Fd true) := by
    rw [one_mul, Real.sqrt_div (by positivity), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
    ring
  have e (t : ℝ) (ht : 0 < t) : d * (1 / (4 * t) * Fd true) = d * Fd true / 4 / t := by field_simp
  refine ⟨?_, ?_, sqrt_le_of_linear hp (by positivity) fun t ht => by linarith [(root t ht).2],
    sqrt_le_of_linear (by positivity) (by positivity) fun t ht => by linarith [(root t ht).1]⟩
  · rw [← half]
    exact le_of_all_t zero_le_one (by positivity) fun t ht => by linarith [(add t ht).2, e t ht]
  · have one : p - p₀ - Fd false - Fd true / 2 ≤ √(d * Fd true) := by
      rw [← half]
      exact le_of_all_t zero_le_one (by positivity) fun t ht => by linarith [(add t ht).1, e t ht]
    have p1 : p ≤ 1 := pr_le_one _ _
    suffices p - p₀ - Fd false ≤ √((d + 1) * Fd true) by linarith
    by_cases big : 1 ≤ (d + 1) * Fd true
    · linarith [Real.one_le_sqrt.2 big]
    · refine (show p - p₀ - Fd false ≤ √(d * Fd true) + Fd true / 2 by linarith).trans (Real.le_sqrt_of_sq_le ?_)
      have s := Real.sq_sqrt (show 0 ≤ d * Fd true by positivity)
      have s0 := Real.sqrt_nonneg (d * Fd true)
      have : √(d * Fd true) ≤ 1 - Fd true / 2 := Real.sqrt_le_iff.2 ⟨by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hq], by nlinarith⟩
      nlinarith
theorem semiClassical : SemiClassical := by
  intro _ _ _ _ _ _ _ _ L E i A o c a k q d n F h hit P hp ag p p' Fd
  have cl : Close p p' (2 * √(d * Fd true)) (Fd false) := by
    refine close_real A.S (cond · p p') (fun s => by cases s <;> exact pr_nonneg _ _) (pr_nonneg _ _) (pr_nonneg _ _) d
      fun K L' x y x' y' leaf lost s t ht => ?_
    have H (b : Bool) : Law.Pointwise o (Sum.elim a fun _ => true) k (cond b L.host h) := by cases b; exacts [hp, F.pointwise]
    have G (b : Bool) (s x) (hx : ¬ hit s x) : cond b L.host h x s = L.host x s := by cases b; exacts [ag s x hx, rfl]
    have V (b : Bool) : (full A i (cond b L.host h) P).val E L.ν = .ofReal (cond b p p') := by
      rw [val_full F (H b)]; cases b <;> rfl
    have := F.lift3 (full A i (cond s L.host h) P) (full A i (cond (!s) L.host h) P) (seen A i L.host hit none' (isFound false))
      (seen A i L.host hit none' (isFound true)) K K (L' * .ofReal (4 * (t + d))) (x + y) (x' + y') fun E F g e => by
        rw [at_full F (H s), at_full F (H !s), at_seen F F.pointwise, at_seen F F.pointwise, ← psum_const (first L E i g e) (x + y),
          ← psum_const (first L E i g e) (x' + y')]
        simp only [← wsum_mul, ← wsum_add]
        refine wsum_le fun r _ => ?_
        have := semi (tab E g) (sure E g) L.host L.last leaf lost (G s) (G !s) (ind_le P) (A.tree r.1.1) A.start A.start A.start
          r.1.2 r.2 t ht (F.counts.2 _)
        simp only [sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add, M_start F, mul_one] at this
        exact this.trans (le_of_eq (by ring))
    rwa [V, V, seen, seen, isFound, isFound, val_pr, val_pr] at this
  exact ⟨fun b => blinded _ _ _ _ _ _ _ _ L E i A o c a k q d n F h hit none' _ hp fun s x hx _ => ag s x hx, cl,
    joined_bound d (pr_nonneg _ _) (pr_nonneg _ _) (pr_nonneg _ _) (pr_nonneg _ _) (pr_le_one _ _) cl⟩
theorem extracts : Extracts := fun _ _ _ _ _ _ _ _ L E i A _ c _ _ _ d n F mine rest hm =>
  finds_le F mine rest (fun b => taken A i mine rest c b (cond b d n)) (cond · d n) (fun b => guesses L E i A mine rest c b (cond b d n))
    (fun _ => pr_nonneg _ _) (fun _ => (val_pr _ _ _ _).le) fun b _ F => taken_ge F mine rest hm b
theorem hidden : Hidden := by
  intro I Q _ _ _ _ R _ L E i A o c a k q d n F mine μ hm hμ
  let p (b : Bool) (y : I) : Prog Q R (Option Q) := .draw (unif (Fin (cond b q n - 1 + 1))) fun j => namer c b (A.tree y) A.start j
  have := finds_le (i := i) F mine none' (fun b => ⟨L.first i >>= fun y => (p b y.1).serve L.host y.2, named mine⟩) (cond · q n) (fun _ => μ)
    (fun _ => (pr_nonneg _ _).trans (hμ fun _ => .ret none)) (fun b => (val_pr _ _ _ _).trans_le (ENNReal.ofReal_le_ofReal (hμ _)))
    fun b E F g e => by
      refine le_of_le_of_eq ?_ (congrArg _ (mean_bind _ _ _ _ _).symm)
      rw [mean, ← wsum_mul]
      refine wsum_le fun r _ => (weight_le_names _ _ _ hm (F.counts.2 _) (fun f s e u => ?_) b F.counts.1 _ _).trans_eq ?_
      · rw [stays_plain F.pointwise u s, lawWith_map, Functor.map_map, ← Functor.map_map (·, s) Prod.fst, ← stays_plain F.pointwise u s,
          law_sure E F.still g (served F.pointwise f s u), PMF.pure_map]
      · rw [← draw_sum]; exact congrArg _ (mean_draw _ _ _ _ _).symm
  simpa only [cond, ← add_mul] using this
theorem unrelated : Unrelated := by
  intro _ _ _ _ _ _ _ _ L E i A o c a k q d n F κ ω h mine rest μ h0 hp ag hm hμ
  rw [add_mul]
  refine sq_real (pr_nonneg _ _) (by positivity) (by positivity) fun t ht => ?_
  have hμ' (s x) : ∑' w, ω w * ind (mine · s x) w ≤ .ofReal μ :=
    (ENNReal.ofReal_toReal (Textbook.avg_ne_top ω _)).symm.trans_le (ENNReal.ofReal_le_ofReal ((Textbook.pr_eq _ _).symm.trans_le (hμ s x)))
  have := F.lift (∅ : Finset Unit) ⟨.draw ω fun w => (seen A i (h w) (mine w) rest anyFound).p, anyFound⟩ (fun _ => ⟨.ret (), 0⟩) 0 0
    (.ofReal (1 + t) * (q * .ofReal μ + n * .ofReal μ) + .ofReal (1 + 1 / t) * (q * .ofReal μ)) fun E F g e => by
      rw [Finset.sum_empty, zero_add, add_zero]
      refine (mean_draw _ _ _ _ _).trans_le ((wsum_le fun w _ => (at_seen F (hp w) (mine w) rest anyFound g e).le).trans ?_)
      rw [wswap]
      refine (wsum_le fun r _ => ?_).trans_eq (psum_const (first L E i g e) _)
      refine (wsum_le fun w _ => (blind _ _ _ _ (ag w) (F.counts.2 _) _ _ _ _).trans_le
        (find_le _ _ _ _ ht (F.counts.2 _) A.start A.start _ _)).trans ?_
      have b (b : Bool) := apart (tab E g) (sure E g) L.host (rest := rest) hμ' hm b (F.counts.2 r.1.1) A.start r.1.2 r.2
      simp only [M_start F, mul_one] at b
      simp only [sub_self, M, mass_zero, ENNReal.ofReal_zero, add_zero, wsum_add, wsum_mul]
      exact add_le_add (mul_le_mul_right (add_le_add (b true) (b false)) _) (mul_le_mul_right (b true) _)
  rw [Finset.sum_empty, zero_add, add_zero, anyFound, val_pr] at this
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact this
theorem splits : Splits := by
  intro _ _ _ _ _ _ _ _ L E i A o c a k q d n F ι _ part others mine rest b hm ho
  have := F.lift Finset.univ (seen A i L.host mine rest (isFound b)) (fun j => seen A i L.host (part j) (others j) (isFound b)) 1 0 0
    fun E F g e => by
      simp only [at_seen F F.pointwise, add_zero, Pi.one_apply, one_mul, ← wsum_fin]
      exact wsum_le fun r _ => split _ _ _ _ hm ho b _ _ _ _
  simp only [add_zero, Pi.one_apply, one_mul, seen, isFound, val_pr] at this
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pr_nonneg _ _] at this
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => pr_nonneg _ _)).1 this
theorem measured_holds : Measured := by
  intro _ _ _ _ _ _ _ _ L E i A o c a k q d n F h hit P hp ag hm
  have g0 (b m) : 0 ≤ guesses L E i A hit none' c b m := pr_nonneg _ _
  have := close_real A.S (fun s => pr (E.law ((withHost L (cond s h L.host)).run A.shadow i)) P) (fun _ => pr_nonneg _ _)
    (mul_nonneg (Nat.cast_nonneg d) (g0 true d)) (mul_nonneg (Nat.cast_nonneg n) (g0 false n)) d fun K L' x y x' y' leaf _ s t ht => by
      have H (b : Bool) : Law.Pointwise o (Sum.elim a fun _ => true) k (cond b h L.host) := by cases b; exacts [F.pointwise, hp]
      have := F.lift3 (full A i (cond s h L.host) P) (full A i (cond (!s) h L.host) P) (taken A i hit none' c false n)
        (taken A i hit none' c true d) K (K * n) (L' * .ofReal (4 * (t + d)) * d) (x + y) (x' + y') fun E F g e => by
          have b (b : Bool) := taken_ge (i := i) F hit none' hm b g e
          rw [at_full F (H s), at_full F (H !s), ← psum_const (first L E i g e) (x + y), ← wsum_add, mul_assoc K, mul_assoc _ (d : ℝ≥0∞)]
          refine le_trans ?_ (add_le_add_left (add_le_add (add_le_add_right (mul_le_mul_right (b false) _) _)
            (mul_le_mul_right (b true) _)) _)
          rw [← psum_const (first L E i g e) (x' + y')]
          simp only [← wsum_mul, ← wsum_add]
          refine wsum_le fun r _ => ?_
          have := measured (tab E g) (sure E g) L.last leaf (cond · h L.host) ag (ind_le P) s (A.tree r.1.1) A.start A.start
            r.1.2 r.2 t ht (F.counts.2 _)
          simp only [Bool.cond_self, sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add, M_start F, mul_one] at this
          exact this.trans (le_of_eq (by simp only [cond]; ring))
      rw [val_full F (H s), val_full F (H !s), taken, taken, met, val_pr, val_pr] at this
      simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc] at this ⊢
      exact this
  rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (Nat.cast_nonneg d), ← mul_assoc] at this
  exact ⟨(abs_sub_comm _ _).trans_le this.1, this.2.2, this.2.1⟩

/-! ## The form with no host -/
theorem law_game {I X Y α : Type} (D : Pair I X Y) (b : Bool) (p : I → Textbook.Program X Y α) :
    Env.closed.law ((game D b α).run p ()) = D.ω.bind fun w => (fixed (D.F b w) (p (D.z w))).map (w, ·) := by
  have one (w : D.Ω) (u : Textbook.Program X Y α) : (lawWith Env.closed.answer (aside (game D b α).ν
      ((u.serve (game D b α).host w).bind fun r => (game D b α).last r.1 r.2)) ()).map Prod.fst = (fixed (D.F b w) u).map (w, ·) := by
    induction u with
    | ret x => exact (PMF.pure_map _ _).trans (PMF.pure_map (w, ·) x).symm
    | draw v f ih => exact (PMF.map_bind ..).trans ((congrArg v.bind (funext ih)).trans (PMF.map_bind ..).symm)
    | ask x f ih => exact ih _
  exact (PMF.pure_bind _ _).trans ((PMF.map_bind ..).trans (congrArg D.ω.bind (funext fun w => one w _)))
theorem published : Published := by
  intro I X Y α A q d n D P hA B find Fd p p₀
  have F : Fits (game D false α) .closed A (fun _ => true) (fun _ => true) (fun _ => true) 0 q d n :=
    ⟨hA, fun x w _ => ⟨.ret (D.F false w x), trivial, rfl⟩, tabled_still fun x => x.elim⟩
  have := (semiClassical _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ F (game D true α).host (fun w x => x ∈ D.S w) (fun r => P r.1 r.2)
    (fun x w _ => ⟨.ret (D.F true w x), trivial, rfl⟩) fun w x hx => congrArg (fun y => Prog.ret (y, w)) (D.agree w x hx)).2.2
  have u := unfound _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ F (fun w x => x ∈ D.S w) (fun r => P r.1 r.2)
  have e : find = Fd true + Fd false :=
    (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (add_nonneg (pr_nonneg _ _) (pr_nonneg _ _))).1
      ((val_pr _ _ _ _).symm.trans (val_any _ _))
  rw [show withHost (game D false α) (game D true α).host = game D true α from rfl, law_game, law_game] at this
  rw [law_game] at u
  change |p false - p true| ≤ √((4 * d + 1) * (Fd true + Fd false)) ∧ |√(p false) - √(p true)| ≤ √((4 * d + 1) * (Fd true + Fd false)) at this
  change p₀ - p false ≤ √(d * Fd true) ∧ p false - p₀ ≤ √((d + 1) * Fd true) + Fd false ∧
    √p₀ ≤ √(p false) + √(d * Fd true) ∧ √(p false) ≤ √(p₀ + Fd false) + √(d * Fd true) at u
  rw [← e] at this
  have f0 : 0 ≤ find := pr_nonneg _ _
  have hq : 0 ≤ Fd true := pr_nonneg _ _
  have hc : 0 ≤ Fd false := pr_nonneg _ _
  have h0 : 0 ≤ p₀ := pr_nonneg _ _
  have up : √((4 * d + 1) * find) ≤ 2 * √((d + 1) * find) := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith⟩
  have m : √(d * Fd true) ≤ √((d + 1) * Fd true) := Real.sqrt_le_sqrt (by nlinarith)
  have cs : √(d * Fd true) + √(Fd false) ≤ √((d + 1) * find) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e1 := Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity); have e2 := Real.sq_sqrt hq; have e3 := Real.sq_sqrt hc
    rw [Real.sqrt_mul (by positivity), e]
    set D' := √(d : ℝ); set U := √(Fd true); set W := √(Fd false)
    rw [← e1, ← e2, ← e3]; nlinarith [sq_nonneg (U - D' * W)]
  have sub : √(p₀ + Fd false) ≤ √p₀ + √(Fd false) := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt h0, Real.sq_sqrt hc, mul_nonneg (Real.sqrt_nonneg p₀) (Real.sqrt_nonneg (Fd false))]⟩
  exact ⟨(abs_sub_comm _ _).trans_le (this.1.trans up), (abs_sub_comm _ _).trans_le (this.2.trans up),
    abs_sub_le_iff.2 ⟨u.2.1, by linarith [u.1]⟩,
    abs_sub_le_iff.2 ⟨by linarith [u.2.2.2], by linarith [u.2.2.1, Real.sqrt_nonneg (Fd false)]⟩⟩
end Quantum.Puncture
