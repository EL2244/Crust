import Sylvanite.Proof.Math.Uc.QConjFrame
/-! The theorem on controlled renaming. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Function Privacy

section
variable {B ι : Type} [Fintype B] {a δ : ℝ≥0∞} {ψ : Vec B}

theorem ex_sum_univ {γ : Type} (μ : PMF γ) (f : B → γ → ℝ≥0∞) :
    (Ex μ fun c => ∑ i, f i c) = ∑ i, Ex μ (f i) := by
  simp only [Ex, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

theorem amp_point {f : ℝ≥0∞} {g : Vec B → ℝ≥0∞} (hg : Eff g) {φ χ : Vec B} {n : ℝ≥0∞}
    (h : Amp (a * rt n) f (g φ)) :
    rt f ≤ rt (g χ) + rt (a ^ 2 * n) + rt (nsq (φ - χ)) ∧
      rt (g χ) ≤ rt f + rt (a ^ 2 * n) + rt (nsq (φ - χ)) := by
  rw [rt_sq_mul]
  have h1 := hg.lip_sub φ χ
  have h2 := hg.lip_sub χ φ
  rw [← nsq_neg, neg_sub] at h2
  exact ⟨h.1.trans ((add_le_add_left h1 _).trans_eq (add_right_comm ..)),
    h2.trans (add_le_add_left h.2 _)⟩

theorem rt_sum_le₃ [Fintype ι] {f g e e' : ι → ℝ≥0∞}
    (h : ∀ i, rt (f i) ≤ rt (g i) + rt (e i) + rt (e' i)) :
    rt (∑ i, f i) ≤ rt (∑ i, g i) + rt (∑ i, e i) + rt (∑ i, e' i) :=
  (rt_sum_le _ (g := fun i => (rt (g i) + rt (e i)) ^ 2) fun i _ => by rw [rt_of_sq]; exact h i).trans
    (add_le_add_left (rt_sum_le _ fun i _ => (rt_of_sq _).le) _)

theorem rt_Ex_le₃ (p : PMF ι) {f g e e' : ι → ℝ≥0∞}
    (h : ∀ i, rt (f i) ≤ rt (g i) + rt (e i) + rt (e' i)) :
    rt (Ex p f) ≤ rt (Ex p g) + rt (Ex p e) + rt (Ex p e') :=
  (rt_Ex_le p (g := fun i => (rt (g i) + rt (e i)) ^ 2) fun i _ => by rw [rt_of_sq]; exact h i).trans
    (add_le_add_left (rt_Ex_le p fun i _ => (rt_of_sq _).le) _)

theorem amp_sum [Fintype ι] {f : ι → ℝ≥0∞} {g : ι → Vec B → ℝ≥0∞} (hg : ∀ i, Eff (g i))
    {φ χ : ι → Vec B} {n : ι → ℝ≥0∞} (h : ∀ i, Amp (a * rt (n i)) (f i) (g i (φ i)))
    (hn : ∑ i, n i ≤ nsq ψ) (hδ : rt (∑ i, nsq (φ i - χ i)) ≤ δ * rt (nsq ψ)) :
    Amp ((δ + a) * rt (nsq ψ)) (∑ i, f i) (∑ i, g i (χ i)) := by
  have e : rt (∑ i, a ^ 2 * n i) + rt (∑ i, nsq (φ i - χ i)) ≤ (δ + a) * rt (nsq ψ) := by
    rw [← Finset.mul_sum, rt_sq_mul, add_mul, add_comm]
    exact add_le_add hδ (mul_le_mul_right (rt_mono hn) _)
  exact ⟨(rt_sum_le₃ fun i => (amp_point (hg i) (h i)).1).trans (by rw [add_assoc]; gcongr),
    (rt_sum_le₃ fun i => (amp_point (hg i) (h i)).2).trans (by rw [add_assoc]; gcongr)⟩

theorem amp_ex (p : PMF ι) {f : ι → ℝ≥0∞} {g : ι → Vec B → ℝ≥0∞} (hg : ∀ i, Eff (g i))
    {φ : ι → Vec B} {χ : Vec B} (h : ∀ i, Amp (a * rt (nsq ψ)) (f i) (g i (φ i)))
    (hδ : rt (Ex p fun i => nsq (φ i - χ)) ≤ δ * rt (nsq ψ)) :
    Amp ((δ + a) * rt (nsq ψ)) (Ex p f) (Ex p fun i => g i χ) := by
  have e : rt (Ex p fun _ => a ^ 2 * nsq ψ) + rt (Ex p fun i => nsq (φ i - χ)) ≤
      (δ + a) * rt (nsq ψ) := by
    rw [ex_const, rt_sq_mul, add_mul, add_comm]
    exact add_le_add hδ le_rfl
  exact ⟨(rt_Ex_le₃ p fun i => (amp_point (hg i) (h i)).1).trans (by rw [add_assoc]; gcongr),
    (rt_Ex_le₃ p fun i => (amp_point (hg i) (h i)).2).trans (by rw [add_assoc]; gcongr)⟩

theorem amp_one {f : ℝ≥0∞} {g : Vec B → ℝ≥0∞} (hg : Eff g) {φ χ : Vec B} {n : ℝ≥0∞}
    (h : Amp (a * rt n) f (g φ)) (hn : n ≤ nsq ψ) (hδ : rt (nsq (φ - χ)) ≤ δ * rt (nsq ψ)) :
    Amp ((δ + a) * rt (nsq ψ)) f (g χ) := by
  simpa using amp_sum (ι := Unit) (f := fun _ => f) (fun _ => hg) (φ := fun _ => φ) (χ := fun _ => χ)
    (fun _ => h) (by simpa using hn) (by simpa using hδ)
end

namespace Ren
variable {K Q A Ref Key β α : Type} {RK : K → Type} [DecidableEq Ref] [DecidableEq K]
  [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Nonempty A] [DecidableEq Q] [Fintype A] {M : Reg K}
  {D : Finset Q} (X : Ren RK Q Ref Key) (hD : X.Closed D)

/-- The value of a program on the compressed outer oracle, from the table `L`, with final value `f`. -/
noncomputable def ev {γ} (c : P RK M A D γ) (f : γ → Log Q (fun _ => A) → Vec (B RK M A D) → ℝ≥0∞)
    (L : Log Q fun _ => A) : Vec (B RK M A D) → ℝ≥0∞ :=
  wp ((ofProg c).sim co L) fun o => f o.1 o.2

section
variable {γ γ' : Type} {f : γ → Log Q (fun _ => A) → Vec (B RK M A D) → ℝ≥0∞} {L} {ψ : Vec (B RK M A D)}

theorem ev_bind (c : P RK M A D γ') (k : γ' → P RK M A D γ) :
    ev (c >>= k) f L ψ = ev c (fun a L => ev (k a) f L) L ψ := by
  simp only [ev, ofProg, Comp.subst_bind, wp_sim_bind]
theorem ev_map (c : P RK M A D γ') (k : γ' → γ) : ev (k <$> c) f L ψ = ev c (fun a => f (k a)) L ψ := by
  rw [Comp.map_def, ev_bind]; rfl
theorem ev_perform [Fintype γ] (T : γ → Lin (Bas RK M)) (h) :
    ev (perform (M := M.withDb RK D) T h) f L ψ = ∑ i, f i L (inn (T i) ψ) :=
  (Fintype.equivFin γ).symm.sum_comp fun i => f i L (inn (T i) ψ)
theorem ev_query (q) {f : Unit → _} : ev (ask (.inl (.query q))) f L ψ = f () L (cquery L q ψ) :=
  wp_co_query q fun o => f o.1 o.2
theorem ev_read (q) {f : A → _} :
    ev (ask (.inr q)) f L ψ = wp (cread q L) (fun o => f o.1 o.2) ψ := by
  simp only [ev, ask, ofProg, Comp.subst_ask, Comp.sim_ask]; rfl
theorem ev_eff (c : P RK M A D γ) (h : ∀ a L, Eff (f a L)) : Eff (ev c f L) :=
  .wp (.sim co_sub _ _) fun _ => h _ _

open Classical in
/-- The possible outcomes of a measurement. -/
noncomputable abbrev outs (M : Reg K) (g : Part RK → γ) (L : Log K RK) : Finset γ :=
  Finset.univ.image fun db : Db RK M => g (view L db)

theorem ev_meas (g : Part RK → γ) (LK) : ev (COp.meas g LK).run f L ψ =
    ∑ i : outs M g LK,
      f i L (inn (proj fun b => g (view LK b.2) = i.1) ψ) := by
  rw [COp.run, ev_map, ev_perform]
end

/-- The value of the rest of a game. -/
noncomputable def W (b : Bool) (g : α → ℝ≥0∞) (c : Comp (RenQ β RK M A Ref D) (RenR Key) α)
    (s : Log K RK × Fixed Ref Key) :=
  ev (c.simE (X.step hD b) s) fun o _ => out (fun o : Option _ => o.elim 0 fun a => g a.1) o

variable {g : α → ℝ≥0∞}

theorem W_eff (hg : ∀ a, g a ≤ 1) (b) (c : Comp (RenQ β RK M A Ref D) (RenR Key) α) (s L) :
    Eff (X.W hD b g c s L) :=
  ev_eff _ fun o _ => Eff.out (fun o => by cases o <;> simp [hg]) o

theorem W_query (b) (x) (k : RenR Key x → Comp (RenQ β RK M A Ref D) (RenR Key) α) (s L ψ) :
    X.W hD b g (.query x k) s L ψ = ev (X.step hD b x s)
      (fun o L φ => o.elim 0 fun o => X.W hD b g (k o.1) o.2 L φ) L ψ := by
  refine (ev_bind ..).trans (congrArg (ev _ · L ψ) ?_)
  funext o L φ
  cases o
  · simp [ev, ofProg, out]
  · rfl

section
variable {X hD} {b : Bool} {L : Log K RK} {F : Fixed Ref Key} {LQ : Log Q fun _ => A}
  {ψ : Vec (B RK M A D)}

theorem W_act (I) (k : Fin I.n → Comp (RenQ β RK M A Ref D) (RenR Key) α) : X.W hD b g (.query (.act I) k) (L, F) LQ ψ =
    ∑ j, X.W hD b g (k j) (L, F) LQ (inn (onW (I.K j)) ψ) :=
  (W_query ..).trans ((ev_map ..).trans (ev_perform ..))

theorem W_meas (f) (k : β → Comp (RenQ β RK M A Ref D) (RenR Key) α) : X.W hD b g (.query (.meas f) k) (L, F) LQ ψ =
    ∑ i : outs M f L,
      X.W hD b g (k i) (L, F) LQ (inn (proj fun b => f (view L b.2) = i.1) ψ) :=
  (W_query ..).trans ((ev_map ..).trans (ev_meas ..))

theorem W_fix_old {r k'} (h : F.lookup r = some k') (k : Option Key → Comp (RenQ β RK M A Ref D) (RenR Key) α) :
    X.W hD b g (.query (.fix r) k) (L, F) LQ ψ = X.W hD b g (k k') (L, F) LQ ψ := by
  rw [W_query]; simp only [step, h]; rfl

theorem W_fix_new {r} (h : F.lookup r = none) (k : Option Key → Comp (RenQ β RK M A Ref D) (RenR Key) α) :
    X.W hD b g (.query (.fix r) k) (L, F) LQ ψ =
    ∑ i : outs M (X.ka · r) L,
      X.W hD b g (k i) (L, (r, i.1) :: F) LQ (inn (proj fun b => X.ka (view L b.2) r = i.1) ψ) := by
  rw [W_query]; simp only [step, h]; exact (ev_map ..).trans (ev_meas ..)

theorem W_outer_none {q} (h : F.lookup (X.col q) = none) (k : A → Comp (RenQ β RK M A Ref D) (RenR Key) α) :
    X.W hD b g (.query (.outer q) k) (L, F) LQ ψ =
      X.W hD b g (k (Classical.arbitrary A)) (L, F) LQ ψ := by
  rw [W_query]; simp only [step, h]; rfl

theorem W_outer {q k'} (h : F.lookup (X.col q) = some k') (k : A → Comp (RenQ β RK M A Ref D) (RenR Key) α) :
    X.W hD b g (.query (.outer q) k) (L, F) LQ ψ =
      wp (cread (M := M.withDb RK D) (if b then X.turn (fun _ => k') q else q) LQ)
        (fun o => X.W hD b g (k o.1) (L, F) o.2) ψ := by
  rw [W_query]; simp only [step, h]; exact (ev_map ..).trans (ev_read ..)

theorem W_inner_old {c r} (h : L.get c = some r) (k : RK c → Comp (RenQ β RK M A Ref D) (RenR Key) α) :
    X.W hD b g (.query (.inner c) k) (L, F) LQ ψ = X.W hD b g (k r) (L, F) LQ ψ := by
  rw [W_query]; simp only [step, AP.compile, h]; rfl

theorem W_inner_in (x : M.D) (h : L.get x.1 = none) (k : RK x.1 → Comp (RenQ β RK M A Ref D) (RenR Key) α) :
    X.W hD b g (.query (.inner x.1) k) (L, F) LQ ψ =
      ∑ r, X.W hD b g (k r) (⟨x.1, r⟩ :: L, F) LQ (inn (take x r ∘ₗ swap x) ψ) := by
  rw [W_query]; simp only [step, AP.compile, h, dif_pos x.2, CProg.run, Comp.subst_map]
  refine (ev_map ..).trans ((ev_map ..).trans ((ev_bind ..).trans ((ev_perform ..).trans ?_)))
  rw [Fintype.sum_option]; exact zero_add _

theorem W_inner_out {c} (hc : c ∉ M.D) (h : L.get c = none) (k : RK c → Comp (RenQ β RK M A Ref D) (RenR Key) α) :
    X.W hD b g (.query (.inner c) k) (L, F) LQ ψ =
      Ex (unif RK c) fun r => X.W hD b g (k r) (⟨c, r⟩ :: L, F) LQ ψ := by
  rw [W_query]; simp only [step, AP.compile, h, dif_neg hc]; rfl

theorem ev_unit {f : Unit → _} (T : Lin (Bas RK M)) (h) :
    ev (perform (M := M.withDb RK D) (fun _ : Unit => T) h) f LQ ψ = f () LQ (inn T ψ) :=
  (ev_perform ..).trans (Fintype.sum_unique _)

theorem W_ctrl {μ : Mixed RK M (fun _ => A) D} (h : ∀ w, μ.rgt w = none) (k : Unit → Comp (RenQ β RK M A Ref D) (RenR Key) α) :
    X.W hD b g (.query (.query μ) k) (L, F) LQ ψ = X.W hD b g (k ()) (L, F) LQ
      (inn (swapAt L μ.any) (inn (ctrl L μ.any) (inn (swapAt L μ.any) ψ))) := by
  rw [W_query]; simp only [step, if_pos h]
  exact (ev_map ..).trans ((ev_bind ..).trans ((ev_unit ..).trans ((ev_bind ..).trans
    ((ev_unit ..).trans (ev_unit ..)))))

theorem W_oracle {μ : Mixed RK M (fun _ => A) D} (h : ¬ ∀ w, μ.rgt w = none) (k : Unit → Comp (RenQ β RK M A Ref D) (RenR Key) α) :
    X.W hD b g (.query (.query μ) k) (L, F) LQ ψ = X.W hD b g (k ()) (L, F) LQ
      (inn (swapAt L μ.any) (cquery LQ (if b then X.turned hD μ L F else μ.mid L)
        (inn (swapAt L μ.any) ψ))) := by
  rw [W_query]; simp only [step, if_neg h]
  exact (ev_map ..).trans ((ev_bind ..).trans ((ev_unit ..).trans ((ev_bind ..).trans
    ((ev_query ..).trans (ev_unit ..)))))
end

/-- The outer tables hold entries of fixed columns only, and correspond. -/
structure Rel (F : Fixed Ref Key) (LA LB : Log Q fun _ => A) : Prop where
  logs : ∀ v, X.Logs (X.force F v) LA LB
  fixed : ∀ q, LA.get q ≠ none → F.lookup (X.col q) ≠ none

variable {X} {F : Fixed Ref Key} {LA LB : Log Q fun _ => A}

theorem turn_fixed {q k} (h : F.lookup (X.col q) = some k) (v) :
    X.turn (X.force F v) q = X.turn (fun _ => k) q := by simp [turn, force, h]

theorem Rel.cons (h : X.Rel F LA LB) {q k} (hq : F.lookup (X.col q) = some k) (a : A) :
    X.Rel F (⟨q, a⟩ :: LA) (⟨X.turn (fun _ => k) q, a⟩ :: LB) := by
  refine ⟨fun v q' => ?_, fun q' n => ?_⟩
  · rw [← turn_fixed hq v]
    by_cases e : q' = q
    · subst e; simp
    · rw [Log.get_cons_ne e, Log.get_cons_ne fun n => e (by
        rw [← X.turn_turn _ q', n, turn_turn])]
      exact h.logs v q'
  · by_cases e : q' = q
    · simp [e, hq]
    · exact h.fixed q' (by rwa [Log.get_cons_ne e] at n)

theorem lookup_ne {a r : Ref} (h : a ≠ r) {k} : ((r, k) :: F).lookup a = F.lookup a := by
  rw [List.lookup_cons]; split <;> simp_all

theorem Rel.fix (h : X.Rel F LA LB) {r} (hr : F.lookup r = none) (k) : X.Rel ((r, k) :: F) LA LB := by
  refine ⟨fun v q => ?_, fun q n => ?_⟩
  · by_cases e : X.col q = r
    · have n : ∀ q', X.col q' = r → LA.get q' = none := fun q' e' => by_contra fun n =>
        h.fixed q' n (e' ▸ hr)
      rw [n q e, ← X.turn_turn (X.force F v) (X.turn _ q), h.logs]
      exact n _ (by simp [col_turn, e])
    · rw [← h.logs v q]
      rw [turn, turn, force, force, lookup_ne (F := F) e]
  · by_cases e : X.col q = r
    · simp [e]
    · simpa [List.lookup_cons, beq_false_of_ne e] using h.fixed q n

theorem pr_moves (h : X.Rel F LA LB) {t} {b : B RK M A D} (hb : size (fun _ => True) LA b.2 ≤ t)
    {c e} (v : Part RK) (he : ∀ r, Pr (unif RK c)
      (fun u => X.ka (update v c (some u)) r ≠ X.ka (update v c none) r) ≤ e) :
    Pr (unif RK c) (fun u =>
      X.Moves (X.force F (update v c (some u))) (X.force F (update v c none)) b.2) ≤ t * e := by
  classical
  set S := Finset.univ.filter fun x : D => True ∧ LA.get x = none ∧ b.2 x ≠ none
  refine (Pr_mono _ (F := fun u => ∃ x : S,
    X.ka (update v c (some u)) (X.col x.1) ≠ X.ka (update v c none) (X.col x.1)) ?_).trans
    ((Pr_exists_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => he _).trans ?_))
  · rintro u - ⟨x, h1, h2⟩
    have : F.lookup (X.col x) = none := by
      cases e : F.lookup (X.col x) with
      | none => rfl
      | some k => simp [force, e] at h2
    refine ⟨⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, trivial,
      by_contra fun n => h.fixed _ n this, h1⟩⟩, by simpa [force, this] using h2⟩
  · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]; gcongr
    refine le_trans (le_trans (Finset.card_le_card fun x hx => ?_) (Nat.le_add_left _ _)) hb
    simpa [S] using hx

theorem nsq_fr_sub (κ κ' : Db RK M → Ref → Option Key) (ψ : Vec (B RK M A D)) :
    nsq (X.fr hD κ' ψ - X.fr hD κ ψ) ≤
      4 * wsq (fun b => by classical exact if X.Moves (κ' b.1.2) (κ b.1.2) b.2 then 1 else 0) ψ := by
  classical
  have hw : ∀ κ₀ : Db RK M → Ref → Option Key,
      wsq (fun b => if X.Moves (κ' b.1.2) (κ b.1.2) b.2 then 1 else 0) (X.fr hD κ₀ ψ) =
      wsq (fun b => if X.Moves (κ' b.1.2) (κ b.1.2) b.2 then 1 else 0) ψ := fun κ₀ => by
    rw [wsq, wsq, ← Equiv.sum_comp
      (Equiv.prodCongrRight fun w : Bas RK M => X.perm (A := A) hD (κ₀ w.2))
      fun b => _ * ‖ψ b‖ₑ ^ 2]
    exact Finset.sum_congr rfl fun b _ => by simp [moves_perm, fr_apply, Equiv.prodCongrRight]
  rw [show (4 : ℝ≥0∞) = 2 + 2 by norm_num, add_mul]
  nth_rw 1 [← hw κ']
  rw [← hw κ, wsq, wsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs with e
  · simpa using enorm_sub_sq_le _ _
  · simp [fr_apply, X.perm_eq hD e]

variable (X) {rel : K → Prop} {e : ℝ≥0∞}

theorem calm (he : ∀ r, Insens rel e (X.ka · r)) {c} [Decidable (rel c)] (v r) : Pr (unif RK c)
    (fun u => X.ka (update v c (some u)) r ≠ X.ka (update v c none) r) ≤ if rel c then e else 0 := by
  split_ifs with h
  · exact (he r).rel v c h
  · exact (pr_eq_zero fun u _ n => n ((he r).off v c u h)).le

theorem still (h : X.Rel F LA LB) {t ψ} (hψ : Supp (M := M.withDb RK D) (fun _ => True) t LA ψ)
    {L : Log K RK} {x : M.D} (hx : L.get x.1 = none) {e} (he : ∀ v r, Pr (unif RK x.1)
      (fun u => X.ka (update v x.1 (some u)) r ≠ X.ka (update v x.1 none) r) ≤ e) :
    X.Still (X.keys L F) x (t * e) ψ := fun b hb db => by
  simp only [keys, view_update x hx]
  exact pr_moves h (hψ b hb) _ (he _)

section
variable {t t' : ℕ} {ψ : Vec (B RK M A D)} {L : Log K RK} (hR : X.Rel F LA LB)
  (hψ : Supp (M := M.withDb RK D) (fun _ => True) t LA ψ)
include hR hψ

theorem err_in (x : M.D) (e' : L.get x.1 = none) (hc : ∀ v r, Pr (unif RK x.1)
      (fun u => X.ka (update v x.1 (some u)) r ≠ X.ka (update v x.1 none) r) ≤ e) :
    rt (∑ r, nsq (X.fr hD (X.keys (⟨x.1, r⟩ :: L) F) (inn (take x r ∘ₗ swap x) ψ) -
      inn (take x r ∘ₗ swap x) (X.fr hD (X.keys L F) ψ))) ≤ 4 * rt (2 * (t * e)) * rt (nsq ψ) := by
  have hi : ∀ r (φ : Vec (B RK M A D)), inn (take x r ∘ₗ swap x) φ =
      inn (take x r) (inn (swap x) φ) := fun r φ => funext fun b => by
    simp only [inn_apply]; rfl
  have hk : ∀ r, X.keys (⟨x.1, r⟩ :: L) F = fun db : Db RK M => X.keys L F (update db x (some r)) :=
    fun r => funext fun db => by rw [keys, keys, view_cons, view_update x e']
  simp only [hi, hk, fr_take, ← map_sub]
  rw [← rt_32]
  exact rt_mono ((sum_nsq_inn _ (sum_nsq_take _) _).trans (X.comm_swap' hD _ (X.still hR hψ e' hc)))

theorem err_out {c} (hx : c ∉ M.D) (e' : L.get c = none) (hc : ∀ v r, Pr (unif RK c)
      (fun u => X.ka (update v c (some u)) r ≠ X.ka (update v c none) r) ≤ e) :
    rt (Ex (unif RK c) fun r => nsq (X.fr hD (X.keys (⟨c, r⟩ :: L) F) ψ - X.fr hD (X.keys L F) ψ)) ≤
      4 * rt (2 * (t * e)) * rt (nsq ψ) := by
  classical
  rw [← rt_32]
  refine rt_mono ((ex_mono _ fun r _ => nsq_fr_sub hD _ _ ψ).trans ?_)
  rw [ex_const_mul, mul_assoc]
  gcongr; · norm_num
  simp only [wsq, nsq, Finset.mul_sum, ex_sum_univ, ex_mul_const]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : ψ b = 0
  · simp [hb]
  gcongr
  have hv : view L b.1.2 = update (view L b.1.2) c none := by
    rw [eq_comm, update_eq_self_iff]; simp [view, e', hx]
  rw [← pr_eq_ex]
  simp only [keys, view_cons]
  nth_rw 2 [hv]
  exact pr_moves hR (hψ b hb) _ (hc _)

theorem err_query {q : Query RK M} {U U' : Lin (B RK M A D)}
    (hs : Supp (M := M.withDb RK D) (fun _ => True) t' LA (U (inn (swapAt L q) ψ)))
    (hU : ∀ φ, nsq (U φ) ≤ nsq φ) (hU' : ∀ φ, nsq (U' φ) ≤ nsq φ)
    (hc : ∀ φ, X.fr hD (X.keys L F) (U φ) = U' (X.fr hD (X.keys L F) φ))
    (he : ∀ w x, target L q w = some x → ∀ v r, Pr (unif RK x.1)
      (fun u => X.ka (update v x.1 (some u)) r ≠ X.ka (update v x.1 none) r) ≤ e) :
    rt (nsq (X.fr hD (X.keys L F) (inn (swapAt L q) (U (inn (swapAt L q) ψ))) -
      inn (swapAt L q) (U' (inn (swapAt L q) (X.fr hD (X.keys L F) ψ))))) ≤
      (4 * rt (2 * (t * e)) + 4 * rt (2 * (t' * e))) * rt (nsq ψ) := by
  have st : ∀ {t φ}, Supp (M := M.withDb RK D) (fun _ => True) t LA φ →
      rt (nsq (X.fr hD (X.keys L F) (inn (swapAt L q) φ) -
        inn (swapAt L q) (X.fr hD (X.keys L F) φ))) ≤ 4 * rt (2 * (t * e)) * rt (nsq φ) := fun hφ => by
    rw [← rt_32]
    exact rt_mono (X.comm_swapAt' hD _ fun w x hx =>
      X.still hR hφ (target_eq_some.1 hx).2 (he w x hx))
  have ns : ∀ φ : Vec (B RK M A D), nsq (inn (swapAt L q) φ) ≤ nsq φ :=
    nsq_inn_le fun φ => (nsq_swapAt φ).le
  rw [← sub_add_sub_cancel _ (inn (swapAt L q) (X.fr hD (X.keys L F) (U (inn (swapAt L q) ψ))))]
  refine (rt_nsq_add _ _).trans ?_
  rw [add_mul, add_comm]
  refine add_le_add ?_ ((st hs).trans (mul_le_mul_right (rt_mono ((hU _).trans (ns _))) _))
  rw [hc, ← map_sub, ← map_sub]
  exact (rt_mono ((ns _).trans (hU' _))).trans (st hψ)
end

theorem small {t T : ℕ} (ht : t ≤ T) (p : Prop) [Decidable p] :
    4 * rt (2 * (t * if p then e else 0)) + 4 * rt (2 * (T * if p then e else 0)) ≤
      (if p then 1 else 0 : ℕ) * (8 * rt (2 * (T * e))) := by
  split_ifs
  · rw [Nat.cast_one, one_mul, show (8 : ℝ≥0∞) = 4 + 4 by norm_num, add_mul]
    gcongr; exact rt_mono (by gcongr)
  · simp

theorem zero {ι : Type} [Fintype ι] {φ χ : ι → Vec (B RK M A D)} (δ : ℝ≥0∞) (h : ∀ i, φ i = χ i) :
    rt (∑ i, nsq (φ i - χ i)) ≤ δ := by simp [h, nsq]

/-- The claim for a game with the given costs. -/
def Holds (e : ℝ≥0∞) (g : α → ℝ≥0∞) (T : ℕ) (c : Comp (RenQ β RK M A Ref D) (RenR Key) α)
    (n m : ℕ) : Prop :=
  ∀ ⦃t⦄, t + m ≤ T → ∀ ⦃L F LA LB ψ⦄, X.Rel F LA LB →
    Supp (M := M.withDb RK D) (fun _ => True) t LA ψ →
    Amp (n * (8 * rt (2 * (T * e))) * rt (nsq ψ)) (X.W hD false g c (L, F) LA ψ)
      (X.W hD true g c (L, F) LB (X.fr hD (X.keys L F) ψ))

section
variable (he : ∀ r, Insens rel e (X.ka · r)) (hg : ∀ a, g a ≤ 1) {T n m : ℕ}
include he hg

theorem holds_act (I) {k : RenR Key (.act I : RenQ β RK M A Ref D) → _}
    (ih : ∀ r, X.Holds hD e g T (k r) n m) : X.Holds hD e g T (.query (.act I) k)
      (RenQ.wK rel (.act I : RenQ β RK M A Ref D) + n)
      (RenQ.wQ (.act I : RenQ β RK M A Ref D) + m) := by
  classical
  intro t ht L F LA LB ψ hR hψ
  have ht₀ : t + m ≤ T := by omega
  have htT : t ≤ T := by omega
  have eff := fun r s L => X.W_eff hD hg true (k r) s L
  rw [Nat.cast_add, add_mul]
  rw [W_act, W_act]
  exact amp_sum (fun j => eff j _ _) (fun j => ih j ht₀ hR (hψ.onW _))
    (sum_nsq_inn _ (fun φ => (nsq_onW I φ).le) ψ) (zero _ fun j => X.fr_onW hD ..)

theorem holds_meas (f) {k : RenR Key (.meas f : RenQ β RK M A Ref D) → _}
    (ih : ∀ r, X.Holds hD e g T (k r) n m) : X.Holds hD e g T (.query (.meas f) k)
      (RenQ.wK rel (.meas f : RenQ β RK M A Ref D) + n)
      (RenQ.wQ (.meas f : RenQ β RK M A Ref D) + m) := by
  classical
  intro t ht L F LA LB ψ hR hψ
  have ht₀ : t + m ≤ T := by omega
  have htT : t ≤ T := by omega
  have eff := fun r s L => X.W_eff hD hg true (k r) s L
  rw [Nat.cast_add, add_mul]
  rw [W_meas, W_meas]
  exact amp_sum (fun j => eff _ _ _) (fun j => ih _ ht₀ hR (hψ.onW _))
    (sum_nsq_inn _ (fun φ => (nsq_meas f L φ).le) ψ) (zero _ fun j => X.fr_proj hD (fun _ _ => rfl) _)

theorem holds_fix (r) {k : RenR Key (.fix r : RenQ β RK M A Ref D) → _}
    (ih : ∀ r, X.Holds hD e g T (k r) n m) : X.Holds hD e g T (.query (.fix r) k)
      (RenQ.wK rel (.fix r : RenQ β RK M A Ref D) + n)
      (RenQ.wQ (.fix r : RenQ β RK M A Ref D) + m) := by
  classical
  intro t ht L F LA LB ψ hR hψ
  have ht₀ : t + m ≤ T := by omega
  have htT : t ≤ T := by omega
  have eff := fun r s L => X.W_eff hD hg true (k r) s L
  rw [Nat.cast_add, add_mul]
  cases e' : F.lookup r with
  | some k' =>
    rw [W_fix_old e', W_fix_old e']
    exact (ih _ ht₀ hR hψ).mono (by gcongr; exact le_add_self)
  | none =>
    rw [W_fix_new e', W_fix_new e']
    refine amp_sum (fun j => eff _ _ _)
      (fun j => ih _ ht₀ (hR.fix e' _) (hψ.onW _))
      (sum_nsq_inn _ (fun φ => (nsq_meas (X.ka · r) L φ).le) ψ)
      (zero _ fun j => X.fr_proj hD (fun b hb => funext fun r' => ?_) _)
    by_cases e'' : r' = r
    · simp [keys, force, e'', e', hb]
    · rw [keys, keys, force, force, lookup_ne (F := F) e'']

theorem holds_outer (q) {k : RenR Key (.outer q : RenQ β RK M A Ref D) → _}
    (ih : ∀ r, X.Holds hD e g T (k r) n m) : X.Holds hD e g T (.query (.outer q) k)
      (RenQ.wK rel (.outer q : RenQ β RK M A Ref D) + n)
      (RenQ.wQ (.outer q : RenQ β RK M A Ref D) + m) := by
  classical
  intro t ht L F LA LB ψ hR hψ
  have ht₀ : t + m ≤ T := by omega
  have htT : t ≤ T := by omega
  have eff := fun r s L => X.W_eff hD hg true (k r) s L
  rw [Nat.cast_add, add_mul]
  cases e' : F.lookup (X.col q) with
  | none =>
    rw [W_outer_none e', W_outer_none e']
    exact (ih _ ht₀ hR hψ).mono (by gcongr; exact le_add_self)
  | some k' =>
    rw [W_outer e', W_outer e', if_pos rfl, if_neg Bool.false_ne_true]
    have hl : LB.get (X.turn (fun _ => k') q) = LA.get q := by
      rw [← turn_fixed e' fun _ => none, hR.logs]
    have hm : t + 1 + m ≤ T := by simp only [RenQ.wQ] at ht; omega
    cases e₂ : LA.get q with
    | some a =>
      rw [cread_of_some e₂, cread_of_some (hl.trans e₂)]
      exact (ih _ ht₀ hR hψ).mono (by gcongr; exact le_add_self)
    | none =>
      by_cases hq : q ∈ D
      · rw [wp_cread_in (M := M.withDb RK D) ⟨q, hq⟩ e₂,
          wp_cread_in (M := M.withDb RK D) ⟨_, hD.turn _ hq⟩ (hl.trans e₂)]
        exact amp_sum (fun j => eff _ _ _) (fun a => ih a hm (hR.cons e' a)
          (by simpa using (hψ.read ⟨q, hq⟩ a).cons q a))
          ((sum_nsq_take (M := M.withDb RK D) ⟨q, hq⟩ _).trans_eq (nsq_swap _ ψ))
          (zero _ fun a => X.fr_read hD (κ := X.keys L F) (x := ⟨q, hq⟩)
          (y := ⟨_, hD.turn (fun _ => k') hq⟩)
            (fun db => Subtype.ext (turn_fixed e' _)) a ψ)
      · rw [wp_cread_out (M := M.withDb RK D) hq e₂, wp_cread_out (M := M.withDb RK D)
          (fun n => hq (by simpa [turn_turn] using hD.turn (fun _ => k') n)) (hl.trans e₂)]
        exact amp_ex _ (fun j => eff _ _ _) (fun a => ih a hm (hR.cons e' a)
          (by simpa using hψ.cons q a)) (by simp [nsq, ex_const])

theorem holds_inner (c) {k : RenR Key (.inner c : RenQ β RK M A Ref D) → _}
    (ih : ∀ r, X.Holds hD e g T (k r) n m) : X.Holds hD e g T (.query (.inner c) k)
      (RenQ.wK rel (.inner c : RenQ β RK M A Ref D) + n)
      (RenQ.wQ (.inner c : RenQ β RK M A Ref D) + m) := by
  classical
  intro t ht L F LA LB ψ hR hψ
  have ht₀ : t + m ≤ T := by omega
  have htT : t ≤ T := by omega
  have eff := fun r s L => X.W_eff hD hg true (k r) s L
  rw [Nat.cast_add, add_mul]
  have hc := fun v r => X.calm he (c := c) v r
  have hs := le_self_add.trans (small (e := e) htT (rel c))
  rw [show RenQ.wK rel (.inner c : RenQ β RK M A Ref D) = if rel c then 1 else 0 by simp [RenQ.wK]]
  cases e' : L.get c with
  | some r =>
    rw [W_inner_old e', W_inner_old e']
    exact (ih _ ht₀ hR hψ).mono (by gcongr; exact le_add_self)
  | none =>
    by_cases hx : c ∈ M.D
    · rw [W_inner_in ⟨c, hx⟩ e', W_inner_in ⟨c, hx⟩ e']
      refine amp_sum (fun j => eff _ _ _) (fun r => ih r ht₀ hR (hψ.onW _))
        (sum_nsq_inn (fun r => take ⟨c, hx⟩ r ∘ₗ swap ⟨c, hx⟩)
          (fun φ => (sum_nsq_take ⟨c, hx⟩ (swap ⟨c, hx⟩ φ)).trans_eq (nsq_swap _ φ)) ψ)
        ((X.err_in hD hR hψ ⟨c, hx⟩ e' hc).trans ?_)
      exact mul_le_mul' hs le_rfl
    · rw [W_inner_out hx e', W_inner_out hx e']
      refine amp_ex _ (fun j => eff _ _ _) (fun r => ih r ht₀ hR hψ)
        ((X.err_out hD hR hψ hx e' hc).trans ?_)
      exact mul_le_mul' hs le_rfl

theorem holds_query (μ) {k : RenR Key (.query μ : RenQ β RK M A Ref D) → _}
    (ih : ∀ r, X.Holds hD e g T (k r) n m) : X.Holds hD e g T (.query (.query μ) k)
      (RenQ.wK rel (.query μ : RenQ β RK M A Ref D) + n)
      (RenQ.wQ (.query μ : RenQ β RK M A Ref D) + m) := by
  classical
  intro t ht L F LA LB ψ hR hψ
  have ht₀ : t + m ≤ T := by omega
  have htT : t ≤ T := by omega
  have eff := fun r s L => X.W_eff hD hg true (k r) s L
  rw [Nat.cast_add, add_mul]
  set p := ∃ H w c, (μ.q H).at' w = some c ∧ rel c
  have hp : ∀ w x, target L μ.any w = some x → (if rel x.1 then e else 0) ≤ if p then e else 0 :=
    fun w x hx => by
      split_ifs with h1 h2
      exacts [le_rfl, (h2 ⟨_, w, _, (target_eq_some.1 hx).1, h1⟩).elim, zero_le, le_rfl]
  have ns : ∀ φ : Vec (B RK M A D), nsq (inn (swapAt L μ.any) φ) ≤ nsq φ :=
    nsq_inn_le fun φ => (nsq_swapAt φ).le
  have fin : ∀ (U U' : Lin (B RK M A D)) t', t' + m ≤ T → (∀ φ, nsq (U φ) ≤ nsq φ) →
      (∀ φ, nsq (U' φ) ≤ nsq φ) → (∀ φ, X.fr hD (X.keys L F) (U φ) = U' (X.fr hD (X.keys L F) φ)) →
      Supp (M := M.withDb RK D) (fun _ => True) t' LA (U (inn (swapAt L μ.any) ψ)) →
      Amp (((if p then 1 else 0 : ℕ) * (8 * rt (2 * (T * e))) + n * (8 * rt (2 * (T * e)))) * rt (nsq ψ))
        (X.W hD false g (k ()) (L, F) LA (inn (swapAt L μ.any) (U (inn (swapAt L μ.any) ψ))))
        (X.W hD true g (k ()) (L, F) LB (inn (swapAt L μ.any) (U' (inn (swapAt L μ.any)
          (X.fr hD (X.keys L F) ψ))))) := fun U U' t' ht' hU hU' hc hs => by
    refine amp_one (eff _ _ _) (ih () ht' hR (hs.onW _))
      ((ns _).trans ((hU _).trans (ns _))) ((X.err_query hD hR hψ hs hU hU' hc
        fun w x hx v r => (X.calm he v r).trans (hp w x hx)).trans ?_)
    refine mul_le_mul_left (le_trans ?_ (small htT p)) _
    gcongr
    exact rt_mono (by gcongr; omega)
  by_cases hr : ∀ w, μ.rgt w = none
  · rw [W_ctrl hr, W_ctrl hr]
    have nc : ∀ φ : Vec (B RK M A D), nsq (inn (ctrl L μ.any) φ) ≤ nsq φ :=
      nsq_inn_le fun φ => (nsq_ctrl φ).le
    exact fin _ _ t (by omega) nc nc (X.fr_ctrl hD _ _ _) ((hψ.onW _).onW _)
  · rw [W_oracle hr, W_oracle hr, if_pos rfl, if_neg Bool.false_ne_true]
    exact fin _ _ (t + 1) (by simp only [RenQ.wQ, if_neg hr] at ht; omega)
      (fun φ => (nsq_cquery φ).le) (fun φ => (nsq_cquery φ).le) (X.fr_cquery hD μ hR.logs)
      ((hψ.onW _).cquery _)

theorem holds (c : Comp (RenQ β RK M A Ref D) (RenR Key) α) (hK : c.Cost (RenQ.wK rel) n)
    (hQ : c.Cost RenQ.wQ m) : X.Holds hD e g T c n m := by
  induction c generalizing n m with
  | pure a =>
    intro t _ L F LA LB ψ _ _
    have : X.W hD false g (.pure a : Comp (RenQ β RK M A Ref D) _ α) (L, F) LA ψ =
        X.W hD true g (.pure a : Comp (RenQ β RK M A Ref D) _ α) (L, F) LB (X.fr hD (X.keys L F) ψ) := by
      show g a * _ = g a * _
      rw [nsq_fr]
    rw [this]; exact ⟨le_self_add, le_self_add⟩
  | sample p k ih =>
    intro t ht L F LA LB ψ hR hψ
    have := fun b => ih b (cost_of_sample hK b) (cost_of_sample hQ b) ht (L := L) hR hψ
    exact ⟨rt_Ex_le_add p fun b _ => (this b).1, rt_Ex_le_add p fun b _ => (this b).2⟩
  | query x k ih =>
    obtain ⟨n, rfl, hK'⟩ := cost_of_query hK
    obtain ⟨m, rfl, hQ'⟩ := cost_of_query hQ
    have ih := fun r => ih r (hK' r) (hQ' r)
    cases x
    exacts [X.holds_act hD he hg _ ih, X.holds_query hD he hg _ ih, X.holds_inner hD he hg _ ih,
      X.holds_meas hD he hg _ ih, X.holds_fix hD he hg _ ih, X.holds_outer hD he hg _ ih]
end

theorem fr_emb (κ) (φ : Vec (Bas RK M)) :
    X.fr (A := A) hD κ (emb (M := M.withDb RK D) φ) = emb (M := M.withDb RK D) φ := funext fun b => by
  rw [fr_apply]
  by_cases h : b.2 = fun _ => none
  · exact congrArg _ (Prod.ext rfl (by rw [h]; rfl))
  · exact (if_neg fun n => h ((X.perm hD _).injective n)).trans (if_neg h).symm

theorem wp_kstep_eq {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {M : Reg Q} (c : Prog R M Q R α) (g : α → ℝ≥0∞) (L) (φ : Vec M.W) :
    wp (c.sim (kstep Comp.ask (ro (unif R))) L) (out fun o => g o.1) φ =
      cval (ofProg c) g L (emb φ) := by
  have ket : ∀ κ : Ket M.W, wp (c.sim (kstep Comp.ask (ro (unif R))) L) (out fun o => g o.1) κ.1 =
      cval (ofProg c) g L (emb κ.1) := fun κ => by
    rw [← (rep_sim _ _ c κ L).ex_out, ← run_eq_cval, ex_map]
    have : ∀ x ψ L, (Quantum.step (M := M) Comp.ask x ψ).run (ro (unif R)) L = (Comp.sim (Quantum.step askP)
        (ofProg (Comp.ask x)) ψ).run roP L := by
      rintro ((I | q) | q) ψ L <;> rw [ofProg, Comp.subst_ask]
      · simp [Quantum.step]
      · simp only [Comp.sim_ask, Quantum.step, readAll_reads, Comp.run_map, run_reads]
      · simp only [Comp.sim_ask, Quantum.step, Comp.run_map, Comp.run_ask]; rfl
    congr 1
    induction c generalizing κ L with
    | pure a => rfl
    | sample p k ih => exact congrArg (PMF.bind p) (funext fun b => ih b L κ)
    | query x k ih =>
      have e : ofProg (.query x k) = ofProg (Comp.ask x) >>= fun r => ofProg (k r) :=
        Comp.subst_bind _ (Comp.ask x) k
      simp only [e, Comp.sim_query, Comp.sim_bind, Comp.run_bind, this, ih]
  rw [← cval_normalize _ φ M.init, ← ket, ← nsq_eq_ofReal]
  exact ((Homog.wp _ (Homog.out _)).normalize φ M.init).symm

/-- The renaming bound between the two games, from any classical state and any vector on the register and the inner
database. -/
theorem conj_from (he : ∀ r, Insens rel e (X.ka · r)) {c : Comp (RenQ β RK M A Ref D) (RenR Key) α}
    {TK TQ : ℕ} (hK : c.Cost (RenQ.wK rel) TK) (hQ : c.Cost RenQ.wQ TQ) (hg : ∀ a, g a ≤ 1) (s)
    (φ : Vec (Bas RK M)) :
    let V b := wp ((c.simE (X.step hD b) s).sim (kstep Comp.ask (ro (unif _))) [])
      (out fun o => o.1.elim 0 fun a => g a.1) φ
    Amp (TK * (8 * rt (2 * (TQ * e))) * rt (nsq φ)) (V false) (V true) := by
  have := X.holds hD he hg (T := TQ) c hK hQ (t := 0) (by omega) (L := s.1) (F := s.2) (LA := []) (LB := [])
    (ψ := emb (M := M.withDb RK D) φ) ⟨fun _ _ => rfl, fun _ h => (h rfl).elim⟩ fun b hb => by
      have : b.2 = fun _ => none := by_contra fun e => hb (if_neg e)
      simp [size, this]
  have n : nsq (emb (R := fun _ => A) (M := M.withDb RK D) φ) = nsq φ := by
    rw [nsq_slices, Finset.sum_eq_single fun _ => none] <;> simp +contextual [emb, nsq]
  rw [fr_emb, n] at this
  intro V
  have h : ∀ b, V b = X.W hD b g c s [] (emb (M := M.withDb RK D) φ) := fun b =>
    wp_kstep_eq (M := M.withDb RK D) _ (fun o : Option (α × _) => o.elim 0 fun a => g a.1) [] φ
  rwa [h, h]

end Ren
end Sylvanite.Quantum
