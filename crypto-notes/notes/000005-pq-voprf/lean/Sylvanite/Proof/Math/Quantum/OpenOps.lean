import Sylvanite.Proof.Math.Quantum.Q1
import Sylvanite.Proof.Math.Quantum.OpenDefs
/-! Operator bounds for opening inputs lazily. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Open
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {L : Log Q R} {m : ℝ≥0∞}

/-- In each block, few values are on the other side of `p` than `⊥` is. -/
def Thin (x : M.D) (p : Bas R M → Prop) (m : ℝ≥0∞) (b : Bas R M) : Prop :=
  Pr (unif R x.1) (fun r => ¬ (p (put b x (some r)) ↔ p (put b x none))) ≤ m

theorem swap_move (x : M.D) {p : Bas R M → Prop} (hp : ∀ b, Thin x p m b)
    {ψ : Vec (Bas R M)} (hψ : ∀ b, p b → ψ b = 0) :
    nsq (proj p (swap x ψ)) ≤ 2 * m * nsq ψ := by
  simpa using nsq_proj_swap x (fun b => ¬ p b) (m := m) (φ := ψ) fun b h =>
    ⟨fun h' => h (hψ b h'), by simpa only [not_iff_not, Thin] using hp b⟩

theorem swapAt_move (q : Query R M) {p : Bas R M → Prop}
    (hp : ∀ b x, target L q b.1 = some x → Thin x p m b)
    {ψ : Vec (Bas R M)} (hψ : ∀ b, p b → ψ b = 0) :
    nsq (proj p (swapAt L q ψ)) ≤ 2 * m * nsq ψ := by
  simpa using nsq_proj_swapAt (L := L) (q := q) (fun b => ¬ p b) (m := m) (φ := ψ) fun b h =>
    ⟨fun h' => h (hψ b h'), fun x e => by simpa only [not_iff_not, Thin] using hp b x e⟩

section
variable {B : Type} [Fintype B]

/-- An operator that moves little weight across `θ` nearly commutes with the sign `θ`. -/
theorem flip_conj (C : Lin B) (θ : B → Bool) {a : ℝ≥0∞}
    (h : ∀ v : Bool, ∀ ψ : Vec B, (∀ b, θ b = v → ψ b = 0) →
      nsq (proj (fun b => θ b = v) (C ψ)) ≤ a * nsq ψ) (ψ : Vec B) :
    rt (nsq (flip θ (C (flip θ ψ)) - C ψ)) ≤ 4 * rt a * rt (nsq ψ) := by
  classical
  set p := proj (fun b => θ b = true) ψ
  set n := proj (fun b => θ b = false) ψ
  have h1 : ψ = p + n := by
    funext b; cases e : θ b <;> simp [p, n, proj_apply, e]
  have h2 : flip θ ψ = n - p := by
    funext b; cases e : θ b <;> simp [p, n, proj_apply, flip_apply, e]
  have h3 : flip θ (C (flip θ ψ)) - C ψ = (-2 : ℂ) •
      (proj (fun b => θ b = true) (C n) + proj (fun b => θ b = false) (C p)) := by
    rw [h2]
    conv_lhs => rw [show C ψ = C p + C n by rw [← map_add, ← h1]]
    funext b
    cases e : θ b <;> simp [proj_apply, flip_apply, e] <;> ring
  have hn := rt_mono ((h true n fun b e => by simp [n, proj_apply, e]).trans
    (mul_le_mul_right (nsq_proj_le _ ψ) a))
  have hp := rt_mono ((h false p fun b e => by simp [p, proj_apply, e]).trans
    (mul_le_mul_right (nsq_proj_le _ ψ) a))
  rw [h3, nsq_smul, rt_mul, rt_of_sq]
  rw [rt_mul] at hn hp
  calc _ ≤ 2 * (rt a * rt (nsq ψ) + rt a * rt (nsq ψ)) :=
        mul_le_mul' (by simp [← ofReal_norm]) ((rt_nsq_add _ _).trans (add_le_add hn hp))
    _ = _ := by ring

end

/-! ### Gates -/

variable {A : Type}

/-- The oracle query with the same inputs as a gate. -/
def base [Inhabited A] (q : Query (fun _ : Q => A) M) : Query R M := q.via fun _ _ => default

/-- A gate whose answers are a function of the view. -/
noncomputable def gctrl (L : Log Q R) (q : Query (fun _ : Q => A) M) (β : Part R → Q → A) :
    Lin (Bas R M) :=
  LinearMap.funLeft ℂ ℂ fun b => ((q.σ (β (view L b.2))).symm b.1, b.2)

theorem gctrl_apply (q : Query (fun _ : Q => A) M) (β : Part R → Q → A) (ψ : Vec (Bas R M)) (b) :
    gctrl L q β ψ b = ψ ((q.σ (β (view L b.2))).symm b.1, b.2) := rfl

theorem nsq_gctrl (q : Query (fun _ : Q => A) M) (β : Part R → Q → A) (ψ : Vec (Bas R M)) :
    nsq (gctrl L q β ψ) = nsq ψ := by
  simp only [nsq, gctrl_apply]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun db _ =>
    Equiv.sum_comp (q.σ (β (view L db))).symm fun w => ‖ψ (w, db)‖ₑ ^ 2

theorem keeps_symm (q : Query (fun _ : Q => A) M) (H w) : q.at' ((q.σ H).symm w) = q.at' w := by
  rw [← q.keeps H, Equiv.apply_symm_apply]

theorem reads_symm (q : Query (fun _ : Q => A) M) {H H' w}
    (h : ∀ c, q.at' w = some c → H c = H' c) : (q.σ H).symm w = (q.σ H').symm w := by
  rw [Equiv.symm_apply_eq, q.reads H H' _ (by rwa [keeps_symm]), Equiv.apply_symm_apply]

theorem onW_perm (e : Equiv.Perm M.W) (j) (ψ : Vec (Bas R M)) (b) :
    onW ((Instr.perm e).K j) ψ b = ψ (e.symm b.1, b.2) := by
  show ∑ w, (if b.1 = e w then 1 else 0) * ψ (w, b.2) = _
  rw [Finset.sum_eq_single (e.symm b.1) (fun w _ h => by
    rw [if_neg fun h' => h (by rw [h', Equiv.symm_apply_apply]), zero_mul]) (by simp)]
  simp

theorem gctrl_const (q : Query (fun _ : Q => A) M) (γ : Q → A) (j) :
    gctrl L q (fun _ => γ) = onW (R := R) ((Instr.perm (q.σ γ)).K j) :=
  LinearMap.ext fun ψ => funext fun b => by rw [onW_perm, gctrl_apply]

theorem swapAt_gctrl_const [Inhabited A] (q : Query (fun _ : Q => A) M) (γ : Q → A)
    (ψ : Vec (Bas R M)) : swapAt L (base q) (gctrl L q (fun _ => γ) ψ) =
      gctrl L q (fun _ => γ) (swapAt L (base q) ψ) := by
  funext b
  have ht : target L (base (R := R) q) ((q.σ γ).symm b.1) = target L (base q) b.1 :=
    target_congr (keeps_symm q _ _) fun _ _ => rfl
  rw [gctrl_apply]
  cases e : target L (base (R := R) q) b.1 with
  | none => rw [swapAt_of_none e, swapAt_of_none (ht.trans e), gctrl_apply]
  | some x => rw [swapAt_of_some e, swapAt_of_some (ht.trans e)]; rfl

/-- Two gates differ only where their answers do. -/
theorem gctrl_sub (q : Query (fun _ : Q => A) M) (β β' : Part R → Q → A) (φ : Vec (Bas R M)) :
    rt (nsq (gctrl L q β φ - gctrl L q β' φ)) ≤ 2 * rt (nsq (proj (fun b =>
      ∃ c, q.at' b.1 = some c ∧ β (view L b.2) c ≠ β' (view L b.2) c) φ)) := by
  classical
  set ξ := proj (fun b : Bas R M =>
    ∃ c, q.at' b.1 = some c ∧ β (view L b.2) c ≠ β' (view L b.2) c) φ
  have : gctrl L q β φ - gctrl L q β' φ = gctrl L q β ξ - gctrl L q β' ξ := by
    funext b
    simp only [Pi.sub_apply, gctrl_apply, ξ, proj_apply, keeps_symm]
    split_ifs with h
    · rfl
    · rw [reads_symm q (H' := β' (view L b.2)) fun c e => by_contra fun h' => h ⟨c, e, h'⟩]
      simp
  rw [this, two_mul]
  exact (rt_nsq_sub _ _).trans (by rw [nsq_gctrl, nsq_gctrl])

/-! ### Signs that depend on the view -/

/-- The sign `μ` of the view. -/
noncomputable def sgn (L : Log Q R) (μ : Part R → Bool) : Lin (Bas R M) :=
  flip fun b => μ (view L b.2)

theorem sgn_sgn (μ : Part R → Bool) (ψ : Vec (Bas R M)) : sgn L μ (sgn L μ ψ) = ψ := flip_self _ _
theorem nsq_sgn (μ : Part R → Bool) (ψ : Vec (Bas R M)) : nsq (sgn L μ ψ) = nsq ψ := nsq_flip _ _

/-- A new entry changes `μ` with probability at most `m`. -/
def Calm (μ : Part R → Bool) (m : ℝ≥0∞) : Prop :=
  ∀ p : Part R, ∀ c, p c = none → Pr (unif R c) (fun r => μ (update p c (some r)) ≠ μ p) ≤ m

variable {μ : Part R → Bool}

theorem Calm.thin (h : Calm μ m) {x : M.D} (hx : L.get x.1 = none) (v : Bool) (b : Bas R M) :
    Thin x (fun b => μ (view L b.2) = v) m b := by
  refine le_trans (Privacy.Pr_mono _ fun r _ hr => ?_) (h (update (view L b.2) x.1 none) x.1 (by simp))
  simp only [view_update x hx] at hr
  rw [update_idem]
  exact fun e => hr (by rw [e])

theorem sgn_swap (h : Calm μ m) {x : M.D} (hx : L.get x.1 = none) (ψ : Vec (Bas R M)) :
    rt (nsq (sgn L μ (swap x (sgn L μ ψ)) - swap x ψ)) ≤ 4 * rt (2 * m) * rt (nsq ψ) :=
  flip_conj _ _ (fun v _ h' => swap_move x (h.thin hx v) h') ψ

theorem sgn_swapAt (h : Calm μ m) (q : Query R M) (ψ : Vec (Bas R M)) :
    rt (nsq (sgn L μ (swapAt L q (sgn L μ ψ)) - swapAt L q ψ)) ≤ 4 * rt (2 * m) * rt (nsq ψ) :=
  flip_conj _ _ (fun v _ h' =>
    swapAt_move q (fun b _ e => h.thin (target_eq_some.1 e).2 v b) h') ψ

theorem sgn_sandwich (h : Calm μ m) (q : Query R M) (Y : Lin (Bas R M))
    (hY : ∀ φ, nsq (Y φ) = nsq φ) (hc : ∀ φ, sgn L μ (Y φ) = Y (sgn L μ φ)) (ψ : Vec (Bas R M)) :
    rt (nsq (sgn L μ (swapAt L q (Y (swapAt L q (sgn L μ ψ)))) - swapAt L q (Y (swapAt L q ψ)))) ≤
      8 * rt (2 * m) * rt (nsq ψ) := by
  set C := swapAt L q
  set ξ := sgn L μ (C (sgn L μ ψ))
  have e : sgn L μ (C (Y (C (sgn L μ ψ)))) - C (Y (C ψ)) =
      (sgn L μ (C (sgn L μ (Y ξ))) - C (Y ξ)) + C (Y (ξ - C ψ)) := by
    rw [hc ξ, sgn_sgn, map_sub, map_sub]; abel
  have h1 := sgn_swapAt (L := L) h q (Y ξ)
  have h2 := sgn_swapAt (L := L) h q ψ
  rw [hY, nsq_sgn, nsq_swapAt, nsq_sgn] at h1
  rw [e]
  refine (rt_nsq_add _ _).trans ?_
  rw [nsq_swapAt, hY]
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem sgn_ctrl (q : Query R M) (φ : Vec (Bas R M)) :
    sgn L μ (ctrl L q φ) = ctrl L q (sgn L μ φ) := rfl
theorem sgn_gctrl (q : Query (fun _ : Q => A) M) (β) (φ : Vec (Bas R M)) :
    sgn L μ (gctrl L q β φ) = gctrl L q β (sgn L μ φ) := rfl

theorem sgn_onW (K) (φ : Vec (Bas R M)) : sgn L μ (onW K φ) = onW K (sgn L μ φ) := by
  funext b
  show (if μ (view L b.2) then -∑ w, _ else ∑ w, _) = ∑ w, K b.1 w * if μ (view L b.2) then _ else _
  split_ifs <;> simp

theorem sgn_take {x : M.D} (hx : L.get x.1 = none) (r) (φ : Vec (Bas R M)) :
    sgn (⟨x.1, r⟩ :: L) μ (take x r φ) = take x r (sgn L μ φ) := by
  funext b
  simp only [sgn, flip_apply, take_apply, view_cons, view_update x hx]
  split_ifs <;> simp

theorem sum_nsq_take (x : M.D) (φ : Vec (Bas R M)) : ∑ r, nsq (take x r φ) ≤ nsq φ := by
  have := wsq_take x (m := fun _ => 1) (fun _ _ => rfl) φ
  simp only [wsq_one] at this
  exact le_self_add.trans this.le

theorem sgn_fresh (h : Calm μ m) {c : Q} (hL : L.get c = none) (hc : c ∉ M.D) (ψ : Vec (Bas R M)) :
    Ex (unif R c) (fun r => nsq (sgn (⟨c, r⟩ :: L) μ (sgn L μ ψ) - ψ)) ≤ 4 * m * nsq ψ := by
  classical
  have e : ∀ r, nsq (sgn (⟨c, r⟩ :: L) μ (sgn L μ ψ) - ψ) = ∑ b : Bas R M,
      (if μ (update (view L b.2) c (some r)) ≠ μ (view L b.2) then 1 else 0) * (4 * ‖ψ b‖ₑ ^ 2) :=
    fun r => Finset.sum_congr rfl fun b _ => by
      simp only [Pi.sub_apply, sgn, flip_apply, view_cons]
      have : ‖-ψ b - ψ b‖ₑ ^ 2 = 4 * ‖ψ b‖ₑ ^ 2 := by
        rw [show -ψ b - ψ b = -2 * ψ b by ring, enorm_mul, mul_pow]
        congr 1
        simp [← ofReal_norm]; norm_num
      cases μ (update (view L b.2) c (some r)) <;> cases μ (view L b.2) <;> simp [this]
  simp only [e]
  simp only [Ex, Finset.mul_sum, nsq]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [← mul_assoc, ENNReal.tsum_mul_right]
  refine mul_le_mul_left ?_ _
  rw [mul_comm 4]
  refine mul_le_mul_left ?_ _
  refine le_of_eq_of_le ?_ (h (view L b.2) c (by simp [view, hL, hc]))
  rw [pr_eq_ex]
  exact tsum_congr fun _ => by congr

/-! ### Deviations both ways -/

section
variable {B : Type} [Fintype B] {α : Type}

def Both (k k' : KProg B α) (ψ : Vec B) (d : ℝ≥0∞) : Prop := Dev k k' ψ d ∧ Dev k' k ψ d

theorem nsq_sub_comm (u v : Vec B) : nsq (u - v) = nsq (v - u) := by
  rw [← neg_sub, Eff.nsq.neg]

theorem both_of_eq {k k' : KProg B α} {ψ} (h : ∀ f : α → Vec B → ℝ≥0∞, (∀ a, Eff (f a)) →
    wp k f ψ = wp k' f ψ) (d) : Both k k' ψ d :=
  ⟨.of_le (fun f hf => (h f hf).le) d, .of_le (fun f hf => (h f hf).ge) d⟩

theorem both_sum {ι : Type} [Fintype ι] {k k' : KProg B α} {ψ d} (o : ι → α) (u v : ι → Vec B)
    (h : ∀ f : α → Vec B → ℝ≥0∞, (∀ a, Eff (f a)) →
      wp k f ψ = ∑ i, f (o i) (u i) ∧ wp k' f ψ = ∑ i, f (o i) (v i))
    (hd : rt (∑ i, nsq (u i - v i)) ≤ d) : Both k k' ψ d := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩ <;> rw [(h f hf).1, (h f hf).2]
  · exact (rt_sum_le _ fun i _ => (hf _).lip_sub (u i) (v i)).trans (by gcongr)
  · refine (rt_sum_le _ fun i _ => (hf _).lip_sub (v i) (u i)).trans ?_
    simp only [nsq_sub_comm (v _)]; gcongr

theorem both_one {k k' : KProg B α} {ψ d} (o : α) (u v : Vec B)
    (h : ∀ f : α → Vec B → ℝ≥0∞, (∀ a, Eff (f a)) → wp k f ψ = f o u ∧ wp k' f ψ = f o v)
    (hd : rt (nsq (u - v)) ≤ d) : Both k k' ψ d :=
  both_sum (ι := Unit) (fun _ => o) (fun _ => u) (fun _ => v) (by simpa using h) (by simpa using hd)

theorem both_Ex {ι : Type} (p : PMF ι) {k k' : KProg B α} {ψ d} (o : ι → α) (u v : ι → Vec B)
    (h : ∀ f : α → Vec B → ℝ≥0∞, (∀ a, Eff (f a)) →
      wp k f ψ = Ex p (fun i => f (o i) (u i)) ∧ wp k' f ψ = Ex p fun i => f (o i) (v i))
    (hd : rt (Ex p fun i => nsq (u i - v i)) ≤ d) : Both k k' ψ d := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩ <;> rw [(h f hf).1, (h f hf).2]
  · exact (rt_Ex_le _ fun i _ => (hf _).lip_sub (u i) (v i)).trans (by gcongr)
  · refine (rt_Ex_le _ fun i _ => (hf _).lip_sub (v i) (u i)).trans ?_
    simp only [nsq_sub_comm (v _)]; gcongr

theorem Both.map {β : Type} {k k' : KProg B α} {ψ d} (h : Both k k' ψ d) (g : α → β) :
    Both (g <$> k) (g <$> k') ψ d := ⟨h.1.map g, h.2.map g⟩

end

/-! ### Measurements as random signs -/

open Classical in
/-- Independent signs for the outcomes of `g`. -/
noncomputable def signs {β : Type} (M : Reg Q) (g : Part R → β) (L : Log Q R) : PMF (β → Bool) :=
  (PMF.uniformOfFintype ((Finset.univ.image fun db : Db R M => g (view L db)) → Bool)).map
    fun θ o => if h : o ∈ Finset.univ.image fun db : Db R M => g (view L db) then θ ⟨o, h⟩ else false

theorem wp_cmeas_sgn {β : Type} (g : Part R → β) {W : Vec (Bas R M) → ℝ≥0∞} (hW : Eff W) (φ) :
    wp (cmeas g L) (fun _ => W) φ = Ex (signs M g L) fun θ => W (sgn L (fun p => θ (g p)) φ) := by
  classical
  rw [cmeas, wp_map, wp_measure, signs, ex_map]
  have := dephase (β := (Finset.univ.image fun db : Db R M => g (view L db)))
    (fun b : Bas R M => ⟨g (view L b.2), by simp⟩) hW φ
  simp only [Subtype.ext_iff] at this
  convert this using 4
  simp [sgn]

end Sylvanite.Quantum.Open
