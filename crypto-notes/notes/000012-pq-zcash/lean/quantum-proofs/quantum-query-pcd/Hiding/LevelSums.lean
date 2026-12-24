import Hiding.LevelTools
import Hiding.RareCell
/-! Uniqueness of a run of calls, its weight, and fresh cells. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Lv
variable {M : Type} [Fintype M] {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) (r : X × Θ)
lemma rho_eq {v v' : Fin m → Y} {j} (h : v j = v' j) : S.L.rho v j = S.L.rho v' j := by unfold Lay.rho; rw [h]
lemma dat_eq {n n' a b v v' h h'} (k) (e : ∀ j, S.L.cell j → S.st j < S.st k → S.L.rho v j = S.L.rho v' j) (eh : h (S.st k) = h' (S.st k)) :
    S.dat r (n, a, b, v, h) k = S.dat r (n', a, b, v', h') k := by
  simp only [Zk.dat, S.J_early r _ _ _ a e, eh]
  exact S.dat_early r k _ _ a b _ _ e fun _ _ => rfl
lemma pt_eq {w w' : Fin m → D} {v v' n n'} (k) (e : w k = w' k) (c : ∀ j, S.L.ch k j → S.L.τ (v j) = S.L.τ (v' j)) (en : S.L.cell k → n = n') :
    S.L.pnt k (w k) (S.L.τ ∘ v) n = S.L.pnt k (w' k) (S.L.τ ∘ v') n' := by
  rw [e, S.L.pnt_ch k _ (S.L.τ ∘ v) (S.L.τ ∘ v') n c]
  by_cases x : S.L.cell k
  · rw [en x]
  · exact S.L.tree_non _ _ _ _ _ x
lemma uq {n a b v v' h h'} {A A' : Fin m → Prop} {T f} (aa : ∀ k, (A k ∧ A' k) ∨ v k = v' k) (hh : ∀ i, ¬ T i → h i = h' i)
    (t1 : S.told r a v h T f) (t2 : S.told r a v' h' T f) (h1 : S.has (S.dat r (n, a, b, v, h)) v n A f)
    (h2 : S.has (S.dat r (n, a, b, v', h')) v' n A' f) : ((n, a, b, v, h) : S.Rec) = (n, a, b, v', h') := by
  have eh : ∀ i, (∀ j, S.L.cell j → S.st j < i → v j = v' j) → h i = h' i := fun i e => by
    by_cases x : T i
    · rw [← t1 i x, ← t2 i x, S.J_early r i _ _ a fun j c l => rho_eq S (e j c l)]
    · exact hh i x
  have ev : ∀ s : ℕ, ∀ k, (S.st k).1 = s → v k = v' k := fun s => by
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    intro k
    induction k using fin_ind with
    | _ k ih' =>
    intro e
    rcases aa k with ⟨p, q⟩ | x
    swap; · exact x
    have lo : ∀ j, S.st j < S.st k → v j = v' j := fun j l => ih _ (e ▸ l) j rfl
    have pe := pt_eq S (n := n) (n' := n) k (dat_eq S r (n := n) (n' := n) (a := a) (b := b) k (fun j _ l => rho_eq S (lo j l)) (eh _ fun j _ l => lo j l))
      (fun j c => congrArg _ ((S.st_ch k j c).1.eq_or_lt.elim (fun x => ih' j (S.L.ch_lt _ _ c) (by rw [x, e])) (lo j))) fun _ => rfl
    have := (h1 k p).symm.trans ((congrArg (fun x => S.π.r f (S.bits x)) pe).trans (h2 k q))
    simp only [Zk.raw, pe] at this
    exact sub_left_injective this
  obtain rfl : v = v' := funext fun k => ev _ k rfl
  rw [show h = h' from funext fun i => eh i fun _ _ _ => rfl]
lemma lv_eq {s v v'} (e : ∀ k, S.L.cell k → (S.st k).1 < s → S.L.rho v k = S.L.rho v' k) : S.lv s v = S.lv s v' := by
  funext k; unfold Zk.lv
  by_cases l : S.l < s
  · rw [show S.L.rho v = S.L.rho v' from funext fun j => by
      by_cases c : S.L.cell j
      · exact e j c ((S.st_cell j c).trans l)
      · simp [Lay.rho, c]]
  · simp [show ¬ S.l + S.ht k < s by omega]
def canon (s : ℕ) (Pre : Fin m → Prop) (T : Fin (S.l + 1) → Prop) (g : S.Rec) : S.Rec :=
  (g.1, g.2.1, g.2.2.1, fun k => if S.lv s g.2.2.2.1 k ∨ Pre k then g.2.2.2.1 k else 0, fun i => if T i then g.2.2.2.2 i else fun _ => none)
lemma lv_canon (s Pre T g) : S.lv s (canon S s Pre T g).2.2.2.1 = S.lv s g.2.2.2.1 :=
  lv_eq S fun k c l => rho_eq S (if_pos (.inl (.inl ⟨c, l⟩)))
lemma canon_idem (s Pre T g) : canon S s Pre T (canon S s Pre T g) = canon S s Pre T g := by
  conv_lhs => rw [canon, lv_canon]
  simp only [canon, Prod.mk.injEq, true_and]
  constructor <;> funext k <;> split_ifs <;> rfl
lemma canon_fix {s Pre T} {g : S.Rec} : canon S s Pre T g = g ↔
    (∀ k, ¬ (S.lv s g.2.2.2.1 k ∨ Pre k) → g.2.2.2.1 k = 0) ∧ ∀ i, ¬ T i → g.2.2.2.2 i = fun _ => none := by
  obtain ⟨n, a, b, v, h⟩ := g
  simp only [canon, Prod.mk.injEq, true_and, funext_iff (f := fun k => if S.lv s v k ∨ Pre k then v k else 0),
    funext_iff (f := fun i => if T i then h i else fun _ => none)]
  refine and_congr (forall_congr' fun k => ?_) (forall_congr' fun k => ?_) <;> split_ifs with x <;> simp [x, eq_comm]
lemma canon_eq {s Pre T} {g g' : S.Rec} (e : canon S s Pre T g = canon S s Pre T g') : g.1 = g'.1 ∧ g.2.1 = g'.2.1 ∧ g.2.2.1 = g'.2.2.1 ∧
    S.lv s g.2.2.2.1 = S.lv s g'.2.2.2.1 ∧ (∀ k, S.lv s g.2.2.2.1 k ∨ Pre k → g.2.2.2.1 k = g'.2.2.2.1 k) ∧ ∀ i, T i → g.2.2.2.2 i = g'.2.2.2.2 i := by
  have l : S.lv s g.2.2.2.1 = S.lv s g'.2.2.2.1 := by rw [← lv_canon S s Pre T g, e, lv_canon]
  simp only [canon, Prod.mk.injEq] at e
  exact ⟨e.1, e.2.1, e.2.2.1, l, fun k x => by simpa [x, l ▸ x] using congrFun e.2.2.2.1 k, fun i x => by simpa [x] using congrFun e.2.2.2.2 i⟩
def wt (s : ℕ) (g : S.Rec) : ℝ := (Fintype.card Y : ℝ)⁻¹ ^ #(univ.filter (S.lv s g.2.2.2.1))
lemma wt0 (s g) : 0 ≤ wt S s g := by unfold wt; positivity
def cw (s : ℕ) (Pre : Fin m → Prop) (T : Fin (S.l + 1) → Prop) (g : S.Rec) : ℝ := if canon S s Pre T g = g then wt S s g else 0
lemma cw0 (s Pre T g) : 0 ≤ cw S s Pre T g := by unfold cw; split_ifs; exacts [wt0 .., le_rfl]
def pre (s : ℕ) (Pre : Fin m → Prop) (T : Fin (S.l + 1) → Prop) (g : S.Rec) (f : Φ →ₗ[K] Y) : Prop :=
  S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 T f ∧ S.has (S.dat r g) g.2.2.2.1 g.1 (fun k => Pre k ∧ ¬ S.lv s g.2.2.2.1 k) f
lemma norm (s Pre T) (u : Zk.St C Cu Y M) :
    ∑ g, cw S s Pre T g * nn (S.calls (pre S r s Pre T g) u) ≤ Fintype.card (Non × Ω1 × Ω2) * nn u := by
  have := tail_sum (π := S.π) (fun g f => canon S s Pre T g = g ∧ pre S r s Pre T g f) (canon S s (fun _ => False) fun _ => False)
    (canon_idem S _ _ _) (fun f ⟨n, a, b, v, h⟩ ⟨n', a', b', v', h'⟩ ⟨c, p⟩ ⟨c', p'⟩ e => by
      obtain ⟨rfl, rfl, rfl, l, ev, -⟩ := canon_eq S e
      rw [canon_fix] at c c'
      refine uq S r (fun k => ?_) (fun i x => (c.2 i x).trans (c'.2 i x).symm) p.1 p'.1 p.2 p'.2
      by_cases x : S.lv s v k
      · exact .inr (ev k (.inl x))
      by_cases y : Pre k
      · exact .inl ⟨⟨y, x⟩, y, l ▸ x⟩
      · exact .inr ((c.1 k (by simp [x, y])).trans (c'.1 k (by simp only [← l]; simp [x, y])).symm))
    fun g => ((√(wt S s g) : ℝ) : ℂ) • u
  refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) (this.trans (le_of_eq ?_))
  · rw [mulVec_smul, nn_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (wt0 ..), cw, wt, wt, lv_canon]
    split_ifs with c
    · simp only [c, true_and]; rfl
    · simp [c, Pic.dg, Pic.hat, nn, mulVec, dotProduct]
  · simp only [nn_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (wt0 ..), canon_fix, Fintype.sum_prod_type, or_false,
      not_false_eq_true, true_implies]
    have k : ∀ (n : Non) (a : Ω1) (b : Ω2), ∑ v : Fin m → Y, ∑ h : Fin (S.l + 1) → Pt → Option Y,
        (if (∀ k, ¬ S.lv s v k → v k = 0) ∧ ∀ i, h i = fun _ => none then wt S s (n, a, b, v, h) * nn u else 0) = nn u := fun n a b => by
      conv_rhs => rw [← one_mul (nn u), ← count (fun k => S.L.cell k ∧ (S.st k).1 < s) (S.lv s) (fun v k x => .inl x)
        (fun v v' e => lv_eq S fun k c l => rho_eq S (e k ⟨c, l⟩)), sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_eq_single (fun _ _ => none) (fun h _ x => if_neg fun y => x (funext y.2)) (by simp)]
      simp [wt]
    simp only [k, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod]; push_cast; ring
lemma mem_pt {w v n P p} (h : some p ∈ S.cells w v n P) (k0 : Fin m) (hk : ∀ x, S.bits x = p → S.L.pos x = k0) : P k0 ∧ S.pt w v n k0 = p := by
  obtain ⟨k, a, e⟩ := mem_image.1 h
  have e := Option.some.inj e
  have := hk _ e
  rw [S.L.pos_pnt, S.types] at this
  exact this ▸ ⟨(mem_filter.1 a).2, e⟩
lemma hid_of {Kk : Type} (w : S.Rec → ℝ) (w0 : ∀ g, 0 ≤ w g) (η0 : 0 ≤ η) (κ : S.Rec → Kk) (N : S.Rec → Fin m → Prop)
    (h : ∀ k p (φ : Kk → ℝ), (∀ x, 0 ≤ φ x) → ∑ g, (if S.pt (S.dat r g) g.2.2.2.1 g.1 k = p then (if N g k then w g * φ (κ g) else 0) else 0) ≤
      η * ∑ g, if N g k then w g * φ (κ g) else 0) : Hid w κ (fun g => S.cells (S.dat r g) g.2.2.2.1 g.1 (N g)) η := fun φ φ0 i => by
  have z : 0 ≤ η * ∑ g, w g * φ (κ g) := mul_nonneg η0 (sum_nonneg fun g _ => mul_nonneg (w0 g) (φ0 _))
  by_cases ex : ∃ x, some (S.bits x) = i
  · obtain ⟨x, rfl⟩ := ex
    refine le_trans (sum_le_sum fun g _ => ?_) ((h (S.L.pos x) (S.bits x) φ φ0).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => ?_) η0))
    · have := mul_nonneg (w0 g) (φ0 (κ g))
      by_cases c : some (S.bits x) ∈ S.cells (S.dat r g) g.2.2.2.1 g.1 (N g)
      · obtain ⟨a, b⟩ := mem_pt S c _ fun y e => by rw [S.bits.injective e]
        simp [c, a, b]
      · rw [if_neg c]; split_ifs <;> simp [this]
    · have := mul_nonneg (w0 g) (φ0 (κ g))
      split_ifs <;> simp [this]
  · rw [sum_eq_zero fun g _ => if_neg fun c => by obtain ⟨k, -, e⟩ := mem_image.1 c; exact ex ⟨_, e⟩]
    exact z
lemma sum_rec (ψ : S.Rec → ℝ) : ∑ g, ψ g = ∑ a, ∑ b, ∑ h, ∑ n, ∑ v, ψ (n, a, b, v, h) := by
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl fun n _ => sum_comm, sum_comm]
lemma rare_c {k} (c : S.L.cell k) (ψ : S.Rec → ℝ) (ψ0 : ∀ g, 0 ≤ ψ g) (i1 : ∀ n n' x, ψ (n, x) = ψ (n', x))
    (i2 : ∀ n a b v h j y, S.L.cell j → S.L.ch k j → S.L.kap y = S.L.kap (v j) → ψ (n, a, b, Function.update v j y, h) = ψ (n, a, b, v, h)) (p) :
    ∑ g, (if S.pt (S.dat r g) g.2.2.2.1 g.1 k = p then ψ g else 0) ≤ η * ∑ g, ψ g := by
  simp only [sum_rec, mul_sum _ _ η]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun h _ => ?_
  simp only [← mul_sum]
  exact S.rare_cell c (fun ρ k => (S.prover r).dat k ρ a b (S.rep (S.J r (S.st k) ρ a) (h (S.st k))))
    (fun n v => ψ (n, a, b, v, h)) (fun _ _ => ψ0 _) (fun n n' v => i1 ..) (fun n v j y => i2 n a b v h j y) p
lemma rare_h (k) (c : ¬ S.L.cell k) (ψ : S.Rec → ℝ) (ψ0 : ∀ g, 0 ≤ ψ g) (hd : ∀ g, ψ g ≠ 0 → S.L.hid (S.L.rho g.2.2.2.1) k)
    (i1 : ∀ n a b b' x, ψ (n, a, b, x) = ψ (n, a, b', x))
    (i2 : ∀ n a b v h j y, S.L.ch k j → ψ (n, a, b, Function.update v j y, h) = ψ (n, a, b, v, h)) (p) :
    ∑ g, (if S.pt (S.dat r g) g.2.2.2.1 g.1 k = p then ψ g else 0) ≤ η * ∑ g, ψ g := by
  have η0 : 0 ≤ η := (P_nonneg _).trans (S.nonce (S.L.τ 0))
  by_cases ex : ∃ x, S.bits x = p
  swap
  · refine (sum_eq_zero fun g _ => if_neg fun e => ex ⟨_, e⟩).trans_le <| mul_nonneg η0 (sum_nonneg fun _ _ => ψ0 _)
  obtain ⟨x, rfl⟩ := ex
  by_cases lf : ∃ j, S.L.ch k j
  · obtain ⟨j, hj⟩ := lf
    simp only [sum_rec, mul_sum _ _ η]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun h _ => sum_le_sum fun n _ => ?_
    have d : P (fun y => S.L.τ y = S.L.sl x j) ≤ η := by
      have := cond_le S.L.kap (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => rfl) (fun y => S.L.τ y = S.L.sl x j) η (S.digest _)
      rwa [mean_const, mul_one, mean, ← P_eq_sum] at this
    rw [← mul_sum]
    refine le_trans (sum_le_sum fun v _ => ?_) (nonce_le j (fun v => ψ (n, a, b, v, h)) (fun _ => ψ0 _) (fun v y => i2 n a b v h j y hj) _ η d)
    by_cases e : S.pt (S.dat r (n, a, b, v, h)) v n k = S.bits x
    · rw [if_pos e, if_pos (by rw [← S.bits.injective e, S.L.sl_pnt k j _ _ _ c hj]; rfl)]
    · rw [if_neg e]; split_ifs; exacts [ψ0 _, le_rfl]
  · have sw : ∀ ψ : S.Rec → ℝ, ∑ g, ψ g = ∑ n, ∑ a, ∑ x, ∑ b, ψ (n, a, b, x) := fun ψ => by
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun n _ => ?_
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type, sum_comm]
    simp only [sw, mul_sum _ _ η]
    refine sum_le_sum fun n _ => sum_le_sum fun a _ => sum_le_sum fun ⟨v, h⟩ _ => ?_
    obtain ⟨b0⟩ : Nonempty Ω2 := inferInstance
    by_cases z : ψ (n, a, b0, v, h) = 0
    · simp [fun b => i1 n a b b0 (v, h), z]
    have := cond_le (fun b => SimDistance.view S.L (S.prover r) (S.L.rho v) a b (S.rep (S.J r (S.st k) (S.L.rho v) a) (h (S.st k))))
      (fun _ => ψ (n, a, b0, v, h)) (fun _ => ψ0 _) (fun _ _ _ => rfl) _ η fun w =>
        (S.h4 r _).salt (S.L.rho v) k a (S.L.τ ∘ v) x w (hd _ z) (not_exists.1 lf)
    rw [mean, mean, ← mul_div_assoc, div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos), mul_sum] at this
    simp only [fun b => i1 n a b b0 (v, h)]
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) this
    simp only [Zk.pt, S.bits.injective.eq_iff, Zk.dat, S.L.tree_non _ _ _ n S.L.n0 c]
end Lv
end QueryPcd
