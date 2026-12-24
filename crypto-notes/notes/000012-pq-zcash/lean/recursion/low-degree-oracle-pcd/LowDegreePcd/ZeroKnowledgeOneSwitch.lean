import LowDegreePcd.ZeroKnowledgeTools
/-! Zero knowledge, the switch of ONE call (any systematic code). -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle.SimDistance
variable {F Φ Y : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
  {W D Dig Non C Zt Ω1 Ω2 Ω0 : Type*} {m : ℕ}

/-- The hash calls of one BCS proof, at positions Fin m in the prover's order. -/
structure Lay (Φ Y W D Dig Non C : Type*) (m : ℕ) where
  e : W → Φ
  o : W → Y
  τ : Y → Dig
  kap : Y → C
  /-- the point at position k, from its data, the digests of its children, and the nonce -/
  pnt : Fin m → D → (Fin m → Dig) → Non → W
  ch : Fin m → Fin m → Prop
  ch_lt : ∀ k j, ch k j → j < k
  pnt_ch : ∀ k d σ σ' n, (∀ j, ch k j → σ j = σ' j) → pnt k d σ n = pnt k d σ' n
  /-- the type of a point, named by one of its positions; at most Γ positions share a type -/
  pos : W → Fin m
  rep : Fin m → Fin m
  pos_pnt : ∀ k d σ n, pos (pnt k d σ n) = rep k
  Γ : ℕ
  rep_card : ∀ t, (univ.filter fun k => rep k = t).card ≤ Γ
  sl : W → Fin m → Dig
  cell : Fin m → Prop
  sl_pnt : ∀ k j d σ n, ¬ cell k → ch k j → sl (pnt k d σ n) j = σ j
  cell_rep : ∀ k, cell k → rep k = k
  tree_non : ∀ k d σ n n', ¬ cell k → pnt k d σ n = pnt k d σ n'
  tree_ch : ∀ k j, ¬ cell k → ch k j → ¬ cell j
  nn : Non → Dig
  nv : W → Dig
  /-- a cell holds the nonce, or the digest of an earlier cell named by its data -/
  cell_fresh : ∀ k, cell k → (∀ d σ n, nv (pnt k d σ n) = nn n) ∨
    ∃ sel : D → Fin m, ∀ d, cell (sel d) ∧ ∀ σ n, nv (pnt k d σ n) = σ (sel d)
  /-- positions at and under co-path nodes, given the coins -/
  hid : (Fin m → C) → Fin m → Prop
  hid_tree : ∀ ρ k, hid ρ k → ¬ cell k
  hid_ch : ∀ ρ k j, hid ρ k → ch k j → hid ρ j ∧ ∀ k', ch k' j → k' = k
  d0 : D
  n0 : Non

/-- what a proof shows: visible data, nonce, values at visible positions, co-path digests -/
abbrev Pf (Y D Dig Non : Type*) (m : ℕ) := (Fin m → D) × Non × (Fin m → Y) × (Fin m → Dig)

namespace Lay
variable (L : Lay Φ Y W D Dig Non C m)
/-- the factor on η': 1, or 2Γ if Γ > 1 -/
def gam : ℕ := if L.Γ ≤ 1 then 1 else 2 * L.Γ
def val (f : Φ →ₗ[F] Y) (w : W) : Y := L.o w + f (L.e w)
def rho (y : Fin m → Y) : Fin m → C := fun k => if L.cell k then L.kap (y k) else L.kap 0
def cop (ρ : Fin m → C) (j : Fin m) : Prop := L.hid ρ j ∧ ∃ k, ¬ L.hid ρ k ∧ L.ch k j
def pf (w : Fin m → D) (non : Non) (y : Fin m → Y) : Pf Y D Dig Non m :=
  (w, non, fun k => if L.hid (L.rho y) k then 0 else y k, fun k => if L.cop (L.rho y) k then L.τ (y k) else L.τ 0)
/-- simulator's values: v on cells and hidden positions, queries elsewhere -/
def yS (w : Fin m → D) (v : Fin m → Y) (f : Φ →ₗ[F] Y) : Fin m → Y := fix fun y k =>
  if L.cell k ∨ L.hid (L.rho v) k then v k else L.val f (L.pnt k (w k) (L.τ ∘ y) L.n0)
def xS (w : Fin m → D) (v : Fin m → Y) (non : Non) (f : Φ →ₗ[F] Y) (k : Fin m) : W :=
  L.pnt k (w k) (L.τ ∘ L.yS w v f) non
def visS (w : Fin m → D) (v : Fin m → Y) (f : Φ →ₗ[F] Y) : Submodule F Φ :=
  Submodule.span F {φ | ∃ k, ¬ L.cell k ∧ ¬ L.hid (L.rho v) k ∧ φ = L.e (L.xS w v L.n0 f k)}
def cellS (w : Fin m → D) (v : Fin m → Y) (non : Non) (f : Φ →ₗ[F] Y) : Submodule F Φ :=
  Submodule.span F {φ | ∃ k, L.cell k ∧ φ = L.e (L.xS w v non f k)}
variable [Fintype Y]
/-- weight of: query the visible tree points over the table S, then program the cells -/
def wC (S : Submodule F Φ) (w : Fin m → D) (v : Fin m → Y) (non : Non) (f : Φ →ₗ[F] Y) : ℝ :=
  pw (univ.filter L.cell) (S ⊔ L.visS w v f) (fun k => L.e (L.xS w v non f k))
    (fun k => v k - L.o (L.xS w v non f k)) f

lemma yS_eq (w v) (f : Φ →ₗ[F] Y) (k) : L.yS w v f k =
    if L.cell k ∨ L.hid (L.rho v) k then v k else L.val f (L.xS w v L.n0 f k) := by
  refine (congrFun (Causal.fix fun y y' k h => ?_) k).symm
  rw [L.pnt_ch k _ (L.τ ∘ y) (L.τ ∘ y') _ fun j hj => congrArg L.τ (h j (L.ch_lt _ _ hj))]
lemma rho_yS (w v) (f : Φ →ₗ[F] Y) : L.rho (L.yS w v f) = L.rho v := by
  funext k; unfold rho; split_ifs with c
  · rw [yS_eq, if_pos (.inl c)]
  · rfl
lemma visA {w v v'} {f f' : Φ →ₗ[F] Y} (h1 : L.rho v' = L.rho v)
    (h2 : ∀ k, L.cop (L.rho v) k → L.τ (v' k) = L.τ (v k)) (h3 : Agree (L.visS w v f) f f') (k) :
    ¬ L.cell k → ¬ L.hid (L.rho v) k →
      L.xS w v' L.n0 f' k = L.xS w v L.n0 f k ∧ L.yS w v' f' k = L.yS w v f k := by
  induction k using fin_ind with
  | _ k ih =>
  intro a b
  have : L.xS w v' L.n0 f' k = L.xS w v L.n0 f k := L.pnt_ch _ _ _ _ _ fun j hj => by
    by_cases c : L.hid (L.rho v) j
    · simp only [Function.comp, yS_eq, h1, c, or_true, if_true]; exact h2 j ⟨c, k, b, hj⟩
    · exact congrArg L.τ (ih j (L.ch_lt _ _ hj) (L.tree_ch _ _ a hj) c).2
  refine ⟨this, ?_⟩
  rw [yS_eq, yS_eq, h1, this, if_neg (by simp [a, b]), if_neg (by simp [a, b])]
  unfold val; rw [h3 _ (Submodule.subset_span ⟨k, a, b, rfl⟩)]
lemma visS_eq {w v v'} {f f' : Φ →ₗ[F] Y} (h1 : L.rho v' = L.rho v)
    (h2 : ∀ k, L.cop (L.rho v) k → L.τ (v' k) = L.τ (v k)) (h3 : Agree (L.visS w v f) f f') :
    L.visS w v' f' = L.visS w v f := by
  unfold visS; congr 1; ext φ
  rw [h1]
  exact exists_congr fun k => and_congr_right fun a => and_congr_right fun b => by rw [(L.visA h1 h2 h3 k a b).1]
lemma same {w v v'} {f f' : Φ →ₗ[F] Y} (non) (h0 : ∀ k, L.cell k → v' k = v k)
    (h2 : ∀ k, L.cop (L.rho v) k → L.τ (v' k) = L.τ (v k)) (h3 : Agree (L.visS w v f) f f') :
    L.rho v' = L.rho v ∧ L.visS w v' f' = L.visS w v f ∧ (∀ k, L.cell k → L.xS w v' non f' k = L.xS w v non f k) ∧
    L.cellS w v' non f' = L.cellS w v non f ∧ L.pf w non (L.yS w v' f') = L.pf w non (L.yS w v f) := by
  have h1 : L.rho v' = L.rho v := by
    funext k; unfold rho; split_ifs with c
    · rw [h0 k c]
    · rfl
  have ey : ∀ j, ¬ L.hid (L.rho v) j → L.yS w v' f' j = L.yS w v f j := fun j b => by
    by_cases a : L.cell j
    · rw [yS_eq, yS_eq, if_pos (.inl a), if_pos (.inl a), h0 j a]
    · exact (L.visA h1 h2 h3 j a b).2
  have ec : ∀ j, L.cop (L.rho v) j → L.τ (L.yS w v' f' j) = L.τ (L.yS w v f j) := fun j c => by
    rw [yS_eq, yS_eq, h1, if_pos (.inr c.1), if_pos (.inr c.1), h2 j c]
  have ex : ∀ k, L.cell k → L.xS w v' non f' k = L.xS w v non f k := fun k a => L.pnt_ch _ _ _ _ _ fun j hj => by
    by_cases c : L.hid (L.rho v) j
    · exact ec j ⟨c, k, fun x => L.hid_tree _ _ x a, hj⟩
    · exact congrArg L.τ (ey j c)
  refine ⟨h1, L.visS_eq h1 h2 h3, ex, ?_, ?_⟩
  · unfold cellS; congr 1; ext φ
    exact exists_congr fun k => and_congr_right fun a => by rw [ex k a]
  · unfold pf; rw [rho_yS, rho_yS, h1]
    congr 3 <;> funext k <;> split_ifs with c
    · rfl
    · exact ey k c
    · exact ec k c
    · rfl
lemma wC_eq (S) {w v v'} {f f' : Φ →ₗ[F] Y} (non) (h0 : ∀ k, L.cell k → v' k = v k)
    (h1 : ∀ k, L.cop (L.rho v) k → L.τ (v' k) = L.τ (v k)) (h2 : Agree (L.visS w v f ⊔ L.cellS w v non f) f f')
    [Fintype (Φ →ₗ[F] Y)] : L.wC S w v' non f' = L.wC S w v non f := by
  obtain ⟨_, a, b, _⟩ := L.same non h0 h1 (h2.mono le_sup_left)
  unfold wC; rw [a]
  refine pw_congr _ _ fun k hk => ?_
  have c := (mem_filter.1 hk).2
  exact ⟨by rw [b k c], by rw [b k c, h0 k c],
    (h2 _ (Submodule.mem_sup_right (Submodule.subset_span ⟨k, c, rfl⟩))).symm⟩
lemma wC_mean [Fintype (Φ →ₗ[F] Y)] (S : Submodule F Φ) (w : (Φ →ₗ[F] Y) → Fin m → D) (ψ : (Φ →ₗ[F] Y) → ℝ)
    (h : ∀ f g, Agree S f g → w g = w f ∧ ψ g = ψ f) (v non) :
    (mean fun f => ψ f * L.wC S (w f) v non f) = mean fun f =>
      if IndepMod (S ⊔ L.visS (w f) v f) (fun k : univ.filter L.cell => L.e (L.xS (w f) v non f k)) then ψ f else 0 := by
  refine pw_mean _ (fun f => S ⊔ L.visS (w f) v f) _ _ ψ fun f g b => ?_
  obtain ⟨a1, a2⟩ := h f g (b.mono le_sup_left)
  obtain ⟨_, a, c, _⟩ := L.same non (fun _ _ => rfl) (fun _ _ => rfl) (b.mono le_sup_right)
  simp only [a1, a]
  exact ⟨trivial, a2, fun k hk => by rw [c k (mem_filter.1 hk).2]; exact ⟨rfl, rfl⟩⟩
end Lay

variable [Fintype Y] [Fintype (Φ →ₗ[F] Y)]
lemma cyl (s : Finset (Fin m)) (a : Fin m → Y) :
    (mean fun v : Fin m → Y => if ∀ k ∈ s, v k = a k then (Fintype.card Y : ℝ) ^ s.card else 0) = 1 := by
  induction s using Finset.induction_on with
  | empty => simpa using mean_const 1
  | insert j s hj ih =>
    rw [mean_update j, ← ih]
    congr 1; funext v
    have : ∀ y, (∀ k ∈ insert j s, Function.update v j y k = a k) ↔ y = a j ∧ ∀ k ∈ s, v k = a k := fun y => by
      rw [forall_mem_insert, Function.update_self]
      exact and_congr_right fun _ => forall₂_congr fun k hk => by
        rw [Function.update_of_ne (fun e : k = j => hj (e ▸ hk))]
    simp only [this]
    unfold mean
    rw [div_eq_iff cardY_pos.ne', card_insert_of_notMem hj, pow_succ]
    by_cases c : ∀ k ∈ s, v k = a k
    · rw [if_pos c, sum_eq_single (a j) (fun y _ h => if_neg fun x => h x.1) (by simp), if_pos ⟨rfl, c⟩]
    · rw [if_neg c, zero_mul]; exact sum_eq_zero fun y _ => if_neg fun x => c x.2

lemma info [Module.Finite F Φ] [Fintype W] (e : W → Φ) (he : LinearIndependent F e) (U : Submodule F Φ) :
    ∃ B : Finset W, B.card ≤ Module.finrank F U ∧ ∀ (s : Finset (Fin m)) (x : Fin m → W), (∀ k ∈ s, ∀ k' ∈ s, x k = x k' → k = k') →
      (∀ k ∈ s, x k ∉ B) → IndepMod U fun k : s => e (x k) := by
  obtain ⟨B, b1, b2⟩ := cover e he 0 U
  refine ⟨B, by simpa using b1, fun s x hx hs c hc => ?_⟩
  funext k
  by_contra ne
  refine b2 ((univ.erase k).image fun i : s => x i) ∅ (x k) (disjoint_left.2 fun z hz => ?_) (hs k k.2) (by simp)
    (fun hz => ?_) (by simp) ((Submodule.smul_mem_iff _ ne).1 ?_)
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hz; exact hs i i.2
  · obtain ⟨i, hi, ei⟩ := mem_image.1 hz; exact ne_of_mem_erase hi (Subtype.ext (hx _ i.2 _ k.2 ei))
  · rw [← add_sum_erase univ _ (mem_univ k)] at hc
    have t : ∑ i ∈ univ.erase k, c i • e (x i) ∈ U ⊔ spanPts F e (((univ.erase k).image fun i : s => x i) ∪ ∅) :=
      sum_mem fun i hi => Submodule.smul_mem _ _ (Submodule.mem_sup_right (mem_spanPts
        (mem_union_left _ (mem_image.2 ⟨i, hi, rfl⟩))))
    simpa using sub_mem (Submodule.mem_sup_left hc) t

section Eval
variable {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
def E5 (ψ : α → β → γ → δ → ε → ℝ) : ℝ :=
  mean fun a => mean fun b => mean fun c => mean fun d => mean fun e => ψ a b c d e
variable {ψ ψ' : α → β → γ → δ → ε → ℝ}
lemma E5_last (h : ∀ a b c d, mean (ψ a b c d) ≤ mean (ψ' a b c d)) : E5 ψ ≤ E5 ψ' :=
  mean_le fun a => mean_le fun b => mean_le fun c => mean_le fun d => h a b c d
lemma E5_fourth (h : ∀ a b c e, (mean fun d => ψ a b c d e) ≤ mean fun d => ψ' a b c d e) : E5 ψ ≤ E5 ψ' :=
  mean_le fun a => mean_le fun b => mean_le fun c => by
    rw [mean_comm, mean_comm (ψ' a b c)]; exact mean_le fun e => h a b c e
lemma rot4 (ψ : β → γ → δ → ε → ℝ) : (mean fun b => mean fun c => mean fun d => mean fun e => ψ b c d e) =
    mean fun c => mean fun d => mean fun e => mean fun b => ψ b c d e := by
  rw [mean_comm]; congr 1; funext c; rw [mean_comm]; congr 1; funext d; rw [mean_comm]
lemma E5_second (h : ∀ a c d e, (mean fun b => ψ a b c d e) ≤ mean fun b => ψ' a b c d e) : E5 ψ ≤ E5 ψ' :=
  mean_le fun a => by
    rw [rot4, rot4 (ψ' a)]; exact mean_le fun c => mean_le fun d => mean_le fun e => h a c d e
lemma E5_rot (ψ : α → β → γ → δ → ε → ℝ) : E5 ψ = E5 fun b c d e a => ψ a b c d e := by
  unfold E5; rw [mean_comm]; congr 1; funext b; exact rot4 _
lemma E5_first (h : ∀ b c d e, (mean fun a => ψ a b c d e) ≤ mean fun a => ψ' a b c d e) : E5 ψ ≤ E5 ψ' := by
  rw [E5_rot, E5_rot ψ']; exact E5_last h
lemma E5_le (h : ∀ a b c d e, ψ a b c d e ≤ ψ' a b c d e) : E5 ψ ≤ E5 ψ' := E5_last fun a b c d => mean_le (h a b c d)
lemma E5_add : (E5 fun a b c d e => ψ a b c d e + ψ' a b c d e) = E5 ψ + E5 ψ' := by simp only [E5, mean_add]
lemma E5_sub : (E5 fun a b c d e => ψ a b c d e - ψ' a b c d e) = E5 ψ - E5 ψ' := by simp only [E5, mean_sub]
lemma E5_cmul (r : ℝ) : (E5 fun a b c d e => r * ψ a b c d e) = r * E5 ψ := by simp only [E5, mean_cmul]
lemma E5_sum {ι} (s : Finset ι) (ψ : ι → α → β → γ → δ → ε → ℝ) :
    (E5 fun a b c d e => ∑ i ∈ s, ψ i a b c d e) = ∑ i ∈ s, E5 (ψ i) := by simp only [E5, mean_sum]
/-- a union bound over the points of a set B of size ≤ T -/
lemma E5_union [Fintype W] (c : α → β → γ → δ → ε → ℝ) (c0 : ∀ a b c' d e, 0 ≤ c a b c' d e)
    (B : α → β → γ → δ → ε → Finset W) (T : ℕ) (hT : ∀ a b c d e, (B a b c d e).card ≤ T)
    (H : W → α → β → γ → δ → ε → Prop) (η : ℝ) (h0 : 0 ≤ η)
    (h : ∀ x, (E5 fun a b c' d e => if H x a b c' d e then (if x ∈ B a b c' d e then c a b c' d e else 0) else 0) ≤
      E5 fun a b c' d e => η * if x ∈ B a b c' d e then c a b c' d e else 0) :
    (E5 fun a b c' d e => if ∃ x ∈ B a b c' d e, H x a b c' d e then c a b c' d e else 0) ≤ T * η * E5 c := by
  refine le_trans (E5_le ?_) ((E5_sum univ _).le.trans ((sum_le_sum fun x _ => h x).trans ?_))
  · intro a b c' d e
    have nn : ∀ x ∈ (univ : Finset W), 0 ≤ (if H x a b c' d e then
        (if x ∈ B a b c' d e then c a b c' d e else 0) else 0) := fun x _ => by
      split_ifs <;> simp [c0]
    split_ifs with k
    · obtain ⟨x, k1, k2⟩ := k
      simpa [k1, k2] using single_le_sum nn (mem_univ x)
    · exact sum_nonneg nn
  · rw [← E5_sum, ← E5_cmul]
    refine E5_le fun a b c' d e => ?_
    rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm η]
    have : ((B a b c' d e).card : ℝ) ≤ T := by exact_mod_cast hT a b c' d e
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this h0) (c0 _ _ _ _ _)
end Eval
end LowDegreeOracle.SimDistance
