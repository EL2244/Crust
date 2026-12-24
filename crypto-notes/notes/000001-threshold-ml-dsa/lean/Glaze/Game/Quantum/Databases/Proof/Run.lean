import Glaze.Game.Quantum.Databases.Proof.Weight
/-! # The induction over the player, with both oracles compressed -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Glaze.Game.Quantum.Databases.Proof
open Classical Common Matrix Function _root_.Quantum _root_.Quantum.Extract Induct Reset
open scoped ENNReal
variable {C C' T Q X Y W α σ ι : Type} {R : Q → Type} {S : Regs} (pick : X → Option C')

/-- A call at a point that `pick` names goes to a cell of the second compressed oracle. All other calls pass on. -/
def route : (y : Q ⊕ X) → Code C' Unit W (Two R fun _ : X => W) (Two R (fun _ : X => W) y)
  | .inl y => .ask (.other (.inl y)) .ret
  | .inr x => (pick x).elim (.ask (.other (.inr x)) .ret) fun c => .ask (.hash c) .ret
/-- A tree with two families of calls, as a player of the second oracle. -/
def outer : Tree S (Q ⊕ X) (Two R fun _ => W) α → Player S C' Unit W (Two R fun _ : X => W) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => outer (k b)
  | .ask y k => after (route pick y) fun r => outer (k r)
  | .act m op k => .act m op fun i => outer (k i)
  | .layer l f k => .layer l (fun x => (f x).via (route pick)) (outer k)
theorem join [Fintype ι] (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {r u Y' Z : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (b : ∑ i, y i = Y') (c : √(∑ i, x i + u * Y') + r * √Y' ≤ Z) :
    ∑ i, ENNReal.ofReal ((√(x i + u * y i) + r * √(y i)) ^ 2) ≤ .ofReal (Z ^ 2) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine ENNReal.ofReal_le_ofReal ((Induct.sum_sq_le _ y (fun i => add_nonneg (hx i) (mul_nonneg hu (hy i))) hy hr (le_of_eq ?_) b).trans
    (pow_le_pow_left₀ (by positivity) c 2))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, b]
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] [Fintype C'] [LinearOrder C'] [Fintype W] [Inhabited W]
variable (mark : C → Y → T)
/-- The player with both databases inside. -/
def twice (t : Twofold S C T Y X W R α) (L : Finset C) (L' : Finset C') : Tree (Nested S C Y C' W) (Q ⊕ X) (Two R fun _ => W) α :=
  compress (fun _ _ => ()) (outer pick (compress mark t L)) L'
variable (host : (x : Q ⊕ X) → σ → PMF (Two R (fun _ : X => W) x × σ)) (val) (V : α × σ → ℝ≥0∞) (L : Finset C) (L' : Finset C')
  (φ : (Nested S C Y C' W).Basis → ℂ) (s : σ)
theorem twice_hash (c) (k : Y → Twofold S C T Y X W R α) : (twice pick mark (.ask (.hash c) k) L L').form host val V φ s =
    ∑ v, (twice pick mark (k (v.elim id id)) (insert c L) L').form host val V (onOwn (look L c v) *ᵥ φ) s :=
  Equiv.sum_comp _ fun v => (twice pick mark (k (Sum.elim id id v)) (insert c L) L').form host val V (onOwn (look L c v) *ᵥ φ) s
theorem twice_extract (τ) (k : Option C → Twofold S C T Y X W R α) : (twice pick mark (.ask (.extract τ) k) L L').form host val V φ s =
    ∑ v, (twice pick mark (k v) L L').form host val V (onOwn (onDB (part (first mark τ · = v))) *ᵥ φ) s :=
  Equiv.sum_comp _ fun v => (twice pick mark (k v) L L').form host val V (onOwn (onDB (part (first mark τ · = v))) *ᵥ φ) s
theorem twice_pass {x} (h : pick x = none) (k : W → Twofold S C T Y X W R α) :
    (twice pick mark (.ask (.other (.inr x)) k) L L').form host val V φ s =
      ∑' r, host (.inr x) s r * (twice pick mark (k r.1) L L').form host val V φ r.2 := by
  simp only [twice, compress, outer, route, h]; rfl
theorem twice_read {x c} (h : pick x = some c) (k : W → Twofold S C T Y X W R α) :
    (twice pick mark (.ask (.other (.inr x)) k) L L').form host val V φ s =
      ∑ v, (twice pick mark (k (v.elim id id)) L (insert c L')).form host val V (look L' c v *ᵥ φ) s := by
  simp only [twice, compress, outer, route, h]; exact Induct.form_measuring ..
theorem twice_layer (l f) (k : Twofold S C T Y X W R α) : ∃ (g : S.X → Code C' Unit W (Two R fun _ : X => W) S.V) (v : S.X → S.V),
    (twice pick mark (.layer l f k) L L').form host val V φ s = (twice pick mark k L L').form host val V
      (shift (S := Nested S C Y C' W) l v (query (S := regs S C Y) L' l g *ᵥ (onOwn (query L l f) *ᵥ φ))) s :=
  ⟨_, _, (Fin.sum_univ_one _).trans (form_layer ..)⟩
theorem mass_onOwn {op : ι → Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ} [Fintype ι] (h : ∀ χ, ∑ i, mass (op i *ᵥ χ) = mass χ) :
    ∑ i, mass (onOwn (op i) *ᵥ φ) = mass φ := by
  simp only [mass_row (onOwn _ *ᵥ φ), mass_row φ, row_onOwn]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun D _ => h _
/-- The gain in the root: layers on the challenges, and all queries of digests. -/
def gain (ρ ε : ℝ) (q d h : ℕ) : ℝ := Real.pi * √(d * q * ε) + 6 * (q + h) * √ρ
theorem gain_nonneg (ρ ε q d h) : 0 ≤ gain ρ ε q d h := by unfold gain; positivity
theorem gain_layer {ρ ε : ℝ} (hε : 0 ≤ ε) (q d h k : ℕ) :
    gain ρ ε q d h + k * (6 * √ρ) + Real.pi * √ε * √k ≤ gain ρ ε (q + k) (d + 1) h := by
  have := mul_le_mul_of_nonneg_left (root_step q d k) (show 0 ≤ Real.pi * √ε by positivity)
  unfold gain
  rw [Real.sqrt_mul' _ hε, Real.sqrt_mul' _ hε]
  push_cast at this ⊢; linarith
variable {B U} {e : C' → X} {n k l : ℕ} {ρ ε a b : ℝ} {J : Finset Bool} {mark pick}
theorem rarely_run (g : Graded mark B U n k l ρ ε) (he : ∀ x c, pick x = some c → e c = x) (hJ : true ∈ J) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (seen : ∀ E L c (φ : (Nested S C Y C' W).Basis → ℂ), √(∑ v, weight B U e J E (insert c L) (look L c v *ᵥ φ)) ≤
      √(weight B U e J E L φ + a * mass φ) + b * √(mass φ)) {ok} (val) (bad : α → Prop) (t : Twofold S C T Y X W R α) :
    ∀ {q d h₁ q' d' l' q'' d'' h₂ m m' : ℕ} L L' E H G H' (φ : (Nested S C Y C' W).Basis → ℂ) s, t.Caps (· matches .hash _) ok q d h₁ →
    t.Caps (· matches .extract _) ok q' d' l' → t.Caps (· matches .other (.inr _)) ok q'' d'' h₂ →
    Extract.Ends (fun r => bad r.1 → (∀ g ∈ r.2.2.2, ∀ g' ∈ r.2.2.2, g.1 = g'.1 → g.2 = g'.2) → ∀ D, (∀ v ∈ r.2.2.1, D v.1 = some v.2) →
      B r.2.1 D ∨ ∃ g ∈ r.2.2.2, U g.1 g.2 D) (noted t E H G) →
    Kept m L H φ → Extract.Within m' φ → Holds L' H' φ → (∀ g ∈ G, ∀ c, pick g.1 = some c → (c, g.2) ∈ H') →
    m + q + h₁ ≤ n → m' + q + h₂ ≤ k → E.length + l' ≤ l →
    (twice pick mark (noted t E H G) L L').form host val (Textbook.ind fun r => bad r.1.1 ∧ ∀ g ∈ r.1.2.2.2, pick g.1 ≠ none) φ s ≤
      .ofReal ((√(weight B U e J E L' φ + h₂ * a * mass φ) + (√J.card * gain ρ ε q d h₁ + h₂ * b) * √(mass φ)) ^ 2) := by
  have pos (q d h₁ h₂ : ℕ) : 0 ≤ √J.card * gain ρ ε q d h₁ + h₂ * b := by have := gain_nonneg ρ ε q d h₁; positivity
  have up {x x' δ : ℝ} (h₂ : ℕ) (φ : (Nested S C Y C' W).Basis → ℂ) (hx : 0 ≤ x) (hx' : 0 ≤ x') (hδ : 0 ≤ δ) (h : √x' ≤ √x + δ) :
      √(x' + h₂ * a * mass φ) ≤ √(x + h₂ * a * mass φ) + δ :=
    Compressed.sqrt_shift _ _ _ _ hx hx' hδ (mul_nonneg (by positivity) (mass_nonneg _)) h
  have wn {ι : Type} [Fintype ι] {E : ι → _} {L : ι → _} {φ : ι → (Nested S C Y C' W).Basis → ℂ} :
      0 ≤ ∑ i, weight B U e J (E i) (L i) (φ i) := Finset.sum_nonneg fun _ _ => weight_nonneg
  induction t with
  | ret x =>
    intro q d h₁ q' d' l' q'' d'' h₂ m m' L L' E H G H' φ s _ _ _ ends u u' holds link _ _ _
    simp only [noted, twice, compress, outer, Tree.form, Textbook.ind]
    split_ifs with miss
    · have : pk (Hit B U e true E L') φ = φ := funext fun z => by
        rw [pk]
        by_cases hz : φ z = 0
        · rw [hz, ite_self]
        have cell (g) (hg : g ∈ G) : ∃ c, pick g.1 = some c ∧ db z c = some g.2 := by
          obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (miss.2 g hg)
          exact ⟨c, hc, (holds _ (link g hg c hc)).2 z hz⟩
        refine if_pos ((ends miss.1 (fun g hg g' hg' x => ?_) _ fun v hv => ((u (db z)).2 v hv).2 (own z) hz).imp id fun ⟨g, hg, r⟩ => ?_)
        · obtain ⟨c, a₁, a₂⟩ := cell g hg
          obtain ⟨c', b₁, b₂⟩ := cell g' hg'
          obtain rfl : c = c' := Option.some_injective _ (a₁.symm.trans (x ▸ b₁))
          exact Option.some_injective _ (a₂.symm.trans b₂)
        · obtain ⟨c, a₁, a₂⟩ := cell g hg
          exact ⟨c, g.2, a₂, nofun, by rwa [he _ _ a₁]⟩
      have w : mass φ ≤ weight B U e J E L' φ := by
        conv_lhs => rw [← this]
        exact Finset.single_le_sum (f := fun b => mass (pk (Hit B U e b E L') φ)) (fun _ _ => mass_nonneg _) hJ
      rw [one_mul]
      refine ENNReal.ofReal_le_ofReal ((Real.sq_sqrt (mass_nonneg φ)).symm.le.trans ?_)
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_le_of_nonneg (Real.sqrt_le_sqrt (le_add_of_le_of_nonneg w ?_)) ?_) 2
      · exact mul_nonneg (by positivity) (mass_nonneg _)
      · exact mul_nonneg (pos ..) (Real.sqrt_nonneg _)
    · simp
  | draw p f ih =>
    intro q d h₁ q' d' l' q'' d'' h₂ m m' L L' E H G H' φ s c1 c2 c3 ends u u' holds link e1 e2 e3
    exact (wsum_le fun x hx => ih x L L' E H G H' φ s (c1 x hx) (c2 x hx) (c3 x hx) (ends x hx) u u' holds link e1 e2 e3).trans
      (psum_const p _).le
  | ask x f ih =>
    intro q d h₁ q' d' l' q'' d'' h₂ m m' L L' E H G H' φ s c1 c2 c3 ends u u' holds link e1 e2 e3
    rcases x with c | τ | x | x
    · obtain ⟨h₁, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h₁ from c1.1)
      rw [noted, twice_hash]
      refine (Finset.sum_le_sum fun v _ => ih _ _ L' E _ G H' _ s (c1.2 _) (c2.2 _) (c3.2 _) (ends _)
        (u.onOwn fun χ a b => ⟨a.look L c v, b.look c v⟩) (((sparse C' Unit Q W R _ φ m' L').2 u').2.2.2.1 _) (holds.onOwn _) link
        (by simp; omega) e2 e3).trans ?_
      refine join _ _ (fun _ => weight_nonneg) (fun _ => mass_nonneg _) (pos ..) (by positivity)
        (mass_onOwn φ (sum_mass_look L c)) ?_
      have := up h₂ φ weight_nonneg wn (by positivity) (weight_hash (e := e) (J := J) (E := E) (L := L') g (by omega) u u' (by omega) c (by omega))
      simp only [Bool.toNat_true, Nat.add_sub_cancel, Bool.toNat_false, Nat.sub_zero, gain] at this ⊢
      push_cast; linarith
    · obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l' from c2.1)
      rw [noted, twice_extract]
      refine (Finset.sum_le_sum fun v _ => ih _ L L' _ H G H' _ s (c1.2 _) (c2.2 _) (c3.2 _) (ends _)
        (u.onOwn fun χ a b => ⟨a.part _, b.pj _⟩) (((sparse C' Unit Q W R _ φ m' L').2 u').2.2.2.1 _) (holds.onOwn _) link
        e1 e2 (by simp; omega)).trans ?_
      refine join _ _ (fun _ => weight_nonneg) (fun _ => mass_nonneg _) (pos ..) (by positivity)
        (mass_onOwn φ (sum_mass_pj (first mark τ))) ?_
      have := up h₂ φ weight_nonneg wn le_rfl ((weight_extract (e := e) (J := J) (E := E) (L := L') (φ := φ) g τ).trans_eq (add_zero _).symm)
      simpa using this
    · exact (wsum_le fun r _ => ih r.1 L L' E H G H' φ r.2 (c1.2 _) (c2.2 _) (c3.2 _) (ends _) u u' holds link e1 e2 e3).trans
        (psum_const (host (.inl x) s) _).le
    · rw [noted]
      cases p : pick x with
      | none =>
        rw [twice_pass _ _ _ _ _ _ _ _ _ p]
        refine (wsum_le fun r _ => ih r.1 L L' E H _ H' φ r.2 (c1.2 _) (c2.2 _)
          ((c3.2 _).mono (fun _ => id) le_rfl le_rfl (Nat.sub_le _ _)) (ends _) u u' holds (fun g hg c hc => ?_) e1 e2 e3).trans
          (psum_const (host (.inr x) s) _).le
        rcases List.mem_cons.1 hg with rfl | hg
        exacts [(nomatch p.symm.trans hc), link g hg c hc]
      | some c =>
        obtain ⟨h₂, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h₂ from c3.1)
        rw [twice_read _ _ _ _ _ _ _ _ _ p]
        refine (Finset.sum_le_sum fun v _ => ih _ L _ E H _ _ (look L' c v *ᵥ φ) s (c1.2 _) (c2.2 _) (c3.2 _) (ends _)
          (u.onDB _) (u'.look L' c v) (holds.look c v) (fun g hg c' hc => ?_) e1 (by simp; omega) e3).trans ?_
        · rcases List.mem_cons.1 hg with rfl | hg
          · rw [p] at hc; cases hc; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (link g hg c' hc)
        refine join _ _ (fun _ => weight_nonneg) (fun _ => mass_nonneg _) (pos ..) (by positivity) (sum_mass_look L' c φ) ?_
        have := up h₂ φ (add_nonneg weight_nonneg (mul_nonneg ha (mass_nonneg _))) wn (by positivity) (seen E L' c φ)
        rw [show weight B U e J E L' φ + a * mass φ + h₂ * a * mass φ = weight B U e J E L' φ + (h₂ + 1 : ℕ) * a * mass φ by
          push_cast; ring] at this
        simp only [Bool.toNat_true, Nat.add_sub_cancel, Bool.toNat_false, Nat.sub_zero] at this ⊢
        push_cast at this ⊢; linarith
  | act m₀ op f ih =>
    intro q d h₁ q' d' l' q'' d'' h₂ m m' L L' E H G H' φ s c1 c2 c3 ends u u' holds link e1 e2 e3
    refine (Finset.sum_le_sum fun i _ => ih i L L' E H G H' _ s (c1.2 i) (c2.2 i) (c3.2 i) (ends i)
      (u.onOwn fun χ a b => ⟨((sparse C T Q Y R S χ m L).2 a).2.2.2.1 _, b.onOwn _⟩)
      (((sparse C' Unit Q W R _ φ m' L').2 u').2.2.2.1 _) (holds.onOwn _) link e1 e2 e3).trans ?_
    refine join _ _ (fun _ => weight_nonneg) (fun _ => mass_nonneg _) (pos ..) (by positivity) (mass_onOwn φ (sum_mass_onOwn c1.1)) ?_
    have := up h₂ φ weight_nonneg wn le_rfl ((weight_act (B := B) (U := U) (e := e) (J := J) (E := E) (L := L') (φ := φ) c1.1).trans_eq
      (add_zero _).symm)
    simpa using this
  | layer l₀ f t ih =>
    intro q d h₁ q' d' l' q'' d'' h₂ m m' L L' E H G H' φ s c1 c2 c3 ends u u' holds link e1 e2 e3
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' c1.2.1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' c1.2.2.1
    obtain ⟨f', v, eq⟩ := twice_layer pick mark host val (Textbook.ind fun r => bad r.1.1 ∧ ∀ g ∈ r.1.2.2.2, pick g.1 ≠ none) L L' φ s l₀ f
      (noted t E H G)
    rw [noted, eq]
    set χ := onOwn (query L l₀ f) *ᵥ φ
    have k₁ : Kept (m + l₀.card) L H χ := u.onOwn fun χ a b => ⟨a.query L l₀ f, b.query l₀ f⟩
    have w₁ : Extract.Within m' χ := ((sparse C' Unit Q W R _ φ m' L').2 u').2.2.2.1 _
    have mχ : mass χ = mass φ := by simpa using mass_onOwn φ (op := fun _ : Unit => query L l₀ f) fun χ => by simp [mass_query]
    refine (ih (m' := m' + l₀.card) L L' E H G H' _ s c1.2.2.2 c2.2.2.2 c3.2.2.2 ends ((k₁.query L' l₀ f').shift _ _)
      (((sparse C' Unit Q W R (regs S C Y) _ _ L').2 (w₁.query (S := regs S C Y) L' l₀ f')).2.2.2.2 _ _)
      (((holds.onOwn _).query (S := regs S C Y) l₀ f').shift _ _) link
      (by simp; omega) (by simp; omega) e3).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (pos ..) (Real.sqrt_nonneg _))) ?_ 2))
    have a₁ := up h₂ φ weight_nonneg weight_nonneg (by positivity)
      (weight_query (e := e) (J := J) (E := E) (L := L') g (by omega) u u' (by omega) l₀ f (by omega))
    have a₂ := up h₂ φ weight_nonneg weight_nonneg (by positivity) (weight_layer (e := e) (J := J) (E := E) (L := L') (φ := χ) g l₀ f')
    have a₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gain_layer (ρ := ρ) g.signs.2 q d h₁ l₀.card)
      (Real.sqrt_nonneg J.card)) (Real.sqrt_nonneg (mass φ))
    rw [mχ] at a₂
    simp only [weight, mass_pk_shift] at a₁ a₂ ⊢
    rw [mass_shift, mass_query, mχ]
    simp only [Nat.add_sub_cancel]; linarith
end Glaze.Game.Quantum.Databases.Proof
