import OneRun.Chains
import OneRun.OracleModel
/-! The lift with an oracle, reductions that pass queries on, and their budgets. -/
open Finset QuantumRewinding
noncomputable section
namespace OneRun
open Classical

variable {X Y F Q A O Q' A' α β : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem OProg.ex_bind (h : X → Y) (p : OProg X Y F α) (g : α → OProg X Y F β) (f : β → Reg (X × Y) F → ℝ) : ∀ ψ,
    ((p.bind g).fix h).ex f ψ = (p.fix h).ex (fun a φ => ((g a).fix h).ex f φ) ψ := by
  induction p with
  | ret a => intro ψ; simp [bind, fix]
  | act p w k ih => intro ψ; simp only [bind, fix, Prog.ex_bind, ih]
  | query k ih => intro ψ; simp only [bind, fix, Prog.ex_bind, ih]
  | look x k ih => exact ih _

namespace OAttacker
variable (𝒜 : OAttacker X Y Q A) (h : X → Y)

theorem play_fix (G : OGame X Y Q A O) (f : O × 𝒜.M → Reg (X × Y) 𝒜.F → ℝ) : ∀ m ψ,
    ((𝒜.play G m).fix h).ex f ψ = ((𝒜.fix h).play (G.fix h) m).ex f ψ := by
  induction G with
  | done o => intros; rfl
  | coin μ k ih =>
    intro m ψ
    exact (Prog.ex_bind _ _ _ _).trans ((Finset.sum_congr rfl fun _ _ => ih _ _ _).trans
      (Prog.ex_bind μ.toss (fun x => (𝒜.fix h).play ((k x).fix h) m) f ψ).symm)
  | ask q k ih =>
    intro m ψ
    exact (OProg.ex_bind _ _ _ _ _).trans ((Finset.sum_congr rfl fun _ _ => ih _ _ _).trans
      (Prog.ex_bind ((𝒜.fix h).step m q) (fun r => (𝒜.fix h).play ((k r.2).fix h) r.1) f ψ).symm)
  | look x k ih => exact ih _

theorem play_under (G : Game Q A O) (f : O × 𝒜.M → Reg (X × Y) 𝒜.F → ℝ) : ∀ m ψ,
    (𝒜.shown.play (G.under h) m).ex f ψ = ((𝒜.fix h).play G m).ex f ψ := by
  induction G with
  | done o => intros; rfl
  | coin μ k ih =>
    intro m ψ
    exact (Prog.ex_bind _ _ _ _).trans ((Finset.sum_congr rfl fun _ _ => ih _ _ _).trans
      (Prog.ex_bind μ.toss (fun x => (𝒜.fix h).play (k x) m) f ψ).symm)
  | ask q k ih =>
    intro m ψ
    exact (Prog.ex_bind (𝒜.shown.step m (h, q)) (fun r => 𝒜.shown.play ((k r.2).under h) r.1) f ψ).trans
      ((Finset.sum_congr rfl fun _ _ => ih _ _ _).trans
      (Prog.ex_bind ((𝒜.fix h).step m q) (fun r => (𝒜.fix h).play (k r.2) r.1) f ψ).symm)

theorem pr_under (G : Game Q A O) (P : O → Prop) : 𝒜.shown.pr (G.under h) P = (𝒜.fix h).pr G P :=
  (Attacker.pr_v _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => 𝒜.play_under h G
    (fun r x => ‖x‖ ^ 2 * if P r.1 then 1 else 0) (𝒜.start.out i) (𝒜.start.K i 1)) ((𝒜.fix h).pr_v G P).symm)
end OAttacker

omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem Game.val_under (h : X → Y) (τ : Strategy ((X → Y) × Q) A) (G : Game Q A O) (f : O → ℝ) : ∀ c : Conv Q A,
    (G.under h).val τ (c.map fun e => ((h, e.1), e.2)) f =
      G.val (fun c q => τ (c.map fun e => ((h, e.1), e.2)) (h, q)) c f := by
  induction G with
  | done o => intro; rfl
  | coin μ k ih => intro c; simp only [under, val, ih]
  | ask q k ih => intro c; exact ih _ ((q, _) :: c)

omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem Game.Turns.under (h : X → Y) {G : Game Q A O} : ∀ {n}, G.Turns n → (G.under h).Turns n := by
  induction G with
  | done o => intros; trivial
  | coin μ k ih => exact fun t i => ih _ (t i)
  | ask q k ih => exact fun t => ⟨t.1, fun a => ih a (t.2 a)⟩

theorem OAttacker.mixture [Fintype Q] [Fintype A] [Nonempty A] (𝒜 : OAttacker X Y Q A) (n : ℕ) :
    ∃ μ : Law ((X → Y) → Strategy Q A), ∀ (h : X → Y) (O : Type) (G : Game Q A O), G.Turns n → ∀ P,
      (𝒜.fix h).pr G P = μ.ex fun σ => (σ h).pr G P := by
  let ν := 𝒜.shown.mixture (early _ _ n)
  refine ⟨{ I := ν.I, w := ν.w, prob := ν.prob
            val := fun i h c q => ν.val i (c.map fun e => ((h, e.1), e.2)) (h, q) }, fun h O G t P => ?_⟩
  rw [← 𝒜.pr_under, 𝒜.shown.pr_mixture _ _ ((t.under h).inside (n := n) (by simp))]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (Game.val_under h _ G _ [])

theorem OAttacker.linear_le [Fintype A] [Nonempty A] (𝒜 : OAttacker X Y Q A) {ι J : Type} [Fintype ι]
    (ρ : ι → Law J) (h : ι → J → X → Y) (T : ι → J → Trial Q A) (c : ι → ℝ) (b : ℝ)
    (rel : ∀ σ : (X → Y) → Strategy Q A, ∑ i, c i * (ρ i).ex (fun j => (T i j).cl (σ (h i j))) ≤ b) :
    ∑ i, c i * (ρ i).ex (fun j => (T i j).qu (𝒜.fix (h i j))) ≤ b := by
  obtain ⟨μ, e⟩ := mixture_family (fun p : Σ i, (ρ i).I => let j := (ρ p.1).val p.2
    ⟨(T p.1 j).G.under (h p.1 j), (T p.1 j).P⟩) 𝒜.shown
  let σ : Strategy ((X → Y) × Q) A → (X → Y) → Strategy Q A := fun τ h c q => τ (c.map fun e => ((h, e.1), e.2)) (h, q)
  have : ∀ i, (ρ i).ex (fun j => (T i j).qu (𝒜.fix (h i j))) = μ.ex fun τ => (ρ i).ex fun j => (T i j).cl (σ τ (h i j)) :=
    fun i => ((ρ i).ex_congr fun j => (𝒜.pr_under _ _ _).symm.trans ((e ⟨i, j⟩).trans
      (μ.ex_congr (g := fun τ => (T i ((ρ i).val j)).cl (σ τ (h i ((ρ i).val j)))) fun _ =>
        Game.val_under _ _ _ _ []))).trans ((ρ i).ex_comm μ fun j τ => (T i j).cl (σ τ (h i j)))
  simp only [this, ← Law.ex_cmul, ← Law.ex_sum]
  exact (μ.ex_mono fun i => by simpa only [← Law.ex_cmul] using rel _).trans_eq (μ.ex_const b)

theorem OReduction.pass (R : OReduction X Y Q A Q' A') (𝒜 : OAttacker X Y Q A) (C : Trial ((X → Y) × Q') A') :
    C.qu (R.shown.around 𝒜.shown) = C.qu (R.around 𝒜).shown := by
  obtain ⟨G, P⟩ := C
  have : ∀ f m (ψ : Reg (X × Y) 𝒜.F), (R.shown.around 𝒜.shown).v G f m ψ = (R.around 𝒜).shown.v G f m ψ := by
    intro f
    induction G with
    | done o => intros; rfl
    | coin μ k ih =>
      intro m ψ
      exact (Attacker.v_coin _ _ _ _ _ _).trans ((μ.ex_congr fun i => ih _ m ψ).trans
        ((R.around 𝒜).shown.v_coin μ k f m ψ).symm)
    | ask q k ih =>
      intro m ψ
      let g : (R.S × A') × 𝒜.M → Reg (X × Y) 𝒜.F → ℝ := fun r φ => (R.around 𝒜).shown.v (k r.1.2) f (r.1.1, r.2) φ
      have e1 : (R.shown.around 𝒜.shown).v (.ask q k) f m ψ =
          (𝒜.shown.play (((R.step m.1 q.2).fix q.1).under q.1) m.2).ex g ψ :=
        (Attacker.v_ask _ _ _ _ _ _).trans (Finset.sum_congr rfl fun _ _ => ih _ _ _)
      have e2 : (R.around 𝒜).shown.v (.ask q k) f m ψ = ((𝒜.play (R.step m.1 q.2) m.2).fix q.1).ex g ψ :=
        ((R.around 𝒜).shown.v_ask q k f m ψ).trans ((OProg.ex_bind q.1 (𝒜.play (R.step m.1 q.2) m.2)
          (fun r => .ret ((r.1.1, r.2), r.1.2)) (fun r φ => (R.around 𝒜).shown.v (k r.2) f r.1 φ) ψ).trans
          (Finset.sum_congr rfl fun _ _ => Prog.ex_one _ _ _ _))
      exact e1.trans ((𝒜.play_under _ _ g _ ψ).trans ((𝒜.play_fix _ _ g _ ψ).symm.trans e2.symm))
  exact (Attacker.pr_v _ _ _).trans ((Finset.sum_congr rfl fun _ _ => this _ _ _).trans ((R.around 𝒜).shown.pr_v G P).symm)

/-! ### Steps for each table -/

section steps
omit [Fintype X] [Fintype Y] [AddCommGroup Y]

/-- The strategy τ when every message names the table h. -/
def Strategy.at (τ : Strategy ((X → Y) × Q) A) (h : X → Y) : Strategy Q A :=
  fun c q => τ (c.map fun e => ((h, e.1), e.2)) (h, q)

theorem Game.pr_drawn {J : Type} (ρ : Law J) (h : J → X → Y) (G : J → Game Q A O) (τ : Strategy ((X → Y) × Q) A)
    (P : O → Prop) : τ.pr (Game.drawn ρ h G) P = ρ.ex fun j => (τ.at (h j)).pr (G j) P :=
  ρ.ex_congr (f := fun j => τ.pr ((G j).under (h j)) P) (g := fun j => (τ.at (h j)).pr (G j) P)
    fun i => Game.val_under (h (ρ.val i)) τ (G (ρ.val i)) _ []

theorem Game.bind_under {O' : Type} (h : X → Y) (G : Game Q A O) (g : O → Game Q A O') :
    (G.under h).bind (fun o => (g o).under h) = (G.bind g).under h := by
  induction G with
  | done o => rfl
  | coin μ k ih => simp only [under, bind, ih]
  | ask q k ih => simp only [under, bind, ih]

theorem OReduction.inside_under (R : OReduction X Y Q A Q' A') (h : X → Y) (C : Game Q' A' O) :
    ∀ s, R.shown.inside (C.under h) s = ((R.fix h).inside C s).under h := by
  induction C with
  | done o => intro; rfl
  | coin μ k ih => intro s; exact congrArg (Game.coin μ) (funext fun x => ih x s)
  | ask q k ih =>
    intro s
    exact (congrArg (((R.step s q).fix h).under h).bind (funext fun r => ih r.2 r.1)).trans (Game.bind_under h _ _)

theorem OReduction.on_drawn {J : Type} (R : OReduction X Y Q A Q' A') (ρ : Law J) (h : J → X → Y) (C : J → Game Q' A' O)
    (P : O → Prop) : R.shown.on ⟨.drawn ρ h C, P⟩ = ⟨.drawn ρ h fun j => (R.fix (h j)).inside (C j) R.s₀, P⟩ :=
  congrArg (Trial.mk · P) (congrArg (Game.coin ρ) (funext fun j => R.inside_under (h j) (C j) R.s₀))
end steps

theorem OAttacker.pr_drawn {J : Type} (𝒜 : OAttacker X Y Q A) (ρ : Law J) (h : J → X → Y) (G : J → Game Q A O)
    (P : O → Prop) : 𝒜.shown.pr (.drawn ρ h G) P = ρ.ex fun j => (𝒜.fix (h j)).pr (G j) P :=
  (Attacker.pr_coin _ _ _ _).trans (ρ.ex_congr fun _ => 𝒜.pr_under _ _ _)

/-! ### Budgets -/

omit [AddCommGroup Y] [FiniteDimensional ℂ F] in
theorem OProg.Spend.bind {p : OProg X Y F α} {g : α → OProg X Y F β} {P : α → ℕ → Prop} {S : β → ℕ → Prop} (r : ℕ)
    (hg : ∀ a t, P a t → (g a).Spend (t + r) S) : ∀ {t}, p.Spend t P → (p.bind g).Spend (t + r) S := by
  induction p with
  | ret a => exact hg a _
  | act p w k ih => exact fun h i => ih _ (h i)
  | @query k ih =>
    intro t h
    exact ⟨by have := h.1; omega, by rw [show t + r - 1 = t - 1 + r by have := h.1; omega]; exact ih h.2⟩
  | look x k ih =>
    intro t h
    exact ⟨by have := h.1; omega, fun y => by rw [show t + r - 1 = t - 1 + r by have := h.1; omega]; exact ih y (h.2 y)⟩

omit [AddCommGroup Y] in
theorem OAttacker.play_spend (𝒜 : OAttacker X Y Q A) {P : O → ℕ → ℕ → Prop} (G : OGame X Y Q A O) :
    ∀ {m n t r}, G.Spend n r P → 𝒜.Within m n t → (𝒜.play G m).Spend (t + r)
      fun o u => ∃ n' t' r', P o.1 n' r' ∧ 𝒜.Within o.2 n' t' ∧ u = t' + r' := by
  induction G with
  | done o => exact fun g w => ⟨_, _, _, g, w, rfl⟩
  | coin μ k ih => exact fun g w i => ih _ (g i) w
  | ask q k ih =>
    intro m n t r g w
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := g.1; omega⟩
    exact OProg.Spend.bind r (fun a t' w' => ih a.2 (g.2 a.2) w') (w q)
  | look x k ih =>
    intro m n t r g w
    exact ⟨by have := g.1; omega, fun y => by rw [show t + r - 1 = t + (r - 1) by have := g.1; omega]; exact ih y (g.2 y) w⟩

omit [AddCommGroup Y] in
theorem OReduction.around_within (R : OReduction X Y Q A Q' A') (𝒜 : OAttacker X Y Q A) :
    ∀ (k : ℕ) {s m n t r}, R.Within s k n r → 𝒜.Within m n t → (R.around 𝒜).Within (s, m) k (t + r)
  | 0, _, _, _, _, _, _, _ => trivial
  | k + 1, _, _, _, _, _, g, w => fun q =>
    OProg.Spend.bind 0 (fun _ _ ⟨_, _, _, g', w', e⟩ => by
      subst e; have := around_within R 𝒜 k g' w'; exact this)
      (𝒜.play_spend _ (g q) w)

/-! ### Few queries see few points -/

/-- A sum of functions of the table, each of which depends on at most d points. -/
inductive Deg {V : Type} [AddCommMonoid V] (d : ℕ) : ((X → Y) → V) → Prop
  | few (s : Finset X) (φ) (l : s.card ≤ d) (dep : ∀ h h' : X → Y, (∀ x ∈ s, h x = h' x) → φ h = φ h') : Deg d φ
  | add {φ χ} : Deg d φ → Deg d χ → Deg d fun h => φ h + χ h

section deg
omit [Fintype X] [Fintype Y] [AddCommGroup Y]
variable {V V' V'' : Type} [AddCommMonoid V] [AddCommMonoid V'] [AddCommMonoid V'']
theorem Deg.const (d : ℕ) (v : V) : Deg d fun _ : X → Y => v := .few ∅ _ (by simp) fun _ _ _ => rfl
theorem Deg.sum {ι : Type} {d : ℕ} (s : Finset ι) {φ : ι → (X → Y) → V} (h : ∀ i, Deg d (φ i)) :
    Deg d fun t => ∑ i ∈ s, φ i t := by
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const d 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih
theorem Deg.mono {d e : ℕ} {φ : (X → Y) → V} (h : Deg d φ) (l : d ≤ e) : Deg e φ := by
  induction h with
  | few s φ l' dep => exact .few s φ (l'.trans l) dep
  | add _ _ a b => exact a.add b
theorem Deg.map {d : ℕ} {φ : (X → Y) → V} (h : Deg d φ) (L : V →+ V') : Deg d fun t => L (φ t) := by
  induction h with
  | few s φ l dep => exact .few s _ l fun h h' e => by rw [dep h h' e]
  | add _ _ a b => simp only [map_add]; exact a.add b
/-- An additive map chosen by the value at one point raises the degree by one. -/
theorem Deg.point {d : ℕ} {φ : (X → Y) → V} (h : Deg d φ) (x : X) (L : Y → V →+ V') :
    Deg (d + 1) fun t => L (t x) (φ t) := by
  induction h with
  | few s φ l dep =>
    exact .few (insert x s) _ ((card_insert_le _ _).trans (by omega)) fun h h' e => by
      rw [dep h h' fun y hy => e y (mem_insert_of_mem hy), e x (mem_insert_self _ _)]
  | add _ _ a b => simp only [map_add]; exact a.add b
theorem Deg.bilin {d e : ℕ} {φ : (X → Y) → V} {χ : (X → Y) → V'} (h : Deg d φ) (k : Deg e χ) (B : V →+ V' →+ V'') :
    Deg (d + e) fun t => B (φ t) (χ t) := by
  induction h with
  | add _ _ a b => simp only [map_add, AddMonoidHom.add_apply]; exact a.add b
  | few s φ l dep =>
    induction k with
    | add _ _ a b => simp only [map_add]; exact a.add b
    | few s' χ l' dep' =>
      exact .few (s ∪ s') _ ((card_union_le _ _).trans (by omega)) fun h h' e => by
        rw [dep h h' fun y hy => e y (mem_union_left _ hy), dep' h h' fun y hy => e y (mem_union_right _ hy)]
end deg

theorem Law.Agree.ex {μ ν : Law (X → Y)} {d : ℕ} (a : μ.Agree ν d) {φ : (X → Y) → ℝ} (h : Deg d φ) : μ.ex φ = ν.ex φ := by
  induction h with
  | add _ _ p q => rw [Law.ex_add, Law.ex_add, p, q]
  | few s φ l dep =>
    have e : φ = fun h => (fun g : s → Y => φ fun x => if hx : x ∈ s then g ⟨x, hx⟩ else 0) fun x => h x :=
      funext fun h => dep _ _ fun x hx => by simp [hx]
    rw [e]; exact a s l fun g : s → Y => φ fun x => if hx : x ∈ s then g ⟨x, hx⟩ else 0

/-- The part of a query that acts at the point x, where the value is y. -/
def cell (x : X) (y : Y) : Reg (X × Y) F →+ Reg (X × Y) F where
  toFun ξ := WithLp.toLp 2 fun p => if p.1 = x then ξ (x, p.2 - y) else 0
  map_zero' := by ext p; simp
  map_add' a b := by ext p; by_cases e : p.1 = x <;> simp [e]

omit [FiniteDimensional ℂ F] in
theorem oracle_cells (h : X → Y) (ξ : Reg (X × Y) F) : oracle h ξ = ∑ x, cell x (h x) ξ := by
  ext p; simp [oracle, cell]; rfl

omit [FiniteDimensional ℂ F] in
theorem OProg.deg (p : OProg X Y F α) (f : α → ℝ) {P : α → ℕ → Prop} : ∀ {t d} {ψ : (X → Y) → Reg (X × Y) F},
    p.Spend t P → Deg d ψ → Deg (2 * (d + t)) fun h => mean (p.fix h) f (ψ h) := by
  induction p with
  | ret a =>
    intro t d ψ _ hψ
    let B : Reg (X × Y) F →+ Reg (X × Y) F →+ ℝ := AddMonoidHom.mk'
      (fun x => AddMonoidHom.mk' (fun y => (inner ℂ x y).re * f a) fun y z => by simp [inner_add_right, add_mul])
      fun x y => by ext z; simp [inner_add_left, add_mul]
    have e : ∀ x, B x x = ‖x‖ ^ 2 * f a := fun x => congrArg (· * f a) (inner_self_eq_norm_sq (𝕜 := ℂ) x)
    simp only [fix, mean_one, ← e]
    exact (hψ.bilin hψ B).mono (by omega)
  | act p w k ih =>
    intro t d ψ s hψ
    simp only [fix, mean_bind]
    exact Deg.sum univ fun i => ih _ (s i) (hψ.map (p.K i).toAddMonoidHom)
  | query k ih =>
    intro t d ψ s hψ
    have e : ∀ h, mean ((query k).fix h) f (ψ h) = mean (k.fix h) f (∑ x, cell x (h x) (ψ h)) := fun h => by
      rw [← oracle_cells]; exact (mean_bind _ _ _ _).trans (Fintype.sum_unique (ι := Unit) _)
    simp only [e]
    exact (ih s.2 (Deg.sum univ fun x => hψ.point x (cell x))).mono (by have := s.1; omega)
  | look x k ih =>
    intro t d ψ s hψ
    let L : Y → Y → Reg (X × Y) F →+ Reg (X × Y) F := fun y z => if z = y then .id _ else 0
    have e : ∀ h, mean ((look x k).fix h) f (ψ h) = ∑ y, mean ((k y).fix h) f (L y (h x) (ψ h)) := fun h => by
      rw [Finset.sum_eq_single (h x) (fun y _ n => by simp [L, n.symm, mean_zero]) (by simp)]; simp [L, fix]
    simp only [e]
    exact Deg.sum univ fun y => (ih y (s.2 y) (hψ.point x (L y))).mono (by have := s.1; omega)

theorem OAttacker.few_points (𝒜 : OAttacker X Y Q A) (G : OGame X Y Q A O) {n t r : ℕ} (b : 𝒜.Budget n t)
    (g : G.Spend n r fun _ _ _ => True) {μ ν : Law (X → Y)} (a : μ.Agree ν (2 * (t + r))) (P : O → Prop) :
    μ.ex (fun h => (𝒜.fix h).pr (G.fix h) P) = ν.ex fun h => (𝒜.fix h).pr (G.fix h) P := by
  have e : ∀ h, (𝒜.fix h).pr (G.fix h) P = ∑ i, mean ((𝒜.play G (𝒜.start.out i)).fix h)
      (fun r => if P r.1 then 1 else 0) (𝒜.start.K i 1) := fun h =>
    (Attacker.pr_v _ _ _).trans (Finset.sum_congr rfl fun i _ => (𝒜.play_fix h G
      (fun r x => ‖x‖ ^ 2 * if P r.1 then 1 else 0) (𝒜.start.out i) (𝒜.start.K i 1)).symm)
  simp only [e]
  exact a.ex (Deg.sum univ fun i => by
    simpa using OProg.deg _ _ (𝒜.play_spend G g (b i)) (Deg.const 0 (𝒜.start.K i 1)))

end OneRun
