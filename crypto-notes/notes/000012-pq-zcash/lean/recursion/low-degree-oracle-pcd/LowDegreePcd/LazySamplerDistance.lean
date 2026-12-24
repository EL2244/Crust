import LowDegreePcd.AdaptiveCallsHybrid
/-! Zero knowledge against the lazy sampler: the simulator as a program of Queries and Programs; distance form. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle.SimDistance
variable {F Φ Y W D Dig C Non Zt Ω1 Ω2 Ω0 : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] {m : ℕ} (L : Lay Φ Y W D Dig Non C m)
local notation "Gm" => Game Φ Y (Prov F Φ Y D C Zt Ω1 Ω2 Ω0 m) (Pf Y D Dig Non m)

/-- query the visible tree points in order -/
def visP (w : Fin m → D) (ρ : Fin m → C) (K : (Fin m → Y) → RankRule.Prog Φ Y Bool) :
    List (Fin m) → (Fin m → Y) → RankRule.Prog Φ Y Bool
  | [], y => K y
  | k :: l, y => if L.cell k ∨ L.hid ρ k then visP w ρ K l y else
      .query (L.e (L.pnt k (w k) (L.τ ∘ y) L.n0)) fun a =>
        visP w ρ K l (Function.update y k (L.o (L.pnt k (w k) (L.τ ∘ y) L.n0) + a))
def progL (x : Fin m → Φ) (v : Fin m → Y) (K : RankRule.Prog Φ Y Bool) : List (Fin m) → RankRule.Prog Φ Y Bool
  | [] => K
  | k :: l => .prog (x k) (v k) (progL x v K l)
/-- the simulated world; the tape holds (v, nonce, Z, coins of S0) for each call -/
def simP : {n : ℕ} → Gm n → (Fin n → (Fin m → Y) × Non × Zt × Ω0) → RankRule.Prog Φ Y Bool
  | _, .done b, _ => .done b
  | _, .query φ k, t => .query φ fun y => simP (k y) t
  | _, .call Q k, t => .query (Q.ev (t 0).2.2.1) fun a =>
      let w := Q.S0 (L.rho (t 0).1) (t 0).2.2.1 a (t 0).2.2.2
      visP L w (L.rho (t 0).1) (fun y => progL (fun j => L.e (L.pnt j (w j) (L.τ ∘ y) (t 0).2.1))
        (fun j => (t 0).1 j - L.o (L.pnt j (w j) (L.τ ∘ y) (t 0).2.1)) (simP (k (L.pf w (t 0).2.1 y)) (Fin.tail t))
        ((List.finRange m).filter fun j => decide (L.cell j))) (List.finRange m) (t 0).1
def Game.map {Pr Pf : Type} (h : Bool → Bool) : {n : ℕ} → Game Φ Y Pr Pf n → Game Φ Y Pr Pf n
  | _, .done b => .done (h b)
  | _, .query φ k => .query φ fun y => (k y).map h
  | _, .call Q k => .call Q fun π => (k π).map h
lemma Game.map_id {Pr Pf : Type} {n} (G : Game Φ Y Pr Pf n) : G.map id = G := by
  induction G with
  | done => rfl
  | query _ _ ih => simp only [Game.map, ih]
  | call _ _ ih => simp only [Game.map, ih]

lemma indep_insert {ι} [DecidableEq ι] {s : Finset ι} {a} (ha : a ∉ s) (S : Submodule F Φ) (x : ι → Φ) :
    IndepMod S (fun k : (insert a s : Finset ι) => x k) ↔ x a ∉ S ∧ IndepMod (S ⊔ F ∙ x a) (fun k : s => x k) := by
  have alt : ∀ (t : Finset ι) (U : Submodule F Φ), IndepMod U (fun k : t => x k) ↔
      ∀ c : ι → F, ∑ k ∈ t, c k • x k ∈ U → ∀ k ∈ t, c k = 0 := fun t U => by
    constructor
    · intro h c hc k hk
      exact congrFun (h (fun k => c k) (by rwa [sum_coe_sort t fun k => c k • x k])) ⟨k, hk⟩
    · intro h c hc
      funext k
      have := h (fun i => if hi : i ∈ t then c ⟨i, hi⟩ else 0) (by
        rw [← sum_coe_sort]; simpa using hc) k k.2
      simpa using this
  rw [alt, alt]
  simp only [sum_insert ha, forall_mem_insert]
  constructor
  · intro h
    refine ⟨fun mm => one_ne_zero (α := F) ?_, fun c hc k hk => ?_⟩
    · have := (h (fun i => if i = a then 1 else 0) (by
        rw [sum_eq_zero fun i hi => by rw [if_neg fun e : i = a => ha (e ▸ hi), zero_smul]]; simpa using mm)).1
      simpa using this
    · obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hc
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have := (h (Function.update c a (-r)) (by
        rw [sum_congr rfl fun i hi => by rw [Function.update_of_ne fun e : i = a => ha (e ▸ hi)], ← e]
        simpa using hu)).2 k hk
      rwa [Function.update_of_ne fun e : k = a => ha (e ▸ hk)] at this
  · rintro ⟨h1, h2⟩ c hc
    have z := h2 c (by
      simpa using sub_mem (Submodule.mem_sup_left hc) (Submodule.mem_sup_right
        (Submodule.smul_mem _ (c a) (Submodule.mem_span_singleton_self (x a)))))
    rw [sum_eq_zero fun i hi => by rw [z i hi, zero_smul], add_zero] at hc
    exact ⟨by by_contra n; exact h1 ((Submodule.smul_mem_iff _ n).1 hc), z⟩

variable [Fintype Y] [Fintype (Φ →ₗ[F] Y)]
def vl (h : Bool → Bool) (f : Φ →ₗ[F] Y) (Q : RankRule.Prog Φ Y Bool) (S : Submodule F Φ) : ℝ :=
  RankRule.wt f Q S * if h (RankRule.out f Q) then 1 else 0
lemma vl_query (h) (f : Φ →ₗ[F] Y) (φ k S) : vl h f (.query φ k) S = vl h f (k (f φ)) (S ⊔ F ∙ φ) := rfl
lemma vl_prog (h) (f : Φ →ₗ[F] Y) (x v K) (l : List (Fin m)) (nd : l.Nodup) : ∀ S,
    vl h f (progL x v K l) S = pw l.toFinset S x v f * vl h f K (S ⊔ Submodule.span F {φ | ∃ k ∈ l, φ = x k}) := by
  induction l with
  | nil =>
    intro S
    rw [pw, if_pos ⟨fun c _ => funext fun k => absurd k.2 (by simp), by simp⟩]
    simp [progL]
  | cons k l ih =>
    intro S
    have hk : k ∉ l.toFinset := by simpa using (List.nodup_cons.1 nd).1
    have e : {φ | ∃ j ∈ k :: l, φ = x j} = insert (x k) {φ | ∃ j ∈ l, φ = x j} := by ext; simp
    have s : vl h f (progL x v K (k :: l)) S = (if x k ∉ S ∧ f (x k) = v k then (Fintype.card Y : ℝ) else 0) *
        vl h f (progL x v K l) (S ⊔ F ∙ x k) := by
      simp only [vl, progL, RankRule.wt, RankRule.Ok, RankRule.np, RankRule.out, pow_succ]
      by_cases a : x k ∉ S ∧ f (x k) = v k
      · simp only [a.1, a.2, not_false_eq_true, true_and, and_self, if_true]; split_ifs <;> ring
      · rw [if_neg a, if_neg fun b => a ⟨b.1, b.2.1⟩]; simp
    rw [s, ih (List.nodup_cons.1 nd).2, e, Submodule.span_insert, ← sup_assoc, ← mul_assoc, List.toFinset_cons]
    congr 1
    unfold pw
    rw [card_insert_of_notMem hk, pow_succ']
    simp only [indep_insert hk, forall_mem_insert, and_and_and_comm (a := x k ∉ S)]
    by_cases a : x k ∉ S ∧ f (x k) = v k
    · simp [a]
    · rw [if_neg a, zero_mul, if_neg]; tauto
lemma vl_vis (h) (f : Φ →ₗ[F] Y) (w v K) (l : List (Fin m)) (so : l.Pairwise (· < ·)) : ∀ y S,
    (∀ j, j ∉ l ∨ L.cell j ∨ L.hid (L.rho v) j → y j = L.yS w v f j) →
    vl h f (visP L w (L.rho v) K l y) S = vl h f (K (L.yS w v f)) (S ⊔ Submodule.span F
      {φ | ∃ k ∈ l, ¬ L.cell k ∧ ¬ L.hid (L.rho v) k ∧ φ = L.e (L.xS w v L.n0 f k)}) := by
  induction l with
  | nil => intro y S hy; simp [visP, show y = L.yS w v f from funext fun j => hy j (.inl (by simp))]
  | cons k l ih =>
    intro y S hy
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 so
    rw [visP]
    split_ifs with c
    · rw [ih s2 y S fun j hj => hy j (by
        by_cases e : j = k
        · exact .inr (e ▸ c)
        · simpa [e] using hj)]
      congr 3; ext φ; simp only [List.mem_cons, exists_eq_or_imp, Set.mem_setOf_eq]; tauto
    · have e : L.pnt k (w k) (L.τ ∘ y) L.n0 = L.xS w v L.n0 f k := L.pnt_ch _ _ _ _ _ fun j hj =>
        congrArg L.τ (hy j (.inl fun mm => by
          have := L.ch_lt _ _ hj
          rcases List.mem_cons.1 mm with rfl | mm
          · exact lt_irrefl _ this
          · exact lt_asymm this (s1 j mm)))
      rw [vl_query, e, ih s2 _ _ fun j hj => ?_, sup_assoc, ← Submodule.span_insert]
      · congr 3; ext φ; simp only [List.mem_cons, exists_eq_or_imp, Set.mem_setOf_eq, Set.mem_insert_iff]; tauto
      · by_cases e' : j = k
        · subst e'; rw [Function.update_self, L.yS_eq, if_neg c]; rfl
        · rw [Function.update_of_ne e']; exact hy j (by simpa [e'] using hj)

variable [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Nonempty Zt] [Nonempty Ω0]
lemma simV_eq (h) (f : Φ →ₗ[F] Y) {n} (G : Gm n) :
    ∀ S, simV L f (G.map h) S = mean fun t => vl h f (simP L G t) S := by
  have : Nonempty Non := ⟨L.n0⟩
  induction G with
  | done b => intro S; simp [Game.map, simV, simP, vl, RankRule.wt, RankRule.Ok, RankRule.np, RankRule.out, mean_const]
  | query φ k ih => intro S; exact ih _ _
  | call Q k ih =>
    intro S
    have e1 : ((List.finRange m).filter fun j => decide (L.cell j)).toFinset = univ.filter L.cell := by ext; simp
    let ψ := fun v non z s tp => L.wC (S ⊔ F ∙ Q.ev z) (Q.S0 (L.rho v) z (f (Q.ev z)) s) v non f *
      vl h f (simP L (k (L.pf (Q.S0 (L.rho v) z (f (Q.ev z)) s) non (L.yS (Q.S0 (L.rho v) z (f (Q.ev z)) s) v f))) tp)
        (S ⊔ F ∙ Q.ev z ⊔ (L.visS (Q.S0 (L.rho v) z (f (Q.ev z)) s) v f ⊔
          L.cellS (Q.S0 (L.rho v) z (f (Q.ev z)) s) v non f))
    have key : ∀ t, vl h f (simP L (.call Q k) t) S = ψ (t 0).1 (t 0).2.1 (t 0).2.2.1 (t 0).2.2.2 (Fin.tail t) := by
      intro t
      rw [simP, vl_query, vl_vis L h f _ _ _ _ (List.pairwise_lt_finRange m) _ _ fun j hj => by
        rw [L.yS_eq, if_pos (by simpa using hj)], vl_prog _ _ _ _ _ _ ((List.nodup_finRange m).filter _), e1]
      simp only [List.mem_finRange, true_and, List.mem_filter, decide_eq_true_eq, sup_assoc, ψ]
      unfold Lay.wC
      simp only [sup_assoc]
      rfl
    simp only [key]
    rw [mean_tape fun (c : (Fin m → Y) × Non × Zt × Ω0) tp => ψ c.1 c.2.1 c.2.2.1 c.2.2.2 tp, mean_comm,
      mean_prod fun v (c : Non × Zt × Ω0) => mean fun tp => ψ v c.1 c.2.1 c.2.2 tp]
    simp only [Game.map, simV, ih, ← mean_cmul]
    congr 1; funext v
    rw [mean_prod fun non (c : Zt × Ω0) => mean fun tp => ψ v non c.1 c.2 tp]
    congr 1; funext non
    exact (mean_prod fun z s => mean fun tp => ψ v non z s tp).symm

/-- Pr[the lazy sampler refuses nothing and the output passes h] in the simulated world -/
def simPr {n} (G : Gm n) (h : Bool → Bool) : ℝ :=
  mean fun t => RankRule.lazy (fun o (_ : Φ →ₗ[F] Y) => if h o then 1 else 0) (simP L G t) ⊥ 0
theorem simV_lazy {n} (G : Gm n) (h) : (mean fun f => simV L f (G.map h) ⊥) = simPr L G h := by
  have c : RankRule.cos (⊥ : Submodule F Φ) (0 : Φ →ₗ[F] Y) = univ := by ext f; simp [RankRule.mem_cos, Agree]
  simp only [simV_eq, simPr, RankRule.rank_rule, c]
  rw [mean_comm]; rfl
theorem sim_mass {n} (G : Gm n) : simPr L G id + simPr L G not ≤ 1 := by
  have : Nonempty Non := ⟨L.n0⟩
  unfold simPr
  rw [← mean_add]
  refine (mean_le fun t => ?_).trans (mean_const 1).le
  obtain ⟨a, b⟩ := RankRule.total (simP L G t) (⊥ : Submodule F Φ) (0 : Φ →ₗ[F] Y)
  refine le_trans (le_of_eq ?_) (le_of_add_le_of_nonneg_left a.le b)
  simp only [RankRule.rank_rule]
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  cases RankRule.out f (simP L G t) <;> simp
lemma real_not (f : Φ →ₗ[F] Y) {n} (G : Gm n) : ∀ t, realD L f (G.map not) t = 1 - realD L f G t := by
  induction G with
  | done b => intro t; cases b <;> simp [Game.map, realD]
  | query _ _ ih => exact fun t => ih _ t
  | call _ _ ih => exact fun t => ih _ _
lemma WF_map (h) {q ζ0 ζ1 η'} {n} (G : Gm n) : ∀ t X, WF L q ζ0 ζ1 η' G t X → WF L q ζ0 ζ1 η' (G.map h) t X := by
  induction G with
  | done => exact fun _ _ _ => trivial
  | query _ _ ih => exact fun _ _ w => ⟨w.1, fun y => ih y _ _ (w.2 y)⟩
  | call _ _ ih => exact fun _ _ w => ⟨w.1, w.2.1, fun y => ih y _ _ (w.2.2 y)⟩

/-- **Distance form.** Whatever is output on a refusal (any p between the two bounds),
|Pr[real = 1] - p| ≤ N (ζ0 + ζ1 + T* (η + γ η')), T* = t + N (q + m). -/
theorem zk_distance_abs [Module.Finite F Φ] [Fintype W] [Nonempty Ω1] [Nonempty Ω2]
    (he : LinearIndependent F L.e) {q t N : ℕ} (hq : 1 ≤ q) {ζ0 ζ1 η η' : ℝ} (z0 : 0 ≤ ζ0 + ζ1) (h0 : 0 ≤ η)
    (hle : η ≤ η') (hη : ∀ σ r, P (fun y => L.kap y = r ∧ L.τ y = σ) ≤ η * P (fun y => L.kap y = r))
    (hN : ∀ σ, P (fun n => L.nn n = σ) ≤ η) (G : Gm N) (w : WF L q ζ0 ζ1 η' G t fun _ => True)
    (p : ℝ) (p1 : simPr L G id ≤ p) (p2 : p ≤ 1 - simPr L G not) :
    |(mean fun f => mean (realD L f G)) - p| ≤ N * (ζ0 + ζ1 + (t + N * (q + m) : ℕ) * (η + L.gam * η')) := by
  have : Nonempty Non := ⟨L.n0⟩
  have a := zk_distance L he hq z0 h0 hle hη hN G w
  have b := zk_distance L he hq z0 h0 hle hη hN (G.map not) (WF_map L not G _ _ w)
  have c := simV_lazy L G id
  rw [Game.map_id] at c
  have d : (mean fun f => mean (realD L f (G.map not))) = 1 - mean fun f => mean (realD L f G) := by
    have : ∀ f, realD L f (G.map not) = fun t => 1 - realD L f G t := fun f => funext (real_not L f G)
    simp only [this, mean_sub, mean_const]
  rw [simV_lazy, d] at b
  rw [abs_le]; constructor <;> linarith

/-- the same distinguisher, with other provers that have the same S0 and ev -/
inductive Same : {n : ℕ} → Gm n → Gm n → Prop
  | done {n} (b) : Same (n := n) (.done b) (.done b)
  | query {n} (φ) {k k' : Y → Gm n} : (∀ y, Same (k y) (k' y)) → Same (.query φ k) (.query φ k')
  | call {n Q Q'} {k k' : _ → Gm n} : Q.S0 = Q'.S0 → Q.ev = Q'.ev → (∀ π, Same (k π) (k' π)) →
      Same (.call Q k) (.call Q' k')
/-- the simulator reads nothing of a call but S0 and ev -/
theorem simP_same {n} {G G' : Gm n} (h : Same G G') : simP L G = simP L G' := by
  induction h with
  | done => rfl
  | query _ _ ih => funext t; simp only [simP, ih]
  | call a b _ ih => funext t; simp only [simP, ih, a, b]

section requests
variable {X Θ : Type} (ev : Zt → Φ) (S0 : X → (Fin m → C) → Zt → Y → Ω0 → Fin m → D)
/-- the simulated world for requests (x, θ): the simulator is given x and never θ -/
def simX : {n : ℕ} → Game Φ Y (X × Θ) (Pf Y D Dig Non m) n → (Fin n → (Fin m → Y) × Non × Zt × Ω0) →
    RankRule.Prog Φ Y Bool
  | _, .done b, _ => .done b
  | _, .query φ k, t => .query φ fun y => simX (k y) t
  | _, .call (x, _) k, t => .query (ev (t 0).2.2.1) fun a =>
      let w := S0 x (L.rho (t 0).1) (t 0).2.2.1 a (t 0).2.2.2
      visP L w (L.rho (t 0).1) (fun y => progL (fun j => L.e (L.pnt j (w j) (L.τ ∘ y) (t 0).2.1))
        (fun j => (t 0).1 j - L.o (L.pnt j (w j) (L.τ ∘ y) (t 0).2.1)) (simX (k (L.pf w (t 0).2.1 y)) (Fin.tail t))
        ((List.finRange m).filter fun j => decide (L.cell j))) (List.finRange m) (t 0).1
/-- each request is answered by the prover on (x, θ) -/
def Game.answer {Pr Pf : Type} (prover : X → Θ → Pr) : {n : ℕ} → Game Φ Y (X × Θ) Pf n → Game Φ Y Pr Pf n
  | _, .done b => .done b
  | _, .query φ k => .query φ fun y => (k y).answer prover
  | _, .call (x, θ) k => .call (prover x θ) fun π => (k π).answer prover
/-- Pr[nothing is refused and the output passes h] -/
def simXPr {n} (G : Game Φ Y (X × Θ) (Pf Y D Dig Non m) n) (h : Bool → Bool) : ℝ :=
  mean fun t => RankRule.lazy (fun o (_ : Φ →ₗ[F] Y) => if h o then 1 else 0) (simX L ev S0 G t) ⊥ 0

/-- **Theorem 5.** Requests are pairs (x, θ), and S0 depends on x alone. -/
theorem zk_statement [Module.Finite F Φ] [Fintype W] [Nonempty Ω1] [Nonempty Ω2]
    (he : LinearIndependent F L.e) {q t N : ℕ} (hq : 1 ≤ q) {ζ0 ζ1 η η' : ℝ} (z0 : 0 ≤ ζ0 + ζ1) (h0 : 0 ≤ η)
    (hle : η ≤ η') (hη : ∀ σ r, P (fun y => L.kap y = r ∧ L.τ y = σ) ≤ η * P (fun y => L.kap y = r))
    (hN : ∀ σ, P (fun n => L.nn n = σ) ≤ η) (prover : X → Θ → Prov F Φ Y D C Zt Ω1 Ω2 Ω0 m)
    (hS : ∀ x θ, (prover x θ).ev = ev ∧ (prover x θ).S0 = S0 x) (G : Game Φ Y (X × Θ) (Pf Y D Dig Non m) N)
    (w : WF L q ζ0 ζ1 η' (G.answer prover) t fun _ => True)
    (p : ℝ) (p1 : simXPr (F := F) L ev S0 G id ≤ p) (p2 : p ≤ 1 - simXPr (F := F) L ev S0 G not) :
    |(mean fun f => mean (realD L f (G.answer prover))) - p| ≤
      N * (ζ0 + ζ1 + (t + N * (q + m) : ℕ) * (η + L.gam * η')) := by
  have e : ∀ {n} (G : Game Φ Y (X × Θ) (Pf Y D Dig Non m) n), simP L (G.answer prover) = simX L ev S0 G := by
    intro n G
    induction G with
    | done => rfl
    | query _ _ ih => funext t; simp only [Game.answer, simP, simX, ih]
    | call r _ ih => funext t; simp only [Game.answer, simP, simX, ih, (hS r.1 r.2).1, (hS r.1 r.2).2]
  exact zk_distance_abs L he hq z0 h0 hle hη hN _ w p (by unfold simPr; rw [e]; exact p1)
    (by unfold simPr; rw [e]; exact p2)
end requests
end LowDegreeOracle.SimDistance
#print axioms LowDegreeOracle.SimDistance.simP_same
#print axioms LowDegreeOracle.SimDistance.simV_lazy
#print axioms LowDegreeOracle.SimDistance.sim_mass
#print axioms LowDegreeOracle.SimDistance.zk_distance_abs
#print axioms LowDegreeOracle.SimDistance.zk_statement
