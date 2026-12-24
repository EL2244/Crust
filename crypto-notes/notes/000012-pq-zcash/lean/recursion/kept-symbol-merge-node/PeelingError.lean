import Mathlib
open Finset Classical
set_option linter.unusedSectionVars false
/-! The peeling argument of Theorem 1: the count and product forms of the failure bound, with error event Ev and descent depth g. -/
namespace Depth
/-- mass of an event under finite weights -/
noncomputable def Pr {X : Type*} [Fintype X] (m : X → ℝ) (A : X → Prop) : ℝ :=
  ∑ x, if A x then m x else 0
section basic
variable {X : Type*} [Fintype X] {m : X → ℝ}
lemma Pr_nonneg (hm : ∀ x, 0 ≤ m x) (A : X → Prop) : 0 ≤ Pr m A :=
  sum_nonneg fun x _ => by split_ifs; exacts [hm x, le_rfl]
lemma Pr_mono (hm : ∀ x, 0 ≤ m x) {A B : X → Prop} (h : ∀ x, A x → B x) : Pr m A ≤ Pr m B :=
  sum_le_sum fun x _ => by
    by_cases a : A x
    · simp [a, h x a]
    · simp only [a, ite_false]; split_ifs; exacts [hm x, le_rfl]
lemma Pr_or (hm : ∀ x, 0 ≤ m x) (A B : X → Prop) :
    Pr m (fun x => A x ∨ B x) ≤ Pr m A + Pr m B := by
  unfold Pr; rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := hm x
  by_cases a : A x <;> by_cases b : B x <;> simp [a, b, this]
lemma Pr_union {I : Type*} (hm : ∀ x, 0 ≤ m x) (S : Finset I) (A : I → X → Prop) :
    Pr m (fun x => ∃ i ∈ S, A i x) ≤ ∑ i ∈ S, Pr m (A i) := by
  unfold Pr; rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have nn : ∀ i ∈ S, 0 ≤ (if A i x then m x else 0) := fun i _ => by
    split_ifs; exacts [hm x, le_rfl]
  split_ifs with h
  · obtain ⟨i, hi, a⟩ := h
    simpa [a] using single_le_sum nn hi
  · exact sum_nonneg nn
/-- if at most D of the events hold at once, masses sum to at most D times the union -/
lemma sum_Pr_le {I : Type*} (hm : ∀ x, 0 ≤ m x) (S : Finset I) (A : I → X → Prop) (D : ℕ)
    (hD : ∀ x, (S.filter fun i => A i x).card ≤ D) :
    ∑ i ∈ S, Pr m (A i) ≤ D * Pr m (fun x => ∃ i ∈ S, A i x) := by
  unfold Pr; rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD x) (hm x)
  · have : (S.filter fun i => A i x) = ∅ := filter_eq_empty_iff.2 fun i hi a => h ⟨i, hi, a⟩
    simp [this]
end basic

lemma Pr_split {X : Type*} [Fintype X] (m : X → ℝ) (A B : X → Prop) :
    Pr m A = Pr m (fun x => A x ∧ B x) + Pr m (fun x => A x ∧ ¬ B x) := by
  unfold Pr; rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : A x <;> by_cases b : B x <;> simp [a, b]
lemma Pr_fiber {X P : Type*} [Fintype X] [Fintype P] (m : X → ℝ) (A : X → Prop) (f : X → P) :
    Pr m A = ∑ p, Pr m (fun x => A x ∧ f x = p) := by
  unfold Pr; rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : A x <;> simp [a]

def anc {W S : Type*} (par : S → W → S) (m : ℕ) (u : S) (w : W) : S := (fun v => par v w)^[m] u
lemma anc_succ {W S : Type*} (par : S → W → S) (m : ℕ) (u : S) (w : W) :
    anc par (m+1) u w = par (anc par m u w) w := Function.iterate_succ_apply' _ _ _
/-- u_0..u_i all needed and non-top -/
def chain {W S : Type*} (nd top : S → W → Prop) (par : S → W → S) (i : ℕ) (u : S) (w : W) : Prop :=
  ∀ m ≤ i, nd (anc par m u w) w ∧ ¬ top (anc par m u w) w

/-- W: main run with all readers and Y calls. S: nodes, as their read forks. P: positions (sg,th). O: bodies. -/
structure Game (W S P O : Type*) [Fintype W] (g : ℕ) where
  mW : W → ℝ
  hW : ∀ w, 0 ≤ mW w
  /-- the run is accepted and u is needed -/
  nd : S → W → Prop
  top : S → W → Prop
  par : S → W → S
  par_nd : ∀ u w, nd u w → ¬ top u w → nd (par u w) w
  /-- (sg_i, th_i) of the chain starting at u -/
  pos : ℕ → S → W → P
  node : P → S
  node_pos : ∀ i u w, chain nd top par i u w → node (pos i u w) = anc par i u w
  /-- the symbol kept on u's par edge is o -/
  mt : S → W → O → Prop
  /-- a position fixes the lower positions and the symbols at the lower nodes of its chain -/
  det : ∀ i ≤ g, ∀ u w u' w', chain nd top par i u w → chain nd top par i u' w' →
    pos i u w = pos i u' w' → ∀ m < i, pos m u w = pos m u' w' ∧
      ∀ o, mt (anc par m u w) w o ↔ mt (anc par m u' w') w' o
  sealFail : W → Prop
  /-- the reader on U(sg,th) at level i returns a valid body -/
  readOK : ℕ → P → W → Prop
  /-- X i m u: the body of u_i with Y applied m times down the chain is a success -/
  X : ℕ → ℕ → S → W → Prop
  X_top : ∀ i u w, top (anc par i u w) w → ¬ sealFail w → X i 0 u w
  X_read : ∀ i u w, ¬ top (anc par i u w) w → readOK i (pos i u w) w → X i 0 u w
  /-- A(u) = Y^Get(par u); a success has the edge's symbol -/
  A : S → W → Option O
  A_mt : ∀ u w o, A u w = some o → mt u w o

variable {W S P O : Type*} [Fintype W] [Fintype S] [Fintype P] {g : ℕ}
namespace Game
variable (G : Game W S P O g) (al : ℝ) (L : S → Finset O)
abbrev an := anc G.par
abbrev ch := chain G.nd G.top G.par
def U (i : ℕ) (p : P) (w : W) : Prop := ∃ u, G.ch i u w ∧ G.pos i u w = p
def light (i : ℕ) (p : P) : Prop :=
  ∀ o ∈ L (G.node p), Pr G.mW (fun w => G.U i p w ∧ G.mt (G.node p) w o) < al * Pr G.mW (G.U i p)
def tru (u : S) (w : W) : Prop := ∃ o ∈ L u, G.mt u w o
def getOK (u : S) (w : W) : Prop := ∃ i ≤ g, (∀ m < i, ¬ G.top (G.an m u w) w) ∧ G.X i i u w
def Ev (w : W) : Prop :=
  G.sealFail w ∨
  (∃ i ≤ g, ∃ u, G.ch i u w ∧ ¬ G.light al L i (G.pos i u w) ∧ ¬ G.readOK i (G.pos i u w) w) ∨
  (∃ i ≤ g, ∃ m < i, ∃ u, G.nd u w ∧ (∀ j < i, ¬ G.top (G.an j u w) w) ∧ G.X i m u w ∧
    ¬ G.X i (m+1) u w) ∨
  (∃ u, G.nd u w ∧ ¬ G.top u w ∧ G.getOK (G.par u w) w ∧ G.A u w = none) ∨
  (∃ u o, G.nd u w ∧ ¬ G.top u w ∧ G.A u w = some o ∧ o ∉ L u)
def Fail (w : W) : Prop := ∃ u, G.nd u w ∧ ¬ G.getOK u w
def XE (i : ℕ) (u : S) (w : W) : Prop :=
  G.ch i u w ∧ (∀ m ≤ i, G.light al L m (G.pos m u w)) ∧ ∀ m < i, G.tru L (G.an m u w) w
def ZE (i : ℕ) (u : S) (w : W) : Prop := G.XE al L i u w ∧ G.tru L (G.an i u w) w

lemma ch_mono {i j : ℕ} (h : j ≤ i) {u w} (c : G.ch i u w) : G.ch j u w :=
  fun m hm => c m (hm.trans h)
variable {K : ℕ} (hL : ∀ u, (L u).card ≤ K) (hal : 0 ≤ al)
include hL hal
lemma light_true (i : ℕ) (p : P) (h : G.light al L i p) :
    Pr G.mW (fun w => G.U i p w ∧ G.tru L (G.node p) w) ≤ K * al * Pr G.mW (G.U i p) := by
  have hP := Pr_nonneg G.hW (G.U i p)
  calc _ ≤ Pr G.mW (fun w => ∃ o ∈ L (G.node p), G.U i p w ∧ G.mt (G.node p) w o) :=
        Pr_mono G.hW fun w ⟨a, o, b, c⟩ => ⟨o, b, a, c⟩
    _ ≤ _ := Pr_union G.hW _ _
    _ ≤ ∑ o ∈ L (G.node p), al * Pr G.mW (G.U i p) := sum_le_sum fun o ho => (h o ho).le
    _ = (L (G.node p)).card * (al * Pr G.mW (G.U i p)) := by simp
    _ ≤ K * (al * Pr G.mW (G.U i p)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hL _) (by positivity)
    _ = _ := by ring
/-- Pr[Z_i] ≤ K·al·Pr[X_i], for each starting node u -/
theorem peel1 (i : ℕ) (hi : i ≤ g) (u : S) :
    Pr G.mW (G.ZE al L i u) ≤ K * al * Pr G.mW (G.XE al L i u) := by
  rw [Pr_fiber _ _ (G.pos i u), Pr_fiber _ (G.XE al L i u) (G.pos i u), mul_sum]
  refine sum_le_sum fun p _ => ?_
  by_cases hex : ∃ w0, G.XE al L i u w0 ∧ G.pos i u w0 = p
  · obtain ⟨w0, ⟨c0, l0, t0⟩, rfl⟩ := hex
    calc _ ≤ Pr G.mW (fun w => G.U i (G.pos i u w0) w ∧ G.tru L (G.node (G.pos i u w0)) w) :=
          Pr_mono G.hW fun w ⟨⟨x, t⟩, e⟩ => ⟨⟨u, x.1, e⟩, by rw [← e, G.node_pos i u w x.1]; exact t⟩
      _ ≤ _ := G.light_true al L hL hal i _ (l0 i le_rfl)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Pr_mono G.hW fun w ⟨u', c, e⟩ => ?_) (by positivity)
          have d := G.det i hi u' w u w0 c c0 e
          have pe : ∀ m ≤ i, G.pos m u' w = G.pos m u w0 := fun m hm => by
            rcases hm.lt_or_eq with h | rfl
            exacts [(d m h).1, e]
          have ae : ∀ m ≤ i, G.an m u' w = G.an m u w0 := fun m hm => by
            have := congrArg G.node (pe m hm)
            rwa [G.node_pos m u' w (G.ch_mono hm c), G.node_pos m u w0 (G.ch_mono hm c0)] at this
          have uu : u' = u := ae 0 (Nat.zero_le _)
          subst uu
          refine ⟨⟨c, fun m hm => pe m hm ▸ l0 m hm, fun m hm => ?_⟩, e⟩
          obtain ⟨o, ho, mo⟩ := t0 m hm
          exact ⟨o, ae m hm.le ▸ ho, ((d m hm).2 o).2 mo⟩
  · refine (Pr_mono G.hW (B := fun _ => False) fun w ⟨⟨x, _⟩, e⟩ => hex ⟨w, x, e⟩).trans ?_
    have := Pr_nonneg G.hW (fun x => G.XE al L i u x ∧ G.pos i u x = p)
    have h0 : Pr G.mW (fun _ => False) = 0 := by simp [Pr]
    rw [h0]; positivity
theorem peel (i : ℕ) (hi : i ≤ g) (u : S) :
    Pr G.mW (G.ZE al L i u) ≤ (K * al)^(i+1) * Pr G.mW (G.XE al L 0 u) := by
  induction i with
  | zero => simpa using G.peel1 al L hL hal 0 hi u
  | succ i ih =>
    have a := G.peel1 al L hL hal (i+1) hi u
    have b : Pr G.mW (G.XE al L (i+1) u) ≤ Pr G.mW (G.ZE al L i u) :=
      Pr_mono G.hW fun w ⟨c, l, t⟩ => ⟨⟨G.ch_mono (Nat.le_succ i) c, fun m hm => l m (by omega),
        fun m hm => t m (by omega)⟩, t i (by omega)⟩
    calc _ ≤ _ := a
      _ ≤ K * al * ((K * al)^(i+1) * _) :=
          mul_le_mul_of_nonneg_left (b.trans (ih (by omega))) (by positivity)
      _ = _ := by ring
theorem peel_not (hb : K * al < 1) (u : S) :
    Pr G.mW (G.ZE al L g u) ≤ (K * al)^(g+1) / (1 - K * al) *
      Pr G.mW (fun w => G.nd u w ∧ ¬ G.top u w ∧ ¬ G.tru L u w) := by
  have a := G.peel al L hL hal g le_rfl u
  have b := G.peel1 al L hL hal 0 (Nat.zero_le _) u
  have c := Pr_split G.mW (G.XE al L 0 u) (fun w => G.tru L (G.an 0 u w) w)
  have d : Pr G.mW (fun w => G.XE al L 0 u w ∧ ¬ G.tru L (G.an 0 u w) w) ≤
      Pr G.mW (fun w => G.nd u w ∧ ¬ G.top u w ∧ ¬ G.tru L u w) :=
    Pr_mono G.hW fun w ⟨x, t⟩ => ⟨(x.1 0 le_rfl).1, (x.1 0 le_rfl).2, t⟩
  have h0 : 0 < 1 - K * al := by linarith
  have e : Pr G.mW (G.XE al L 0 u) ≤
      Pr G.mW (fun w => G.nd u w ∧ ¬ G.top u w ∧ ¬ G.tru L u w) / (1 - K * al) := by
    rw [le_div_iff₀ h0]
    change _ = Pr G.mW (G.ZE al L 0 u) + _ at c
    linarith
  calc _ ≤ _ := a
    _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by ring
omit hL hal
lemma tru_of {w} (hE : ¬ G.Ev al L w) {u} (n : G.nd u w) (t : ¬ G.top u w)
    (ok : G.getOK (G.par u w) w) : G.tru L u w := by
  rcases h : G.A u w with _ | o
  · exact absurd (.inr (.inr (.inr (.inl ⟨u, n, t, ok, h⟩)))) hE
  · by_cases ho : o ∈ L u
    · exact ⟨o, ho, G.A_mt u w o h⟩
    · exact absurd (.inr (.inr (.inr (.inr ⟨u, o, n, t, h, ho⟩)))) hE
lemma carry {w} (hE : ¬ G.Ev al L w) {u} (n : G.nd u w) {i} (hi : i ≤ g)
    (t : ∀ j < i, ¬ G.top (G.an j u w) w) (x : G.X i 0 u w) : G.getOK u w := by
  have : ∀ m ≤ i, G.X i m u w := fun m => by
    induction m with
    | zero => exact fun _ => x
    | succ m ih =>
      intro hm; by_contra hn
      exact hE (.inr (.inr (.inl ⟨i, hi, m, hm, u, n, t, ih (by omega), hn⟩)))
  exact ⟨i, hi, t, this i le_rfl⟩
/-- outside Ev, a node where Get fails and its next g ancestors are all non-top and at light positions -/
lemma fail_chain {w} (hE : ¬ G.Ev al L w) {u} (n : G.nd u w) (f : ¬ G.getOK u w) :
    G.ch g u w ∧ ∀ m ≤ g, G.light al L m (G.pos m u w) := by
  have c : ∀ i ≤ g, G.ch i u w := fun i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi m hm
      rcases hm.lt_or_eq with h | rfl
      · exact ih m h (by omega) m le_rfl
      · have t : ∀ j < m, ¬ G.top (G.an j u w) w := fun j hj => (ih j hj (by omega) j le_rfl).2
        refine ⟨?_, fun tp => f (G.carry al L hE n hi t (G.X_top m u w tp fun s => hE (.inl s)))⟩
        rcases m with _ | m
        · exact n
        · rw [anc_succ]
          exact G.par_nd _ _ (ih m (by omega) (by omega) m le_rfl).1 (t m (by omega))
  refine ⟨c g le_rfl, fun m hm => ?_⟩
  by_contra hl
  by_cases r : G.readOK m (G.pos m u w) w
  · exact f (G.carry al L hE n hm (fun j hj => (c m hm j hj.le).2)
      (G.X_read m u w (c m hm m le_rfl).2 r))
  · exact hE (.inr (.inl ⟨m, hm, u, c m hm, hl, r⟩))
lemma rk_anc (rk : S → ℕ) {w} (hp : ∀ u, G.nd u w → ¬ G.top u w → rk u < rk (G.par u w))
    {i u} (c : G.ch i u w) : ∀ m ≤ i + 1, rk u + m ≤ rk (G.an m u w) := fun m => by
  induction m with
  | zero => exact fun _ => le_rfl
  | succ m ih =>
    intro hm
    have := hp _ (c m (by omega)).1 (c m (by omega)).2
    have h2 := ih (by omega)
    unfold an at *; rw [anc_succ]; omega
/-- outside Ev, a node where Get fails, with no such node of higher rank, is counted in Z_g -/
lemma Z_of (rk : S → ℕ) {w} (hp : ∀ u, G.nd u w → ¬ G.top u w → rk u < rk (G.par u w))
    (hE : ¬ G.Ev al L w) {u} (n : G.nd u w) (f : ¬ G.getOK u w)
    (hi : ∀ v, G.nd v w → rk u < rk v → G.getOK v w) : G.ZE al L g u w := by
  obtain ⟨c, l⟩ := G.fail_chain al L hE n f
  have t : ∀ m ≤ g, G.tru L (G.an m u w) w := fun m hm => by
    refine G.tru_of al L hE (c m hm).1 (c m hm).2 (hi _ (G.par_nd _ _ (c m hm).1 (c m hm).2) ?_)
    have := G.rk_anc rk hp c (m+1) (by omega)
    unfold an at *; rw [anc_succ] at this; omega
  exact ⟨⟨c, l, fun m hm => t m hm.le⟩, t g le_rfl⟩
include hL hal
lemma Z_union (hb : K * al < 1) (T : Finset S) (D : ℕ)
    (hD : ∀ w, (T.filter fun u => G.nd u w ∧ ¬ G.top u w).card ≤ D) :
    Pr G.mW (fun w => ∃ u ∈ T, G.ZE al L g u w) ≤ D * ((K * al)^(g+1) / (1 - K * al)) *
      Pr G.mW (fun w => ∃ u ∈ T, G.nd u w ∧ ¬ G.top u w ∧ ¬ G.tru L u w) := by
  have h0 : 0 < 1 - K * al := by linarith
  calc _ ≤ _ := Pr_union G.hW T (G.ZE al L g)
    _ ≤ _ := sum_le_sum fun u _ => G.peel_not al L hL hal hb u
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Pr_le G.hW T
        (fun u w => G.nd u w ∧ ¬ G.top u w ∧ ¬ G.tru L u w) D fun w => le_trans (card_le_card
          fun u hu => by simp only [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.1, hu.2.2.1⟩) (hD w))
          (by positivity)
    _ = _ := by ring
/-- Count form, x = (K·al)^(g+1)/(1-K·al), any g -/
theorem depth_bound_count (hb : K * al < 1) (D : ℕ) (hx : D * ((K * al)^(g+1) / (1 - K * al)) < 1)
    (rk : W → S → ℕ) (hp : ∀ w u, G.nd u w → ¬ G.top u w → rk w u < rk w (G.par u w))
    (hD : ∀ w, (univ.filter fun u => G.nd u w ∧ ¬ G.top u w).card ≤ D) :
    Pr G.mW (fun w => G.Ev al L w ∨ G.Fail w) ≤
      Pr G.mW (G.Ev al L) / (1 - D * ((K * al)^(g+1) / (1 - K * al))) := by
  have h0 : 0 < 1 - K * al := by linarith
  have hu := G.Z_union al L hL hal hb univ D hD
  set M := Pr G.mW (fun w => G.Ev al L w ∨ G.Fail w)
  have a : Pr G.mW (fun w => ∃ u ∈ univ, G.nd u w ∧ ¬ G.top u w ∧ ¬ G.tru L u w) ≤ M :=
    Pr_mono G.hW fun w ⟨u, _, n, t, nt⟩ => by
      by_contra h; rw [not_or] at h
      exact nt (G.tru_of al L h.1 n t (by_contra fun f => h.2 ⟨_, G.par_nd _ _ n t, f⟩))
  have b : M ≤ Pr G.mW (G.Ev al L) + Pr G.mW (fun w => ∃ u ∈ univ, G.ZE al L g u w) := by
    refine le_trans (Pr_mono G.hW fun w hw => ?_) (Pr_or G.hW _ _)
    by_cases hE : G.Ev al L w
    · exact .inl hE
    obtain ⟨u0, h1⟩ := hw.resolve_left hE
    obtain ⟨u, hu, hmax⟩ := (univ.filter fun u => G.nd u w ∧ ¬ G.getOK u w).exists_max_image (rk w)
      ⟨u0, by simpa using h1⟩
    have hu' := (mem_filter.1 hu).2
    refine .inr ⟨u, mem_univ _, G.Z_of al L (rk w) (hp w) hE hu'.1 hu'.2 fun v n lt => ?_⟩
    by_contra f
    have := hmax v (by simp [n, f])
    omega
  have : (0:ℝ) ≤ D * ((K * al)^(g+1) / (1 - K * al)) := by positivity
  rw [le_div_iff₀ (by linarith)]
  nlinarith
/-- Product form: one needed non-top node per height, non-top heights in [1,d) -/
theorem depth_bound_prod (hb : K * al < 1) (h : S → ℕ) (d : ℕ)
    (hp : ∀ w u, G.nd u w → ¬ G.top u w → h u < h (G.par u w))
    (hr : ∀ w u, G.nd u w → ¬ G.top u w → 1 ≤ h u ∧ h u < d)
    (hdis : ∀ w u v, G.nd u w → ¬ G.top u w → G.nd v w → ¬ G.top v w → h u = h v → u = v) :
    Pr G.mW (fun w => G.Ev al L w ∨ G.Fail w) ≤
      (1 + (K * al)^(g+1) / (1 - K * al))^(d-g-1) * Pr G.mW (G.Ev al L) := by
  have h0 : 0 < 1 - K * al := by linarith
  set x := (K * al)^(g+1) / (1 - K * al) with hx
  have x0 : 0 ≤ x := by positivity
  let M : ℕ → ℝ := fun j => Pr G.mW fun w => G.Ev al L w ∨ ∃ u, G.nd u w ∧ ¬ G.getOK u w ∧ j ≤ h u
  have step : ∀ j, M j ≤ (1 + x) * M (j+1) := fun j => by
    have hu := G.Z_union al L hL hal hb (univ.filter fun u => h u = j) 1 (fun w => by
      refine card_le_one.2 fun a ha b hb => ?_
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact hdis w a b ha.2.1 ha.2.2 hb.2.1 hb.2.2 (ha.1.trans hb.1.symm))
    have a : Pr G.mW (fun w => ∃ u ∈ univ.filter (fun u => h u = j),
        G.nd u w ∧ ¬ G.top u w ∧ ¬ G.tru L u w) ≤ M (j+1) :=
      Pr_mono G.hW fun w ⟨u, hj, n, t, nt⟩ => by
        by_contra hh; rw [not_or] at hh
        have := hp w u n t
        have := (mem_filter.1 hj).2
        exact nt (G.tru_of al L hh.1 n t
          (by_contra fun f => hh.2 ⟨_, G.par_nd _ _ n t, f, by omega⟩))
    have b : M j ≤ M (j+1) +
        Pr G.mW (fun w => ∃ u ∈ univ.filter (fun u => h u = j), G.ZE al L g u w) := by
      refine le_trans (Pr_mono G.hW fun w hw => ?_) (Pr_or G.hW _ _)
      by_cases h1 : G.Ev al L w ∨ ∃ u, G.nd u w ∧ ¬ G.getOK u w ∧ j + 1 ≤ h u
      · exact .inl h1
      rw [not_or] at h1
      obtain ⟨u, n, f, hj⟩ := hw.resolve_left h1.1
      have hj' : h u = j := by
        by_contra hne; exact h1.2 ⟨u, n, f, by omega⟩
      exact .inr ⟨u, by simp [hj'], G.Z_of al L h (hp w) h1.1 n f fun v nv lt =>
        by_contra fun fv => h1.2 ⟨v, nv, fv, by omega⟩⟩
    simp only [Nat.cast_one, one_mul] at hu
    nlinarith
  have it : ∀ n, M 1 ≤ (1 + x)^n * M (1+n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc _ ≤ _ := ih
        _ ≤ (1 + x)^n * ((1 + x) * M (1+n+1)) := mul_le_mul_of_nonneg_left (step _) (by positivity)
        _ = _ := by rw [pow_succ, mul_assoc]; rfl
  have a : Pr G.mW (fun w => G.Ev al L w ∨ G.Fail w) ≤ M 1 := Pr_mono G.hW fun w hw => by
    by_cases hE : G.Ev al L w
    · exact .inl hE
    obtain ⟨u, n, f⟩ := hw.resolve_left hE
    have c := (G.fail_chain al L hE n f).1 0 (Nat.zero_le _)
    exact .inr ⟨u, n, f, (hr w u n c.2).1⟩
  have b : M (1 + (d-g-1)) ≤ Pr G.mW (G.Ev al L) := Pr_mono G.hW fun w hw => by
    by_contra hE
    obtain ⟨u, n, f, hj⟩ := hw.resolve_left hE
    have c := (G.fail_chain al L hE n f).1
    have := G.rk_anc h (hp w) c g (by omega)
    have := (hr w _ (c g le_rfl).1 (c g le_rfl).2).2
    unfold an at *; omega
  exact a.trans ((it _).trans (mul_le_mul_of_nonneg_left b (by positivity)))
end Game
/-- The case g = 0: x = K·al (field det is vacuous) -/
theorem Game.depth_bound_zero (G : Game W S P O 0) (al : ℝ) (L : S → Finset O) {K : ℕ}
    (hL : ∀ u, (L u).card ≤ K) (hal : 0 ≤ al) (D : ℕ) (hx : D * (K * al) < 1)
    (rk : W → S → ℕ) (hp : ∀ w u, G.nd u w → ¬ G.top u w → rk w u < rk w (G.par u w))
    (hD : ∀ w, (univ.filter fun u => G.nd u w ∧ ¬ G.top u w).card ≤ D) :
    Pr G.mW (fun w => G.Ev al L w ∨ G.Fail w) ≤ Pr G.mW (G.Ev al L) / (1 - D * (K * al)) := by
  set M := Pr G.mW (fun w => G.Ev al L w ∨ ∃ u ∈ univ, G.XE al L 0 u w)
  have fx : ∀ w u, ¬ G.Ev al L w → G.nd u w → ¬ G.getOK u w → G.XE al L 0 u w :=
    fun w u hE n f => ⟨(G.fail_chain al L hE n f).1, (G.fail_chain al L hE n f).2, by simp⟩
  have a0 : Pr G.mW (fun w => G.Ev al L w ∨ G.Fail w) ≤ M := Pr_mono G.hW fun w hw => by
    by_cases hE : G.Ev al L w
    · exact .inl hE
    obtain ⟨u, n, f⟩ := hw.resolve_left hE
    exact .inr ⟨u, mem_univ _, fx w u hE n f⟩
  have a : Pr G.mW (fun w => ∃ u ∈ univ, G.XE al L 0 u w) ≤ M := Pr_mono G.hW fun w h => .inr h
  have s := sum_Pr_le G.hW univ (G.XE al L 0) D fun w => le_trans (card_le_card fun u hu => by
    simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.1 0 le_rfl) (hD w)
  have z : Pr G.mW (fun w => ∃ u ∈ univ, G.ZE al L 0 u w) ≤ K * al * (D * M) :=
    calc _ ≤ _ := Pr_union G.hW univ (G.ZE al L 0)
      _ ≤ _ := sum_le_sum fun u _ => G.peel1 al L hL hal 0 le_rfl u
      _ = _ := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (s.trans (mul_le_mul_of_nonneg_left a (by positivity))) (by positivity)
  have b : M ≤ Pr G.mW (G.Ev al L) + Pr G.mW (fun w => ∃ u ∈ univ, G.ZE al L 0 u w) := by
    refine le_trans (Pr_mono G.hW fun w hw => ?_) (Pr_or G.hW _ _)
    by_cases hE : G.Ev al L w
    · exact .inl hE
    obtain ⟨u0, _, h1⟩ := hw.resolve_left hE
    obtain ⟨u, hu, hmax⟩ := (univ.filter fun u => G.XE al L 0 u w).exists_max_image (rk w)
      ⟨u0, by simpa using h1⟩
    have hu' := (mem_filter.1 hu).2
    obtain ⟨n, t⟩ := hu'.1 0 le_rfl
    refine .inr ⟨u, mem_univ _, hu', G.tru_of al L hE n t (by_contra fun f => ?_)⟩
    have := hmax _ (mem_filter.2 ⟨mem_univ _, fx w _ hE (G.par_nd _ _ n t) f⟩)
    have := hp w u n t
    exact absurd this (not_lt.2 ‹_›)
  refine a0.trans ?_
  rw [le_div_iff₀ (by linarith)]
  nlinarith
/-- The summary form: at al = 1/(2KD) the factor is 2 -/
theorem Game.summary_factor (G : Game W S P O 0) (L : S → Finset O) {K D : ℕ} (hK : 0 < K) (hD0 : 0 < D)
    (hL : ∀ u, (L u).card ≤ K)
    (rk : W → S → ℕ) (hp : ∀ w u, G.nd u w → ¬ G.top u w → rk w u < rk w (G.par u w))
    (hD : ∀ w, (univ.filter fun u => G.nd u w ∧ ¬ G.top u w).card ≤ D) :
    Pr G.mW (fun w => G.Ev (1 / (2 * K * D)) L w ∨ G.Fail w) ≤ 2 * Pr G.mW (G.Ev (1 / (2 * K * D)) L) := by
  have e : (D : ℝ) * (K * (1 / (2 * K * D))) = 1 / 2 := by field_simp
  have := G.depth_bound_zero (1 / (2 * K * D)) L hL (by positivity) D (by rw [e]; norm_num) rk hp hD
  rw [e] at this
  exact this.trans (le_of_eq (by ring))
/-- "fix the sequences": a bound for every z lifts to the product law, lists L z independent of W -/
theorem average {Z : Type*} [Fintype Z] (mW : W → ℝ) (mZ : Z → ℝ) (hZ : ∀ z, 0 ≤ mZ z)
    (A B : Z → W → Prop) (c : ℝ) (h : ∀ z, Pr mW (A z) ≤ c * Pr mW (B z)) :
    Pr (fun p : Z × W => mZ p.1 * mW p.2) (fun p => A p.1 p.2) ≤
      c * Pr (fun p : Z × W => mZ p.1 * mW p.2) (fun p => B p.1 p.2) := by
  have e : ∀ C : Z → W → Prop, Pr (fun p : Z × W => mZ p.1 * mW p.2) (fun p => C p.1 p.2) =
      ∑ z, mZ z * Pr mW (C z) := fun C => by
    unfold Pr; rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun w _ => ?_
    by_cases a : C z w <;> simp [a]
  rw [e, e, mul_sum]
  exact sum_le_sum fun z _ => by nlinarith [mul_le_mul_of_nonneg_left (h z) (hZ z)]
/-- Agreement (1-5eta/16) al nu exceeds sqrt(k nu) when nu=(1+eta)k/al^2 -/
theorem eta_ok (e : ℝ) (h0 : 0 < e) (h1 : e ≤ 0.84) : 1 < (1 - 5*e/16)^2 * (1 + e) := by
  nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0, mul_nonneg h0.le (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1)) (sub_nonneg.2 h1)]
end Depth
#print axioms Depth.Game.peel
#print axioms Depth.Game.depth_bound_count
#print axioms Depth.Game.depth_bound_prod
#print axioms Depth.Game.depth_bound_zero
#print axioms Depth.Game.summary_factor
#print axioms Depth.average
#print axioms Depth.eta_ok
