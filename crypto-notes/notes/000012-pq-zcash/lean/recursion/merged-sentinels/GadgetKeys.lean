import Mathlib
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LevelKeys
/-! Columns live in an abelian group H (Z_q^h), phases in a seminormed group T (Z_q, centred), duals are H →+ T. -/
structure Gad (H : Type) [AddCommGroup H] (m : ℕ) where
  G : Fin m → H
  inv : H → Fin m → ℤ
  bd : ∀ v k, |inv v k| ≤ 1
  re : ∀ v, ∑ k, inv v k • G k = v
variable {H A T : Type} [AddCommGroup H] [AddCommGroup A] [SeminormedAddCommGroup T] {m : ℕ} (g : Gad H m)
/-- N G^-1(v) -/
def app (N : Fin m → A) (v : H) : A := ∑ k, g.inv v k • N k
/-- w is planted on the block N with message w'^T G, noise ≤ B -/
def Pl (w : A →+ T) (N : Fin m → A) (w' : H →+ T) (B : ℝ) : Prop := ∀ k, ‖w (N k) - w' (g.G k)‖ ≤ B
theorem sm {c : ℤ} (h : |c| ≤ 1) (x : T) : ‖c • x‖ ≤ ‖x‖ := by
  have : c = -1 ∨ c = 0 ∨ c = 1 := by have := abs_le.1 h; omega
  rcases this with rfl | rfl | rfl <;> simp
theorem read {w : A →+ T} {N w' B} (h : Pl g w N w' B) (v : H) : ‖w (app g N v) - w' v‖ ≤ m * B := by
  conv_lhs => rw [← g.re v, map_sum w', g.re v]
  simp only [app, map_sum, map_zsmul, ← sum_sub_distrib, ← smul_sub]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun k _ => (sm (g.bd v k) _).trans (h k)).trans (by simp))
theorem tri {a b c : T} {x y : ℝ} (e : a = b + c) (h : ‖b‖ ≤ x) (h' : ‖c‖ ≤ y) : ‖a‖ ≤ x + y :=
  e ▸ (norm_add_le _ _).trans (add_le_add h h')

/-! Level key. Layer j is p = d-j (bit p from the LSB); w_j = W (d-j). -/
def bit (l p : ℕ) : ℕ := l / 2^p % 2
variable {C : Type} (N : ℕ → ℕ → Fin m → H) (K : ℕ → C → H)
def key (l : ℕ) (c : C) : ℕ → H
  | 0 => 0
  | p+1 => app g (N p (bit l p)) (key l c p) + if bit l p = 0 then K p c else 0
def LayS (i : ℕ) (W : ℕ → H →+ T) (B : ℝ) (p : ℕ) : Prop :=
  if bit i p = 0 then Pl g (W (p+1)) (N p 0) (W p) B ∧ (∀ c, ‖W (p+1) (K p c)‖ ≤ B) ∧ Pl g (W (p+1)) (N p 1) 0 B
  else Pl g (W (p+1)) (N p 1) (W p) B
def LayX (i : ℕ) (W : ℕ → H →+ T) (B : ℝ) (f : C → T) (p : ℕ) : Prop :=
  bit i p ≠ 0 → Pl g (W (p+1)) (N p 0) 0 B ∧ ∀ c, ‖W (p+1) (K p c) - f c‖ ≤ B

theorem key_read (i l : ℕ) (W : ℕ → H →+ T) (B : ℝ) (hB : 0 ≤ B) (f : C → T) (c : C) (d : ℕ) (hS : ∀ p < d, LayS g N K i W B p) :
    (i % 2^d ≤ l % 2^d → ‖W d (key g N K l c d)‖ ≤ d * (m + 1) * B) ∧
    ((∀ p < d, LayX g N K i W B f p) → l % 2^d < i % 2^d → ‖W d (key g N K l c d) - f c‖ ≤ d * (m + 1) * B) := by
  induction d with
  | zero => simp [key, Nat.mod_one]
  | succ p ih =>
    obtain ⟨i1, i2⟩ := ih fun r h => hS r (by omega)
    have s := hS p (by omega)
    have a : i % 2^p < 2^p := Nat.mod_lt _ (by positivity)
    have b : l % 2^p < 2^p := Nat.mod_lt _ (by positivity)
    have pB : (0:ℝ) ≤ p * (m + 1) * B := by positivity
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
    change (_ + _ * bit i p ≤ _ + _ * bit l p → _) ∧ (_ → _ + _ * bit l p < _ + _ * bit i p → _)
    have hi : bit i p = 0 ∨ bit i p = 1 := by unfold bit; omega
    have hl : bit l p = 0 ∨ bit l p = 1 := by unfold bit; omega
    set v := key g N K l c p with hv
    rcases hi with hi | hi <;> rcases hl with hl | hl <;> simp only [LayS, hi, if_true, one_ne_zero, if_false] at s <;>
      simp only [key, hi, hl, ← hv, if_true, one_ne_zero, if_false, add_zero, mul_zero, mul_one, map_add] <;> push_cast
    · refine ⟨fun h => ?_, fun x h => ?_⟩
      · refine (tri (by abel) (tri rfl (read g s.1 v) (s.2.1 c)) (i1 h)).trans (by linarith)
      · refine (tri (by abel) (tri rfl (read g s.1 v) (s.2.1 c)) (i2 (fun r h => x r (by omega)) h)).trans (by linarith)
    · refine ⟨fun _ => ?_, fun _ h => by omega⟩
      have := read g s.2.2 v; simp at this; linarith
    · refine ⟨fun h => by omega, fun x _ => ?_⟩
      have y := x p (by omega) (by omega)
      have := read g y.1 v; simp at this
      exact (tri (by abel) this (y.2 c)).trans (by linarith)
    · refine ⟨fun h => ?_, fun x h => ?_⟩
      · exact (tri (by abel) (read g s v) (i1 (by omega))).trans (by linarith)
      · exact (tri (by abel) (read g s v) (i2 (fun r h => x r (by omega)) (by omega))).trans (by linarith)

/-- Patterns: columns some k = R_l, none = k_l; B_S = d(m+1)B0. -/
theorem patterns (K : ℕ → Option (Fin m) → H) (i l d : ℕ) (hi : i < 2^d) (hl : l < 2^d) (W : ℕ → H →+ T) (B : ℝ) (hB : 0 ≤ B)
    (half : T) (hS : ∀ p < d, LayS g N K i W B p) :
    (i ≤ l → Pl g (W d) (fun k => key g N K l (some k) d) 0 (d * (m + 1) * B) ∧ ‖W d (key g N K l none d)‖ ≤ d * (m + 1) * B) ∧
    ((∀ p < d, LayX g N K i W B (fun c => c.elim half fun k => - W d (g.G k)) p) → l < i →
      Pl g (W d) (fun k => key g N K l (some k) d) (- W d) (d * (m + 1) * B) ∧
      ‖W d (key g N K l none d) - half‖ ≤ d * (m + 1) * B) := by
  have := fun c => key_read g N K i l W B hB (fun c => c.elim half fun k => - W d (g.G k)) c d hS
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hl] at this
  exact ⟨fun h => ⟨fun k => by simpa using (this _).1 h, (this _).1 h⟩, fun x h => ⟨fun k => (this (some k)).2 x h, (this none).2 x h⟩⟩

/-- counter carry -/
theorem carry (i d : ℕ) (h : i + 1 < 2^d) : ∃ s < d, bit i s = 0 ∧ bit (i+1) s = 1 ∧
    (∀ p < s, bit i p = 1 ∧ bit (i+1) p = 0) ∧ ∀ p, s < p → bit (i+1) p = bit i p := by
  have sh : ∀ l p, bit l (p+1) = bit (l/2) p := fun l p => by unfold bit; rw [pow_succ', Nat.div_div_eq_div_mul]
  have z : ∀ l, bit l 0 = l % 2 := fun l => by simp [bit]
  induction d generalizing i with
  | zero => simp at h
  | succ d ih =>
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · refine ⟨0, by omega, by rw [z]; omega, by rw [z]; omega, by omega, fun p hp => ?_⟩
      obtain ⟨p, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      rw [sh, sh, show (i+1)/2 = i/2 by omega]
    · have k : (i+1)/2 = i/2 + 1 := by omega
      obtain ⟨s, a, b, c, e1, e2⟩ := ih (i/2) (by rw [pow_succ] at h; omega)
      refine ⟨s+1, by omega, by rw [sh, b], by rw [sh, k, c], fun p hp => ?_, fun p hp => ?_⟩
      · rcases p with _ | p
        · rw [z, z]; omega
        · rw [sh, sh, k]; exact e1 p (by omega)
      · obtain ⟨p, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
        rw [sh, sh, k]; exact e2 p (by omega)

theorem comb {t : ℕ} (P : Fin t → ℤ) (hP : ∀ b, |P b| ≤ 1) (e : Fin t → T) (B : ℝ) (h : ∀ b, ‖e b‖ ≤ B) :
    ‖∑ b, P b • e b‖ ≤ t * B :=
  (norm_sum_le _ _).trans ((sum_le_sum fun k _ => (sm (hP k) _).trans (h k)).trans (by simp))
theorem Pl_comb {t : ℕ} (P : Fin t → ℤ) (hP : ∀ b, |P b| ≤ 1) {z : Fin t → A →+ T} {z' : Fin t → H →+ T} {M B}
    (h : ∀ b, Pl g (z b) M (z' b) B) : Pl g (∑ b, P b • z b) M (∑ b, P b • z' b) (t * B) := fun k => by
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, ← sum_sub_distrib, ← smul_sub]
  exact comb P hP _ B fun b => h b k
theorem Pl_three {ρ : ℤ} (hρ : |ρ| ≤ 1) {o x z : A →+ T} {o' x' z' : H →+ T} {M a b c}
    (h : Pl g o M o' a) (hx : Pl g x M x' b) (hz : Pl g z M z' c) : Pl g (o + ρ • x + z) M (o' + ρ • x' + z') (a + b + c) := fun k =>
  tri (by simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_sub]; abel) (tri rfl (h k) ((sm hρ _).trans (hx k))) (hz k)

/-- om' = o + ρ x + Σ P z above the carry s, Σ P z at and below it (one sentinel row) -/
def merge {t : ℕ} (s : ℕ) (ρ : ℤ) (P : Fin t → ℤ) (o x : ℕ → H →+ T) (z : Fin t → ℕ → H →+ T) (n : ℕ) : H →+ T :=
  if s < n then o n + ρ • x n + ∑ b, P b • z b n else ∑ b, P b • z b n
/-- **Layer messages**: om' has pattern S_(i+1) on every layer; noise adds above the carry, is Pz's alone below. -/
theorem layer_messages {t : ℕ} (i s : ℕ) (h0 : bit i s = 0) (h1 : bit (i+1) s = 1) (hi : ∀ p, s < p → bit (i+1) p = bit i p)
    (ρ : ℤ) (hρ : |ρ| ≤ 1) (P : Fin t → ℤ) (hP : ∀ b, |P b| ≤ 1) (o x : ℕ → H →+ T) (z : Fin t → ℕ → H →+ T)
    (a b c : ℝ) (p : ℕ) (hz : ∀ j, LayS g N K (i+1) (z j) c p) :
    (p < s → LayS g N K (i+1) (merge s ρ P o x z) (t * c) p) ∧
    (s ≤ p → LayS g N K i o a p → LayS g N K i x b p → LayS g N K (i+1) (merge s ρ P o x z) (a + b + t * c) p) := by
  have Z : LayS g N K (i+1) (fun n => ∑ j, P j • z j n) (t * c) p := by
    unfold LayS at *
    split_ifs at * with e
    · refine ⟨Pl_comb g P hP fun j => (hz j).1, fun k => ?_, by simpa using Pl_comb g P hP fun j => (hz j).2.2⟩
      simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
      exact comb P hP _ c fun j => (hz j).2.1 k
    · exact Pl_comb g P hP hz
  refine ⟨fun h => ?_, fun h ho hx => ?_⟩
  · simpa only [LayS, merge, show ¬ s < p + 1 by omega, show ¬ s < p by omega, if_false] using Z
  rcases h.eq_or_lt with rfl | h
  · simp only [LayS, h0, h1, if_true, one_ne_zero, if_false, merge, Nat.lt_succ_self, lt_irrefl] at *
    simpa using Pl_three g hρ ho.2.2 hx.2.2 Z
  · simp only [LayS, hi p h, merge, h, show s < p + 1 by omega, if_true] at ho hx Z ⊢
    split_ifs at * with e
    · exact ⟨Pl_three g hρ ho.1 hx.1 Z.1, fun k => tri (by simp) (tri rfl (ho.2.1 k) ((sm hρ _).trans (hx.2.1 k))) (Z.2.1 k),
        by simpa using Pl_three g hρ ho.2.2 hx.2.2 Z.2.2⟩
    · exact Pl_three g hρ ho hx Z
/-- anchor duals add up to messages (om', Ga) on the A_k columns. -/
theorem anchor_duals_add {t : ℕ} (ρ γ : ℤ) (hρ : |ρ| ≤ 1) (P : Fin t → ℤ) (hP : ∀ b, |P b| ≤ 1) (v vx : A →+ T) (vz : Fin t → A →+ T)
    (o x : H →+ T) (z : Fin t → H →+ T) (J a b c) (h : Pl g v J (γ • o) a) (hx : Pl g vx J (γ • x) b) (hz : ∀ j, Pl g (vz j) J (γ • z j) c) :
    Pl g (v + ρ • vx + ∑ j, P j • vz j) J (γ • (o + ρ • x + ∑ j, P j • z j)) (a + b + t * c) := by
  have := Pl_three g hρ h hx (Pl_comb g P hP hz)
  rwa [smul_add, smul_add, smul_sum, smul_comm γ ρ, sum_congr rfl fun j _ => smul_comm γ (P j) (z j)]
/-- the merged phase difference splits termwise, for every D, F -/
theorem hybrid_diff_split {t : ℕ} (ρ : ℤ) (P : Fin t → ℤ) (v vx : A →+ T) (vz : Fin t → A →+ T) (o x : H →+ T) (z : Fin t → H →+ T) (D : H) (F : A) :
    (o + ρ • x + ∑ j, P j • z j) D - (v + ρ • vx + ∑ j, P j • vz j) F =
      (o D - v F) + (ρ • (x D - vx F) + ∑ j, P j • (z j D - vz j F)) := by
  simp only [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, smul_sub, sum_sub_distrib]; abel
/-! Selector: the branching program unfolded to a tree. -/
inductive BP (κ : Type) | sink (b : Bool) | node (k : κ) (u0 u1 : BP κ)
def BP.depth {κ} : BP κ → ℕ | .sink _ => 0 | .node _ a b => max a.depth b.depth + 1
def BP.run {κ} (sk : κ → Bool) : BP κ → Bool | .sink b => b | .node k a b => if sk k then b.run sk else a.run sk
def sel {κ} (Ck : κ → Fin m → H) (c : Fin m) : BP κ → H
  | .sink b => if b then g.G c else 0
  | .node k a b => sel Ck c a + app g (Ck k) (sel Ck c b - sel Ck c a)
theorem mux {w : H →+ T} {Cm : Fin m → H} {b : Bool} {B} (h : Pl g w Cm (if b then w else 0) B) (u0 u1 : H) :
    ‖w (u0 + app g Cm (u1 - u0)) - w (if b then u1 else u0)‖ ≤ m * B := by
  have := read g h (u1 - u0)
  cases b <;> simp at this ⊢
  · exact this
  · convert this using 2; abel
theorem selector {κ} (Ak : κ → Fin m → H) (sk : κ → Bool) (w : H →+ T) (B : ℝ) (hB : 0 ≤ B) (h : ∀ k, Pl g w (Ak k) 0 B)
    (P : BP κ) (lB : ℕ) (hl : P.depth ≤ lB) :
    Pl g w (fun c => sel g (fun k j => Ak k j + if sk k then g.G j else 0) c P) (if P.run sk then w else 0) (lB * m * B) := by
  intro c
  induction P generalizing lB with
  | sink b => cases b <;> simp [sel, BP.run] <;> positivity
  | node k a b ia ib =>
    obtain ⟨n, rfl⟩ : ∃ n, lB = n + 1 := ⟨lB - 1, by simp [BP.depth] at hl; omega⟩
    simp only [BP.depth] at hl
    have p : Pl g w (fun j => Ak k j + if sk k then g.G j else 0) (if sk k then w else 0) B := fun j => by
      have := h k j; cases sk k <;> simpa using this
    have x := mux g p (sel g (fun k j => Ak k j + if sk k then g.G j else 0) c a) (sel g (fun k j => Ak k j + if sk k then g.G j else 0) c b)
    have ia := ia n (by omega)
    have ib := ib n (by omega)
    simp only [sel]; push_cast
    by_cases e : sk k = true
    · rw [if_pos e] at x; rw [show BP.run sk (.node k a b) = b.run sk by simp [BP.run, e]]; exact (tri (by abel) x ib).trans (by linarith)
    · rw [if_neg e] at x; rw [show BP.run sk (.node k a b) = a.run sk by simp [BP.run, e]]; exact (tri (by abel) x ia).trans (by linarith)

/-! Step[pi], the F* cases and the ends, with explicit constants. -/
section step
def Et (R : Fin m → H) (E : H) : H := E + app g R E
def bz (b : Bool) : ℤ := if b then 1 else 0
theorem bz_abs (b) : |bz b| ≤ 1 := by cases b <;> simp [bz]
def Eh (R : Fin m → H) (k E : H) (b : Bool) : H := Et g R E + bz b • k
/-- the parent's column -/
def par (Cm : Fin m → H) (e1 e2 : H) : H := e1 + app g Cm (e2 - e1)
/-- register after n steps -/
def reg (J : ℕ → Fin m → A) (e : ℕ → H) (n : ℕ) : A := ∑ j ∈ range n, app g (J j) (e j)
def B1 (m : ℕ) (BS BC B0 : ℝ) : ℝ := 3 * m * (BS + BC + B0)
/-- rounding to {0, half}; |half| ≥ (q-1)/2 -/
noncomputable def rd (q : ℝ) (y : T) : Bool := decide (q / 4 ≤ ‖y‖)
variable {q BS BC B0 : ℝ} {half : T} {x w : H →+ T} {R Rc Cm : Fin m → H} {k kc : H}

theorem rd_far (hh : q / 2 - 1/2 ≤ ‖half‖) (y : T) (b : Bool) (h : rd q y ≠ b) : q / 4 - 1/2 ≤ ‖y - bz b • half‖ := by
  cases b <;> simp [rd, bz] at h ⊢
  · linarith
  · linarith [norm_sub_norm_le half y, norm_sub_rev half y]
theorem low (h : Pl g x R (-x) BS) (E : H) : ‖x (Et g R E)‖ ≤ m * BS := by
  have := read g h E; simpa [Et, add_comm] using this
theorem low_hat (hB : 0 ≤ BS) (h : Pl g x R (-x) BS) (hk : ‖x k - half‖ ≤ BS) (E : H) (b : Bool) :
    ‖x (Eh g R k E b) - bz b • half‖ ≤ m * BS + BS :=
  tri (by simp only [Eh, map_add, map_zsmul, smul_sub]; abel) (low g h E) ((sm (bz_abs b) _).trans hk)
theorem valid_step {s : Bool} (h : Pl g w R 0 BS) (hC : Pl g w Cm (if s then w else 0) BC) (e1 e2 : H) :
    ‖w (Et g R (par g Cm e1 e2)) - w (if s then e2 else e1)‖ ≤ m * (BS + BC) := by
  have a := read g h (par g Cm e1 e2)
  exact (tri (by simp [Et, par]; abel) a (mux g hC e1 e2)).trans (by linarith)
theorem valid_step_x {s : Bool} (hS : 0 ≤ BS) (h : Pl g x R 0 BS) (hC : Pl g x Cm (if s then x else 0) BC) (e1 e2 E : H) (b : Bool)
    (hc : (if s then e2 else e1) = Eh g Rc kc E b) (hR : Pl g x Rc (-x) BS) (hk : ‖x kc - half‖ ≤ BS) :
    ‖x (Et g R (par g Cm e1 e2)) - bz b • half‖ ≤ m * (BS + BC) + (m * BS + BS) :=
  tri (by rw [hc]; abel) (valid_step g h hC e1 e2) (low_hat g hS hR hk E b)
theorem le_B1 (hm : 1 ≤ m) (hS : 0 ≤ BS) (hC : 0 ≤ BC) (h0 : 0 ≤ B0) : m * (BS + BC) + (m * BS + BS) ≤ B1 m BS BC B0 := by
  have : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold B1; nlinarith
/-- an anchor dual reads a register; each step costs m B0, for ANY columns (so it is a local invariant) -/
theorem anchor {v : A →+ T} {J} {γ : ℕ → ℤ} {B} (e : ℕ → H) (n : ℕ) (h : ∀ j < n, Pl g v (J j) (γ j • w) B) :
    ‖v (reg g J e n) - ∑ j ∈ range n, γ j • w (e j)‖ ≤ n * (m * B) := by
  simp only [reg, map_sum, ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun j hj => read g (h j (mem_range.1 hj)) (e j)).trans (by simp))
theorem sumbd (f : ℕ → T) (γ : ℕ → ℤ) (hγ : ∀ j, |γ j| ≤ 1) (n : ℕ) (B : ℝ) (h : ∀ j < n, ‖f j‖ ≤ B) :
    ‖∑ j ∈ range n, γ j • f j‖ ≤ n * B :=
  (norm_sum_le _ _).trans ((sum_le_sum fun j hj => (sm (hγ j) _).trans (h j (mem_range.1 hj))).trans (by simp))
/-- w(Eh - k pi)Ga - v F : one entry of eps, y or eta -/
def gap (w : H →+ T) (v : A →+ T) (eh : ℕ → H) (k : H) (π : ℕ → Bool) (γ : ℕ → ℤ) (L : ℕ) (F : A) : T :=
  ∑ j ∈ range L, γ j • w (eh j - bz (π j) • k) - v F

variable {L t : ℕ} {Rr : ℝ} {v : A →+ T} {J : ℕ → Fin m → A} {γ : ℕ → ℤ}
structure Par (m L t : ℕ) (q BS BC B0 Rr : ℝ) : Prop where
  m1 : 1 ≤ m
  L1 : 1 ≤ L
  t1 : 1 ≤ t
  S : 0 ≤ BS
  C : 0 ≤ BC
  O : 1 ≤ B0
  R : 0 ≤ Rr
  q : 16 * t * (Rr + L * B1 m BS BC B0) ≤ q
theorem Par.facts (p : Par m L t q BS BC B0 Rr) : ∃ a b c, a = m * BS ∧ b = m * BC ∧ c = m * B0 ∧ BS ≤ a ∧ 0 ≤ b ∧ 1 ≤ c ∧
    a ≤ L * a ∧ b ≤ L * b ∧ c ≤ L * c ∧ L * B1 m BS BC B0 = 3 * (L * a) + 3 * (L * b) + 3 * (L * c) ∧ L * BS ≤ L * a ∧
    16 * (Rr + L * B1 m BS BC B0) ≤ q := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast p.m1
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast p.L1
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast p.t1
  have := p.S; have := p.C; have := p.O; have := p.R
  have a : BS ≤ m * BS := by nlinarith
  have b : 0 ≤ m * BC := by positivity
  have c : 1 ≤ m * B0 := by nlinarith
  have d : 0 ≤ Rr + L * B1 m BS BC B0 := by have : 0 ≤ B0 := by linarith
                                            unfold B1; positivity
  exact ⟨_, _, _, rfl, rfl, rfl, a, b, c, by nlinarith, by nlinarith, by nlinarith, by unfold B1; ring, by nlinarith, by nlinarith [p.q]⟩

/-- top end: l < i gives pi* = pi and |eps| ≤ L * B1 m BS BC B0. -/
theorem top_end (p : Par m L t q BS BC B0 Rr) (hh : q / 2 - 1/2 ≤ ‖half‖) (hR : Pl g x R (-x) BS) (hk : ‖x k - half‖ ≤ BS)
    (E : ℕ → H) (π : ℕ → Bool) (hv : ∀ j < L, Pl g v (J j) (γ j • w) B0) :
    (∀ j, rd q (x (Eh g R k (E j) (π j))) = π j) ∧
    ‖gap w v (fun j => Eh g R k (E j) (π j)) k π γ L (reg g J (fun j => Et g R (E j)) L)‖ ≤ L * B1 m BS BC B0 := by
  obtain ⟨a, b, c, ha, hb, hc, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := p.facts
  have := p.S; have := p.R
  refine ⟨fun j => by_contra fun h => ?_, ?_⟩
  · linarith [rd_far hh _ _ h, low_hat g p.S hR hk (E j) (π j)]
  · have := anchor g (fun j => Et g R (E j)) L hv
    simp only [gap, Eh, add_sub_cancel_right]
    rw [norm_sub_rev]; rw [← hc] at this; linarith

/-- skip: F' = register of a run at level l' < i (or 0), |eta_x| ≤ R, pi*_j ≠ pi'_j ⇒ the large-shift event, free of anchor duals. -/
theorem skip (p : Par m L t q BS BC B0 Rr) (hh : q / 2 - 1/2 ≤ ‖half‖) (hR : Pl g x R (-x) BS) (hk : ‖x k - half‖ ≤ BS)
    (hγ : ∀ j, |γ j| ≤ 1) (hv : ∀ j < L, Pl g v (J j) (γ j • x) B0) (E eh : ℕ → H) (π : ℕ → Bool) :
    (∀ n ≤ L, ‖v (reg g J (fun j => Et g R (E j)) n)‖ ≤ n * B1 m BS BC B0) ∧
    (∀ F, ‖v F‖ ≤ L * B1 m BS BC B0 → ‖gap x v eh k π γ L F‖ ≤ Rr →
      ‖∑ j ∈ range L, γ j • x (eh j - bz (π j) • k)‖ ≤ Rr + L * B1 m BS BC B0) ∧
    ∀ j, rd q (x (eh j)) ≠ π j → q / 4 - L * B1 m BS BC B0 ≤ ‖x (eh j - bz (π j) • k)‖ ∧
      2 * (Rr + L * B1 m BS BC B0) < ‖x (eh j - bz (π j) • k)‖ := by
  obtain ⟨a, b, c, ha, hb, hc, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := p.facts
  have := p.S; have := p.R
  refine ⟨fun n hn => ?_, fun F h h' => tri (by simp [gap]) h' h, fun j h => ?_⟩
  · refine (tri (by abel) (anchor g _ n fun j hj => hv j (by omega)) (sumbd _ γ hγ n _ fun j _ => low g hR (E j))).trans ?_
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold B1; linarith
  · have e : ‖x (eh j) - bz (π j) • half‖ ≤ ‖x (eh j - bz (π j) • k)‖ + BS :=
      tri (by simp only [map_sub, map_zsmul, smul_sub]; abel) le_rfl ((sm (bz_abs (π j)) _).trans hk)
    have := rd_far hh _ _ h
    constructor <;> linarith

end step

/-! LOCAL forms: the step hypotheses yield single valid steps on arbitrary states, never a whole run. -/
section loc
variable {q BS BC B0 Rr : ℝ} {half : T} {x w : H →+ T} {R Rc Cm : Fin m → H} {k kc : H} {L t : ℕ} {v th v0 : A →+ T} {Jn : Fin m → A} {γ : ℤ}
theorem loc {B b : ℝ} {w' : H →+ T} (h : Pl g v Jn w' B) (S : A) (c : T) (e : H) (hS : ‖v S - c‖ ≤ b) :
    ‖v (S + app g Jn e) - (c + w' e)‖ ≤ b + m * B := tri (by rw [map_add]; abel) hS (read g h e)
theorem loc_skip (p : Par m L t q BS BC B0 Rr) (hR : Pl g x R (-x) BS) (hγ : |γ| ≤ 1) (h : Pl g v Jn (γ • x) B0) (S : A) (E : H) (n : ℕ)
    (hS : ‖v S‖ ≤ n * B1 m BS BC B0) : ‖v (S + app g Jn (Et g R E))‖ ≤ (n + 1 : ℕ) * B1 m BS BC B0 := by
  obtain ⟨a, b, c, ha, hb, hc, f1, f2, f3, -⟩ := p.facts
  have := p.S
  refine (tri (by simp) (loc g h S 0 (Et g R E) (by simpa using hS)) ((sm hγ _).trans (low g hR E))).trans ?_
  push_cast; unfold B1; linarith
/-- v^x - v0 - Ga_j th has message 0 on every J_n, noise 3 B0 -/
theorem zero_msg (Γ : ℕ → ℤ) (j n : ℕ) (hγ : |Γ j| ≤ 1) (hv : Pl g v Jn (Γ n • x) B0) (h0 : Pl g v0 Jn (Function.update Γ j 0 n • x) B0)
    (ht : Pl g th Jn ((if n = j then 1 else 0 : ℤ) • x) B0) : Pl g (v - v0 - Γ j • th) Jn 0 (3 * B0) := fun i => by
  have a := h0 i; have b := (sm hγ _).trans (ht i)
  rw [← norm_neg] at a b
  refine (tri ?_ (tri rfl (hv i) a) b).trans (by linarith)
  by_cases e : n = j
  · subst e; simp [smul_sub]; abel
  · simp [e, smul_sub]; abel
/-- step j of the window dual; other steps are loc with message 0 -/
theorem loc_win (h : Pl g th Jn x B0) (S : A) (e : H) (b : Bool) {a s : ℝ} (hS : ‖th S‖ ≤ a) (hb : ‖x e - bz b • half‖ ≤ s) :
    ‖th (S + app g Jn e) - bz b • half‖ ≤ a + m * B0 + s :=
  tri (by abel) (loc g h S 0 e (by simpa using hS)) hb
/-- the window case from the two slid invariants on F' alone -/
theorem window_loc (p : Par m L t q BS BC B0 Rr) (hh : q / 2 - 1/2 ≤ ‖half‖) (hk : ‖x k‖ ≤ BS) (Γ : ℕ → ℤ) (j : ℕ) (hj : j < L)
    (eh : ℕ → H) (π : ℕ → Bool) (b : Bool) (F : A) (wrong : rd q (x (eh j)) ≠ b)
    (i1 : ‖th F - bz b • half‖ ≤ L * (m * B0) + B1 m BS BC B0) (i2 : ‖(v - v0 - Γ j • th) F‖ ≤ L * (m * (3 * B0))) :
    2 * (Rr + L * B1 m BS BC B0) < ‖x (eh j - bz (π j) • k) - th F‖ ∧
    q / 4 - 2 * (L * B1 m BS BC B0) ≤ ‖x (eh j - bz (π j) • k) - th F‖ ∧
    (‖gap x v eh k π Γ L F‖ ≤ Rr →
      ‖gap x v0 eh k π (Function.update Γ j 0) L F + Γ j • (x (eh j - bz (π j) • k) - th F)‖ ≤ Rr + L * B1 m BS BC B0) := by
  obtain ⟨a, b', c, ha, hb', hc, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := p.facts
  have := p.S; have := p.R
  have e1 : B1 m BS BC B0 = 3 * a + 3 * b' + 3 * c := by rw [ha, hb', hc]; unfold B1; ring
  have e2 : L * (m * (3 * B0)) = 3 * (L * c) := by rw [hc]; ring
  rw [← hc] at i1
  have up : ∀ f : ℕ → T, ∑ n ∈ range L, Γ n • f n = ∑ n ∈ range L, Function.update Γ j 0 n • f n + Γ j • f j := fun f => by
    rw [← sum_erase_add _ _ (mem_range.2 hj), ← sum_erase_add _ _ (mem_range.2 hj), Function.update_self, zero_smul, add_zero]
    congr 1; exact sum_congr rfl fun n hn => by rw [Function.update_of_ne (ne_of_mem_erase hn)]
  have e : ‖x (eh j) - bz b • half‖ ≤ ‖x (eh j - bz (π j) • k) - th F‖ + BS + (L * c + B1 m BS BC B0) :=
    tri (by simp only [map_sub, map_zsmul]; abel) (tri rfl le_rfl ((sm (bz_abs (π j)) _).trans hk)) i1
  have := rd_far hh _ _ wrong
  refine ⟨by linarith, by linarith, fun h => (tri ?_ h i2).trans (by linarith)⟩
  simp only [gap, up, smul_sub, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply]; abel
/-- the main invariant, one step with the right bit -/
theorem loc_main (p : Par m L t q BS BC B0 Rr) {s : Bool} (hR : Pl g w R 0 BS) (hC : Pl g w Cm (if s then w else 0) BC)
    (hγ : |γ| ≤ 1) (h : Pl g v Jn (γ • w) B0) (e1 e2 E : H) (b : Bool) (hc : (if s then e2 else e1) = Eh g Rc kc E b)
    (S Sc : A) (c : T) (n : ℕ) (hS : ‖v (S - Sc) - c‖ ≤ n * (B1 m BS BC B0 - BS)) :
    ‖v ((S + app g Jn (Et g R (par g Cm e1 e2))) - (Sc + app g Jn (Et g Rc E))) - (c + γ • w (bz b • kc))‖ ≤
      (n + 1 : ℕ) * (B1 m BS BC B0 - BS) := by
  obtain ⟨a, b', c', ha, hb, hc', f1, f2, f3, -⟩ := p.facts
  have := p.S
  have a2 := read g h (Et g Rc E)
  rw [norm_sub_rev] at a2
  have a3 := valid_step g hR hC e1 e2
  rw [hc] at a3
  refine (tri ?_ (tri rfl (tri rfl hS (read g h (Et g R (par g Cm e1 e2)))) a2) ((sm hγ _).trans a3)).trans ?_
  · simp only [Eh, map_sub, map_add, smul_sub, smul_add, AddMonoidHom.smul_apply]; abel
  · push_cast; unfold B1; linarith
theorem main_end (hS : 0 ≤ BS) (hk : ‖w k‖ ≤ BS) (Γ : ℕ → ℤ) (hγ : ∀ j, |Γ j| ≤ 1) (eh : ℕ → H) (π πs : ℕ → Bool) (F Fc : A) (b1 : ℝ)
    (I : ‖v (F - Fc) - ∑ j ∈ range L, Γ j • w (bz (πs j) • kc)‖ ≤ L * (b1 - BS)) :
    ‖gap w v eh kc πs Γ L Fc - gap w v eh k π Γ L F‖ ≤ L * b1 := by
  have a4 := sumbd (fun j => w (bz (π j) • k)) Γ hγ L BS fun j _ => by rw [map_zsmul]; exact (sm (bz_abs _) _).trans hk
  refine (tri ?_ I a4).trans (by linarith)
  simp only [gap, map_sub, smul_sub, sum_sub_distrib]; abel
end loc

/-- LWE hops of one step (first hop, anchor duals, layer messages, skip, L windows) and of the ends; heights h, a. -/
theorem counts (L u u' t n : ℕ) (h : 1 ≤ u') :
    (1 + t + u' * (1 + t)) + u' * (1 + t) + (2 * t + 1) + u' * (u + t + 1) + L * (1 + u' + u' * (u + t + 1)) ≤ (L + 4) * ((u' + 1) * (u + t + 2)) ∧
    (u + u * u') + 2 * (u * u' + u + 1) ≤ 4 * ((u' + 1) * (u + t + 2)) ∧
    n + 1 + (u + t + 1) ≤ n + u + t + 3 ∧ n + 1 + (u' * (u + t + 1) + u') ≤ n + 2 + u' * (u + t + 2) := by
  refine ⟨?_, by nlinarith, by omega, by nlinarith⟩
  have : L * (1 + u' + u' * (u + t + 1)) ≤ L * ((u' + 1) * (u + t + 2)) := Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith
/-- the binary gadget on Z_q^h exists (m = h * nb, q ≤ 2^nb) -/
theorem gad_exists (q h nb : ℕ) [NeZero q] (hq : q ≤ 2^nb) : Nonempty (Gad (Fin h → ZMod q) (h * nb)) := by
  have bits : ∀ n a : ℕ, ∑ i ∈ range n, bit a i * 2^i = a % 2^n := fun n a => by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, bit, mul_comm]
  refine ⟨⟨fun k => Pi.single (finProdFinEquiv.symm k).1 (2^((finProdFinEquiv.symm k).2 : ℕ)),
    fun v k => bit (v (finProdFinEquiv.symm k).1).val (finProdFinEquiv.symm k).2, fun v k => ?_, fun v => ?_⟩⟩
  · rw [abs_of_nonneg (by positivity)]; unfold bit; omega
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    ext a
    have := congrArg (Nat.cast : ℕ → ZMod q) (bits nb (v a).val)
    rw [Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le hq), ZMod.natCast_zmod_val, sum_range] at this
    rw [← this, Finset.sum_apply, sum_eq_single a] <;> simp +contextual [Pi.single_apply, eq_comm]
end LevelKeys
#print axioms LevelKeys.patterns
#print axioms LevelKeys.carry
#print axioms LevelKeys.layer_messages
#print axioms LevelKeys.anchor_duals_add
#print axioms LevelKeys.hybrid_diff_split
#print axioms LevelKeys.selector
#print axioms LevelKeys.top_end
#print axioms LevelKeys.skip
#print axioms LevelKeys.valid_step_x
#print axioms LevelKeys.loc_skip
#print axioms LevelKeys.zero_msg
#print axioms LevelKeys.loc_win
#print axioms LevelKeys.window_loc
#print axioms LevelKeys.loc_main
#print axioms LevelKeys.main_end
#print axioms LevelKeys.counts
#print axioms LevelKeys.gad_exists
