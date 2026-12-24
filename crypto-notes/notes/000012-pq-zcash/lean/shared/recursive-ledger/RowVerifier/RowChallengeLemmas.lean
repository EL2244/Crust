import RowVerifier.RowStepLemmas
open Finset Classical
namespace TowerProofs.SlotPrograms
open IP
variable {K Msg Cell : Type} [Field K]
theorem sum_pt {n N} {ix : ℕ → ℕ} (h : ∀ j < N, ix j < n) (f g : ℕ → K) : ∑ x ∈ range n, f x * ∑ j ∈ range N, (if x = ix j then g j else 0) = ∑ j ∈ range N, f (ix j) * g j := by
  simp only [mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun j m => by simp [h j (mem_range.1 m)]
namespace Fr
variable (F : Fr K Msg Cell) (c : Co K)
def A0 (j : ℕ) : K := ∑ k ∈ range 128, cs c.sg k (ck F.τ c.r k) * F.mu c j ^ 2 ^ k
def a0 (x : ℕ) : K := ∑ i ∈ range F.w, eqT c.u i * if i * F.m + x < F.P.NW / 2 then F.A0 c (i * F.m + x) else 0
def ixj (j : ℕ) : ℕ := j % F.m + 64 * (j / F.m)
def M (n : ℕ) : K := ∑ j ∈ range (F.P.NW / 2), if n = F.ixj j then F.mu c j else 0
def Ψ (p z : List K) (n : ℕ) : K := ∑ k ∈ range 128, (∏ b ∈ range 7, F.fac c z k b) * eqT ((p ++ c.u).map (fi k)) n
noncomputable def app (dA : Msg → ℕ → K) (cl : Cell → Option (K × K)) (T : K) (Y : ℕ → K) : IP Msg Cell K := (rounds (F.ch 1) 2 (stP dA) 6 [] T).bind fun a => send 0 fun m =>
  check (a.2 = (∑ x ∈ range F.m, eqT a.1 x * Y (F.H + x)) * (c.be * dA m 0)) <| (rounds (F.ch 0) 1 (stI dA) 7 [] (dA m 0)).bind fun b => (rounds (F.ch 1) 2 (stP dA) (5 + F.LR) [] b.2).bind fun d =>
  send 2 fun n => chal cl fun z => check (stP dA d.1 d.2 n z.1 = F.psi c a.1 b.1 (d.1 ++ [z.1]) * F.muE c (d.1 ++ [z.1])) (ret z.2)
variable {F c} (m : F.m ≤ 64) (m0 : 0 < F.m)
include m
theorem ip_tr (f g : ℕ → K) : ip 6 f (fun x => if x < F.m then g x else 0) = ∑ x ∈ range F.m, f x * g x := sum_tr m f g
include m0
theorem eq_ix {p u : List K} (h : p.length = 6) {j} (l : j / F.m < 2 ^ u.length) : F.ixj j < 2 ^ (6 + u.length) ∧ eqT (p ++ u) (F.ixj j) = eqT p (j % F.m) * eqT u (j / F.m) := by
  have := Nat.mod_lt j m0
  have e : F.ixj j < 2 ^ (6 + u.length) := by rw [ixj, pow_add]; omega
  refine ⟨e, ?_⟩
  rw [eqT_app _ _ _ (h ▸ e), h, ixj]; congr 2 <;> omega
omit m in
theorem a0_sum (n : F.P.NW / 2 ≤ F.w * F.m) (f : ℕ → K) : ∑ x ∈ range F.m, f x * F.a0 c x = ∑ j ∈ range (F.P.NW / 2), f (j % F.m) * eqT c.u (j / F.m) * F.A0 c j := by
  rw [← sum_tr n, sum_grid, sum_comm]
  refine sum_congr rfl fun x b => ?_
  rw [a0, mul_sum]; refine sum_congr rfl fun i _ => ?_
  have b := mem_range.1 b
  rw [Nat.mul_add_mod_of_lt b, show (i * F.m + x) / F.m = i by rw [add_comm, Nat.add_mul_div_right _ _ m0, Nat.div_eq_of_lt b, zero_add], mul_assoc]
variable [CharP K 2]
omit m m0 in
theorem T0_ne {S n Y} (e : (F.out c S n).2.2 ≠ dot (F.H + F.m) (F.out c S n).2.1 Y) : F.T0 c S n Y ≠ ∑ x ∈ range F.m, Y (F.H + x) * (c.be * F.a0 c x) := fun z => e <| by
  rw [T0, CharTwo.add_eq_iff_eq_add, ← sum_add_distrib] at z
  rw [z, dot, sum_range_add, sum_eq_zero (s := range F.H) fun i b => by simp only [out, if_neg (mem_range.1 b).not_ge, zero_mul], zero_add]
  refine sum_congr rfl fun x _ => ?_
  simp only [out, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, a, A, a0, A0, mul_add, sum_add_distrib]; ring
variable [Fintype K] [Fintype Cell] {ε : ℝ} {dA : Msg → ℕ → K} {cl : Cell → Option (K × K)}
omit m m0 [CharP K 2] in
theorem chal_map {α β C : Type} [Fintype C] {δ φ} {π : Cell → Option β} {f : β → C} (d : Draw ε δ fun y => (π y).map f) {k : β → IP Msg Cell α} (b : C → Prop) (hb : pr b ≤ δ) (h : ∀ z, ¬ b (f z) → Safe ε φ (k z)) : Safe ε φ (chal π k) := by
  intro _; show (_ : ℝ) ≤ _
  rw [card_pr]; gcongr
  refine (pr_mono fun y n => ?_).trans (d b hb)
  cases e : π y with
  | none => simp [e, Safe] at n
  | some z => exact ⟨f z, by simp [e], by by_contra x; simp only [e] at n; exact n (h z x)⟩
omit m m0 [CharP K 2] in
theorem app_mm (e0 : 0 ≤ ε) (d : Draw ε ((1 : ℕ) / Fintype.card K) fun y => (cl y).map (·.2)) {A B : K} (h : ¬ (A = 0 ∧ B = 0)) (T Y) : Safe ε (fun x => A + x * B ≠ 0) (F.app c dA cl T Y) := by
  have t := fun {α} (p : IP Msg Cell α) => safe_true e0 p fun _ => trivial
  refine (t _).bind fun _ _ _ => safe_check fun _ => (t _).bind fun _ _ => (t _).bind fun _ _ _ => chal_map d (fun x => A + x * B = 0) (Deg.pr (Deg.lin _ _) (Deg.const _) fun z => h ?_) fun z x => safe_check fun _ => x
  have z0 := congrFun z 0; have z1 := congrFun z 1
  exact ⟨by linear_combination z0, by linear_combination z1 - z0⟩
omit m0 in
theorem app_false (h : F.OK ε) (τ : ∀ b < 7, F.τ.getD ((b + 3) % 7) 0 ^ 2 ^ 2 ^ b = F.τ.getD ((b + 3) % 7) 0 + 1) (d : Draw ε ((2 : ℕ) / Fintype.card K) fun y => (cl y).map (·.1))
    (L : c.r.length = 7 ∧ c.sg.length = 7 ∧ c.u.length = F.LR) {T Y} (e : T ≠ ∑ x ∈ range F.m, Y (F.H + x) * (c.be * F.a0 c x)) : Safe ε (fun _ => False) (F.app c dA cl T Y) := by
  obtain ⟨t7, w, m0, n, -⟩ := h.num
  replace m0 : 0 < F.m := by omega
  have rnd := fun (a b : ℕ → K) i => safe_rounds (len := 2) (h.ch 1 one_le_two) (fun n rs s => s ≠ ip (n + i) (folds rs a) (folds rs b)) fun n rs s y x => stepP (dK := dA) a b (n + i) rs s y (by rwa [Nat.add_right_comm] at x)
  have lt : ∀ j < F.P.NW / 2, j / F.m < 2 ^ F.LR := fun j l => (Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)).trans_le w
  refine (rnd (fun x => if x < F.m then Y (F.H + x) else 0) (fun x => if x < F.m then c.be * F.a0 c x else 0) 0 6 [] T ?_).bind fun a x y => safe_check fun z => ?_
  · rw [folds_nil, folds_nil, ip_tr m, sum_congr rfl fun i b => by rw [if_pos (mem_range.1 b)]]; exact e
  obtain ⟨x, p⟩ := x
  replace p : a.1.length = 6 := p
  rw [ip, add_zero, pow_zero, sum_range_one, ← mle, ← mle, mle_eq, mle_eq, p, ip_tr m, ip_tr m, z] at x
  simp only [mul_left_comm _ c.be, ← mul_sum] at x
  rw [a0_sum m0 n] at x
  refine (swi h.fr (h.ch 0 (by omega)) 7 [] _ (fun k => cs c.sg k (ck F.τ c.r k) * ∑ j ∈ range (F.P.NW / 2), eqT (a.1 ++ c.u) (F.ixj j) * F.mu c j ^ 2 ^ k) rfl fun v => x ?_).bind fun b v => ?_
  · rw [v]; congr 2; simp only [A0, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun j l => sum_congr rfl fun k _ => by rw [(eq_ix m m0 p (L.2.2 ▸ lt j (mem_range.1 l))).2]; ring
  have ix : ∀ j < F.P.NW / 2, F.ixj j < 2 ^ (6 + F.LR) := fun j l => L.2.2 ▸ (eq_ix m m0 p (L.2.2 ▸ lt j l)).1
  refine (rnd (F.Ψ c a.1 b.1) (F.M c) 1 _ [] _ fun u => v.2 (u.trans ?_)).bind fun o u y => chal_map d _ (stepP (dK := dA) _ _ 0 _ _ y u.1) fun r s => safe_check fun q => s fun s => s (q.trans ?_)
  · rw [folds_nil, folds_nil, ip, show 5 + F.LR + 1 = 6 + F.LR by omega]; simp only [M]; rw [sum_pt ix]; simp only [Ψ, sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun k l => ?_
    have l := mem_range.1 l
    rw [Nat.mod_eq_of_lt (show k < 2 ^ 7 from l), fi_mul, mul_right_comm, fac_eq h.fr t7 L.1 L.2.1 τ _ l, fi_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [fi_mul, fi_pow le_rfl l.le, Nat.sub_self, show ∀ x : K, fi 0 x = x from h.fr, fi, eqT_fr, mul_assoc]; rfl
  · have g : (o.1 ++ [r.1]).length = 6 + F.LR := by rw [List.length_append, u.2]; simp; omega
    generalize o.1 ++ [r.1] = xi at g
    rw [ip, pow_zero, sum_range_one]; congr 1
    · rw [psi]; unfold Ψ; rw [folds_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← mle, mle_eqT _ _ (by simp [g, p, L.2.2]), g, mul_comm]
      congr 1; exact prod_congr rfl fun j _ => by rw [← List.getD_map _ _ (fi k), show fi k (0 : K) = 0 from zero_pow (by positivity)]
    · rw [← mle, mle_eq, ip, g, muE]; simp only [M]; rw [sum_pt ix]
      refine sum_congr rfl fun j l => ?_
      rw [← (eq_ix m m0 (by simp [g]) (by simpa [g] using lt j (mem_range.1 l))).2, List.take_append_drop]
end Fr
end TowerProofs.SlotPrograms
