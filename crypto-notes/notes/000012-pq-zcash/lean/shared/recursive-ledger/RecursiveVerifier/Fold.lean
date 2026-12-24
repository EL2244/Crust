import RecursiveVerifier.NarrowFront
/-! The fold: claims on one table M are batched and folded to one point; coins are shifted by pads fixed before. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] (dE : Msg → ℕ → K) (ch : Cell → Option K)
def srp (pd : ℕ → K) : ℕ → ℕ → K → IP Msg Cell (List K × K)
  | 0, _, c => .ret ([], c)
  | n + 1, j, c => send 6 fun e => chal ch fun y => (srp pd n (j + 1) (nx c (dE e 0) (dE e 1) (y + pd j))).bind fun o => .ret ((y + pd j) :: o.1, o.2)
/-- n values v; returns the batching coin, the point and the last claim -/
def fld (pd : ℕ → K) (n pt : ℕ) (v : ℕ → K) : IP Msg Cell (K × List K × K) := chal ch fun μ => (srp dE ch pd pt 0 (∑ i ∈ range n, μ ^ i * v i)).bind fun o => .ret (μ, o)
section
variable [Fintype Cell] {ε : ℝ} {ch}
theorem srp_safe (d : Draw ε (2 / Fintype.card K) ch) (pd) : ∀ n j (A f : ℕ → K) c, c ≠ ip n A f → Safe ε (fun o => o.1.length = n ∧ o.2 ≠ mle o.1 A * mle o.1 f) (srp dE ch pd n j c)
  | 0, _, _, _, _, i => ⟨rfl, by simpa [ip, mle] using i⟩
  | n + 1, j, A, f, c, i => fun e => safe_chal d _ ((pr_equiv (Equiv.addRight (pd j)) _).le.trans (nx_pr (l := []) (p := 0) (ip_deg n A f) (by rwa [pdot_nil, zero_add, ← ip_succ]) (dE e 0) (dE e 1))) fun y z =>
      (srp_safe d pd n _ _ _ _ (by simpa only [pdot_zero, zero_add, Equiv.coe_addRight] using z)).bind fun _ x => ⟨congrArg (· + 1) x.1, x.2⟩
/-- if the folded claim is true, all claims were -/
theorem fld_safe (e0 : 0 ≤ ε) {n : ℕ} (d : Draw ε ((n + 2 : ℕ) / Fintype.card K) ch) (pd pt) (v M : ℕ → K) (w : ℕ → ℕ → K) :
    Safe ε (fun o => o.2.2 = (∑ i ∈ range n, o.1 ^ i * mle o.2.1 (w i)) * mle o.2.1 M → ∀ i < n, v i = ip pt (w i) M) (fld dE ch pd n pt v) := by
  by_cases h : ∀ i < n, v i = ip pt (w i) M; exact safe_true e0 _ fun _ _ => h
  push Not at h
  refine safe_chal d _ (pow_ne (b := fun i => ip pt (w i) M) h (by push_cast; linarith)) fun μ z => (srp_safe dE (d.le (by gcongr; exact_mod_cast Nat.le_add_left _ _)) pd pt 0 (fun y => ∑ i ∈ range n, μ ^ i * w i y) M _ fun e => z ?_).bind
    fun o x e => (x.2 (by rwa [mle_s])).elim
  rw [e]; simp only [ip, sum_mul, mul_sum, mul_assoc]; exact sum_comm
end
/-- index = row (g bits), block (b bits), word (8), selector -/
def t4 {α} (g b : ℕ) (F : ℕ → ℕ → ℕ → ℕ → α) (i : ℕ) : α := F (i % 2 ^ g) (i / 2 ^ g % 2 ^ b) (i / 2 ^ g / 2 ^ b % 2 ^ 8) (i / 2 ^ g / 2 ^ b / 2 ^ 8)
theorem t4_mle {g b} {r : List K} (l : g + b + 8 ≤ r.length) (A B C D : ℕ → K) : mle r (t4 g b fun x y z u => A x * B y * C z * D u) =
    mle (r.take g) A * mle ((r.drop g).take b) B * mle ((r.drop (g + b)).take 8) C * mle (r.drop (g + b + 8)) D := by
  have k : ∀ (t : List K) n (A E : ℕ → K), n ≤ t.length → mle t (fun i => A (i % 2 ^ n) * E (i / 2 ^ n)) = mle (t.take n) A * mle (t.drop n) E := fun t n A E h => by
    rw [mle2 t h fun x y => A x * E y, ← mle_m]; congr 1; funext y; rw [mul_comm, ← mle_m]; simp only [mul_comm]
  unfold t4; simp only [mul_assoc]
  rw [k r g A (fun y => B (y % 2 ^ b) * (C (y / 2 ^ b % 2 ^ 8) * D (y / 2 ^ b / 2 ^ 8))) (by omega), k _ b B (fun y => C (y % 2 ^ 8) * D (y / 2 ^ 8)) (by simp; omega), k _ 8 C D (by simp; omega)]
  simp only [List.drop_drop]
theorem t4_sum (g b s) (F : ℕ → ℕ → ℕ → ℕ → K) : ∑ i ∈ range (2 ^ (g + b + 8 + s)), t4 g b F i = ∑ u ∈ range (2 ^ s), ∑ z ∈ range (2 ^ 8), ∑ y ∈ range (2 ^ b), ∑ x ∈ range (2 ^ g), F x y z u := by
  rw [add_assoc, add_assoc, pow_add, pow_add, pow_add, sum_split, sum_split, sum_split]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ c => sum_congr rfl fun _ d => sum_congr rfl fun _ e => by simp only [t4, dm (mem_range.1 c), dm (mem_range.1 d), dm (mem_range.1 e)]
theorem eqT_hi : ∀ (a : List K) i, 2 ^ a.length ≤ i → eqT a i = 0
  | [], i, h => if_neg (by simp at h; omega)
  | _ :: a, i, h => by rw [eqT, eqT_hi a _ (by rw [List.length_cons, pow_succ] at h; omega), mul_zero]
theorem sum_eqT {a : List K} {n} (h : a.length ≤ n) (f) : ∑ i ∈ range (2 ^ n), eqT a i * f i = mle a f := by
  rw [mle_eq]; exact (sum_subset (range_mono (Nat.pow_le_pow_right two_pos h)) fun i _ m => by rw [eqT_hi a i (by simpa using m), zero_mul]).symm
/-- the table of all circuits: Mt selector row column; selector = slot + 32 id; id 0 holds the block matrices with the bit in the place of the block -/
def Mx (g b : ℕ) (Mt : ℕ → ℕ → ℕ → K) : ℕ → K := t4 g b fun x y z u => Mt u x (z + 256 * y)
namespace Fr
variable (N : Fr K Cell) (g b : ℕ)
def w1 (u a : K) (t w : List K) (s : ℕ → K) : ℕ → K := t4 g b fun x y z q => trunc 64 (N.lag u) (x / 2 ^ 8) * eqT (t.take 8) (x % 2 ^ 8) * trunc 64 s y * eqT w z * [a, a ^ 2, 1].getD q 0
def w2 (id : ℕ) (μ a : K) (t Q : List K) : ℕ → K := t4 g b fun x y z q => eqT (t.drop 6) x * eqT (Q.drop 8) y * eqT (Q.take 8) z * if q / 32 = id then N.cf μ a t (q % 32) else 0
variable {N g b} {s : ℕ} {Mt : ℕ → ℕ → ℕ → K}
theorem stc {n m} (l : n ≤ m) (f g : ℕ → K) : ∑ i ∈ range m, trunc n f i * g i = ∑ i ∈ range n, f i * g i := by
  rw [← sum_subset (range_mono l) fun i _ m => by simp [trunc, mt mem_range.mpr m]]; exact sum_congr rfl fun i m => by rw [trunc, if_pos (mem_range.mp m)]
theorem w1_ip (l : 14 ≤ g ∧ 6 ≤ b ∧ 2 ≤ s) (h : ∀ q < 3, Mt q = N.Mb q) (u a) {t w : List K} (lw : w.length = 8) (v : ℕ → K) :
    ip (g + b + 8 + s) (N.w1 g b u a t w v) (Mx g b Mt) = ∑ c ∈ range 64, mle w (fun j => N.M u a t (j + 256 * c)) * v c := by
  obtain ⟨k, rfl⟩ : ∃ k, g = 8 + k := ⟨g - 8, by omega⟩
  have p : ∀ {n m}, n ≤ m → 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right two_pos
  refine (t4_sum _ b s fun x y z q => trunc 64 (N.lag u) (x / 2 ^ 8) * eqT (t.take 8) (x % 2 ^ 8) * trunc 64 v y * eqT w z * [a, a ^ 2, 1].getD q 0 * Mt q x (z + 256 * y)).trans ?_
  rw [← sum_subset (range_mono ((show 3 ≤ 2 ^ 2 by decide).trans (p l.2.2))) fun q _ m => by rw [List.getD_eq_default _ _ (by simpa using m)]; simp]
  have : ∀ q ∈ range 3, ∀ z y, ∑ x ∈ range (2 ^ (8 + k)), trunc 64 (N.lag u) (x / 2 ^ 8) * eqT (t.take 8) (x % 2 ^ 8) * trunc 64 v y * eqT w z * [a, a ^ 2, 1].getD q 0 * Mt q x (z + 256 * y) =
      trunc 64 v y * (eqT w z * ∑ i ∈ range 64, N.lag u i * ([a, a ^ 2, 1].getD q 0 * mle (t.take 8) fun j => N.Mb q (256 * i + j) (z + 256 * y))) := fun q m z y => by
    rw [pow_add, sum_split, ← stc (show 64 ≤ 2 ^ k from p (n := 6) (by omega)), h q (mem_range.1 m), mul_sum, mul_sum]; refine sum_congr rfl fun i _ => ?_
    simp only [← sum_eqT (List.length_take_le 8 t), mul_sum]; exact sum_congr rfl fun j m => by rw [(dm (mem_range.1 m) i).1, (dm (mem_range.1 m) i).2, add_comm j]; ring
  rw [sum_congr rfl fun q m => by simp only [this q m, stc (show 64 ≤ 2 ^ b from p (n := 6) l.2.1)]; rfl]
  simp only [← sum_eqT lw.le, M, sum_mul (range (2 ^ 8))]
  rw [sum_comm, sum_comm (s := range 64)]; refine sum_congr rfl fun z _ => sum_comm.trans (sum_congr rfl fun c _ => ?_)
  rw [← mul_sum, ← mul_sum, sum_comm, mul_comm]; simp only [mul_sum]
theorem w2_ip {id} (l : 5 ≤ s ∧ id < 2 ^ (s - 5)) (h : ∀ q < 32, Mt (q + 32 * id) = N.Mg q) (μ a) {t Q : List K} (lt : t.length ≤ g + 6) (lq : 8 ≤ Q.length ∧ Q.length ≤ b + 8) :
    ip (g + b + 8 + s) (N.w2 g b id μ a t Q) (Mx g b Mt) = mle Q fun y => ∑ q ∈ range 32, N.cf μ a t q * mle (t.drop 6) (N.Mg q · y) := by
  refine (t4_sum g b s fun x y z q => (eqT (t.drop 6) x * eqT (Q.drop 8) y * eqT (Q.take 8) z * if q / 32 = id then N.cf μ a t (q % 32) else 0) * Mt q x (z + 256 * y)).trans ?_
  rw [← Nat.add_sub_cancel' l.1, pow_add, sum_split, sum_eq_single id (fun j _ n => sum_eq_zero fun q m => by rw [show 2 ^ 5 = 32 from rfl] at m ⊢; simp [(dm (mem_range.1 m) j).2, n]) (by simp [l.2]), mle_s]
  refine sum_congr rfl fun q m => ?_
  have := mle2 Q lq.1 fun z y => mle (t.drop 6) (N.Mg q · (z + 2 ^ 8 * y)); simp only [Nat.mod_add_div] at this
  rw [show 2 ^ 5 = 32 from rfl, (dm (mem_range.1 m) id).1, (dm (mem_range.1 m) id).2, if_pos rfl, h q (mem_range.1 m), this, sum_comm]
  simp only [← sum_eqT (List.length_take_le 8 Q), ← sum_eqT (show (Q.drop 8).length ≤ b by simp; omega), ← sum_eqT (show (t.drop 6).length ≤ g by simp; omega), mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Fr
#print axioms fld_safe
end RecursiveVerifier
