import IncrementalProofs.GeneralTightness
import IncrementalProofs.RunFamilies
/-! Message and coin counts of the root Batch. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
section
variable {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
theorem Frag.Cnt.map {α β : Type} {f : Frag α} {a κ} (h : Cnt f a κ) (g : α → β) :
    Cnt (f.bind fun o => ret (g o)) a κ := Cnt.bind (b := 0) (μ := 0) (fun _ => by trivial) h
theorem cnt_lin (D : ℕ) : ∀ (a : ℕ) (W : (Fin a → K) → K) (z : V), Cnt (lin D a W z) (a+1) a
  | 0, _, _ => Cnt.msg' fun _ => Cnt.check (by trivial)
  | a+1, _, _ => Cnt.msg' fun _ => Cnt.check (Cnt.coin' fun _ => (cnt_lin D a _ _).map _)
theorem cnt_sc0 (q : V → V') : ∀ (a : ℕ) (th : Ten K a) (y : V'), Cnt (sc0 q a th y) (a+1) a
  | 0, _, _ => Cnt.msg' fun _ => Cnt.check (by trivial)
  | a+1, _, _ => Cnt.msg' fun _ => Cnt.check (Cnt.coin' fun _ => (cnt_sc0 q a _ _).map _)
theorem bits_mono {lam n n' : ℕ} (h : n ≤ n') : bits lam n ≤ bits lam n' := by
  rw [bits_eq, bits_eq]; exact Nat.mul_le_mul_right _ h
theorem cnt_linR {lam D n j0 : ℕ} (h : n ≤ j0) (W : Pt K lam n → K) (z : V) :
    Cnt (linR D n W z) (bits lam j0 + 1) (bits lam j0) :=
  ((cnt_lin D _ _ _).map _).mono (Nat.succ_le_succ (bits_mono h)) (bits_mono h)
end

def Ch.len {dx lam t : ℕ} : ∀ {n}, Ch K dx lam t n → ℕ
  | _, .nil => 0
  | _, .snoc c _ _ _ => c.len + 1
theorem Ch.len_plus {dx lam t : ℕ} : ∀ {n} (c : Ch K dx lam t n), c.plus.len = c.len
  | _, .nil => rfl
  | _, .snoc c _ _ _ => congrArg (· + 1) c.len_plus

variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]
namespace Sys
variable {S : Sys K Cf Cq} {j0 : ℕ}
/-- own budget of one call -/
def own (S : Sys K Cf Cq) (j0 : ℕ) := (S.l ^ 2 + 2) * (bits S.lam j0 + 2)
def BC (j0 : ℕ) {j n : ℕ} (b : S.BatchT j n) : Prop := ∀ t c Φ Γ, t + j = j0 → c.len ≤ (t - n) * S.l →
  ∃ N, N + 1 = 2 ^ (2*j+n+1) ∧ Cnt (b t c Φ Γ) (N * S.own j0) (N * S.own j0)

theorem cnt_baseCh {t : ℕ} (ht : t ≤ j0) : ∀ {n} (c : Ch K S.dx S.lam t n),
    Cnt (S.baseCh c) ((c.len + 1) * (bits S.lam j0 + 1)) ((c.len + 1) * (bits S.lam j0 + 1))
  | _, .nil => (Cnt.coin' fun _ => (cnt_sc0 _ _ _ _).map _).mono
      (by simpa [Ch.len] using bits_mono ht) (by simpa [Ch.len] using bits_mono ht)
  | _, .snoc c h ph φ => (Cnt.bind (fun _ => cnt_linR ((Ch.snoc c h ph φ).le.trans ht) _ _)
      (cnt_baseCh ht c)).mono (by simp only [Ch.len]; nlinarith) (by simp only [Ch.len]; nlinarith)

theorem pow_pred (p : ℕ) : ∃ N, N + 1 = 2 ^ (p+1) ∧ 1 ≤ N :=
  ⟨2 ^ (p+1) - 1, by have := Nat.one_le_two_pow (n := p); rw [pow_succ]; omega⟩

theorem bc_base (hl : j0 ≤ S.l) (n : ℕ) : BC j0 (S.base n) := by
  intro t c Φ Γ ht hc
  obtain ⟨N, hN, h1⟩ := pow_pred (2*0+n)
  have hg : ∀ o, Cnt (S.baseGam n o Γ) (bits S.lam j0 + 1) (bits S.lam j0 + 1) := fun o => by
    cases Γ with
    | none => trivial
    | some g => exact Cnt.coin' fun _ => cnt_linR (c.le.trans (by omega)) _ _
  have h2 : c.len ≤ S.l ^ 2 := hc.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  have h3 : (c.len + 1) * (bits S.lam j0 + 1) + (bits S.lam j0 + 1 + 0) ≤ N * S.own j0 :=
    calc _ = (c.len + 2) * (bits S.lam j0 + 1) := by ring
      _ ≤ S.own j0 := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ h1
  exact ⟨N, hN, (Cnt.bind (fun o => Cnt.bind (b := 0) (μ := 0) (fun _ => Cnt.check (by trivial)) (hg o))
    (cnt_baseCh (by omega) c)).mono h3 h3⟩

theorem own_pos : 1 ≤ S.own j0 := Nat.mul_pos (by omega) (by omega)

theorem bc_small {j n : ℕ} {prev : S.BatchT j (n+1)} (hp : BC j0 prev) : BC j0 (S.small prev) := by
  intro t c Φ Γ ht hc
  obtain ⟨N, hN, h⟩ := hp (t+1) c.plus 0 Γ (by omega) (by rwa [Ch.len_plus, Nat.add_sub_add_right])
  have := own_pos (S := S) (j0 := j0)
  refine ⟨2 * N + 1, by rw [show 2*(j+1)+n+1 = (2*j+(n+1)+1)+1 by omega, pow_succ]; omega,
    (Cnt.msg' fun _ => Cnt.check (Cnt.bind (b := 0) (μ := 0+1)
      (fun _ => Cnt.check (Cnt.coin' fun _ => by trivial)) h)).mono (by nlinarith) (by nlinarith)⟩

theorem cnt_inner {j n t a B : ℕ} {sub : S.BatchT (j+1) n} (hn : n + 1 ≤ j0)
    (hs : ∀ c Φ Γ, c.len ≤ B → Cnt (sub t c Φ Γ) a a) : ∀ (s : ℕ) (Pre : Type) σ τ Λ Λ' wt
    (c : Ch K S.dx S.lam t (n+1)) χ' c0 c1, c.len + s + 1 ≤ B → S.A + s + 1 ≤ j0 →
    Cnt (S.inner sub s Pre σ τ Λ Λ' wt c χ' c0 c1) (a + 3 + s * (2 * bits S.lam j0 + 3))
      (a + 3 + s * (2 * bits S.lam j0 + 3))
  | 0, _, _, _, _, _, _, c, χ', c0, c1, hc, _ => by
      rw [inner]
      have h4 : Cnt (S.lastStep χ' c0 c1) (0+1) (0+1+1+1) := Cnt.msg' fun _ => Cnt.check
        (Cnt.coin' fun _ => Cnt.check (Cnt.coin' fun _ => Cnt.coin' fun _ => by trivial))
      exact (Cnt.bind (fun _ => (hs _ _ _ (by exact hc)).map _) h4).mono (by omega) (by omega)
  | s+1, _, _, _, _, _, _, c, χ', c0, c1, hc, hA => by
      rw [inner]
      have h3 : Cnt (S.stage (S.A+s+1) χ' c0 c1) (bits S.lam j0 + 1 + 1) (bits S.lam j0 + 1 + 1) :=
        Cnt.coin' fun _ => Cnt.msg' fun _ => Cnt.coin' fun _ => (cnt_linR hA _ _).map _
      refine (Cnt.bind (fun _ => Cnt.bind (fun _ => (cnt_linR hn _ _).map _)
        (cnt_inner hn hs s _ _ _ _ _ _ _ _ _ _ (by simp only [Ch.len]; omega) (by omega))) h3).mono
        (by rw [Nat.add_one_mul s]; omega) (by rw [Nat.add_one_mul s]; omega)

theorem bc_general (hl : j0 ≤ S.l) {j r : ℕ} {prev : S.BatchT j (S.A+r+1+1)}
    {sub : S.BatchT (j+1) (S.A+r)} (hp : BC j0 prev) (hs : BC j0 sub) : BC j0 (S.general r prev sub) := by
  intro t c Φ Γ ht hc
  have hle := c.le
  obtain ⟨N, hN, h⟩ := hp (t+1) c.plus 0 Γ (by omega) (by rwa [Ch.len_plus, Nat.add_sub_add_right])
  have hs' : ∀ c Φ Γ, c.len ≤ (t - (S.A+r)) * S.l →
      Cnt (sub t c Φ Γ) (N * S.own j0) (N * S.own j0) := fun c Φ Γ hc => by
    obtain ⟨N', hN', h'⟩ := hs t c Φ Γ ht hc
    rw [show 2*(j+1)+(S.A+r)+1 = 2*j+(S.A+r+1+1)+1 by omega, ← hN] at hN'
    obtain rfl : N' = N := by omega
    exact h'
  have hB : c.len + r + 1 ≤ (t - (S.A+r)) * S.l := by
    rw [show t - (S.A+r) = t - (S.A+r+1) + 1 by omega, Nat.succ_mul]; omega
  have h2 : Cnt (S.lowerStep prev c Γ) (N * S.own j0 + (0+1)) (N * S.own j0 + 0) :=
    Cnt.bind (fun _ => Cnt.msg' fun _ => Cnt.check (by trivial)) h
  have h6 : ∀ χ cl, Cnt (S.last (S.A+r+1) χ cl) (bits S.lam j0 + 1) (bits S.lam j0 + 1) :=
    fun _ _ => Cnt.coin' fun _ => cnt_linR (by omega) _ _
  have ho : 6 + bits S.lam j0 + r * (2 * bits S.lam j0 + 3) ≤ S.own j0 := by
    have : 2 * r + 3 ≤ S.l ^ 2 + 2 := by nlinarith [show r + 2 ≤ S.l by omega]
    calc _ ≤ (2 * r + 3) * (bits S.lam j0 + 2) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have e : (2 * N + 1) * S.own j0 = N * S.own j0 + N * S.own j0 + S.own j0 := by ring
  exact ⟨2 * N + 1, by rw [show 2*(j+1)+(S.A+r+1)+1 = (2*j+(S.A+r+1+1)+1)+1 by omega, pow_succ]; omega,
    (Cnt.msg' fun χ => Cnt.bind (fun _ => Cnt.bind (h6 χ)
      (cnt_inner (j0 := j0) (by omega) hs' r _ _ _ _ _ _ c _ _ _ hB (by omega))) h2).mono (by omega) (by omega)⟩

theorem bc_upper (hl : j0 ≤ S.l) {j : ℕ} {prev : ∀ n, S.BatchT j n} (hp : ∀ n, BC j0 (prev n)) :
    ∀ r, BC j0 (S.upper prev r)
  | 0 => bc_small (hp _)
  | r+1 => bc_general hl (hp _) (bc_upper hl hp r)
theorem BC_cast {j n n' : ℕ} (h : n = n') {b : S.BatchT j n} (hb : BC j0 b) :
    BC j0 (h ▸ b : S.BatchT j n') := by subst h; exact hb
theorem bc_batch (hl : j0 ≤ S.l) : ∀ j n, BC j0 (S.batch j n)
  | 0, n => bc_base hl n
  | j+1, n => by
      rw [batch]; split
      · exact bc_small (bc_batch hl j _)
      · exact BC_cast _ (bc_upper hl (bc_batch hl j) _)

/-- messages AND coins of the root are ≤ 2 4^j (l²+2)(m+2) on every path -/
theorem root_cnt {j : ℕ} (hj : j ≤ S.l) (Γ) (x : Cf × Cf) :
    Cnt (S.root j Γ x) (2 * 4 ^ j * (S.l ^ 2 + 2) * (bits S.lam j + 2))
      (2 * 4 ^ j * (S.l ^ 2 + 2) * (bits S.lam j + 2)) := by
  obtain ⟨N, hN, h⟩ := bc_batch hj j 0 0 .nil 0 Γ (by omega) (Nat.zero_le _)
  have : N * S.own j + 0 ≤ 2 * 4 ^ j * (S.l ^ 2 + 2) * (bits S.lam j + 2) := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    rw [Nat.add_zero, pow_succ, pow_mul] at hN; norm_num at hN; omega
  exact (Cnt.bind (b := 0) (μ := 0) (fun _ => Cnt.check (by trivial)) h).mono this this
end Sys

#print axioms Sys.root_cnt
end IncrementalProofs
