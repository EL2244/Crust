import Common.Hops.Statement.Layers
import Common.OracleGames.Proof.RulePass
/-! # Larger gains, and gains at larger counts -/
noncomputable section
namespace Common.Hop
open Classical
variable {I Q α : Type} {R : Q → Type} {o : Q → Bool} {A : I → Prog Q R α} {v v' : Gains}
theorem fresh_mono {p : Prog Q R Bool} {k k' n n' m : ℕ} {ε x x' e e' : ℝ} (h : ReprogramMany.Resists o p k n m ε x e) (lk : k' ≤ k)
    (ln : n' ≤ n) (lx : x ≤ x') (le : e ≤ e') : ReprogramMany.Resists o p k' n' m ε x' e' := fun X S Y _ _ W f sets =>
  (h X S Y W (f.mono lk ln) sets).imp (·.mono lx le) (·.mono lx le)
/-- v' at (k, n) is at least v at some larger counts (c k n, d k n). -/
theorem bounds_mono (h : v.Bounds o A) (c d : ℕ → ℕ → ℕ) (hc : ∀ k n, k ≤ c k n) (hd : ∀ k n, n ≤ d k n)
    (a : ∀ k n μ, 0 ≤ μ → v.hideX (c k n) (d k n) μ ≤ v'.hideX k n μ ∧ v.hideE (c k n) (d k n) μ ≤ v'.hideE k n μ ∧
      v.search (c k n) (d k n) μ ≤ v'.search k n μ ∧ v.collide (c k n) (d k n) μ ≤ v'.collide k n μ ∧
      ∀ m, v.freshX (c k n) (d k n) m μ ≤ v'.freshX k n m μ ∧ v.freshE (c k n) (d k n) m μ ≤ v'.freshE k n m μ)
    (b : ∀ k n M, 0 < M → v.factor (c k n) (d k n) M ≤ v'.factor k n M) : v'.Bounds o A := fun k n => by
  obtain ⟨u, w⟩ := h (c k n) (d k n)
  refine ⟨fun μ l => ?_, fun M l => (w M l).mono (hc k n) (hd k n) le_rfl le_rfl (b k n M l)⟩
  obtain ⟨u1, u2, u3, u4⟩ := u μ l
  obtain ⟨a1, a2, a3, a4, a5⟩ := a k n μ l
  exact ⟨u1.mono (hc k n) (hd k n) le_rfl a1 a2, u2.mono (hc k n) (hd k n) le_rfl a3, u3.mono (hc k n) (hd k n) le_rfl a4,
    fun m => fresh_mono (u4 m) (hc k n) (hd k n) (a5 m).1 (a5 m).2⟩
/-- Gains may be read at a larger weight and with more own calls. -/
theorem under_mono {c' : ℕ → ℕ} {n₀' : ℕ} (h : v.Bounds o A) (hc : ∀ k, k ≤ c' k) :
    (v.under c' n₀').Bounds o A :=
  bounds_mono h (fun k _ => c' k) (fun k n => n + k * n₀') (fun k _ => hc k) (fun _ _ => Nat.le_add_right ..)
    (fun _ _ _ _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩) fun _ _ _ _ => le_rfl
theorem profile_mono {I' Q' α' : Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o' : Q' → Bool} {c c' : ℕ → ℕ}
    (h : L.Profile o o' c) (l : ∀ k, c k ≤ c' k) : L.Profile o o' c' := fun x s hx =>
  let ⟨f, e, w⟩ := h x s hx
  ⟨f, e, fun k => by
    have all {β : Type} (p : Prog (Q' ⊕ L.Z) (Two R' L.V) β) : ∀ n m, Weigh o' k p n → n ≤ m → Weigh o' k p m := by
      induction p with
      | ret a => exact fun _ _ _ _ => trivial
      | draw p f ih => exact fun _ _ h _ => h
      | ask x f ih =>
        rcases x with x | z
        · exact fun n m h l => ⟨h.1, h.2.1.trans l, fun r => ih r _ _ (h.2.2 r) (by omega)⟩
        · exact fun n m h l => ⟨h.1.trans l, fun r => ih r _ _ (h.2 r) (by omega)⟩
    exact all f _ _ (w k) (l k)⟩
end Common.Hop
