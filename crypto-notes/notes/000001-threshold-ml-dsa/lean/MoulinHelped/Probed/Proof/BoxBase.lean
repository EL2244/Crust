import MoulinHelped.Probed.Proof.Plan
open Common.Hop MoulinMajority MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (val_ret val_draw val_ask)
open scoped ENNReal
variable {G : Setup} {α σ τ : Type}

/-- The answer to a test of the call c on the box b. -/
def tested (c : Call G) (b : Box G) : Option Vals := if c.holds (b.last c) then some 0 else none
/-- A host with tests, which read the box π s of its state. -/
def probeOn (π : σ → Box G) (h : Hosts G σ) : (x : Ask G ⊕ Call G) → σ → PMF (Option Vals × σ)
  | .inl x, s => h x s
  | .inr c, s => pure (tested c (π s), s)
theorem probing_eq (h : Host G) : probing h = probeOn id h := funext fun x => funext fun _ => by cases x <;> rfl
abbrev flaggedP : (x : Ask G ⊕ Call G) → Box G × Bool → PMF (Option Vals × Box G × Bool) := probeOn Prod.fst flagged
def MasksP : Prop := ∀ (G : Setup) (α : Type) (pay : α → ℝ≥0∞) (A : CallerP G α), (∀ a, pay a ≤ 1) → RuledP Ok A [] →
  worthP boxR pay A ≤ Hop.val flaggedP (fun a z => if z.2 then 1 else pay a) A ({}, false) +
    (G.maxRuns * 32 : ℕ) * ((Fintype.card MacField.K : ℝ≥0∞)⁻¹ + (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹)
def RareP : Prop := ∀ (G : Setup) (α : Type) (A : CallerP G α) (M : ℕ), RuledP Ok A [] → Law.Calls Sum.isRight A M →
  Hop.val flaggedP (fun _ z => if z.2 then 1 else 0) A ({}, false) ≤
    (G.maxRuns * 32 : ℕ) * (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ + M * (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹

variable {P : Trail G → Ask G → Prop} {h : Hosts G σ} {h' : Hosts G τ} {π : σ → Box G} {π' : τ → Box G}
  {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem valP_test (c : Call G) (k : Option Vals → CallerP G α) (s : σ) :
    Hop.val (probeOn π h) fin (.ask (.inr c) k) s = Hop.val (probeOn π h) fin (k (tested c (π s))) s := by
  rw [val_ask]; exact Up.mean_pure' ..
theorem valP_le_one (one : ∀ a s, fin a s ≤ 1) (A : CallerP G α) (s : σ) : Hop.val (probeOn π h) fin A s ≤ 1 :=
  val_le_falls (fun _ => 1) one (fun _ _ => (Up.mean_const _ _).le) A s
theorem valP_family_eq (K : τ → PMF σ) (Inv : Trail G → τ → Prop) (last : ∀ a l t, Inv l t → avg (K t) (fin a) = fin' a t)
    (keep : ∀ l t x, Inv l t → P l x → ∀ r ∈ (h' x t).support, Fits x r.1 ∧ Inv ((x, r.1.isSome) :: l) r.2)
    (step : ∀ l t x F, Inv l t → P l x → avg (K t) (fun s => avg (h x s) F) = avg (h' x t) fun r => avg (K r.2) fun s => F (r.1, s))
    (test : ∀ t c, ∀ s ∈ (K t).support, tested c (π s) = tested c (π' t))
    (A : CallerP G α) : ∀ l t, RuledP P A l → Inv l t → avg (K t) (Hop.val (probeOn π h) fin A) = Hop.val (probeOn π' h') fin' A t := by
  induction A with
  | ret a => intro l t _ i; simp only [funext (val_ret (probeOn π h) fin a), val_ret]; exact last a l t i
  | draw q k ih =>
    intro l t R i; simp only [funext (val_draw (probeOn π h) fin q k), val_draw]
    rw [Up.mean_comm]; exact Up.mean_congr _ fun b hb => ih b l t (R b hb) i
  | ask x k ih =>
    intro l t R i
    rcases x with x | c
    · simp only [funext (val_ask (probeOn π h) fin (.inl x) k), val_ask]
      refine (step l t x _ i R.1).trans ?_
      exact Up.mean_congr _ fun r hr => ih r.1 _ r.2 (R.2 _ (keep l t x i R.1 r hr).1) (keep l t x i R.1 r hr).2
    · rw [valP_test, ← ih _ l t (R.2 _) i]
      exact Up.mean_congr _ fun s hs => by rw [valP_test, test t c s hs]
theorem valP_family_le (K : τ → PMF σ) (Inv : Trail G → τ → Prop) (Φ : τ → ℝ≥0∞) (Lost : τ → Prop) (one : ∀ a s, fin a s ≤ 1)
    (lost : (∀ a t, Lost t → 1 ≤ fin' a t) ∧ ∀ x t, Lost t → ∀ r ∈ (h' x t).support, Lost r.2)
    (last : ∀ a l t, Inv l t → avg (K t) (fin a) ≤ fin' a t + Φ t)
    (step : ∀ l t x (F : Option Vals × σ → ℝ≥0∞) (Ψ : Option Vals × τ → ℝ≥0∞), Inv l t → P l x → (∀ r, F r ≤ 1) →
      (∀ r, Lost r.2 → 1 ≤ Ψ r) → (∀ r t', Fits x r → Inv ((x, r.isSome) :: l) t' → avg (K t') (fun s => F (r, s)) ≤ Ψ (r, t') + Φ t') →
      avg (K t) (fun s => avg (h x s) F) ≤ avg (h' x t) Ψ + Φ t)
    (test : ∀ t c, ∀ s ∈ (K t).support, tested c (π s) = tested c (π' t))
    (A : CallerP G α) : ∀ l t, RuledP P A l → Inv l t →
      avg (K t) (Hop.val (probeOn π h) fin A) ≤ Hop.val (probeOn π' h') fin' A t + Φ t := by
  have high (A : CallerP G α) : ∀ t, Lost t → 1 ≤ Hop.val (probeOn π' h') fin' A t := by
    induction A with
    | ret a => intro t e; rw [val_ret]; exact lost.1 a t e
    | draw q k ih => intro t e; rw [val_draw]; exact (Up.mean_const q 1).ge.trans (Up.mean_mono _ fun b _ => ih b t e)
    | ask x k ih =>
      intro t e
      rcases x with x | c
      · rw [val_ask]; exact (Up.mean_const _ 1).ge.trans (Up.mean_mono _ fun r hr => ih _ _ (lost.2 x t e r hr))
      · rw [valP_test]; exact ih _ t e
  induction A with
  | ret a => intro l t _ i; simp only [funext (val_ret (probeOn π h) fin a), val_ret]; exact last a l t i
  | draw q k ih =>
    intro l t R i; simp only [funext (val_draw (probeOn π h) fin q k), val_draw]
    rw [Up.mean_comm, ← Up.mean_const q (Φ t), ← Up.mean_add]; exact Up.mean_mono _ fun b hb => ih b l t (R b hb) i
  | ask x k ih =>
    intro l t R i
    rcases x with x | c
    · simp only [funext (val_ask (probeOn π h) fin (.inl x) k), val_ask]
      exact step l t x _ _ i R.1 (fun _ => valP_le_one one ..) (fun r e => high _ _ e) fun r t' f i' => ih r _ t' (R.2 r f) i'
    · rw [valP_test]
      exact le_of_eq_of_le (Up.mean_congr _ fun s hs => by rw [valP_test, test t c s hs]) (ih _ l t (R.2 _) i)
/-- A potential with a price ε for each test. B is the price of the tests to come. -/
theorem valP_family_pot (K : τ → PMF σ) (Inv : Trail G → τ → Prop) (Φ : τ → ℝ≥0∞) (ε : ℝ≥0∞) (one : ∀ a s, fin a s ≤ 1)
    (last : ∀ a l t, Inv l t → avg (K t) (fin a) ≤ Φ t)
    (step : ∀ l t x (F : Option Vals × σ → ℝ≥0∞) B, Inv l t → P l x → (∀ r, F r ≤ 1) →
      (∀ r t', Fits x r → Inv ((x, r.isSome) :: l) t' → avg (K t') (fun s => F (r, s)) ≤ Φ t' + B) → avg (K t) (fun s => avg (h x s) F) ≤ Φ t + B)
    (test : ∀ l t c (F : Option Vals × σ → ℝ≥0∞) B, Inv l t → Ok l (.inr c) → (∀ r, F r ≤ 1) →
      (∀ r, avg (K t) (fun s => F (r, s)) ≤ Φ t + B) → avg (K t) (fun s => F (tested c (π s), s)) ≤ Φ t + B + ε)
    (A : CallerP G α) : ∀ (m : ℕ) l t, RuledP P A l → Law.Calls Sum.isRight A m → Inv l t →
      avg (K t) (Hop.val (probeOn π h) fin A) ≤ Φ t + m * ε := by
  induction A with
  | ret a => intro m l t _ _ i; simp only [funext (val_ret (probeOn π h) fin a)]; exact (last a l t i).trans le_self_add
  | draw q k ih =>
    intro m l t R C i; simp only [funext (val_draw (probeOn π h) fin q k)]
    rw [Up.mean_comm]; exact Up.mean_le _ fun b hb => ih b m l t (R b hb) (C b hb) i
  | ask x k ih =>
    intro m l t R C i
    rcases x with x | c
    · simp only [funext (val_ask (probeOn π h) fin (.inl x) k)]
      exact step l t x _ _ i R.1 (fun _ => valP_le_one one ..) fun r t' f i' => ih r m _ t' (R.2 r f) (by simpa using C.2 r) i'
    · obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := C.1; simp at this; omega⟩
      simp only [funext (valP_test (π := π) (h := h) (fin := fin) c k)]
      refine (test l t c (fun r => Hop.val (probeOn π h) fin (k r.1) r.2) (m * ε) i R.1 (fun _ => valP_le_one one ..)
        fun r => ih r m l t (R.2 r) (by simpa using C.2 r) i).trans (le_of_eq ?_)
      push_cast; ring
end MoulinHelped.Brief
