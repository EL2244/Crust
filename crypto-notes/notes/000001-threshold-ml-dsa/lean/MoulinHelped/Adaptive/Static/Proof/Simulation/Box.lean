-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.Box`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.Settle
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Stage Ora)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {l : List KeyState} {of b : ℕ} {i : Fin 4} {k : KeyState} {pk : PK} {T₀ : Vec 6 Fq} {T : Attempt}

theorem tries_get_put (t : Attempts) (no no' : ℕ) (i i' : Fin 4) (τ : Attempt) : (t.put no i τ).get no' i' =
    if no' = no ∧ i' = i then (t.get no i).map fun _ => τ else t.get no' i' := by
  obtain ⟨bl, mus⟩ := t
  simp only [Attempts.get, Attempts.put]
  induction bl with
  | nil => simp
  | cons x bl ih =>
    obtain ⟨n, f⟩ := x
    by_cases h : n = no
    · subst h
      by_cases h' : no' = n
      · subst h'; by_cases e : i' = i <;> simp [e]
      · simpa [List.lookup_cons, h', beq_false_of_ne h'] using ih
    · by_cases h' : no' = n
      · subst h'; simp [h]
      · simpa [List.lookup_cons, h, beq_false_of_ne h', beq_false_of_ne (Ne.symm h)] using ih
def staged (k : KeyState) (b : ℕ) (i : Fin 4) (T : Attempt) (x : Stage) (mus : List Bytes) : KeyState :=
  { k with tries := { k.tries.put b i { T with stage := x } with mus := mus } }
variable (hk : l[of]? = some k) (hl : k.live = some (pk, T₀)) (hT : k.tries.get b i = some T)
include hk hl
theorem onBox_use (u : MoulinMajority.IdealSigner.Use) : onBox G g (under of (.use u)) l = (fixed g (MoulinMajority.IdealSigner.use G.caps hash k.cls.row k.s pk u k.tries)).map
    fun o => o.elim (none, l) fun r => (some r.1, l.set of { k with tries := r.2 }) := by
  rw [onBox_under g l hk]
  simp only [MoulinMajority.IdealSigner.step, hl, fixed_map, PMF.map_comp]
  congr 1; funext o; cases o <;> simp
include hT
theorem box_next1 (m : Bytes) (W : Vec 6 Fq) (h : T.stage = .made) (hN : k.tries.mus.length < G.maxAttempts) :
    let mu := Up.Table.mu g pk m; let w := Common.image pk.A T.y
    onBox G g (under of (.use (.commit b i m W))) l = PMF.pure (some w, l.set of
      (staged k b i T (.opened mu w (Up.Table.pick g k.cls.row pk.A mu (enc' 14 (w + W)))) (mu :: k.tries.mus))) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := T
  obtain rfl : st = .made := h
  rw [onBox_use hk hl]
  simp only [MoulinMajority.IdealSigner.use, hT, show k.tries.mus.length < G.caps.opens from hN, if_true, fixed_bind]
  rw [show fixed g (digest hash pk m) = PMF.pure (Up.Table.mu g pk m) from rfl, PMF.pure_bind,
    show fixed g (pickOffset k.cls.row hash pk.A _ _) = _ from Up.fixed_steer g _ _ _ _, PMF.pure_bind, fixed_pure, PMF.pure_map]
  rfl
theorem box_next1_none (m : Bytes) (W : Vec 6 Fq) (h : T.stage ≠ .made) :
    onBox G g (under of (.use (.commit b i m W))) l = PMF.pure (none, l) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := T
  rw [onBox_use hk hl]
  cases st
  · exact absurd rfl h
  all_goals simp only [MoulinMajority.IdealSigner.use, hT, fixed_pure, PMF.pure_map]; rfl
theorem box_next2 (c : Chal) {mu w p} (h : T.stage = .opened mu w p) :
    let y : Moulin.Fp := (logRatio k.cls.row T.x k.s c : ℤ) + T.gn + T.gr
    onBox G g (under of (.use (.test b i c))) l = PMF.pure (some y, l.set of (staged k b i T (.gated mu w p c y) k.tries.mus)) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := T
  obtain rfl : st = _ := h
  rw [onBox_use hk hl]
  simp only [MoulinMajority.IdealSigner.use, hT, fixed_pure, PMF.pure_map]; rfl
theorem box_next2_none (c : Chal) (h : ∀ mu w p, T.stage ≠ .opened mu w p) :
    onBox G g (under of (.use (.test b i c))) l = PMF.pure (none, l) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := T
  rw [onBox_use hk hl]
  cases st
  case opened => exact absurd rfl (h _ _ _)
  all_goals simp only [MoulinMajority.IdealSigner.use, hT, fixed_pure, PMF.pure_map]; rfl
theorem box_next3 {mu w p y} (h : T.stage = .gated mu w (some p) p.c y) :
    onBox G g (under of (.use (.release b i))) l = PMF.pure (some (if Accepts k.cls.row y T.gr then
      some (modq (T.y.1 + scale p.c k.s.1)) else none), l.set of (staged k b i T .done k.tries.mus)) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := T
  obtain rfl : st = _ := h
  rw [onBox_use hk hl]
  simp only [MoulinMajority.IdealSigner.use, hT, fixed_pure, PMF.pure_map, if_true]; rfl
theorem box_next3_none (h : T.stage = .done) : onBox G g (under of (.use (.release b i))) l = PMF.pure (none, l) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := T
  obtain rfl : st = _ := h
  rw [onBox_use hk hl]
  simp only [MoulinMajority.IdealSigner.use, hT, fixed_pure, PMF.pure_map]; rfl
omit hk hl hT

theorem onBox_loop {β : Type} [AddCommMonoid β] : ∀ (n : ℕ) (f : Fin n → OverIdeal β) (P : ℕ → β → List KeyState → Prop) (a : β)
    (l : List KeyState), P 0 a l → (∀ (i : Fin n) a l, P i a l → ∃ v l', onBox G g (f i) l = PMF.pure (v, l') ∧ P (i + 1) (a + v) l') →
    ∃ v l', onBox G g (each n f) l = PMF.pure (v, l') ∧ P n (a + ∑ i, v i) l'
  | 0, _, _, a, l, h, _ => ⟨Fin.elim0, l, rfl, by simpa using h⟩
  | n + 1, f, P, a, l, h, s => by
    obtain ⟨v, l₁, e, h₁⟩ := s 0 a l h
    obtain ⟨u, l₂, e', h₂⟩ := onBox_loop n (fun i => f i.succ) (fun m => P (m + 1)) (a + v) l₁ h₁ fun i => s i.succ
    refine ⟨Fin.cons v u, l₂, ?_, by rw [Fin.sum_cons, ← add_assoc]; exact h₂⟩
    simp only [each, onBox_bind, e, e', PMF.pure_bind, onBox_pure]
end MoulinHelped.Adaptive
