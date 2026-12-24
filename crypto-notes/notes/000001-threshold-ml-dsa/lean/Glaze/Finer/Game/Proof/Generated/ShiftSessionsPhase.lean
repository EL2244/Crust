import Glaze.Finer.Game.Proof.Generated.ShiftPlan
import Glaze.Finer.Game.Proof.Sessions.Top
-- A copy of `Glaze.Game.Proof.Generated.ShiftSessionsPhase` for cells of 11 bits and more signers.
/-! # Sessions under a shifted key: the run before the shift, and the run after it -/
noncomputable section
namespace Glaze.Game.Generated.Waiting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Sess
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {Q α β σ τ ι : Type} {R : Q → Type}

abbrev OnMoves (Γ : Setting) := Prog (Late (scheme Γ)) (Late.Reply (scheme Γ))
/-- Once the shift is named, a further shift is refused. -/
def drop : (x : Late (scheme Γ)) → Prog (Move (scheme Γ)) Move.Reply (Late.Reply (scheme Γ) x)
  | .inl x => call (R := Move.Reply) x
  | .inr _ => pure none
/-- The adversary after the shift. -/
def rest (k : Option (Input (scheme Γ)) → OnMoves Γ α) : Adversary (scheme Γ) α := fun y => (k (some y)).via drop
/-- Runs the adversary until it names a shift, and hands the rest of it to `go`. -/
def phase (rd : (z : Bytes ⊕ Ora Γ) → σ → Prog Q R (Hashes Γ z × σ)) (stop : β)
    (go : Pair → Adversary (scheme Γ) α → σ → Prog Q R β) : OnMoves Γ α → σ → Prog Q R β
  | .ret _, _ => pure stop
  | .draw p k, s => .draw p fun b => phase rd stop go (k b) s
  | .ask (.inl (.oracle z)) k, s => rd z s >>= fun r => phase rd stop go (k r.1) r.2
  | .ask (.inl (.step ..)) k, s | .ask (.inl (.corrupt _)) k, s | .ask (.inl (.ideal ..)) k, s => phase rd stop go (k none) s
  | .ask (.inr w) k, s => go w (rest k) s
/-- The mean of `go` at the shift. A run with no shift counts nothing. -/
def prize (rd : (z : Bytes ⊕ Ora Γ) → σ → PMF (Hashes Γ z × σ)) (go : Pair → Adversary (scheme Γ) α → σ → ℝ≥0∞) :
    OnMoves Γ α → σ → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, s => mean p fun b => prize rd go (k b) s
  | .ask (.inl (.oracle z)) k, s => mean (rd z s) fun r => prize rd go (k r.1) r.2
  | .ask (.inl (.step ..)) k, s | .ask (.inl (.corrupt _)) k, s | .ask (.inl (.ideal ..)) k, s => prize rd go (k none) s
  | .ask (.inr w) k, s => go w (rest k) s

section Programs
variable {rd : (z : Bytes ⊕ Ora Γ) → σ → Prog Q R (Hashes Γ z × σ)} {stop : β} {go go' : Pair → Adversary (scheme Γ) α → σ → Prog Q R β}
theorem mean_phase (h : (x : Q) → τ → PMF (R x × τ)) (φ : β × τ → ℝ≥0∞) (h0 : ∀ t, φ (stop, t) = 0) (A : OnMoves Γ α) (s t) :
    mean (lawWith h (phase rd stop go A s) t) φ = prize (under h rd) (fun w B u => mean (lawWith h (go w B u.1) u.2) φ) A (s, t) := by
  induction A generalizing s t with
  | ret a => exact (mean_pure ..).trans (h0 t)
  | draw p k ih => exact (mean_bind ..).trans (mean_congr _ fun b _ => ih b s t)
  | ask x k ih =>
    rcases x with (z | _ | _ | _) | w
    · rw [phase, prize, mean_lawWith_seq, Common.under, mean_map]; exact mean_congr _ fun r _ => ih ..
    · exact ih ..
    · exact ih ..
    · exact ih ..
    · rfl
theorem runs_phase {ok : Q → Prop} {J : σ → Prop} {P : β → Prop} (h0 : P stop) (keep : ∀ z s, J s → Runs ok (fun r => J r.2) (rd z s))
    (last : ∀ w B s, J s → Runs ok P (go w B s)) (A : OnMoves Γ α) {s} (hs : J s) : Runs ok P (phase rd stop go A s) := by
  induction A generalizing s with
  | ret a => exact h0
  | draw p k ih => exact fun b => ih b hs
  | ask x k ih =>
    rcases x with (z | _ | _ | _) | w
    · exact (keep z s hs).bind fun r hr => ih _ hr
    · exact ih _ hs
    · exact ih _ hs
    · exact ih _ hs
    · exact last _ _ _ hs
theorem fixed_phase (G : (x : Q) → R x) (last : ∀ w B s, fixed G (go w B s) = fixed G (go' w B s)) (A : OnMoves Γ α) (s) :
    fixed G (phase rd stop go A s) = fixed G (phase rd stop go' A s) := by
  induction A generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with (z | _ | _ | _) | w
    · rw [phase, phase, fixed_bind, fixed_bind]; exact congrArg _ (funext fun r => ih ..)
    · exact ih ..
    · exact ih ..
    · exact ih ..
    · exact last ..
end Programs

variable {rd : (z : Bytes ⊕ Ora Γ) → σ → PMF (Hashes Γ z × σ)} {go : Pair → Adversary (scheme Γ) α → σ → ℝ≥0∞}
/-- A host that waits for the shift. -/
theorem mean_host (H : (x : Late (scheme Γ)) → τ → PMF (Late.Reply (scheme Γ) x × τ)) (pre : σ → τ) (φ : α × τ → ℝ≥0∞)
    (h0 : ∀ a s, φ (a, pre s) = 0) (h1 : ∀ z s, H (.inl (.oracle z)) (pre s) = (rd z s).map fun r => (r.1, pre r.2))
    (h2 : ∀ s, (∀ i run x, H (.inl (.step i run x)) (pre s) = .pure (none, pre s)) ∧
      (∀ i, H (.inl (.corrupt i)) (pre s) = .pure (none, pre s)) ∧ ∀ c x, H (.inl (.ideal c x)) (pre s) = .pure (none, pre s))
    (h3 : ∀ w (k : Option (Input (scheme Γ)) → OnMoves Γ α) s,
      mean (H (.inr w) (pre s)) (fun r => mean (lawWith H (k r.1) r.2) φ) = go w (rest k) s) (A : OnMoves Γ α) (s) :
    mean (lawWith H A (pre s)) φ = prize rd go A s := by
  induction A generalizing s with
  | ret a => exact (mean_pure ..).trans (h0 ..)
  | draw p k ih => exact (mean_bind ..).trans (mean_congr _ fun b _ => ih b s)
  | ask x k ih =>
    refine (mean_bind ..).trans ?_
    rcases x with (z | _ | _ | _) | w
    · rw [h1, mean_map]; exact mean_congr _ fun r _ => ih ..
    · rw [(h2 s).1, mean_pure]; exact ih ..
    · rw [(h2 s).2.1, mean_pure]; exact ih ..
    · rw [(h2 s).2.2, mean_pure]; exact ih ..
    · exact h3 ..
/-- The same host after the shift. -/
theorem law_after (H : (x : Late (scheme Γ)) → τ → PMF (Late.Reply (scheme Γ) x × τ)) (G : (x : Move (scheme Γ)) → σ → PMF (x.Reply × σ))
    (post : σ → τ) (h1 : ∀ x s, H (.inl x) (post s) = (G x s).map fun r => (r.1, post r.2))
    (h2 : ∀ w s, H (.inr w) (post s) = .pure (none, post s)) (A : OnMoves Γ α) (s) :
    lawWith H A (post s) = (lawWith G (A.via drop) s).map fun r => (r.1, post r.2) := by
  rw [lawWith_via]
  refine (lawWith_abs post (fun x s => ?_) A s).symm
  rcases x with x | w
  · rw [drop, lawWith_call, h1]
  · rw [h2]; exact PMF.pure_map ..
/-- Two means at the shift, where the second reads a part of the state. -/
theorem prize_le {rd' : (z : Bytes ⊕ Ora Γ) → τ → PMF (Hashes Γ z × τ)} {go' : Pair → Adversary (scheme Γ) α → τ → ℝ≥0∞} (abs : σ → τ)
    {Inv : σ → Prop} {c : ℝ≥0∞} (same : ∀ z s, (rd z s).map (fun r => (r.1, abs r.2)) = rd' z (abs s))
    (keep : ∀ z s, Inv s → ∀ r ∈ (rd z s).support, Inv r.2) (last : ∀ w B s, Inv s → go w B s ≤ go' w B (abs s) + c)
    (A : OnMoves Γ α) {s} (hs : Inv s) : prize rd go A s ≤ prize rd' go' A (abs s) + c := by
  induction A generalizing s with
  | ret a => exact zero_le
  | draw p k ih => rw [prize, prize, ← mean_add_const]; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    rcases x with (z | _ | _ | _) | w
    · rw [prize, prize, ← same, mean_map, ← mean_add_const]; exact mean_mono _ fun r hr => ih _ (keep z s hs r hr)
    · exact ih _ hs
    · exact ih _ hs
    · exact ih _ hs
    · exact last _ _ _ hs
theorem prize_mean (p : PMF ι) (go : ι → Pair → Adversary (scheme Γ) α → σ → ℝ≥0∞) (A : OnMoves Γ α) (s) :
    mean p (fun i => prize rd (go i) A s) = prize rd (fun w B s => mean p fun i => go i w B s) A s := by
  induction A generalizing s with
  | ret a => exact mean_const ..
  | draw l k ih => exact (mean_comm ..).trans (mean_congr _ fun b _ => ih b s)
  | ask x k ih =>
    rcases x with (z | _ | _ | _) | w
    · exact (mean_comm ..).trans (mean_congr _ fun r _ => ih ..)
    · exact ih ..
    · exact ih ..
    · exact ih ..
    · rfl

/-! ## Counts -/
/-- One for a typed oracle, and `b` for a step. -/
def lateWeight (b : ℕ) : Late (scheme Γ) → ℕ | .inl x => moveWeight 0 1 b x | .inr _ => 0
theorem costs_drop {b n : ℕ} {A : OnMoves Γ α} (h : Costs (lateWeight b) A n) : Costs (moveWeight 0 1 b) (A.via drop) n :=
  Costs.via (fun x => by cases x; exacts [Costs.call le_rfl, Costs.pure]) h
/-- A potential that rises by at most `δ` for each unit of cost, before the shift and after it. -/
theorem prize_bound {b : ℕ} {Inv : ℕ → σ → Prop} {Ψ : σ → ℝ≥0∞} {δ : ℝ≥0∞}
    (keep : ∀ z s n, moveWeight 0 1 b (.oracle z) ≤ n → Inv n s → ∀ r ∈ (rd z s).support, Inv (n - moveWeight 0 1 b (.oracle z)) r.2)
    (step : ∀ z s n, Inv n s → mean (rd z s) (fun r => Ψ r.2) ≤ Ψ s + moveWeight 0 1 b (.oracle z) * δ)
    (last : ∀ w B s n, (∀ y, Costs (moveWeight 0 1 b) (B y) n) → Inv n s → go w B s ≤ Ψ s + n * δ)
    {A : OnMoves Γ α} {n s} (hA : Costs (lateWeight b) A n) (hs : Inv n s) : prize rd go A s ≤ Ψ s + n * δ := by
  induction A generalizing s n with
  | ret a => exact zero_le
  | draw p k ih => exact mean_le _ fun b hb => ih b (hA b hb) hs
  | ask x k ih =>
    rcases x with (z | _ | _ | _) | w
    · have l : moveWeight 0 1 b (.oracle z) ≤ n := hA.1
      calc _ ≤ mean (rd z s) fun r => Ψ r.2 + (n - moveWeight 0 1 b (.oracle z) : ℕ) * δ :=
          mean_mono _ fun r hr => ih r.1 (hA.2 _) (keep z s n l hs r hr)
        _ ≤ Ψ s + moveWeight 0 1 b (.oracle z) * δ + (n - moveWeight 0 1 b (.oracle z) : ℕ) * δ := by
          rw [mean_add_const]; gcongr; exact step z s n hs
        _ = Ψ s + n * δ := by rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' l]
    · exact ih _ ((hA.2 _).mono (Nat.sub_le ..)) hs
    · exact ih _ ((hA.2 _).mono (Nat.sub_le ..)) hs
    · exact ih _ ((hA.2 _).mono (Nat.sub_le ..)) hs
    · exact last _ _ _ _ (fun y => costs_drop (hA.2 _)) hs
theorem costs_filling {b : ℕ} (hb : (honest Γ.ρ 0 1).Under Γ.ρ b) (M : Model (scheme Γ)) (C : Finset (Party Γ.ρ)) (x g) :
    Costs (moveWeight 0 1 b) (filling M C x g) (1 * x.isOracle.toNat + b * (x matches .step ..).toNat) := by
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Costs.map (Costs.call (Nat.zero_le _))
  · exact Costs.map (Costs.call le_rfl)
  · refine Costs.mono (a := b) ?_ (by simp)
    exact Costs.ite (Costs.bind_free (Costs.elim (Costs.map (Costs.call le_rfl)) fun s => Costs.sample_bind fun _ => Costs.map
      (costs_obey i (Costs.map (Costs.serve (costs_operate 0 1 _ i) (costs_control hb ..) _)))) fun _ => Costs.pure) Costs.pure
  · exact Costs.pure
  · exact Costs.ite (Costs.map (Costs.call (Nat.zero_le _))) Costs.pure
/-- The filled adversary stays within the count of all calls. -/
theorem costs_fill' {n : Numbers} (row : Γ.ρ ∈ rows) {A : Shifter (scheme Γ) α} (hA : Stepping n A) (C : Finset (Party Γ.ρ)) (e) :
    Costs (lateWeight (2 ^ 16)) (fill' C n A e) n.calls := by
  obtain ⟨hK, hN⟩ := row_sizes row
  have le := Nat.mul_le_mul hK hN
  have hb : (honest Γ.ρ 0 1).Under Γ.ρ (2 ^ 16) := by simp only [Weights.Under, honest]; ring_nf at le ⊢; omega
  have run (x g) := Costs.via (c' := lateWeight (2 ^ 16)) (h := fun z => call (R := Late.Reply (scheme Γ)) (.inl z))
    (fun _ => Costs.call le_rfl) (costs_filling hb (model Γ n.Qa n.Qs) C x g)
  refine Costs.mono (Costs.map (Costs.serve (fun x g => ?_) ((Costs.of_marked (hA _).1 1).add (Costs.of_marked (hA _).2 (2 ^ 16))) _))
    (by unfold Numbers.calls; omega)
  obtain ⟨y, s⟩ := g
  rcases x with x | w <;> rcases y with _ | y
  · cases x
    · exact Costs.map (run ..)
    all_goals exact Costs.pure
  · cases x <;> exact Costs.map (run ..)
  · exact Costs.map (Costs.call (Nat.zero_le _))
  · exact Costs.pure
theorem costs_outer (row : Γ.ρ ∈ rows) {B : Adversary (scheme Γ) α} {n : ℕ} (h : ∀ y, Costs (moveWeight 0 1 (2 ^ 16)) (B y) n)
    (U : PieceSet Γ.ρ) (Qa Qs k d K) : Costs Inner.cost (Sess.outer U Qa Qs k B d K) n := by
  obtain ⟨hK, hN⟩ := row_sizes row
  have le := Nat.mul_le_mul hK hN
  refine Costs.serve (costs_ruling (b := 2 ^ 16) ?_ U _ _ k) (h _) _
  simp only [Weights.Under]; ring_nf at le ⊢; omega

end Glaze.Game.Generated.Waiting
