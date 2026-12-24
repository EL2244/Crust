import Pingo.Game.Wire.CostSteps

/-! # Pingo: the potential of the desks, and the adversary's budget -/
noncomputable section
namespace Pingo.Game.Cost
open Classical Finset Function
open Common Common.Threshold
open scoped ENNReal
variable {Γ : Family} {α : Type}

section Desks
variable (V : Layout Γ → Rates)
/-- The potential of a run. -/
def running : Option (Run Γ) → ℕ | none => 0 | some r => (V r.L).stage r.L r.stage
/-- The potential of all runs. -/
def desks (d : Party Γ → Desk Γ) : ℝ≥0∞ := ∑' x : Party Γ × ℕ, (running V ((d x.1).pool x.2) : ℕ)
theorem desks_start : desks V (fun _ => ⟨fun _ => none, fun _ => none⟩) = 0 := by simp [desks, running]
/-- All runs but one. -/
def beside (d : Party Γ → Desk Γ) (i : Party Γ) (n : ℕ) : ℝ≥0∞ :=
  ∑' x : Party Γ × ℕ, if x = (i, n) then 0 else (running V ((d x.1).pool x.2) : ℕ)
theorem desks_eq (d : Party Γ → Desk Γ) (i : Party Γ) (n : ℕ) : desks V d = (running V ((d i).pool n) : ℕ) + beside V d i n := by
  unfold desks beside; convert ENNReal.tsum_eq_add_tsum_ite (i, n)
theorem desks_after (d : Party Γ → Desk Γ) (i : Party Γ) (n : ℕ) (L : Layout Γ) (j : Place Γ) (z : Stage Γ) :
    desks V (update d i ((d i).after n L j z)) = ((V L).stage L z : ℕ) + beside V d i n := by
  rw [desks_eq V _ i n]
  congr 1
  · simp [Desk.after, running]
  · refine tsum_congr fun ⟨i', n'⟩ => ?_
    split
    · rfl
    · rename_i h
      rcases eq_or_ne i' i with rfl | e
      · simp only [update_self, Desk.after]; rw [update_of_ne fun e => h (by rw [e])]
      · simp only [update_of_ne e]
theorem desks_same (d : Party Γ → Desk Γ) (i : Party Γ) (d' : Desk Γ) (h : d'.pool = (d i).pool) : desks V (update d i d') = desks V d :=
  tsum_congr fun ⟨i', n'⟩ => by
    rcases eq_or_ne i' i with rfl | e
    · simp only [update_self, h]
    · simp only [update_of_ne e]
variable {p : Public Γ.X} {i : Party Γ} {n : ℕ} {d : Desk Γ} {x : Command (types Γ) ⊕ In Γ}
theorem step_inl {d'} (e : d.step p i n x = .inl d') : d'.pool = d.pool := by
  unfold Desk.step at e; split at e
  · split at e <;> cases e; rfl
  · cases e; split <;> rfl
  · rcases h : d.pool n with _ | r <;> rw [h] at e <;> cases e; rfl
  · cases e; rfl
theorem step_inr {L j code} (e : d.step p i n x = .inr (L, j, code)) :
    (x = .inl (.other (some L)) ∧ 0 < L.blocks.val * L.size ∧ code = (fun x => (some (.fresh x), .named x)) <$> act .fresh) ∨
      ∃ y z, x = .inr y ∧ d.pool n = some ⟨L, j, z⟩ ∧ code = z.step p.key d.approved L j y := by
  unfold Desk.step at e; split at e
  · split at e <;> cases e
    rename_i h; exact .inl ⟨rfl, h.2.1, rfl⟩
  · cases e
  · rcases h : d.pool n with _ | r <;> rw [h] at e <;> cases e
    exact .inr ⟨_, _, rfl, rfl, rfl⟩
  · cases e
/-- What a move pays in a run with the layout `L`. -/
def fee (L : Layout Γ) : Command (types Γ) ⊕ In Γ → ℕ
  | .inl _ => (V L).fresh + (V L).begun Γ.row.active L.blocks L.size
  | .inr y => (V L).paid y
theorem step_ends (s : Small Γ) {L j code} (e : d.step p i n x = .inr (L, j, code)) :
    Ends ((V L).w x.getRight?) (fun r => (V L).stage L r.2) code (fee V L x + running V (d.pool n)) := by
  rcases step_inr e with ⟨rfl, -, rfl⟩ | ⟨y, z, rfl, h, rfl⟩
  · exact .map (.mono (.top (a := (V L).fresh) (c_act _ _ .fresh) fun _ => le_rfl) (Nat.le_add_right ..))
  · rw [h]; exact c_step s ..
end Desks

/-- Multiples of the counts of a budget. -/
structure Price where (q m n w s r : ℕ)
/-- The weight of a move. -/
def Price.of (c : Price) : Move (scheme Γ) → ℕ
  | .oracle _ => c.q
  | .step _ _ (.inl (.other (some L))) => c.m + c.n + c.w * (L.blocks * L.size)
  | .step _ _ (.inr (.prove ..)) => c.m + c.s
  | .step _ _ (.inr (.answer ..)) => c.m + c.r
  | .step .. => c.m
  | _ => 0
def Price.total (c : Price) (N : Budget) : ℕ := c.q * N.q + c.m * N.m + c.n * N.n + c.w * N.w + c.s * N.s + c.r * N.r
theorem Price.costs (c : Price) {N : Budget} {A : Adversary (scheme Γ) α} (h : N.Holds A) (v) : Costs c.of (A v) (c.total N) := by
  obtain ⟨h1, h2, h3, h4, -, h5, h6⟩ := h v
  rw [calls_iff] at h1 h2 h3 h5 h6
  rw [← costs_iff] at h1 h2 h3 h4 h5 h6
  have add {a b : ℕ} {u u' : Move (scheme Γ) → ℕ} (k : Costs u (A v) a) (k' : Costs u' (A v) b) :
      Costs (fun x => u x + u' x) (A v) (a + b) := by
    have := worst_sum (w := fun x => u x + u' x) univ (fun _ : Bool => 1) (fun b => if b then u else u') (by simp) (A v)
    have k := k.out; have k' := k'.out
    simp only [Fintype.sum_bool, Nat.cast_zero, Nat.cast_one, one_mul, if_true, Bool.false_eq_true, if_false] at this k k'
    exact .intro (by simpa using this.trans (add_le_add k k'))
  have sc {a : ℕ} (e : ℕ) {u : Move (scheme Γ) → ℕ} (k : Costs u (A v) a) : Costs (fun x => e * u x) (A v) (e * a) :=
    (k.scale fun _ => le_rfl).mono (mul_comm ..).le
  have := add (add (add (add (add (sc c.q h1) (sc c.m h2)) (sc c.n h3)) (sc c.w h4)) (sc c.s h5)) (sc c.r h6)
  refine (this.scale (c := 1) fun x => ?_).mono (mul_one _).le
  unfold Price.of; split
  all_goals first | (simp [Move.isOracle]; done) | skip
  simp only [Move.isOracle, Bool.toNat_true, mul_one, one_mul]; omega
/-- A host with a potential that also reads the record of a tally. -/
theorem serve_tallies {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {w' : Q' → ℕ}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Φ : σ → τ → ℝ≥0∞} {t : Q → τ → ℕ × τ} {c : ℕ}
    (hh : ∀ x s u, worst w' (h x s) (fun r => Φ r.2 (t x u).2) ≤ (w x + c * (t x u).1 : ℕ) + Φ s u) (p : Prog Q R α)
    {n a : ℕ} {u : τ} (hp : Weighs w p n) (ht : Tallies t p u a) (s : σ) :
    worst w' (p.serve h s) (fun _ => 0) ≤ (n + c * a : ℕ) + Φ s u := by
  induction p generalizing s n a u with
  | ret a => exact zero_le
  | draw q k ih => exact iSup₂_le fun b hb => ih b (hp b hb) (ht b hb) s
  | ask x k ih =>
    refine (worst_bind (h x s) _ _).le.trans ((worst_le (ψ := fun r : R x × σ => Φ r.2 (t x u).2) _ fun r =>
      ih r.1 (hp.2 r.1) (ht.2 r.1) r.2).trans ((add_le_add le_rfl (hh x s u)).trans ?_))
    rw [← add_assoc, ← Nat.cast_add]
    refine add_le_add (Nat.cast_le.2 ?_) le_rfl
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht.1
    have := hp.1
    rw [Nat.add_sub_cancel_left, mul_add]; omega
end Pingo.Game.Cost
