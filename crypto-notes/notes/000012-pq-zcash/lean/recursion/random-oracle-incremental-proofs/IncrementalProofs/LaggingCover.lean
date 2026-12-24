import IncrementalProofs.ProveJobs
/-! The lagging cover, micro-states, V0, Next, waiver rule; definitions, arithmetic, completeness. -/
open Classical
set_option linter.deprecated false
namespace IncrementalProofs

/-- everything U and V use, for one fixed oracle and one F -/
structure Sch (Cf Z In Rec : Type) where
  L : ℕ
  hL : 2 ≤ L
  F : Cf → Cf
  f : Z → Z
  out : Cf → Z
  ini : Z → Cf
  out_F : ∀ c, out (F c) = f (out c)
  out_ini : ∀ z, out (ini z) = z
  job : ℕ → Job In Rec
  top : ℕ → Cf → In
  fin : Rec → Cf
  om : ℕ → ℕ
  hW : ∀ J, 0 < J → (job J).W J = L ^ J * om J
  base_fin : ∀ c, fin ((job 0).base (top 0 c)) = F c

@[ext] structure MS (Rec : Type) where
  tiles : ℕ → List Rec
  jobs : ℕ → Job.St Rec

inductive Pf (Rec : Type)
  | st : MS Rec → Pf Rec
  | waiver : ℕ → ℕ → MS Rec → Pf Rec

namespace Sch
variable {Cf Z In Rec : Type} (S : Sch Cf Z In Rec)

/-- j > 0 and a_j > 0 -/
def act (t j : ℕ) : Prop := 0 < j ∧ S.L ^ j ≤ t
/-- the micro-steps of one U: om_j steps in job j, j ascending -/
noncomputable def mid (t : ℕ) : List ℕ :=
  (List.range (t+1)).flatMap (fun j => List.replicate (if S.act t j then S.om j else 0) j)
/-- calls made by job j at micro-time (t,i): i = 0 before the append, i = |mid|+1 before the move -/
noncomputable def N (t i j : ℕ) : ℕ := (t % S.L ^ j) * S.om j + ((S.mid t).take (i-1)).count j
/-- b_j / L^j (level 0: t, plus the appended record) -/
def hi (t i j : ℕ) : ℕ := if j = 0 then t + min i 1 else t / S.L ^ j - 1
/-- b_(j+1) / L^j -/
def lo (t j : ℕ) : ℕ := (t / S.L ^ (j+1) - 1) * S.L
def lastc (c : Cf) (l : List Rec) : Cf := (l.getLast?.map S.fin).getD c
def above (z0 : Z) (tl : ℕ → List Rec) : ℕ → ℕ → Cf
  | _, 0 => S.ini z0
  | j, d+1 => S.lastc (above z0 tl (j+1) d) (tl j)
/-- the claimed configuration at b_j: the c' of the last record of levels ≥ j, else c_0 -/
def cfg (z0 : Z) (t : ℕ) (tl : ℕ → List Rec) (j : ℕ) : Cf := S.above z0 tl j (t+1-j)
def Shape (t i : ℕ) (σ : MS Rec) : Prop := ∀ j, (σ.tiles j).length = S.hi t i j - S.lo t j ∧
  (S.act t j → (S.job j).ShapeS j (S.N t i j) (σ.jobs j)) ∧ (¬ S.act t j → σ.jobs j = .inl [])
/-- V0 reads, for job level J, a record r of level k with derived input y -/
def Rd (z0 : Z) (t : ℕ) (σ : MS Rec) (J k : ℕ) (y : In) (r : Rec) : Prop :=
  (k = J ∧ Reads (fun l => S.top J (S.lastc (S.cfg z0 t σ.tiles (J+1)) l)) (σ.tiles J) y r) ∨
  (S.act t J ∧ (S.job J).JRS J (S.top J (S.cfg z0 t σ.tiles J)) (σ.jobs J) k y r)
def V0 (z0 : Z) (t i : ℕ) (σ : MS Rec) : Prop :=
  S.Shape t i σ ∧ ∀ J k y r, S.Rd z0 t σ J k y r → (S.job J).acc k y r
def done : Job.St Rec → List Rec
  | .inl _ => []
  | .inr r => [r]
noncomputable def move (t : ℕ) (σ : MS Rec) : MS Rec where
  tiles j := (σ.tiles j ++ if S.act t j ∧ S.L ^ j ∣ t+1 then done (σ.jobs j) else []).drop
    (if S.act t (j+1) ∧ S.L ^ (j+1) ∣ t+1 then S.L else 0)
  jobs j := if 0 < j ∧ S.L ^ j ∣ t+1 then .inl (Job.init j) else σ.jobs j
noncomputable def Next (z0 : Z) (t : ℕ) : ℕ → MS Rec → MS Rec
  | 0, σ => ⟨Function.update σ.tiles 0
      (σ.tiles 0 ++ [(S.job 0).base (S.top 0 (S.cfg z0 t σ.tiles 0))]), σ.jobs⟩
  | i+1, σ => match (S.mid t)[i]? with
      | some j => ⟨σ.tiles, Function.update σ.jobs j
          ((S.job j).stepS j (S.top j (S.cfg z0 t σ.tiles j)) (σ.jobs j))⟩
      | none => S.move t σ
noncomputable def nxt (t i : ℕ) : ℕ × ℕ := if i ≤ (S.mid t).length then (t, i+1) else (t+1, 0)
noncomputable def loop (z0 : Z) (t : ℕ) : ℕ → ℕ → MS Rec → Pf Rec
  | _, 0, σ => .st σ
  | i, d+1, σ => if S.V0 z0 (S.nxt t i).1 (S.nxt t i).2 (S.Next z0 t i σ)
      then loop z0 t (i+1) d (S.Next z0 t i σ) else .waiver t i σ
noncomputable def U (z0 : Z) (t : ℕ) : Pf Rec → Pf Rec
  | .st σ => S.loop z0 t 0 ((S.mid t).length + 2) σ
  | p => p
def V (z0 z : Z) (t : ℕ) : Pf Rec → Prop
  | .st σ => S.V0 z0 t 0 σ ∧ z = S.out (S.cfg z0 t σ.tiles 0)
  | .waiver t' i σ => t' < t ∧ i ≤ (S.mid t').length + 1 ∧ S.V0 z0 t' i σ ∧
      ¬ S.V0 z0 (S.nxt t' i).1 (S.nxt t' i).2 (S.Next z0 t' i σ)
def empty : MS Rec := ⟨fun _ => [], fun _ => .inl []⟩
noncomputable def Pi (z0 : Z) : ℕ → Pf Rec
  | 0 => .st empty
  | t+1 => S.U z0 t (Pi z0 t)

/-! cover arithmetic -/
theorem pw_pos (j : ℕ) : 0 < S.L ^ j := Nat.pow_pos (by have := S.hL; omega)
theorem lt_pw (j : ℕ) : j < S.L ^ j := Nat.lt_pow_self (by have := S.hL; omega)
theorem div_succ (t j : ℕ) : t / S.L ^ (j+1) = t / S.L ^ j / S.L := by
  rw [Nat.div_div_eq_div_mul, pow_succ]
theorem lo_eq (t i j : ℕ) : S.lo t j = S.hi t i (j+1) * S.L := by simp [lo, hi]
theorem lo_aux (a : ℕ) : (a / S.L - 1) * S.L ≤ a - 1 ∧ a - (a / S.L - 1) * S.L < 2 * S.L := by
  have h := Nat.div_add_mod a S.L
  have h2 := Nat.mod_lt a (show 0 < S.L by have := S.hL; omega)
  have := S.hL
  rw [Nat.sub_mul, mul_comm]
  generalize S.L * (a / S.L) = u at *
  omega
theorem lo_le_hi (t i j : ℕ) : S.lo t j ≤ S.hi t i j := by
  have := (S.lo_aux (t / S.L ^ j)).1
  rw [lo, div_succ]; unfold hi; split
  · subst j; simp at this ⊢; omega
  · exact this
/-- fewer than 2L records a level in Pi_t (at most 2L at level 0 inside a step) -/
theorem count_lt (t j : ℕ) : S.hi t 0 j - S.lo t j < 2 * S.L := by
  have := (S.lo_aux (t / S.L ^ j)).2
  rw [lo, div_succ]; unfold hi; split
  · subst j; simpa using this
  · omega
theorem count_le (t i j : ℕ) : S.hi t i j - S.lo t j ≤ 2 * S.L := by
  have := S.count_lt t j
  unfold hi at *; split <;> simp_all <;> omega
theorem hi_zero {t i j : ℕ} (h : t < j) : S.hi t i j = 0 := by
  have := S.lt_pw j
  rw [hi, if_neg (by omega), Nat.div_eq_of_lt (by omega)]
theorem hi_move (t i j : ℕ) : S.hi (t+1) 0 j =
    S.hi t (i+1) j + if S.act t j ∧ S.L ^ j ∣ t+1 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [hi, act, hj]
  · have h : S.act t j ↔ 0 < t / S.L ^ j := by
      rw [Nat.div_pos_iff]; simp [act, S.pw_pos j, Nat.pos_of_ne_zero hj]
    simp only [hi, hj, if_false, h, Nat.succ_div]
    generalize t / S.L ^ j = a
    by_cases h1 : S.L ^ j ∣ t+1 <;> by_cases h2 : 0 < a <;> simp [h1, h2] <;> omega
theorem lo_move (t j : ℕ) : S.lo (t+1) j =
    S.lo t j + if S.act t (j+1) ∧ S.L ^ (j+1) ∣ t+1 then S.L else 0 := by
  rw [S.lo_eq (t+1) 0, S.lo_eq t 1, S.hi_move t 0]; split <;> simp [add_mul]
theorem count_mid (t j : ℕ) : (S.mid t).count j = if S.act t j then S.om j else 0 := by
  have : ∀ (g : ℕ → ℕ) n, ((List.range n).flatMap (fun j => List.replicate (g j) j)).count j
      = if j < n then g j else 0 := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.count_append, ih]
      simp [List.count_replicate]
      rcases lt_trichotomy j n with h | h | h
      · simp [h, h.le, h.ne']
      · simp [h]
      · simp [h.ne, h.not_ge, h.le.not_gt]
  rw [mid, this]
  by_cases h : S.act t j
  · have := S.lt_pw j; have := h.2
    rw [if_pos (by omega)]
  · simp [h]
theorem lastc_snoc (c l r) : S.lastc c (l ++ [r]) = S.fin r := by simp [lastc]

/-! Completeness from EVERY accepted state; no hypothesis on acc, child, asm -/
theorem V_zero (z0 : Z) : S.V z0 z0 0 (.st empty) := by
  have ha : ∀ j, ¬ S.act 0 j := fun j h => by have := S.pw_pos j; have := h.2; omega
  refine ⟨⟨fun j => ⟨?_, fun h => absurd h (ha j), fun _ => rfl⟩, ?_⟩, ?_⟩
  · simp [empty, hi]
  · rintro J k y r (⟨_, i, h, _⟩ | ⟨h, _⟩)
    · simp [empty] at h
    · exact absurd h (ha J)
  · simp [cfg, above, lastc, empty, S.out_ini]

theorem loop_ok (z0 : Z) (t : ℕ) (c : Cf) : ∀ d i σ, i + d = (S.mid t).length → S.V0 z0 t (i+1) σ →
    (∃ l r, σ.tiles 0 = l ++ [r] ∧ S.fin r = c) →
    S.V z0 (S.out c) (t+1) (S.loop z0 t (i+1) (d+1) σ) := by
  intro d
  induction d with
  | zero =>
    rintro i σ hi hv ⟨l, r, hl, rfl⟩
    rw [loop]; split
    · rename_i h
      have e : S.nxt t (i+1) = (t+1, 0) := by simp [nxt]; omega
      have e2 : S.Next z0 t (i+1) σ = S.move t σ := by
        rw [Next, List.getElem?_eq_none (by omega)]
      rw [e, e2] at h; rw [e2]
      refine ⟨h, ?_⟩
      have h1 := (hv.1 0).1
      have h2 := S.lo_move t 0
      have h3 := (S.lo_aux (t+1)).1
      have h4 : S.lo (t+1) 0 ≤ t := by simpa [lo] using h3
      have h5 : (if S.act t (0+1) ∧ S.L ^ (0+1) ∣ t+1 then S.L else 0) ≤ l.length := by
        simp [hl, Sch.hi] at h1; omega
      have : (S.move t σ).tiles 0 = l.drop (if S.act t (0+1) ∧ S.L ^ (0+1) ∣ t+1 then S.L else 0) ++ [r] := by
        simp only [move]
        rw [if_neg (show ¬ (S.act t 0 ∧ S.L ^ 0 ∣ t+1) by simp [act]), List.append_nil, hl, List.drop_append_of_le_length h5]
      simp only [cfg, Nat.sub_zero, above, this, lastc_snoc]
    · rename_i h; exact ⟨by omega, by omega, hv, h⟩
  | succ d ih =>
    rintro i σ hi hv hl
    rw [loop]; split
    · rename_i h
      have e : S.nxt t (i+1) = (t, i+1+1) := by simp [nxt]; omega
      rw [e] at h
      refine ih (i+1) _ (by omega) h ?_
      rw [Next, List.getElem?_eq_getElem (by omega)]
      exact hl
    · rename_i h; exact ⟨by omega, by omega, hv, h⟩

theorem ivc_complete (z0 z : Z) (t : ℕ) : ∀ π, S.V z0 z t π → S.V z0 (S.f z) (t+1) (S.U z0 t π)
  | .waiver _ _ _, h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩
  | .st σ, ⟨h, hz⟩ => by
      rw [U, loop]; split
      · rename_i h'
        have e : S.nxt t 0 = (t, 0+1) := by simp [nxt]
        rw [e] at h'
        rw [hz, ← S.out_F]
        exact S.loop_ok z0 t _ _ 0 _ (by omega) h' ⟨σ.tiles 0, _, by simp [Next], S.base_fin _⟩
      · rename_i h'; exact ⟨by omega, by omega, h, h'⟩
end Sch
#print axioms Sch.V_zero
#print axioms Sch.ivc_complete
#print axioms Sch.count_lt
end IncrementalProofs
