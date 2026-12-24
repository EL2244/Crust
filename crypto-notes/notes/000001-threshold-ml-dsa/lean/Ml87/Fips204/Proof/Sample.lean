import Ml87.Fips204.Proof.Pack
-- A copy of `Fips204.Proof.Sample` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The samplers of Fips204 in other forms, and larger bounds -/
namespace Fips204
open Function Common Pack
variable {p : Params} {X : Xof} {b b' : Bound} {α : Type}

/-- One byte j of SampleInBall's stream x, on c as a function and the turn i. -/
def ballStep (tau : ℕ) (x : ℕ → Fin 256) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then (update (update s.1 s.2 (s.1 j)) j
    (if (x ((s.2 - (256 - tau)) / 8)).val.testBit ((s.2 - (256 - tau)) % 8) then -1 else 1), s.2 + 1) else s
/-- The state after the bytes 8 to n - 1. -/
def ballAfter (tau : ℕ) (x : ℕ → Fin 256) (n : ℕ) : (ℕ → ℤ) × ℕ :=
  ((List.range' 8 (n - 8)).map x).foldl (ballStep tau x) (fun _ => 0, 256 - tau)
/-- The same step on c as a vector. -/
def vstep (p : Params) (h : Bits) (s : R × ℕ) (j : Fin 256) : R × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then
    ((s.1.setIfInBounds s.2 (s.1.get j)).set j (if h.getD (s.2 + p.tau - 256) false then -1 else 1), s.2 + 1) else s
theorem sampleInBall_fold (rho : Bytes) : sampleInBall p X b rho =
    let r := ((X.h rho b.ball).drop 8).foldl (vstep p (bytesToBits (X.h rho 8))) (.replicate _ 0, 256 - p.tau)
    if r.2 = 256 then some r.1 else none := by
  unfold sampleInBall
  simp only [bind_pure_comp, map_pure, ← apply_ite (pure (f := Id)), ← apply_ite ForInStep.yield, List.forIn_pure_yield_eq_foldl]
  rfl
theorem h_drop (x : Bytes) (n : ℕ) : (X.h x n).drop 8 = (List.range' 8 (n - 8)).map (X.H x) := by
  apply List.ext_getElem <;> simp [Xof.h]
theorem vstep_ballStep (h : p.tau ≤ 64) (rho : Bytes) (l : List (Fin 256)) (s : R × ℕ) (t : (ℕ → ℤ) × ℕ) (e : s.2 = t.2)
    (lo : 256 - p.tau ≤ s.2) (v : ∀ k : Fin 256, s.1[k] = t.1 k) :
    (l.foldl (vstep p (bytesToBits (X.h rho 8))) s).2 = (l.foldl (ballStep p.tau (X.H rho)) t).2 ∧
    ∀ k : Fin 256, (l.foldl (vstep p (bytesToBits (X.h rho 8))) s).1[k] = (l.foldl (ballStep p.tau (X.H rho)) t).1 k := by
  induction l generalizing s t with
  | nil => exact ⟨e, v⟩
  | cons j l ih =>
    obtain ⟨a, i⟩ := s; obtain ⟨f, i'⟩ := t
    obtain rfl : i = i' := e
    simp only [List.foldl_cons, vstep, ballStep]
    split_ifs with c h1 h2 h2
    all_goals first | exact ih _ _ rfl lo v | skip
    all_goals
      have i1 : i + p.tau - 256 = i - (256 - p.tau) := by dsimp only at lo; omega
      have i2 : (i - (256 - p.tau)) / 8 < 8 := by omega
      rw [i1, bytesToBits_getD, h_getD _ i2] at h1
    all_goals first | exact absurd h1 h2 | exact absurd h2 h1 | skip
    all_goals
      refine ih _ _ rfl (by dsimp only at lo ⊢; omega) fun k => ?_
      have vj := v j; have vk := v k
      simp only [Fin.getElem_fin] at vj vk
      simp only [Fin.getElem_fin, Vector.getElem_set, Vector.getElem_setIfInBounds, update_apply, Vector.get_eq_getElem, vj, vk, eq_comm]
theorem sampleInBall_eq_some (h : p.tau ≤ 64) (rho : Bytes) (a : R) : sampleInBall p X b rho = some a ↔
    (ballAfter p.tau (X.H rho) b.ball).2 = 256 ∧ ∀ k : Fin 256, a[k] = (ballAfter p.tau (X.H rho) b.ball).1 k := by
  obtain ⟨e, v⟩ := vstep_ballStep (X := X) h rho ((List.range' 8 (b.ball - 8)).map (X.H rho)) (.replicate _ 0, 256 - p.tau)
    (fun _ => 0, 256 - p.tau) rfl le_rfl (by simp)
  rw [sampleInBall_fold, h_drop, ballAfter, ← e]
  dsimp only
  split_ifs with c
  · simp only [c, true_and, Option.some.injEq, ← v]
    exact ⟨fun x k => by rw [x], fun x => Vector.ext fun i hi => (x ⟨i, hi⟩).symm⟩
  · simp [c]
theorem sum_update (f : ℕ → ℤ) {i : ℕ} (h : i < 256) (v : ℤ) :
    ∑ k ∈ Finset.range 256, (update f i v k).natAbs + (f i).natAbs = ∑ k ∈ Finset.range 256, (f k).natAbs + v.natAbs := by
  have m : i ∈ Finset.range 256 := Finset.mem_range.2 h
  rw [← Finset.add_sum_erase _ _ m, ← Finset.add_sum_erase _ (fun k => (f k).natAbs) m, update_self,
    Finset.sum_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]]
  omega
theorem ballStep_weight (tau : ℕ) (x : ℕ → Fin 256) (l : List (Fin 256)) (t : (ℕ → ℤ) × ℕ) (h1 : ∀ k, (t.1 k).natAbs ≤ 1)
    (h0 : ∀ k, t.2 ≤ k → t.1 k = 0) (hs : ∑ k ∈ Finset.range 256, (t.1 k).natAbs + (256 - tau) = t.2) :
    let r := l.foldl (ballStep tau x) t
    (∀ k, (r.1 k).natAbs ≤ 1) ∧ ∑ k ∈ Finset.range 256, (r.1 k).natAbs + (256 - tau) = r.2 := by
  induction l generalizing t with
  | nil => exact ⟨h1, hs⟩
  | cons j l ih =>
    obtain ⟨f, i⟩ := t
    rw [List.foldl_cons, ballStep]
    by_cases c : i < 256 ∧ j.val ≤ i
    · rw [if_pos c]
      generalize hv : (if (x ((i - (256 - tau)) / 8)).val.testBit ((i - (256 - tau)) % 8) then (-1 : ℤ) else 1) = v
      have av : v.natAbs = 1 := by rw [← hv]; split_ifs <;> rfl
      dsimp only at h1 h0 hs
      refine ih _ (fun k => ?_) (fun k hk => ?_) ?_
      · simp only [update_apply]; split_ifs <;> simp [av, h1]
      · dsimp only at hk ⊢
        rw [update_of_ne (by omega), update_of_ne (by omega), h0 k (by omega)]
      · have s1 := sum_update f c.1 (f j)
        have s2 := sum_update (update f i (f j)) j.isLt v
        have s3 : update f i (f j) j = f j := by rw [update_apply]; split_ifs <;> rfl
        rw [s3] at s2; rw [h0 i le_rfl] at s1
        dsimp only
        simp only [Int.natAbs_zero] at s1
        omega
    · rw [if_neg c]; exact ih _ h1 h0 hs
/-- c has values in {-1, 0, 1}, tau of them not 0. -/
theorem sampleInBall_weight (h : p.tau ≤ 64) {rho : Bytes} {a : R} (e : sampleInBall p X b rho = some a) :
    (∀ k : Fin 256, a[k].natAbs ≤ 1) ∧ (∑ k : Fin 256, a[k].natAbs) = p.tau := by
  obtain ⟨e2, v⟩ := (sampleInBall_eq_some h rho a).1 e
  obtain ⟨w1, ws⟩ := ballStep_weight p.tau (X.H rho) ((List.range' 8 (b.ball - 8)).map (X.H rho)) (fun _ => 0, 256 - p.tau)
    (by simp) (by simp) (by simp)
  refine ⟨fun k => by rw [v]; exact w1 k, ?_⟩
  rw [Finset.sum_congr rfl fun k _ => by rw [v], Fin.sum_univ_eq_sum_range fun k => ((ballAfter p.tau (X.H rho) b.ball).1 k).natAbs]
  unfold ballAfter at e2 ⊢
  omega
/-- The loop gives the first turn that does not give ⊥. -/
theorem attempts_eq_some (f : ℕ → Option (Option α)) (n kappa : ℕ) (a : α) : attempts p f n kappa = some a ↔
    ∃ t < n, f (kappa + p.l * t) = some (some a) ∧ ∀ u < t, f (kappa + p.l * u) = some none := by
  induction n generalizing kappa with
  | zero => simp [attempts]
  | succ n ih =>
    have st (t : ℕ) : kappa + p.l * (t + 1) = kappa + p.l + p.l * t := by ring
    rw [attempts, Nat.exists_lt_succ_left]
    simp only [Nat.forall_lt_succ_left, st, Nat.mul_zero, Nat.add_zero, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]
    rcases f kappa with _ | _ | a' <;> simp [ih]

/-! ## A larger bound keeps a result -/
theorem vstep_done (h : Bits) (l : List (Fin 256)) (s : R × ℕ) (e : s.2 = 256) : l.foldl (vstep p h) s = s := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, vstep, if_neg (by omega), ih]
theorem sampleInBall_keeps (rho : Bytes) : Keeps (sampleInBall p X · rho) := fun b b' h a e => by
  have pre : (X.h rho b.ball).drop 8 <+: (X.h rho b'.ball).drop 8 := by
    rw [← h_take (X := X) rho h.1, List.drop_take]; exact List.take_prefix ..
  obtain ⟨t, ht⟩ := pre
  simp only [sampleInBall_fold] at e ⊢
  split_ifs at e with c
  rw [← ht, List.foldl_append, vstep_done _ _ _ c, if_pos c, e]
end Fips204
