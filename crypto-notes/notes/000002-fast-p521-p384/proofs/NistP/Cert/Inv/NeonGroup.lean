import NistP.Cert.Inv.NeonSteps
/-! # A group of steps of the inversion in NEON lanes -/
namespace NistP.Cert.Inv.Neon
open Isa NistP.Inversion

theorem parity {G : W} {j : Nat} {g : Int} (hj : j < 64) (h : G.toNat / 2 ^ j % 2 = 1 ↔ g % 2 = 1) : bitW G j = W.ofBool (decide (g % 2 = 1)) := by
  rw [bitW_eq _ hj]; exact congrArg _ (decide_eq_decide.2 h)

theorem step_mid {k : Nat} {s : State} {w : List W} (h : Rep k 0 w s) (ho : s.f % 2 = 1) (hy : |s.y| < 2 ^ 62) (hg : |s.g| < 2 ^ 61) :
    Rep (k + 1) 0 (stepW (k % 6) 1 (w.getD 0 0) (w.getD 1 0) (w.getD 2 0) (w.getD 3 0)) (Inversion.step (periodThree k) s) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [abs_lt] at hg
  rw [h0, h1, h2]
  simp only [stepW, show k % 6 % 2 = k % 2 by omega, show k % 6 % 3 = k % 3 by omega, Nat.reduceEqDiff, reduceIte]
  have e : asrW (word ((if k % 2 = 1 then 2 else 4) * s.g)) (if k % 2 = 1 then 1 else 2) = word (s.g + 0) := by
    split <;> rw [asrW_word (by omega) (by omega) (by omega)] <;> congr 1 <;> omega
  rw [e, parity (g := s.g) (by split <;> omega) (by have := word_toNat (2 * s.g); have := word_toNat (4 * s.g); split <;> omega)]
  refine select ho hy rfl rfl rfl ?_ ?_ h3
  · simp only [upW_one, word_add, word_sub, ← apply_ite word]; congr 1; split_ifs <;> ring
  · simp only [← apply_ite word]; congr 1; split_ifs <;> ring

theorem step_first {y f g : Int} {x : W} (ho : f % 2 = 1) (hy : |y| < 2 ^ 62) (hx : (x.toNat / 4 % 2 ^ 30 : Nat) = g) :
    Rep 1 0 (stepW 0 0 (word f) x (word (-y)) 0) (Inversion.step (periodThree 0) ⟨y, f, g + 2 ^ 61⟩) := by
  have e : c2 x 2 30 0x80000000 0 32 = word (g + 2 ^ 61 + 0) := by
    have := word_toNat (g + 2 ^ 61 + 0)
    apply BitVec.eq_of_toNat_eq
    rw [c2_toNat _ _ _ _ (by omega), show (0x80000000 : W).toNat = 2 ^ 31 from rfl]; omega
  simp only [stepW, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
  rw [e, parity (g := g + 2 ^ 61) (j := 2) (by omega) (by omega)]
  exact select (k := 0) (s := ⟨y, f, g + 2 ^ 61⟩) (c := 1) (b := 0) ho hy rfl rfl (by simp) (by simp [word_sub]) (by simp) (by simp)

theorem step_last {s : State} {w : List W} (h : Rep 29 0 w s) (ho : s.f % 2 = 1) (hy : |s.y| < 2 ^ 62) (hg : |s.g| < 2 ^ 61) :
    Rep 30 (2 ^ 30) (stepW 5 2 (w.getD 0 0) (w.getD 1 0) (w.getD 2 0) (w.getD 3 0)) (Inversion.step (periodThree 29) s) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [abs_lt] at hg
  rw [h0, h1, h2]
  simp only [stepW, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
  rw [parity (g := s.g) (by omega) (by have := word_toNat (2 * s.g); omega)]
  refine select (k := 29) (c := 2) ho hy rfl ?_ ?_ ?_ rfl h3
  · rw [show (word (2 * s.g)).sshiftRight 1 = _ from sar_one (by omega) (by omega), show (0x40000000 : W) = word (2 ^ 30) from rfl, word_add]
    congr 1; omega
  · rw [show (0x40000000 : W) = word (2 ^ 30) from rfl, word_add, add_zero]
  · simp only [upW_one, word_add, Nat.reduceMod, reduceIte]; congr 1; ring

def pad (k : Nat) (x : List W) : List W := (List.range k).map (x.getD · 0)

theorem pad_getD {k j : Nat} (x : List W) (h : j < k) : (pad k x).getD j 0 = x.getD j 0 := by
  simp [pad, List.getD_eq_getElem?_getD, h]

theorem app_sat {C : Calls} {σ : Nat → W} {i f k : Nat} {a : List Atom} (h : (Stmt.app f a k).Sat C σ i) :
    (nodes i k).map (·.eval σ) = pad k (C.fn f (a.map (·.eval σ))) := by
  simp only [nodes, pad, List.map_map]
  exact List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

theorem chained_sat {C : Calls} {σ : Nat → W} {k : Nat} (P : Nat → List W → Prop) {rest : List Stmt} :
    ∀ (ids : List Nat) (id i j : Nat) (cur : List Atom), Sat C σ i (chained k (id :: ids) i cur ++ rest) →
      (∀ t d w, (id :: ids)[t]? = some d → P (j + t) w → P (j + t + 1) (pad k (C.fn d w))) → P j (cur.map (·.eval σ)) →
      P (j + ids.length + 1) ((nodes (i + k * ids.length) k).map (·.eval σ)) ∧ Sat C σ (i + k * ids.length + k) rest
  | [], id, i, j, cur, h, hs, h0 => ⟨by rw [List.length_nil, Nat.mul_zero, Nat.add_zero i, app_sat h.1]; exact hs 0 id _ rfl h0, h.2⟩
  | d :: r, id, i, j, cur, h, hs, h0 => by
    have := chained_sat P r d (i + k) (j + 1) (nodes i k) h.2
      (fun t e w ht hw => by have := hs (t + 1) e w ht (by rwa [show j + (t + 1) = j + 1 + t by omega]); rwa [show j + (t + 1) = j + 1 + t by omega] at this)
      (by rw [app_sat h.1]; exact hs 0 id _ rfl h0)
    rwa [show j + 1 + r.length = j + (r.length + 1) by omega, show i + k + k * r.length = i + k * (r.length + 1) by ring] at this

theorem Rep.pad {k a w s} (h : Rep k a w s) : Rep k a (pad 4 w) s := by
  simpa only [Rep, pad_getD _ (show 0 < 4 by omega), pad_getD _ (show 1 < 4 by omega), pad_getD _ (show 2 < 4 by omega),
    pad_getD _ (show 3 < 4 by omega)] using h

theorem marked_size {s : State} (ho : s.f % 2 = 1) {t : Nat} (h0 : 0 < t) (h : t ≤ 30) :
    |(run periodThree ⟨s.y, s.f % 2 ^ 30, s.g % 2 ^ 30 + 2 ^ 61⟩ t).g| < 2 ^ 61 := by
  have e := (run_add_high periodThree (s.low 30) (s.low_odd ho (by omega)) t (61 - t) 0 1).1
  rw [show t + (61 - t) = 61 by omega] at e
  simp only [State.low, zero_mul, add_zero, one_mul, mul_zero, mul_one, zero_add] at e
  rw [e]
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have a := (mat_abs_qr_lt periodThree (s.low 30) u).2
  have b := (run_low_abs_lt periodThree s ho (show 0 < 30 by omega) (u + 1)).2
  simp only [State.low] at a b
  have c : (2 : Int) ^ 31 ≤ 2 ^ (61 - (u + 1)) := pow_le_pow_right₀ (by omega) (by omega)
  have d : (2 : Int) ^ (61 - (u + 1)) * 2 ^ (u + 1) = 2 ^ 61 := by rw [← pow_add]; congr 1; omega
  generalize (2 : Int) ^ (61 - (u + 1)) = A at *
  rw [abs_lt] at *
  constructor <;> nlinarith

/-- `C` gives the functions that do not depend on the modulus their meaning. -/
def Fixed (C : Calls) : Prop := ∀ i f, [step 0 1, step 1 1, step 2 1, step 3 1, step 4 1, step 5 1, step 0 0, step 5 2, group, ratio, correction,
  joint, column, middle, matrix, short][i]? = some f → ∀ x, C.fn i x = f.eval C x

theorem group_ids : ∀ t < 30, groupIds[t]? = some (if t = 0 then 6 else if t = 29 then 7 else t % 6) := by decide

/-- A group of thirty steps: the low words after it, with one column of its matrix above them. -/
theorem group_spec {C : Calls} (I : Fixed C) {s : State} {x : W} (ho : s.f % 2 = 1) (hy : |s.y| < 2 ^ 40)
    (hx : (x.toNat / 4 % 2 ^ 30 : Nat) = s.g % 2 ^ 30) :
    let o := C.fn 8 [word (s.f % 2 ^ 30), x, word (-s.y)]
    let l := run periodThree (s.low 30) 30
    let T := mat periodThree (s.low 30) 30
    o.getD 0 0 = word (l.f + 2 ^ 31 * T.v + 2 ^ 30) ∧ o.getD 1 0 = word (4 * (l.g + 2 ^ 31 * T.r)) ∧ o.getD 2 0 = word (-l.y) := by
  intro o l T
  have lo := s.low_odd ho (show 0 < 30 by omega)
  let m : State := ⟨s.y, s.f % 2 ^ 30, s.g % 2 ^ 30 + 2 ^ 61⟩
  have sat := group.nodes_sat C [word (s.f % 2 ^ 30), x, word (-s.y)] (by decide +kernel)
  have e : o = group.outs.map (·.eval (group.nodes C.fn [word (s.f % 2 ^ 30), x, word (-s.y)])) := I 8 _ rfl _
  have i0 := group.nodes_in C [word (s.f % 2 ^ 30), x, word (-s.y)]
  generalize group.nodes C.fn _ = σ at sat e i0
  have := (chained_sat (C := C) (σ := σ) (k := 4) (rest := [])
    (fun t w => if t = 0 then w = [word (s.f % 2 ^ 30), x, word (-s.y), 0] else Rep t (if t = 30 then 2 ^ 30 else 0) w (run periodThree m t))
    groupIds.tail 6 3 0 [.n 0, .n 1, .n 2, .c 0] (by rw [List.append_nil]; exact sat) (fun t d w ht hw => ?_)
    (by simp [Atom.eval, i0 0 (by decide), i0 1 (by decide), i0 2 (by decide)])).1
  · have r := run_packed periodThree (s.low 30) lo 30 (2 ^ 31)
    simp only [show 0 + groupIds.tail.length + 1 = 30 from rfl, show 3 + 4 * groupIds.tail.length = 119 from rfl, Nat.reduceEqDiff, reduceIte] at this
    rw [show run periodThree m 30 = _ from r] at this
    obtain ⟨h0, h1, h2, -⟩ := this
    rw [e]
    exact ⟨h0, h1, h2⟩
  · have lt : t < 30 := by
      by_contra c
      rw [List.getElem?_eq_none (show (6 :: groupIds.tail).length ≤ t by rw [show (6 :: groupIds.tail).length = 30 from rfl]; omega)] at ht
      cases ht
    rw [show (6 :: groupIds.tail) = groupIds from rfl, group_ids t lt] at ht
    cases ht
    simp only [Nat.zero_add, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at hw ⊢
    have yt : |(run periodThree m t).y| < 2 ^ 62 := by
      have := run_y_abs_le periodThree m t
      have : (t : Int) < 30 := by exact_mod_cast lt
      simp only [m] at *; omega
    have ot := run_odd periodThree m lo t
    refine Rep.pad ?_
    by_cases h0 : t = 0
    · subst h0
      simp only [ite_true] at hw ⊢
      rw [hw, I 6 _ rfl, step_eval C _ (by omega)]
      exact step_first lo (by omega) hx
    · rw [if_neg h0] at hw
      have gt := marked_size ho (Nat.pos_of_ne_zero h0) lt.le
      by_cases h9 : t = 29
      · subst h9
        simp only [Nat.reduceEqDiff, reduceIte] at hw ⊢
        rw [I 7 _ rfl, step_eval C _ (by omega)]
        exact step_last hw ot yt gt
      · rw [if_neg (show t ≠ 30 by omega)] at hw
        rw [if_neg h0, if_neg h9, if_neg (show t + 1 ≠ 30 by omega)]
        have : C.fn (t % 6) w = (step (t % 6) 1).eval C w := by
          have : t % 6 < 6 := by omega
          generalize t % 6 = j at this
          interval_cases j <;> exact I _ _ rfl _
        rw [this, step_eval C _ (by omega)]
        exact step_mid hw ot yt gt

end NistP.Cert.Inv.Neon
