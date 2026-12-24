import Aggregate.Circuit.Statement.Fidelity.Placement
open Aggregate.Iop.Keccak

open Finset

namespace Aggregate.Iop.Placement

variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4]
  [Algebra K E4]

theorem sum_at (ly : Layout) (p : Placement) (f : ℕ → E4) (M : ℕ) (l : Lc E4)
    (h : ∀ t ∈ l, addr ly p t.1 < M) :
    ∑ y ∈ range M, at' ly p l y * f y = (l.map fun t => t.2 * f (addr ly p t.1)).sum := by
  induction l with
  | nil => simp [at']
  | cons t l ih =>
    have ht := h t (by simp)
    have hl := ih fun u hu => h u (by simp [hu])
    have step : ∀ y, at' ly p (t :: l) y = (if addr ly p t.1 = y then t.2 else 0) + at' ly p l y := by
      intro y
      unfold at'
      by_cases e : addr ly p t.1 = y <;> simp [e]
    simp only [step, add_mul, sum_add_distrib, hl, List.map_cons, List.sum_cons, ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_range.2 ht)]

theorem mw_eq (S : Sys K E E4) (p : Placement) (W : ℕ → K) (j : Fin 4) (x : ℕ) (l : Lc E4)
    (h : ∀ t ∈ l, addr S.ly p t.1 < 2 ^ S.ly.mu) (e : ∀ y, S.Ms S.ty j x y = at' S.ly p l y) :
    S.MW W j x = eval (asg S p W) l := by
  unfold Sys.MW eval asg
  simp only [e]
  exact sum_at S.ly p (fun y => algebraMap K E4 (W (S.ly.phys y))) _ l h

theorem kind_var (k x : ℕ) (h : x < 2 ^ 60) : kindOf (var k x) = k ∧ lowOf (var k x) = x := by
  unfold kindOf lowOf var
  omega

theorem addr_unit (ly : Layout) (p : Placement) (u c : ℕ) (hu : u < 2 ^ 54) (hc : c < 64) :
    addr ly p (var kUnit (64 * u + c)) = c + 64 * p.unit u := by
  obtain ⟨a, b⟩ := kind_var kUnit (64 * u + c) (by omega)
  have e1 : (64 * u + c) / 64 = u := by omega
  have e2 : (64 * u + c) % 64 = c := by omega
  simp only [addr, a, b, e1, e2]
  simp [kUnit, kWire, add_comm]

theorem addr_and (ly : Layout) (p : Placement) (s k : ℕ) (hs : s < 2 ^ 58) (hk : k < 4) :
    addr ly p (var kAnd (4 * s + k)) = 8 * k + p.and s % 8 + 64 * (p.and s / 8) := by
  obtain ⟨a, b⟩ := kind_var kAnd (4 * s + k) (by omega)
  have e1 : (4 * s + k) / 4 = s := by omega
  have e2 : (4 * s + k) % 4 = k := by omega
  simp only [addr, a, b, e1, e2]
  simp [kUnit, kWire, kAnd]
  omega

theorem addr_stmt (ly : Layout) (p : Placement) (i : ℕ) (hi : i < 2 ^ 60) :
    addr ly p (var kStmt i) = ly.top - 2 ^ ly.sl + i := by
  obtain ⟨a, b⟩ := kind_var kStmt i hi
  simp only [addr, a, b]
  simp [kUnit, kWire, kAnd, kStmt]

theorem lane_lt (x y : Fin 5) : lane x y < 25 := by
  unfold lane
  omega

theorem unitRel_congr (β : Module.Basis (Fin 64) (ZMod 2) K) (a : Bool) (f g : ℕ → K)
    (h : ∀ c < 64, f c = g c) (hf : UnitRel β a f) : UnitRel β a g := by
  have k : ∀ x y, f (24 + lane x y) = g (24 + lane x y) := fun x y =>
    h _ (by have := lane_lt x y; omega)
  have k0 : ∀ x y, f (lane x y) = g (lane x y) := fun x y =>
    h _ (by have := lane_lt x y; omega)
  have k1 : ∀ x y, f (lane x y - 1) = g (lane x y - 1) := fun x y =>
    h _ (by have := lane_lt x y; omega)
  have k3 : ∀ x y, f (39 + lane x y) = g (39 + lane x y) := fun x y =>
    h _ (by have := lane_lt x y; omega)
  unfold UnitRel at hf ⊢
  simp only [k, k0, k1, k3, h 22 (by norm_num)] at hf
  refine ⟨hf.1, fun x y => ⟨fun hl => ?_, (hf.2 x y).2⟩⟩
  rw [← h _ (by omega)]
  exact (hf.2 x y).1 hl

theorem pull_back : PullBackStmt := by
  intro K E E4 _ _ _ _ _ _ S R p W ⟨hin, hpl, hgr, hli, hun, ⟨hna, hsl⟩, han⟩ ⟨_, ⟨⟨i1, i2⟩, i3, i4⟩, i5⟩
  have hU : 0 < 2 ^ S.ly.lu := Nat.two_pow_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨a, b, e⟩ := hpl i hi
    have m : ∀ l ∈ [R.plain[i].1, R.plain[i].2.1, R.plain[i].2.2], ∀ t ∈ l,
        addr S.ly p t.1 < 2 ^ S.ly.mu := fun l hl => hin l
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hr, hl⟩)))
    rw [← mw_eq S p W 0 _ _ (m _ (by simp)) fun y => (e y).1,
      ← mw_eq S p W 1 _ _ (m _ (by simp)) fun y => (e y).2.1,
      ← mw_eq S p W 2 _ _ (m _ (by simp)) fun y => (e y).2.2]
    exact i1 _ a b
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨a, e⟩ := hgr i hi
    have m : ∀ r : Fin 16, ∀ l ∈ [(R.groups[i] r).1, (R.groups[i] r).2.1, (R.groups[i] r).2.2],
        ∀ t ∈ l, addr S.ly p t.1 < 2 ^ S.ly.mu := fun r l hl => hin l
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
        ⟨_, hg, List.mem_flatMap.2 ⟨r, List.mem_finRange r, hl⟩⟩)))
    have t := i2 _ a
    rw [Finset.sum_range, Finset.sum_range] at t
    have q0 := fun r : Fin 16 => mw_eq S p W 0 _ _ (m r _ (by simp)) fun y => (e r y).1
    have q1 := fun r : Fin 16 => mw_eq S p W 1 _ _ (m r _ (by simp)) fun y => (e r y).2.1
    have q2 := fun r : Fin 16 => mw_eq S p W 2 _ _ (m r _ (by simp)) fun y => (e r y).2.2
    simpa only [q0, q1, q2] using t
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨a, e⟩ := hli i hi
    rw [← mw_eq S p W 3 _ _ (hin _ (List.mem_append_right _ hl)) e]
    exact i3 _ a
  · intro u hu
    obtain ⟨a, b, c⟩ := hun u hu
    have t := (i5 _ (Nat.mod_lt (p.unit u) hU)).1 _ b
    rw [Nat.mod_add_div] at t
    refine unitRel_congr _ _ (fun c => W (S.ly.phys (c + 64 * p.unit u))) _
      (fun c hc => by simp only [asg, addr_unit _ _ _ _ a hc]) ?_
    unfold UnitRel
    simp only [c]
    exact t
  · intro s hs z
    obtain ⟨a, b⟩ := han s hs
    have t := (i5 _ (Nat.mod_lt (p.and s / 8) hU)).2 _ a b
    rw [Nat.mod_add_div] at t
    have hs' : s < 2 ^ 58 := lt_of_lt_of_le hs hna
    have e0 := addr_and S.ly p s 0 hs' (by norm_num)
    rw [add_zero] at e0
    simp only [asg, e0, addr_and _ _ _ 1 hs' (by norm_num), addr_and _ _ _ 2 hs' (by norm_num)]
    have := t _ (Nat.mod_lt (p.and s) (by norm_num : 0 < 8)) z
    simpa [word] using this
  · intro i hi
    have : i < 2 ^ 60 := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) hsl)
    simp only [asg, addr_stmt _ _ _ this]
    exact i4 i hi

end Aggregate.Iop.Placement
