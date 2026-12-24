import Aggregate.Inner.Proof.BoolHalf.Defs
open Aggregate.Circuit.Rounds.Zerocheck

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Rounds.Circ.Slot.Each (remap pub)
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

theorem rowB_unit (c : CCirc) (z : ℕ → W) {u : ℕ} (hu : u < c.units.length) (x y : Fin 5) (s : ℕ) :
    rowB c z 1 (32 * u + (x + 5 * y)) s = ((c.units[u].input (lane x y)).eval z).getLsbD s := by
  have h1 : (32 * u + (x + 5 * y)) / 32 = u := by omega
  have h2 : (32 * u + (x + 5 * y)) % 32 = x + 5 * y := by omega
  have h3 : (x : ℕ) + 5 * y < 25 := by omega
  simp only [rowB, exprAt, if_true, h1, h2, List.getElem?_eq_getElem hu, h3, dif_pos]
  rfl

theorem rowB_gen (c : CCirc) (z : ℕ → W) (g : ℕ) {e : ℕ} (he : e < 8) (s : ℕ) :
    rowB c z 0 (8 * g + e) s = if h : g < c.genRows.length then
      (([c.genRows[g].a1, c.genRows[g].b1, c.genRows[g].c1, c.genRows[g].a2, c.genRows[g].b2,
        c.genRows[g].c2].getD e (kc 0)).eval z).getLsbD s else false := by
  have h1 : (8 * g + e) / 8 = g := by omega
  have h2 : (8 * g + e) % 8 = e := by omega
  simp only [rowB, exprAt, zero_ne_one, if_false, h1, h2]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]
  · rw [List.getElem?_eq_none (not_lt.1 h)]; simp

theorem and_bits (a b c : W) : a &&& b = c ↔ ∀ s : Fin 64, c.getLsbD s = (a.getLsbD s && b.getLsbD s) :=
  ⟨fun h s => by rw [← h, BitVec.getLsbD_and], fun h => BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [BitVec.getLsbD_and]; exact (h ⟨i, hi⟩).symm⟩

theorem check_iff (c : CCirc) (sel : Bool) (z : ℕ → W) (h1 : c.tl = 8) (h2 : c.units.length = 10)
    (h3 : c.genRows.length ≤ 1024) (h4 : ∀ u (h : u < c.units.length), c.units[u].t0 = 24 * u ∧
      c.units[u].rc = RC.map fun r => if sel then r else 0) :
    c.check z ↔ ∀ th < 128, ∀ s : Fin 64, (pb c sel z th s).Ok := by
  have hRC : RC.length = 24 := rfl
  have rc : ∀ (r : W) x y s, rcBit (if sel then r else 0) x y s = (sel && rcBit r x y s) := by
    intro r x y s; cases sel <;> simp [rcBit]
  have units : (∀ u ∈ c.units, u.Ok c.tl z) ↔ ∀ t < 240, ∀ x y s, state 8 z t x y s =
      Chi.chi (fun x => Zerocheck.lin (prev c z t) x y s)
        (fun x => sel && rcBit (RC.getD (t % 24) 0) x y s) x := by
    have step : ∀ u (hu : u < c.units.length) r (hr : r < c.units[u].rc.length),
        (state c.tl z (c.units[u].t0 + r) = rnd (c.units[u].prev c.tl z r) c.units[u].rc[r]) ↔
        ∀ x y s, state 8 z (24 * u + r) x y s = Chi.chi (fun x => Zerocheck.lin (prev c z (24 * u + r)) x y s)
          (fun x => sel && rcBit (RC.getD ((24 * u + r) % 24) 0) x y s) x := by
      intro u hu r hr
      obtain ⟨e1, e2⟩ := h4 u hu
      have hr' : r < 24 := by rwa [e2, List.length_map] at hr
      have p : c.units[u].prev c.tl z r = prev c z (24 * u + r) := by
        rw [Call.prev, prev, h1, e1, show (24 * u + r) % 24 = r by omega]
        split_ifs with h0
        · funext x y s
          rw [show (24 * u + r) / 24 = u by omega, rowB_unit c z hu]; rfl
        · rfl
      have q : c.units[u].rc[r] = if sel then RC.getD ((24 * u + r) % 24) 0 else 0 := by
        rw [show (24 * u + r) % 24 = r by omega, List.getD_eq_getElem _ _ (hRC ▸ hr')]
        simp only [e2, List.getElem_map]
      rw [p, q, h1, e1]
      simp only [funext_iff, rnd, iota, chiStep, Chi.chi, rc]
    constructor
    · intro h t ht
      have hu : t / 24 < c.units.length := by omega
      have hr : t % 24 < c.units[t / 24].rc.length := by
        rw [(h4 _ hu).2, List.length_map, hRC]; omega
      have := (step _ hu _ hr).1 (h _ (List.getElem_mem hu) _ hr)
      rwa [show 24 * (t / 24) + t % 24 = t by omega] at this
    · intro h u hu r hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      have hr' : r < 24 := by rwa [(h4 k hk).2, List.length_map] at hr
      exact (step k hk r hr).2 (h _ (by omega))
  have gens : (∀ g ∈ c.genRows, g.Ok z) ↔ ∀ g < 1024, ∀ s : Fin 64,
      rowB c z 0 (8 * g + 2) s = (rowB c z 0 (8 * g + 0) s && rowB c z 0 (8 * g + 1) s) ∧
      rowB c z 0 (8 * g + 5) s = (rowB c z 0 (8 * g + 3) s && rowB c z 0 (8 * g + 4) s) := by
    have r := fun g e (he : e < 8) s => rowB_gen c z g he s
    simp only [r _ 0 (by norm_num), r _ 1 (by norm_num), r _ 2 (by norm_num), r _ 3 (by norm_num),
      r _ 4 (by norm_num), r _ 5 (by norm_num)]
    constructor
    · intro h g _ s
      by_cases hg : g < c.genRows.length
      · obtain ⟨a, b⟩ := h _ (List.getElem_mem hg)
        simp only [dif_pos hg]
        exact ⟨(and_bits _ _ _).1 a s, (and_bits _ _ _).1 b s⟩
      · simp [dif_neg hg]
    · intro h g hg
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
      have := h k (by omega)
      simp only [dif_pos hk] at this
      exact ⟨(and_bits _ _ _).2 fun s => (this s).1, (and_bits _ _ _).2 fun s => (this s).2⟩
  rw [CCirc.check, units, gens]
  constructor
  · rintro ⟨hu, hg⟩ th _ s
    refine ⟨fun b y x => ?_, fun b g => ?_⟩
    · by_cases ht : 2 * th + b < 240
      · have := hu _ ht x y s
        simpa only [pb, Chi.chi, ht, decide_true, Bool.true_and] using this
      · simp [pb, Chi.chi, ht]
    · by_cases ht : 2 * th + b < 64
      · have := hg (16 * (2 * th + b) + g) (by omega) s
        simpa only [pb, ht, decide_true, Bool.true_and] using this
      · simp [pb, ht]
  · refine fun h => ⟨fun t ht x y s => ?_, fun g hg s => ?_⟩
    · have := (h (t / 2) (by omega) s).1 ⟨t % 2, Nat.mod_lt _ two_pos⟩ y x
      simpa only [pb, Chi.chi, show 2 * (t / 2) + t % 2 = t by omega, ht, decide_true,
        Bool.true_and] using this
    · have := (h (g / 16 / 2) (by omega) s).2 ⟨g / 16 % 2, Nat.mod_lt _ two_pos⟩
        ⟨g % 16, Nat.mod_lt _ (by norm_num)⟩
      simpa only [pb, show 2 * (g / 16 / 2) + g / 16 % 2 = g / 16 by omega,
        show g / 16 < 64 by omega, show 16 * (g / 16) + g % 16 = g by omega, decide_true,
        Bool.true_and] using this

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E)

theorem fac_eq (A : E) (c : CCirc) (sel : Bool) (z : ℕ → W) (k : Fin 5) (th : ℕ) (b : Fin 2)
    (u : Chi.RowIdx) (s : Fin 64) :
    fac A c sel z k (2 * th + b) (Chi.rowY u) s = Chi.rowP A (pb c sel z th s) b u k := by
  have h1 : (2 * th + b) / 2 = th := by omega
  have h2 : (⟨(2 * th + b) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = b := Fin.ext (by simp only; omega)
  rcases u with y | g
  · simp only [fac, dif_pos s.2, h1, h2, Chi.rowY, dif_pos y.2]
  · have n5 : ¬ (16 + (g : ℕ) < 5) := by omega
    have y16 : 16 ≤ 16 + (g : ℕ) ∧ 16 + (g : ℕ) < 32 := by omega
    simp only [fac, dif_pos s.2, h1, h2, Chi.rowY, dif_neg n5, dif_pos y16, Nat.add_sub_cancel_left]

theorem f8_emb {v : ℕ} (hv : v < 256) : B.f8 v = Chi.emb (algebraMap K E B.A) (UInt8.ofNat v) := by
  rw [Bool8.f8, Chi.emb, ← Fin.sum_univ_eq_sum_range (fun i => if v.testBit i then _ else 0) 8]
  refine sum_congr rfl fun i _ => ?_
  rw [show (UInt8.ofNat v).toNat = v by simp; omega]
  cases v.testBit i <;> simp

theorem map_emb (b : UInt8) : algebraMap K E (Chi.emb B.A b) = Chi.emb (algebraMap K E B.A) b := by
  simp only [Chi.emb, map_sum, map_mul, map_pow, Chi.map_bit]

theorem zk_eq (u : Chi.RowIdx) : B.zk (Chi.rowY u) = Chi.kappa B.A B.t₁ B.t₂ B.Y (Chi.rowY u) := by
  rcases u with y | g
  · have : (Chi.rowY (.inl y) : ℕ) = y := rfl
    rw [Bool8.zk, Chi.kappa, this]
    have := y.2
    split_ifs with h1 h2
    · rfl
    · rw [f8_emb B (by norm_num), f8_emb B (by norm_num), map_add, map_mul, map_emb, map_emb]; rfl
    all_goals omega
  · have e : (Chi.rowY (.inr g) : ℕ) = 16 + g := rfl
    have hg := g.2
    have hb : ∀ m < 4, UInt8.ofNat (4 ^ m) = (1 : UInt8) <<< UInt8.ofNat (2 * m) := by decide
    have hm : (16 + (g : ℕ)) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [Bool8.zk, Chi.kappa, e, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega), map_mul, map_emb, ← hb _ hm,
      f8_emb B (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega : _ ≤ 3)) (by norm_num)),
      mul_assoc]
    rfl

theorem sum_rows (F : ℕ → E) (h : ∀ y, 5 ≤ y → y < 16 → F y = 0) :
    ∑ y ∈ range 32, F y = ∑ u : Chi.RowIdx, F (Chi.rowY u) := by
  have a := sum_range_add F 16 16
  have b := sum_range_add F 5 11
  rw [sum_eq_zero (s := range 11) fun y hy => h _ (by omega) (by simp at hy; omega), add_zero] at b
  rw [Fintype.sum_sum_type]
  refine a.trans (congrArg₂ (· + ·) (b.trans (Fin.sum_univ_eq_sum_range F 5).symm) ?_)
  exact (Fin.sum_univ_eq_sum_range (fun x => F (16 + x)) 16).symm

theorem inner_eq [CharP E 2] (i : ℕ) (z : ℕ → W) (th : ℕ) (s : Fin 64) : inner B i z th s =
    Chi.pairValue B.A B.t₁ B.t₂ B.t₃ B.Y (pb (B.inSlot i) (decide (i < B.s)) z th s) := by
  rw [inner, Chi.pairValue, ← Fin.sum_univ_eq_sum_range (fun l => eqv 1 (fun _ => B.r0) l * _) 2]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_rows _ fun y h1 h2 => by
    simp only [facAt, fac, dif_pos s.2, dif_neg (show ¬ y < 5 by omega),
      dif_neg (show ¬ (16 ≤ y ∧ y < 32) by omega), mul_zero, add_zero], mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have e0 : eqv 1 (fun _ => B.r0) b = Chi.eq0 B.t₃ b := by
    have : B.r0 = Chi.rt0 B.t₃ := by rw [Bool8.r0, Chi.rt0, div_eq_mul_inv, add_comm]
    fin_cases b <;> simp [eqv, Chi.eq0, this]
  simp only [facAt, fac_eq, zk_eq, e0, Chi.rowVal, mul_assoc]

theorem bool_inner : InnerStmt := by
  intro K E _ _ _ _ _ β B hB
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  have : IsScalarTower (ZMod 2) K E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : CharP K 2 := (algebraMap K E).charP (algebraMap K E).injective 2
  have hc : Chi.Consts B.A B.t₁ B.t₂ B.t₃ B.Y := ⟨hB.1, hB.2.1, hB.2.2.1⟩
  obtain ⟨f1, f2, f3, f4⟩ := hB.2.2.2.2
  refine ⟨fun x hx y hy e => ?_, fun i z => ?_⟩
  · rw [f8_emb B hx, f8_emb B hy] at e
    have := congrArg UInt8.toNat (Chi.emb_injective (Chi.IsAesRoot.map hc.aes) e)
    have hx : x < 256 := hx
    have hy : y < 256 := hy
    simp at this
    omega
  · rw [check_iff (B.inSlot i) (decide (i < B.s)) z f1
      (by rw [Bool8.inSlot, remap, List.length_mapIdx, f2])
      (by rw [Bool8.inSlot, remap, List.length_mapIdx]; omega) fun u h => by
        have h' : u < B.c.units.length := by simpa [Bool8.inSlot, remap] using h
        simp only [Bool8.inSlot, remap, List.getElem_mapIdx, (f4 u h').1, (f4 u h').2,
          decide_eq_true_eq, and_self]]
    refine forall₂_congr fun th _ => ⟨fun h s hs => ?_, fun h s => ?_⟩
    · exact (inner_eq B i z th ⟨s, hs⟩).trans ((Chi.pairValue_eq_zero_iff hc _).2 (h _))
    · exact (Chi.pairValue_eq_zero_iff hc _).1 ((inner_eq B i z th s).symm.trans (h s s.2))

end Aggregate.Iop.Inner.BoolProof
