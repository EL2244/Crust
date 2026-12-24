import Aggregate.Inner.Proof.BoolHalf.Inner
import Aggregate.Unregistered.Proof.Key.ClosePlace
import Aggregate.Unregistered.Proof.Key.CloseShape
import Aggregate.Unregistered.Statement.Inner.BoolDefs
open Aggregate.Circuit.Rounds.Zerocheck Aggregate.Circuit.Unregistered

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Rounds.Circ.Slot.Each (remap)
open Aggregate.Circuit.Unregistered (fullCirc blockCirc sigCirc renU blockWord sigWord)
open Aggregate.Iop.Inner.BoolProof (rowB rowB_unit rowB_gen and_bits f8_emb zk_eq sum_rows)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK

namespace Inner

def mark (u : Call) : ℕ × Bool := (u.t0, decide (u.rc = RC))

theorem block_marks : blockCirc.units.map mark = [0, 24, 48, 72, 96].map fun t => (t, true) := by decide +kernel

theorem sig_marks : sigCirc.units.map mark =
    [0, 24, 48, 72, 96, 128, 152, 176, 200, 224].map fun t => (t, true) := by decide +kernel

theorem marks_ren (s : ℕ) (f : ℕ → ℕ) (U : List Call) :
    (U.map (renU (s + ·) f)).map mark = (U.map mark).map fun p => (s + p.1, p.2) := by
  rw [List.map_map, List.map_map]; rfl

theorem full_marks : fullCirc.units.map mark = (List.range 160).map fun u => (tAt u, true) := by
  rw [Close.full_units, List.map_append, List.map_flatMap, marks_ren, sig_marks]
  simp only [marks_ren, block_marks]
  decide +kernel

theorem full_units_length : fullCirc.units.length = 160 := by
  simpa using congrArg List.length full_marks

theorem full_unit (u : ℕ) (h : u < fullCirc.units.length) :
    fullCirc.units[u].t0 = tAt u ∧ fullCirc.units[u].rc = RC := by
  have e : (fullCirc.units.map mark)[u]'(by simpa using h) = (tAt u, true) := by
    simp only [full_marks, List.getElem_map, List.getElem_range]
  rw [List.getElem_map, mark, Prod.mk.injEq, decide_eq_true_eq] at e
  exact e

theorem full_rows_length : fullCirc.genRows.length = 65536 := by
  rw [Close.full_rows, List.length_append,
    Close.flat_length 2048 _ fun b => Close.filled_length _ _ (by
      rw [List.length_map]; have := Close.block_rows; omega),
    Close.filled_length _ _ (by rw [List.length_map]; have := Close.sig_rows; omega)]

theorem at_mod (u : ℕ) {r : ℕ} (hr : r < 24) :
    (tAt u + r) % 128 = 24 * (u % 5) + r ∧ (tAt u + r) / 128 = u / 5 := by
  have : u % 5 < 5 := Nat.mod_lt _ (by norm_num)
  unfold tAt
  generalize u % 5 = a at this ⊢
  generalize hk : 24 * a + r = k
  have : k < 128 := by omega
  rw [add_assoc, hk]
  omega

theorem at_step {t : ℕ} (ha : t % 128 < 120) : tAt (5 * (t / 128) + t % 128 / 24) + t % 128 % 24 = t := by
  have h1 : t % 128 / 24 < 5 := by omega
  have h2 := Nat.div_add_mod (t % 128) 24
  have h3 := Nat.div_add_mod t 128
  unfold tAt
  generalize t % 128 / 24 = a at h1 h2 ⊢
  rw [show (5 * (t / 128) + a) / 5 = t / 128 by omega, show (5 * (t / 128) + a) % 5 = a by omega]
  omega

theorem check_iff (c : CCirc) (sel : Bool) (z : ℕ → W) (h1 : c.tl = 12) (h2 : c.units.length = 160)
    (h3 : c.genRows.length ≤ 65536) (h4 : ∀ u (h : u < c.units.length), c.units[u].t0 = tAt u ∧
      c.units[u].rc = RC.map fun r => if sel then r else 0) :
    c.check z ↔ ∀ th < 2 ^ 11, ∀ s : Fin 64, (pb c sel z th s).Ok := by
  have hRC : RC.length = 24 := rfl
  have rc : ∀ (r : W) x y s, rcBit (if sel then r else 0) x y s = (sel && rcBit r x y s) := by
    intro r x y s; cases sel <;> simp [rcBit]
  have units : (∀ u ∈ c.units, u.Ok c.tl z) ↔ ∀ t < 4096, t % 128 < 120 → ∀ x y s, state 12 z t x y s =
      Chi.chi (fun x => Zerocheck.lin (prev c z t) x y s)
        (fun x => sel && rcBit (RC.getD (t % 128 % 24) 0) x y s) x := by
    have step : ∀ u (hu : u < c.units.length) r (hr : r < c.units[u].rc.length),
        (state c.tl z (c.units[u].t0 + r) = rnd (c.units[u].prev c.tl z r) c.units[u].rc[r]) ↔
        ∀ x y s, state 12 z (tAt u + r) x y s = Chi.chi (fun x => Zerocheck.lin (prev c z (tAt u + r)) x y s)
          (fun x => sel && rcBit (RC.getD ((tAt u + r) % 128 % 24) 0) x y s) x := by
      intro u hu r hr
      obtain ⟨e1, e2⟩ := h4 u hu
      have hr' : r < 24 := by rwa [e2, List.length_map] at hr
      have m : (tAt u + r) % 128 % 24 = r := by rw [(at_mod u hr').1]; omega
      have p : c.units[u].prev c.tl z r = prev c z (tAt u + r) := by
        rw [Call.prev, prev, h1, e1, m]
        split_ifs with h0
        · funext x y s
          rw [show 5 * ((tAt u + r) / 128) + (tAt u + r) % 128 / 24 = u by
            rw [(at_mod u hr').1, (at_mod u hr').2]; omega, inp,
            rowB_unit c z hu]; rfl
        · rfl
      have q : c.units[u].rc[r] = if sel then RC.getD ((tAt u + r) % 128 % 24) 0 else 0 := by
        rw [m, List.getD_eq_getElem _ _ (hRC ▸ hr')]
        simp only [e2, List.getElem_map]
      rw [p, q, h1, e1]
      simp only [funext_iff, rnd, iota, chiStep, Chi.chi, rc]
    constructor
    · intro h t ht ha
      have hu : 5 * (t / 128) + t % 128 / 24 < c.units.length := by omega
      have hr : t % 128 % 24 < c.units[5 * (t / 128) + t % 128 / 24].rc.length := by
        rw [(h4 _ hu).2, List.length_map, hRC]; omega
      have := (step _ hu _ hr).1 (h _ (List.getElem_mem hu) _ hr)
      rwa [at_step ha] at this
    · intro h u hu r hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      have hr' : r < 24 := by rwa [(h4 k hk).2, List.length_map] at hr
      exact (step k hk r hr).2 (h _ (by have := (at_mod k hr').2; omega) (by rw [(at_mod k hr').1]; omega))
  have gens : (∀ g ∈ c.genRows, g.Ok z) ↔ ∀ g < 65536, ∀ s : Fin 64,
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
  · rintro ⟨hu, hg⟩ th hth s
    refine ⟨fun b y x => ?_, fun b g => ?_⟩
    · by_cases ht : (2 * th + b) % 128 < 120
      · have := hu _ (by omega) ht x y s
        simpa only [pb, Chi.chi, ht, decide_true, Bool.true_and] using this
      · simp [pb, Chi.chi, ht]
    · have := hg (16 * (2 * th + b) + g) (by omega) s
      simpa only [pb] using this
  · refine fun h => ⟨fun t ht ha x y s => ?_, fun g hg s => ?_⟩
    · have := (h (t / 2) (by omega) s).1 ⟨t % 2, Nat.mod_lt _ two_pos⟩ y x
      simpa only [pb, Chi.chi, show 2 * (t / 2) + t % 2 = t by omega, ha, decide_true,
        Bool.true_and] using this
    · have := (h (g / 16 / 2) (by omega) s).2 ⟨g / 16 % 2, Nat.mod_lt _ two_pos⟩
        ⟨g % 16, Nat.mod_lt _ (by norm_num)⟩
      simpa only [pb, show 2 * (g / 16 / 2) + g / 16 % 2 = g / 16 by omega,
        show 16 * (g / 16) + g % 16 = g by omega] using this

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

theorem inner_eq [CharP E 2] (i : ℕ) (z : ℕ → W) (th : ℕ) (s : Fin 64) : inner B i z th s =
    Chi.pairValue B.A B.t₁ B.t₂ B.t₃ B.Y (pb (inSlot B.s i) (decide (i < B.s)) z th s) := by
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

theorem remap_form (c : CCirc) (f : ℕ × ℕ → W → W) (g : W → W) :
    (remap c f g).tl = c.tl ∧ (remap c f g).units.length = c.units.length ∧
      (remap c f g).genRows.length = c.genRows.length ∧
      ∀ u (h : u < (remap c f g).units.length) (h' : u < c.units.length),
        (remap c f g).units[u].t0 = c.units[u].t0 ∧ (remap c f g).units[u].rc = c.units[u].rc.map g :=
  ⟨rfl, by rw [remap, List.length_mapIdx], by rw [remap, List.length_mapIdx], fun u h h' => by
    simp only [remap, List.getElem_mapIdx, and_self]⟩

end Inner

open Aggregate.Iop.Inner.Any.BoolK.Inner Inner in
theorem bool_inner : InnerStmt := by
  intro K E _ _ _ _ _ β B hB
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  have : IsScalarTower (ZMod 2) K E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : CharP K 2 := (algebraMap K E).charP (algebraMap K E).injective 2
  have hc : Chi.Consts B.A B.t₁ B.t₂ B.t₃ B.Y := ⟨hB.1, hB.2.1, hB.2.2.1⟩
  refine ⟨fun x hx y hy e => ?_, fun i z => ?_⟩
  · rw [f8_emb B hx, f8_emb B hy] at e
    have := congrArg UInt8.toNat (Chi.emb_injective (Chi.IsAesRoot.map hc.aes) e)
    have hx : x < 256 := hx
    have hy : y < 256 := hy
    simp at this
    omega
  · obtain ⟨f1, f2, f3, f4⟩ := remap_form fullCirc (fun _ k => if i < B.s then k else 0)
      fun r => if i < B.s then r else 0
    rw [check_iff (inSlot B.s i) (decide (i < B.s)) z (f1.trans Close.full_tl) (f2.trans full_units_length)
      (f3.trans full_rows_length).le fun u h => by
        have h' : u < fullCirc.units.length := f2 ▸ h
        obtain ⟨g1, g2⟩ := f4 u h h'
        obtain ⟨g3, g4⟩ := full_unit u h'
        refine ⟨g1.trans g3, g2.trans ?_⟩
        simp only [g4, decide_eq_true_eq]]
    refine forall₂_congr fun th _ => ⟨fun h s hs => ?_, fun h s => ?_⟩
    · exact (inner_eq B i z th ⟨s, hs⟩).trans ((Chi.pairValue_eq_zero_iff hc _).2 (h _))
    · exact (Chi.pairValue_eq_zero_iff hc _).1 ((inner_eq B i z th s).symm.trans (h s s.2))

end Aggregate.Iop.Inner.Any.BoolK
