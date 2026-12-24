import MoulinMajority.Counted.Proof.Programs.ByteWord
import MoulinMajority.Counted.Proof.Programs.SimDith
open Cost Moulin.Sampler MoulinMajority.Counted.Programs.Simulator
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
set_option exponentiation.threshold 1100
open MoulinMajority.Counted.Programs.Simulator (levels levelDraw slight chain)
variable {E : Library} {v w : Val} {c c' d : Code} {a b i j k m m' n x y N W : ℕ}
attribute [local irreducible] dig blk window bytesAt

theorem gauss_eq (s : Stream) (i : ℕ) : gaussAt s i = levelDraw levels (lo (window s (up i 4)) 128) := by
  have (y : ℕ) : #{k ∈ Icc 1 155 | y < Moulin.Sampler.c 13.2 155 16 k} = #{i | y < levels i} :=
    (card_bij (fun (i : Fin 155) _ => i.val + 1) (fun i h => mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, (mem_filter.1 h).2⟩)
      (fun _ _ _ _ e => Fin.ext (by omega)) fun k h => by
        simp only [mem_filter, mem_Icc] at h
        exact ⟨⟨k - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, by
          change y < Moulin.Sampler.c 13.2 155 16 (k - 1 + 1); rw [Nat.sub_add_cancel h.1.1]; exact h.2⟩, Nat.sub_add_cancel h.1.1⟩).symm
  have key (x : ℕ) : (if x % 2 = 1 then -1 else 1) * (#{k ∈ Icc 1 155 | x / 2 < Moulin.Sampler.c 13.2 155 16 k} : ℤ) = levelDraw levels x := by
    rw [this, levelDraw]; generalize #{k | x / 2 < levels k} = y; split_ifs <;> simp
  have e : lo (window s (up i 4)) 128 = integer (s.read (16 * i) 16) := by
    rw [show up i 4 = 16 * i by simp [up, mul_comm]]; exact (lo_window (n := 16) s _ (by decide)).trans (by rw [bytesAt])
  rw [e]; unfold gaussAt; exact key _
theorem gauss_made : Made 22600 fun g => ∀ E a (s : Stream) (i : ℕ) u w, stream s u → sized a i w →
    Ev E (pair u w) (gaussAt s i) slight g (20 * a + 182000) := by
  apply Exists.intro; refine ⟨fun E a s i u w h h' => ?_, ?_⟩
  · have : Has stream s u := ⟨h⟩; have : Has (sized a) i w := ⟨h'⟩
    have X : Ev E (pair u w) (lo (window s (up i 4)) 128) (sized (128 + 1)) _ _ := inferInstance
    rw [gauss_eq]
    refine ((levels_made.spec E _).via X fun _ _ p p' => levelDraw_made.spec E _ _ _ _ p p').le ?_
    simp only [wds, show wd 4 = 4 by decide +kernel]; omega
  · exact Sized.out.trans (by decide +kernel)
instance {s : Stream} [h : Ev E v s stream c m] [h' : Ev E v j (sized a) c' m'] :
    Ev E v (gaussAt s j) (sized 12) (.comp gauss_made.code (.pair c c')) (m + m' + 1 + (20 * a + 182000) + 1) :=
  (h.via h' fun u w g g' => gauss_made.spec E a s j u w g g').as fun _ g => g.1
theorem gauss_le (s : Stream) (i : ℕ) : (gaussAt s i).natAbs ≤ 155 := by
  have key (T : Fin 155 → ℕ) (x : ℕ) : (levelDraw T x).natAbs ≤ 155 := by
    have : #{i | x / 2 < T i} ≤ 155 := (card_filter_le ..).trans (by simp)
    unfold levelDraw; split_ifs <;> simpa
  rw [gauss_eq]; exact key _ _
attribute [local irreducible] gaussAt
def chainAt (s : Stream) (ws : List ℕ) (j : ℕ) : ℤ := ∑ k ∈ range ws.length, (ws.getD k 0 : ℤ) * gaussAt s (j * ws.length + k)
theorem drawGa_eq (s : ℕ → Stream) (d : ℕ × ℕ) (i : ℕ) : drawGa s d i = chainAt (s (lo i 2)) (weights d.1 d.2) (hi i 2) := by
  have key (ws : List ℕ) (f : ℕ → ℤ) : (ws.zipIdx.map fun x => (x.1 : ℤ) * f x.2).sum = ∑ k ∈ range ws.length, (ws.getD k 0 : ℤ) * f k := by
    have e : ws.zipIdx = (List.range ws.length).map fun k => (ws.getD k 0, k) :=
      List.ext_getElem (by simp) fun k h _ => by simp at h; simp [h]
    rw [e, List.map_map]; rfl
  rw [show lo i 2 = i % 4 from rfl, show hi i 2 = i / 4 from rfl]
  unfold drawGa chainAt; exact key _ fun k => gaussAt (s (i % 4)) (i / 4 * (weights d.1 d.2).length + k)
theorem chainAt_made : Made 23200 fun g => ∀ E (z : Held (_root_.Cost.both stream (_root_.Cost.both chain (sized 12)))),
    Ev E z.w (chainAt z.a.1 z.a.2.1 z.a.2.2) (sized 70) g 4000000 := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have b : (chainAt z.a.1 z.a.2.1 z.a.2.2).natAbs ≤ 21 * (heavy * 155) := by
      refine (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ (heavy * 155) fun k hk => ?_).trans ?_)
      · rw [Int.natAbs_mul, Int.natAbs_natCast, List.getD_eq_getElem _ _ (mem_range.1 hk)]
        obtain ⟨_, p⟩ := held_of_many z.ok.2.1 _ (List.getElem_mem (mem_range.1 hk))
        exact Nat.mul_le_mul p.2 (gauss_le ..)
      · rw [card_range]; exact Nat.mul_le_mul_right _ z.ok.2.1.1
    have : (chainAt z.a.1 z.a.2.1 z.a.2.2).natAbs.size ≤ 66 := Nat.size_le.2 (by unfold heavy at b; omega)
    have L : Up E z.w z.a.2.1.length 21 _ _ := ⟨inferInstance⟩
    have T : ∀ k : Held (upto 21), Ev E (pair z.w k.w) ((z.a.2.1.getD k.a 0 : ℤ) * gaussAt z.a.1 (z.a.2.2 * z.a.2.1.length + k.a)) (sized _) _ _ :=
      fun k => by
        have A : Ev E (pair z.w k.w) (z.a.2.1.getD k.a 0) (upto _) _ _ := inferInstance
        have A' : Ev E (pair z.w k.w) (z.a.2.1.getD k.a 0) (sized _) _ _ := A.as fun _ => upto_sized
        have B : Ev E (pair z.w k.w) (z.a.2.2 * z.a.2.1.length + k.a) (sized _) _ _ := inferInstance
        infer_instance
    have S := evSumInt (f' := fun k : Fin z.a.2.1.length => (z.a.2.1.getD k 0 : ℤ) * gaussAt z.a.1 (z.a.2.2 * z.a.2.1.length + k)) (hn := L)
      (h := onFin (f := fun k => (z.a.2.1.getD k 0 : ℤ) * gaussAt z.a.1 (z.a.2.2 * z.a.2.1.length + k)) L.ev.most fun i _ => T i)
    rw [← sum_range (fun k => (z.a.2.1.getD k 0 : ℤ) * gaussAt z.a.1 (z.a.2.2 * z.a.2.1.length + k)), ← chainAt] at S
    exact (S.tight ((size_int _).2.1.trans (by omega))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_nth {s : Fin n → Stream} (h : Ev E v s (table stream) c m) (h' : Ev E v k (sized b) c' m') (e : k < n) :
    Ev E v (nth s k) stream (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ p p' =>
  ⟨by rw [nth, dif_pos e, p'.1]; exact p ⟨k, e⟩, Nat.mul_le_mul_left 2 p'.2⟩
theorem hi_bits (h : i < 2 ^ 12) : (code (hi i 2)).size ≤ 12 := size_lt.2 (by unfold hi; omega)
def chainPair (z : (List ℕ × List ℕ) × (Fin 8 → Stream)) : Pair :=
  (fun i => chainAt (nth z.2 (lo i 2)) z.1.1 (hi i 2), fun i => chainAt (nth z.2 (4 + lo i 2)) z.1.2 (hi i 2))
theorem wideOf_made : Made (2 ^ 16) fun g => ∀ E (s : Fin 4 → Stream) w, table stream s w → Ev E w (wideOf s) vals g (2 ^ 33) := by
  have k := many_heavy (ws := weights 13 0) (by decide +kernel)
  have l : (weights 13 0).length = 13 := by decide +kernel
  have : Sized (quote (code (weights 13 0))) 800 := ⟨(size_quote _).trans_le (by omega)⟩
  apply Exists.intro; refine ⟨fun E s w h => ?_, ?_⟩
  · have : Has (table stream) s w := ⟨h⟩
    have far : ∀ i, 1301 ≤ i → wideOf s i = 0 := fun i e => if_neg (by omega)
    have A := ev_table_fits (E := E) (v := w) (n := 1301) (r := Simulator.cell) (f := wideOf s) evFixedUpto (fun i e =>
        have := ev_nth (E := E) (v := pair w i.w) (s := s) (k := lo i.a 2) inferInstance inferInstance (lo_lt ..)
        have := (inferInstance : Ev E (pair w i.w) (hi i.a 2) _ _ _).tight (hi_bits (e.trans (by decide)))
        have : Ev E (pair w i.w) (weights 13 0) chain _ 800 := ⟨_, _, run_quote .., k.1.le (by omega), by omega⟩
        (((inferInstance : Ev E _ (nth s (lo i.a 2), weights 13 0, hi i.a 2) _ _ _).once (f := fun z => chainAt z.1 z.2.1 z.2.2) (chainAt_made.spec E)).comp
          fun _ p => cast_made.spec E _ _ p).as fun _ p => by rw [wideOf, if_pos e, drawGa_eq]; exact p)
      fun i e => by rw [far i e]; exact ⟨⟨⟨rfl, by decide⟩, rfl, by decide⟩, by decide⟩
    exact A.mono (fun _ p => ⟨⟨fun i => (p.1 i).1, p.2.trans (by decide)⟩, fun i e => far i (le_trans (by decide) e)⟩) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Byte
