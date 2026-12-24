import MoulinProg.SRead
import MoulinProg.SEng
import MoulinProg.SParts
import MoulinProg.SPartsA
/-! The form of the awaited reply. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {U : Setup} {P : SP}
open Pl

namespace Fm
variable {R : Par} {i : Place}
theorem bc {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) : bit p = bit q := bit_congr h
theorem bn {p : Prop} {_ : Decidable p} (h : ¬ p) : 0 = bit p := (bit_neg h).symm
def lenAt (R : Par) (li : Vec) (j : Place) : Nat × Nat := if R.places.idxOf j < rd li 4 then (rd li 5, rd li 6) else (rd li 7, rd li 8)
/-- The entries and tags of the first k places stand in pl. -/
def Part (R : Par) (i : Place) (li : Vec) (G : Prop) (pl₀ pl : Vec) (k : Nat) : Prop :=
  Bnd pl (2 ^ 26) ∧ (∀ n, n < 16 ∨ (528 ≤ n ∧ n < 2064) → rd pl n = rd pl₀ n) ∧ ∀ j : Place,
    (rd pl (16 + 2 * j), rd pl (17 + 2 * j)) = (if j ∈ R.places.take k then lenAt R li j else (0, 0)) ∧
      rd pl (2064 + j) = bit (G ∧ j ∈ R.places.take k ∧ j ≠ i)
theorem Part.step {li pl₀ pl : Vec} {G : Prop} {k x a b c : Nat} (h : Part R i li G pl₀ pl k) (hs : R.places.Pairwise (· < ·))
    (hk : k < R.places.length) (hx : x = (R.places[k]).val) (sz : pl.size = 2320) (bl : Bnd li 257)
    (hab : (a, b) = if k < rd li 4 then (rd li 5, rd li 6) else (rd li 7, rd li 8)) (hc : c = bit (G ∧ x ≠ i.val)) :
    Part R i li G pl₀ (wr (wr (wr pl (16 + 2 * x) a) (17 + 2 * x) b) (2064 + x) c) (k + 1) := by
  have xl : x < 256 := hx ▸ Fin.isLt _
  have ab : a < 257 ∧ b < 257 := by
    split at hab <;> (cases hab; exact ⟨bl _, bl _⟩)
  have cl : c ≤ 1 := hc ▸ bit_le
  refine ⟨((h.1.wr (by omega)).wr (by omega)).wr (by omega), fun n hn => ?_, fun j => ?_⟩
  · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact h.2.1 n hn
  · have jl := j.isLt
    have m : j ∈ R.places.take (k + 1) ↔ j ∈ R.places.take k ∨ j = R.places[k] := by
      rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]
    by_cases e : j = R.places[k]
    · have ex : j.val = x := by rw [hx, e]
      rw [ex, rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_same (by omega), rd_wr_ne (by omega), rd_wr_same (by simp; omega),
        rd_wr_same (by simp; omega), if_pos (m.2 (.inr e)), hab, hc]
      refine ⟨by rw [lenAt, e, (nodup_sorted hs).idxOf_getElem], bit_congr ⟨fun z => ⟨z.1, m.2 (.inr e), fun y => z.2 (by rw [← ex, y])⟩,
        fun z => ⟨z.1, fun y => z.2.2 (Fin.ext (ex.trans y))⟩⟩⟩
    · have ex : j.val ≠ x := fun y => e (Fin.ext (y.trans hx))
      have m' : j ∈ R.places.take (k + 1) ↔ j ∈ R.places.take k := m.trans ⟨fun y => y.resolve_right e, .inl⟩
      rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega),
        rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), (h.2.2 j).1, (h.2.2 j).2]
      exact ⟨by simp only [m'], bit_congr (by rw [m'])⟩
theorem Part.fin {li pl₀ pl : Vec} {r rc a b : Nat} (me : i ∈ R.places) (hs : R.places.Pairwise (· < ·)) (hE : PlanE (runPlan R i r rc) pl₀)
    (hz : ∀ n, n = 2 ∨ (8 ≤ n ∧ n < 528) ∨ 1552 ≤ n → rd pl₀ n = 0) (hL : IsLst R r li) (sz : pl.size = 2320)
    (h : Part R i li ((2 ≤ rd li 0 ∧ rd li 2 ≤ R.places.idxOf i) ∧ R.places.idxOf i < rd li 2 + rd li 3) pl₀ pl (rd li 1))
    (ha : a = bit (r = 1 ∧ kindOf R < 3)) (hb : b = 64 * bit (r ≠ 0)) (hc : rc ≤ 256) :
    IsPlan (runPlan R i r rc) (wr (wr (wr pl 2 a) 8 b) 9 rc) := by
  have al : a ≤ 1 := ha ▸ bit_le
  have bl : b ≤ 64 := by have := @bit_le (r ≠ 0) _; omega
  have g : ∀ n, n ≠ 2 → n ≠ 8 → n ≠ 9 → rd (wr (wr (wr pl 2 a) 8 b) 9 rc) n = rd pl n := fun n h1 h2 h3 => by
    rw [rd_wr_ne h3, rd_wr_ne h2, rd_wr_ne h1]
  have g0 : ∀ n, (n < 8 ∧ n ≠ 2) ∨ (528 ≤ n ∧ n < 2064) → rd (wr (wr (wr pl 2 a) 8 b) 9 rc) n = rd pl₀ n := fun n hn => by
    rw [g n (by omega) (by omega) (by omega), h.2.1 n (by omega)]
  obtain ⟨-, e1, e2, e3, e4, e5⟩ := hE
  have c := kind_iff R
  refine ⟨⟨by simp [sz], ?_, ?_, ?_, ?_, fun j => ?_⟩, ⟨?_, ?_, ?_, fun j => ?_⟩, ((h.1.wr (by omega)).wr (by omega)).wr (by omega), ?_⟩
  · rw [g0 0 (by omega), g0 1 (by omega)]; exact e1
  · rw [g0 3 (by omega), g0 4 (by omega)]; exact e2
  · rw [g0 5 (by omega)]; exact e3
  · rw [g0 6 (by omega), g0 7 (by omega)]; exact e4
  · have := j.isLt
    rw [g0 _ (by omega), g0 _ (by omega), g0 _ (by omega), g0 _ (by omega)]; exact e5 j
  · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_same (by omega), ha]
    refine bit_congr ?_
    show _ ↔ decide (r = 1 ∧ R.kind ≠ .reshare ∧ ¬ R.pk) = true
    rw [decide_eq_true_iff]
    exact and_congr_right fun _ => ⟨fun z => ⟨fun y => by have := c.2.1.2 y; omega, fun y => by have := c.2.2.1.2 y; omega⟩,
      fun z => by have := mt c.2.1.1 z.1; have := mt c.2.2.1.1 z.2; omega⟩
  · rw [rd_wr_ne (by omega), rd_wr_same (by simp; omega), hb]
    show _ = if r = 0 then 0 else 64
    split
    · next z => rw [bit_neg (fun y => y z)]
    · next z => rw [bit_pos z]
  · exact rd_wr_same (by simp; omega)
  · have := j.isLt
    rw [g _ (by omega) (by omega) (by omega), g _ (by omega) (by omega) (by omega), g0 _ (by omega), g0 _ (by omega),
      g _ (by omega) (by omega) (by omega), hz _ (by omega), hz _ (by omega), (h.2.2 j).1, (h.2.2 j).2]
    obtain ⟨-, -, l1, l2, l3⟩ := hL
    have tg : (∃ L, R.lst r = some L ∧ L.nm.isSome ∧ i ∈ L.rcv ∧ j ∈ L.snd ∧ j ≠ i) ↔ (runPlan R i r rc).tag j := Iff.rfl
    show (_ = match R.lst r with | some L => on L.snd (L.len j) j | none => (0, 0)) ∧ _ ∧ _
    generalize (runPlan R i r rc).tag j = tj at tg ⊢
    cases e : R.lst r with
    | none =>
      rw [e] at l3 tg
      exact ⟨by rw [l3.2]; simp, rfl, bc (Iff.trans ⟨fun z => by omega, fun ⟨_, z, _⟩ => nomatch z⟩ tg)⟩
    | some L =>
      rw [e] at l3 tg
      obtain ⟨m1, m2, m3, m4⟩ := l3
      rw [span_zero] at m1
      refine ⟨?_, rfl, bc (Iff.trans ⟨fun z => ⟨L, rfl, ?_, ?_, m1 ▸ z.2.1, z.2.2⟩, fun ⟨L', z0, z1, z2, z3, z4⟩ => ?_⟩ tg)⟩
      · show _ = on L.snd (L.len j) j
        rw [on, m1]
        split
        · next z =>
          have jm := List.mem_of_mem_take z
          have := m4 _ (List.idxOf_lt_length_of_mem jm) ((mem_take_iff jm _).1 z)
          rw [List.getElem_idxOf] at this
          exact this.symm
        · rfl
      · cases q : L.nm with
        | none => rw [q] at m3; have := z.1.1.1; simp only at m3; omega
        | some _ => rfl
      · rw [m2]; exact (mem_span me (nodup_sorted hs) _ _).2 ⟨z.1.1.2, z.1.2⟩
      · cases z0
        have := (mem_span me (nodup_sorted hs) _ _).1 (m2 ▸ z2)
        refine ⟨⟨⟨?_, this.1⟩, this.2⟩, m1 ▸ z3, z4⟩
        cases q : L.nm with
        | none => rw [q] at z1; cases z1
        | some _ => rw [q] at m3; exact m3.1
  · show (wordPlan R r).1 ≤ 3 ∧ ((wordPlan R r).1 = 0 → (wordPlan R r).2 = 0) ∧ ((wordPlan R r).1 = 1 → (wordPlan R r).2 = 64)
    unfold wordPlan
    repeat' split
    all_goals simp
theorem sum_plan {rc : Nat} (hc : rc ≤ 256) :
    IsPlan { sum := (3926, 3926), rc := rc } (wr (wr (wr (wr (Lang.zeros 2320) 0 3926) 1 3926) 8 64) 9 rc) := by
  have g : ∀ n, 2 ≤ n → n ≠ 8 → n ≠ 9 → rd (wr (wr (wr (wr (Lang.zeros 2320) 0 3926) 1 3926) 8 64) 9 rc) n = 0 := fun n h1 h2 h3 => by
    rw [rd_wr_ne h3, rd_wr_ne h2, rd_wr_ne (by omega), rd_wr_ne (by omega), rd_zeros]
  refine ⟨⟨by simp, by simp [rd_wr], ?_, ?_, ?_, fun j => ?_⟩, ⟨?_, by simp [rd_wr], by simp [rd_wr], fun j => ?_⟩,
    ((((Bnd.zeros (by omega)).wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega), by simp⟩
  · rw [g 3 (by omega) (by omega) (by omega), g 4 (by omega) (by omega) (by omega)]
  · rw [g 5 (by omega) (by omega) (by omega)]
  · rw [g 6 (by omega) (by omega) (by omega), g 7 (by omega) (by omega) (by omega)]
  · rw [g _ (by omega) (by omega) (by omega), g _ (by omega) (by omega) (by omega), g _ (by omega) (by omega) (by omega),
      g _ (by omega) (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  · rw [g 2 (by omega) (by omega) (by omega)]; exact (bit_neg (by simp)).symm
  · rw [g _ (by omega) (by omega) (by omega), g _ (by omega) (by omega) (by omega), g _ (by omega) (by omega) (by omega),
      g _ (by omega) (by omega) (by omega), g _ (by omega) (by omega) (by omega)]
    exact ⟨rfl, rfl, bn id⟩
theorem one_list {a : Vec} (h : a.size = 1) (c : Nat) : (wr a 0 c).toList = [c] :=
  toList_of_rd (by simp [h]) fun i hi => by
    rw [size_wr, h] at hi
    rw [rd_wr, if_pos (by omega), show i = 0 by omega]; rfl
end Fm
open Fm

theorem runform_run (pl li hd : Vec) (r : Nat) (hz : pl = Lang.zeros 2320) (hl : li.size = 9) (h : Params (U.par P.hd) P.i hd)
    (ok : (U.par P.hd).Ok) (hs : (U.par P.hd).places.Pairwise (· < ·)) (hr : rd hd 9 = r + 2 ∧ r < (U.par P.hd).stop P.i) :
    j_runform.Does O [] [pl, li, hd] fun _ out =>
      IsPlan (runPlan (U.par P.hd) P.i r (listed U P.hd (r + 2)).length) (out 0) ∧ IsLst (U.par P.hd) r (out 1) := by
  revert hr
  generalize r = u
  intro hu
  obtain ⟨r1, r2⟩ := hu
  have s4 := h.size; have s5 := h.bnd
  have sp : pl.size = 2320 := by rw [hz]; exact size_zeros
  obtain ⟨p1, p2, -, -, -, -, -, -, p10⟩ := h.par
  have ls := length_sorted hs
  vc_start
  vc_step 1
  have eu : r = u := by omega
  subst eu
  vc_call eng.plan_spec O _ _ r (listed U P.hd (r + 2)).length _ _ trivial ok h r2 r1 hz
  vc_call j_lst.spec O _ _ _ hl h ok hs
  have b1 := h_j_lst.1; have b2 := h_j_lst.2.1; have b3 := h_j_lst.2.2.1
  obtain ⟨hE, hB, hZ⟩ := h_j_plan
  have I0 : Part (U.par P.hd) P.i li ((2 ≤ rd li 0 ∧ rd li 2 ≤ (U.par P.hd).places.idxOf P.i) ∧ (U.par P.hd).places.idxOf P.i < rd li 2 + rd li 3)
      pl pl 0 := ⟨hB, fun _ _ => rfl, fun j => by
    have := j.isLt
    rw [hZ _ (by omega), hZ _ (by omega), hZ _ (by omega)]
    exact ⟨by simp, bn (by simp)⟩⟩
  vc_step 1
  vc_for Part (U.par P.hd) P.i li ((2 ≤ rd li 0 ∧ rd li 2 ≤ (U.par P.hd).places.idxOf P.i) ∧ (U.par P.hd).places.idxOf P.i < rd li 2 + rd li 3) pl₀ pl k
  · exact I0
  · have kl : k < (U.par P.hd).places.length := by omega
    vc_step 1
    have ej := hj.trans (h.at kl)
    vc_split
    · vc
      exact inv.step hs kl ej sz_pl b2 (by rw [if_pos hc]) (bc (by rw [p10, p2]))
    · vc
      exact inv.step hs kl ej sz_pl b2 (by rw [if_neg hc]) (bc (by rw [p10, p2]))
  · vc_step 2
    vc_call j_listed.spec O U P.hd hd _ h ok
    vc
    rw [r1] at h_j_listed
    rw [h_j_listed.1]
    exact ⟨Part.fin h.me hs hE hZ h_j_lst sz_pl inv (bit_congr (by rw [p1])) rfl (by omega), h_j_lst⟩
end Threshold.JPf
