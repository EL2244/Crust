import Refine.Frazil.Statement.Options
import Refine.Frazil.Proof.Honest.Base
import Refine.Frazil.Proof.Tables.Levers.Signs
/-! # The values of levered nonces -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Batch
open _root_.MoulinCores.Circuits (Bit bitAt)
variable {R α : Type} [CommRing R]

theorem mul_mapIdx (l : List α) (f : ℕ → α → R) (c : R) : c * (l.mapIdx f).sum = (l.mapIdx fun i a => c * f i a).sum := by
  simp only [List.mapIdx_eq_zipIdx_map, List.sum_map_mul_left]
theorem cast_mapIdx (l : List α) (f : ℕ → α → ℕ) : ((l.mapIdx f).sum : ℕ) = (l.mapIdx fun i a => (f i a : R)).sum := by
  simp only [List.mapIdx_eq_zipIdx_map, Nat.cast_list_sum, List.map_map, Function.comp_def]
theorem cast_number (l : List Bit) : (Tables.number l : R) = (l.mapIdx fun c b => 2 ^ c * (b.val : R)).sum := by
  rw [Tables.number, Nat.ofDigits_eq_sum_mapIdx, cast_mapIdx]
  exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => by simp [mul_comm])

variable {π : ℕ → R} {z : R} {d S : ℕ}
/-- The form of the one holder u shares 1. -/
theorem single_shares {u : ℕ} (hu : u < 32) (h : IsUnit (z - π u)) (hd : 1 ≤ d) :
    Shares π z d S (phi π z (2 ^ u)) 1 ∧ phi π z (2 ^ u) u = 0 := by
  have e : members (2 ^ u) = {u} := by
    ext j
    simp only [members, Finset.mem_filter, Finset.mem_range, Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton]
    omega
  refine ⟨⟨SeedEngine.Interp.zeros π z (members (2 ^ u)), (SeedEngine.Interp.natDegree_zeros ..).trans (by simpa [e]),
    ?_, fun j _ => SeedEngine.Interp.eval_zeros ..⟩, by simp [phi, e]⟩
  rw [SeedEngine.Interp.eval_zeros, SeedEngine.Interp.prod_self _ _ _ fun v hv => ?_]
  rw [e, Finset.mem_singleton] at hv
  rwa [hv]
/-- The carries of the top step, and then the whole step. -/
theorem carries_share (F : α → ℕ → R) (c : ℕ → R) : ∀ (L : List α) (k : ℕ) (t : List Bit),
    List.Forall₂ (fun (l : α × ℕ) (b : Bit) => Shares π z d S (fun j => c (min l.2 1) * F l.1 j) (c (min l.2 1) * (b.val : ℕ))) (L.zipIdx (k + 1)) t →
    Shares π z d S (fun j => (L.map fun l => c 1 * F l j).sum) (c 1 * (Tables.ones t : ℕ))
  | [], _, _, .nil => by simpa [Tables.ones] using Shares.const π z d S 0
  | a :: L, k, b :: t, .cons h hs => by
    rw [show min (k + 1) 1 = 1 by omega] at h
    exact (h.add (carries_share F c L (k + 1) t hs)).congr (fun _ _ => by simp) (by simp [Tables.ones, mul_add])
theorem step_shares (F : α → ℕ → R) (c : ℕ → R) {L : List α} {t : List Bit}
    (h : List.Forall₂ (fun (l : α × ℕ) (b : Bit) => Shares π z d S (fun j => c (min l.2 1) * F l.1 j) (c (min l.2 1) * (b.val : ℕ))) L.zipIdx t) :
    Shares π z d S (fun j => (L.mapIdx fun k l => c (min k 1) * F l j).sum) (c 0 * ((t.headD 0).val : ℕ) + c 1 * (Tables.ones t.tail : ℕ)) := by
  rcases L with _ | ⟨a, L⟩
  · obtain rfl := List.forall₂_nil_left_iff.1 h
    simpa [Tables.ones] using Shares.const π z d S 0
  · obtain ⟨b, t, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h
    refine (h1.add (carries_share F c L 0 t h2)).congr (fun j _ => ?_) rfl
    rw [List.mapIdx_cons, List.sum_cons]
    exact congrArg (_ + List.sum ·) (List.ext_getElem (by simp) fun i _ _ => by simp)

theorem levered_values : Levered := by
  intro p o n x a m h w count
  refine ⟨fun h0 hs g i hi => ?_, fun i => ⟨fun r π z d U bits sign y s sq e len hy hb hs => ?_, fun r e β t => ?_⟩⟩
  · rw [laneOf, if_pos ⟨h0, hs⟩, show (64 * g + i) % 64 = i by omega, show (64 * g + i) / 64 = g by omega]
  · have b : Shares π z d U (fun j => 2 ^ h * binary (r j) m n count bits i) (2 ^ h * (Tables.number ((List.range w).map fun c => bitAt y c + s) : ℕ)) := by
      refine (Shares.list_sum (x := π) (a := z) (d := d) (S := U) bits.zipIdx (f := fun l j => 2 ^ (h + l.2) * lifted (r j) m n count l.1 i)
        (e := fun l => 2 ^ (h + l.2) * ((bitAt y l.2 + s).val : ℕ)) fun l hl => hb l.2 l.1 (List.mem_zipIdx_iff_getElem?.1 hl)).congr (fun j _ => ?_) ?_
      · rw [binary, mul_mapIdx, List.mapIdx_eq_zipIdx_map]
        simp only [pow_add, mul_assoc]
      · rw [cast_number, mul_mapIdx]
        exact congrArg List.sum (List.ext_getElem (by simp [len]) fun c _ _ => by simp [pow_add, mul_assoc])
    have s1 := (Tables.Proof.signs_hold.1 w y s hy).1
    have v j : levered p o (r j) n x a i = 2 ^ h * binary (r j) m n count bits i + (1 - h - 2 ^ (h + w)) * lifted (r j) m n count sign i + h := by
      rw [levered, if_pos sq, e, List.take_left' len, List.drop_left' len]
      simp [binary, h, w, m, count]
    simp only [v]
    generalize Tables.number _ = X at s1 b
    have two : h = 0 ∨ h = 1 := by have := half_le p; omega
    clear_value h
    rcases two with rfl | rfl
    · have := congrArg (Int.cast : ℤ → GR m n) (show (1 - 2 * s.val) * (2 ^ 0 * y + (0 : ℕ)) = (X - (2 ^ w - 1) * s.val : ℤ) by
        rw [pow_succ] at s1; push_cast; linarith)
      rw [this]
      exact (b.add (hs.mul_left (1 - 2 ^ w))).congr (fun j _ => by push_cast; ring) (by push_cast; ring)
    · have := congrArg (Int.cast : ℤ → GR m n) (show (1 - 2 * s.val) * (2 ^ 1 * y + (1 : ℕ)) = (2 * X - 2 ^ (w + 1) * s.val + 1 : ℤ) by
        rw [s1]; push_cast; ring)
      rw [this]
      exact ((b.sub hs).add (Shares.const π z d U 1)).congr (fun j _ => by push_cast; ring) (by push_cast; ring)
  · intro π z U hp hx sq len hr ht
    have sz := hp.sizes
    have dg := hp.degree
    have le : (shownOf x.1 a).length = e.length := (hr 0 (by omega)).2.1.length_eq
    have one (c : ℕ) := single_shares (π := π) (z := z) (d := p.f.val) (S := U) (u := c % p.n.val)
      (by have := Nat.mod_lt c (show 0 < p.n.val by omega); omega) (by
        have := Nat.mod_lt c (show 0 < p.n.val by omega)
        refine unit_inG dg.1 ?_ (by omega) ?_ <;> unfold slotAt <;> split_ifs <;> omega) sz.1
    have pieces := Shares.list_sum (x := π) (a := z) (d := p.f.val) (S := U) β.zipIdx
      (f := fun b j => 2 ^ (b.2 / p.n.val) * (b.1.val : GR m n) * phi π z (2 ^ (b.2 % p.n.val)) j)
      (e := fun b => 2 ^ (b.2 / p.n.val) * (b.1.val : GR m n) * 1) fun b _ => (one b.2).1.mul_left _
    have top := step_shares (fun l j => lifted (r j) m n count l i) (fun k => 2 ^ (h + e.length + k)) ht
    refine (((Shares.const π z _ U (2 ^ h * (Tables.number e : ℕ) - 2 ^ h * 2 ^ w + h)).add top).sub (pieces.mul_left (2 ^ h))).congr
      (fun j hj => ?_) ?_
    · obtain ⟨me, sh, own⟩ := hr j (members_all hj)
      have e1 : ((shownOf x.1 a).mapIdx fun c u => 2 ^ c * bitIn m n (r j).store.publics u i).sum = (Tables.number e : ℕ) := by
        rw [cast_number]
        refine congrArg List.sum (List.ext_getElem (by simp [le]) fun c h1 h2 => ?_)
        simp only [List.getElem_mapIdx]
        exact congrArg _ ((List.forall₂_iff_get.1 sh).2 c (by simpa using h1) (by simpa using h2))
      have e2 : ((piecesOf x.1 a).mapIdx fun c u => if c % p.n.val = (r j).me.val then 0 else 2 ^ (c / p.n.val) *
          phi π z (2 ^ (c % p.n.val)) (r j).me.val * bitIn m n (r j).store.values u i).sum =
          (β.zipIdx.map fun b => 2 ^ (b.2 / p.n.val) * (b.1.val : GR m n) * phi π z (2 ^ (b.2 % p.n.val)) j).sum := by
        refine congrArg List.sum (List.ext_getElem (by simp [len]) fun c h1 h2 => ?_)
        simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_zipIdx, zero_add, me]
        split
        · rw [show phi π z (2 ^ (c % p.n.val)) j = 0 from ‹c % p.n.val = j› ▸ (one c).2, mul_zero]
        · rw [own c _ (List.getElem?_eq_getElem _) ‹_›, getElem!_pos β c (by simpa using h2), mul_right_comm]
      have e3 : 2 ^ h * (2 ^ e.length * ((ofNonces x.1 a).mapIdx fun c l => 2 ^ min c 1 * lifted (r j) m n count l i).sum) =
          ((ofNonces x.1 a).mapIdx fun c l => 2 ^ (h + e.length + min c 1) * lifted (r j) m n count l i).sum := by
        simp only [mul_mapIdx, pow_add, mul_assoc]
      rw [levered, if_neg sq, addedAt, le, ← e3, ← e1, ← e2]
      ring
    · rw [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_sub, Int.cast_natCast (List.sum _), cast_mapIdx, List.mapIdx_eq_zipIdx_map]
      push_cast
      simp only [mul_one]
      ring

end Refine.Frazil.Honest
