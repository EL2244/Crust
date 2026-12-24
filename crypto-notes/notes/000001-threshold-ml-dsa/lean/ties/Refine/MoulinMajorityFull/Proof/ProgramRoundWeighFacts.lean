import Refine.MoulinMajorityFull.Proof.FieldWeighSpec
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighModel
open Moulin MoulinMajority.Check moulin_majority_full.program
open moulin_majority_full moulin_majority_full.field.Fp.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)

theorem field_weigh_spec (r : field.Kp) (a b : Slice field.Fp) (hr : KpOk r) (ha : ∀ x ∈ a.val, FpOk x)
    (hb : ∀ x ∈ b.val, FpOk x) :
    field.weigh Moulin_majority_fullFieldScalar (field.Ext.Insts.Moulin_majority_fullFieldElement 8#usize 7#usize Moulin_majority_fullFieldScalar) r a b
      ⦃ z => KpOk z ∧ kpOf z = weighed (kpOf r) ((a.val ++ b.val).map fpOf) ⦄ := by
  have := weigh_spec fpLaws kpElemLaws (by norm_num) (by norm_num) r a b hr ha hb
  simpa only [kpElemLaws_val, kpElemLaws_good, fpLaws_val] using this

theorem zipIdx_weighed (ρ : Kp) : ∀ (L : List Fp) (g : ℕ),
    ((L.zipIdx g).map fun z => z.1 • ρ ^ (z.2 + 1)).sum = ∑ k ∈ range L.length, L.getD k 0 • ρ ^ (g + k + 1)
  | [], g => by simp
  | x :: L, g => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, zipIdx_weighed ρ L (g + 1), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
theorem weighed_eq (ρ : Kp) (L : List Fp) :
    weighed ρ L = (L.zipIdx.map fun z => z.1 • ρ ^ (z.2 + 1)).sum := by
  rw [zipIdx_weighed]; simp [weighed]

def addedS (m : Prog) (ys : Ys) (s : List (ℕ × ℕ) × Option ℕ × Bool) : Fp :=
  s.2.1.elim 0 fun w => if s.2.2 then -m.val ys w else m.val ys w
theorem added_shape (m : Prog) (ys : Ys) (x : CW) : m.added ys x = addedS m ys (CW.shape x) := by
  unfold Prog.added addedS CW.shape; cases x.add <;> rfl
theorem adds_eq {c : program.Program} {m : Prog} (h : Is c m) (hd : m.follows = false) (v : ℕ → Fp) :
    addsOf (pts c) (c.lists.val.map (·.val)) c.claims.val = m.claims.map (m.added (m.path v)) := by
  have hl : c.lists.val.map (·.val) = m.lists := h.lists
  rw [hl]
  have e : m.claims.map (m.added (m.path v)) = (m.claims.map CW.shape).map (addedS m (m.path v)) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => added_shape m _ x
  rw [e, ← h.claims, List.map_flatMap]
  unfold addsOf
  refine List.flatMap_congr fun r hr => ?_
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.recs r hr
  apply List.ext_getElem (by simp [cw]) fun k h1 h2 => ?_
  have hk : k < r.len.val := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  have hmem : (cw m.lists r)[k]'(by simp [cw, hk]) ∈ m.claims.map CW.shape := by
    rw [← h.claims]; exact List.mem_flatMap.2 ⟨r, hr, List.getElem_mem _⟩
  obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hmem
  simp only [cw, List.getElem_map, List.getElem_range] at hxs ⊢
  simp only [addedS, addVal]
  by_cases e0 : r.v.len.val = 0
  · simp [e0]
  · have hkv : k < r.v.len.val := by rcases r3 with e | e <;> omega
    have hwv := r5 r.v (by simp)
    have hadd : x.add = some ((wv r.v).get m.lists k) := by
      simp only [CW.shape, if_neg e0] at hxs
      exact (Prod.mk.inj (Prod.mk.inj hxs).2).1
    have hn := (h.ready x hx).2 _ (by rw [hadd]; rfl)
    simp only [if_neg e0, Option.elim]
    rw [point_val h hd (hwv.2 _ hkv) hn v]
    by_cases e1 : r.less.val = 1 <;> simp [e1]

theorem pOf_lt (lists : List ℕ) (W : ℕ) : ∀ (l : List program.Claims) (g : ℕ),
    (∀ r ∈ l, r.x.len.val = r.per.val * r.len.val ∧ r.y.len.val = r.x.len.val ∧ (∀ i < r.x.len.val, (wv r.x).get lists i < W) ∧
      ∀ i < r.y.len.val, (wv r.y).get lists i < W) → ∀ z ∈ pOf lists g l, z.2.1 < W ∧ z.2.2 < W
  | [], _, _, z, hz => by simp [pOf] at hz
  | r :: l, g, hl, z, hz => by
    rw [pOf, List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨k, hk, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
      rw [List.mem_range] at hk ht
      obtain ⟨a1, a2, a3, a4⟩ := hl r (by simp)
      have hlt : r.per.val * k + t < r.per.val * r.len.val :=
        calc r.per.val * k + t < r.per.val * k + r.per.val := by omega
          _ = r.per.val * (k + 1) := by ring
          _ ≤ r.per.val * r.len.val := Nat.mul_le_mul_left _ hk
      exact ⟨a3 _ (by omega), a4 _ (by omega)⟩
    · exact pOf_lt lists W l _ (fun r' hr' => hl r' (by simp [hr'])) z hz

theorem pOf_vals {c : program.Program} {m : Prog} (h : Is c m) (hd : m.follows = false) (v : ℕ → Fp) :
    ∀ z ∈ pOf m.lists 0 c.claims.val, ptv (pts c) z.2.1 = m.val (m.path v) z.2.1 ∧ ptv (pts c) z.2.2 = m.val (m.path v) z.2.2 := by
  intro z hz
  have hlt := pOf_lt m.lists m.wires c.claims.val 0 (fun r hr => by
    obtain ⟨r1, r2, -, -, r5⟩ := h.recs r hr
    exact ⟨r1, r2, (r5 r.x (by simp)).2, (r5 r.y (by simp)).2⟩) z hz
  rw [← pOf_eq h] at hz
  obtain ⟨zz, hzz, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hz
  have hx : zz.1 ∈ m.claims := List.fst_mem_of_mem_zipIdx hzz
  obtain ⟨hn1, hn2⟩ := (h.ready zz.1 hx).1 pr hpr
  exact ⟨point_val h hd hlt.1 hn1 v, point_val h hd hlt.2 hn2 v⟩
end Refine.MoulinMajorityFull.Prog.Round
