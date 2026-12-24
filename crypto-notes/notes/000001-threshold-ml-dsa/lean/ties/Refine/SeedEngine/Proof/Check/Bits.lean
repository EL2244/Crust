import Refine.SeedEngine.Proof.CheckBits.Rows
import Refine.SeedEngine.Proof.CheckBits.Cross
import Refine.SeedEngine.Proof.CheckBits.Second
import Refine.SeedEngine.Proof.Dots
/-! # K with its bits keeps the laws of a check ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Bits
open seed_engine.program hiding Ring Unit
variable {P : Plan} {s : store.Store} {x : Mem}

theorem bits_length {m planes count : ℕ} {d : store.Data} {v : Vec} (h : IsVec m planes .Bit count d v) : v.ks.length ≤ count := by
  by_cases t : v.There
  · exact (h.wordsOf t).length.le
  · obtain rfl : v = .none := not_not.1 t
    exact Nat.zero_le _
/-- The call for the degree of the plan. -/
theorem by_degree {β : Type} (hP : Check.All.Base P) (f : Usize → Result β) {post : β → Prop}
    (h : ∀ M : Usize, M.val = deg P → f M ⦃ post ⦄) : (do
      let e ← keys.Terms.small P.terms
      match e.m.val with
      | 2 => f 2#usize
      | 4 => f 4#usize
      | _ => f 8#usize) ⦃ post ⦄ := by
  refine spec_bind (small_spec P.terms hP.terms) fun e he => ?_
  have e1 : e.m.val = deg P := he.2.1
  rcases hP.degree with d | d | d <;> rw [e1, d] <;> exact h _ d.symm
theorem entry_eq (L : Line) (v : Vec) (i : ℕ) : entry checkK L v i = v.ks.getD i 0 := congrArg (List.getD · i 0) (ite_self v.ks)
theorem row_eq (L : Line) (products : Bool) (j : ℕ) :
    plain checkK x L j + (if products then productsAt checkK x.points L j else 0) = rowAt x L products j := by
  simp only [plain, productsAt, rowAt, prods, ln, entry_eq, CharTwo.sub_eq_add]
theorem row_past (hs : Stands P s x) {L : Line} (hL : Lined P x L) (products : Bool) {j : ℕ} (hj : L.count.val ≤ j) :
    rowAt x L products j = 0 := by
  have wire : ∀ w, IsWire P w .Bit L.count.val → ln x w j = 0 := fun w ⟨h1, h2, h3⟩ =>
    getD_past ((bits_length (h2 ▸ hs.point h1)).trans (h3 ▸ hj))
  have e1 : L.form.linear.elim 0 (fun a => ln x a.val j) = 0 := by
    rcases e : L.form.linear with _ | a
    · rfl
    · exact wire _ (hL.form _ (by simp [formWires, e])).1
  have e2 : L.wire.elim 0 (fun a => ln x a.val j) = 0 := by
    rcases e : L.wire with _ | a
    · rfl
    · exact wire _ (hL.wire _ e).1
  have e3 : L.public.elim 0 (fun u => (x.publics u.val).ks.getD j 0) = 0 := by
    rcases e : L.public with _ | a
    · rfl
    · obtain ⟨h1, h2, h3, h4⟩ := (hL.shown _ e).1
      exact getD_past ((bits_length (h2 ▸ hs.publics.at h1 h4)).trans (h3 ▸ hj))
  have e4 : prods x L.form.products.val j = 0 := List.sum_eq_zero fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    rw [wire _ (hL.form _ (by simp only [formWires, List.mem_append, List.mem_flatMap]; exact .inl ⟨p, hp, by simp⟩)).1, zero_mul]
  rw [rowAt, e1, e2, e3, e4, ite_self, add_zero, add_zero, add_zero]

theorem ringsK : Rings checkK := ⟨nofun, fun _ => ⟨nofun, nofun⟩, nofun, nofun, ⟨fun _ => rfl, nofun⟩, nofun, nofun⟩
theorem lanesK : Lanes checkK := fun _ _ _ _ _ h => ⟨bits_length h, fun t => (IsVec.wordsOf h t).length⟩
theorem has_bits (hP : All.Base P) (hs : Stands P s x) {a : Wire} {c : ℕ} (h : IsWire P a.val .Bit c) (t : (x.points a.val).There) :
    HasBits (deg P) s a (x.points a.val).ks ∧ (x.points a.val).ks.length = c := by
  obtain ⟨l, e, -, p⟩ := IsVec.bit (h.2.1 ▸ h.2.2 ▸ hs.point h.1) t
  have lt : a.val < s.points.val.length := hs.points.1 ▸ h.1
  rw [getElem!_pos s.points.val _ lt] at e
  exact ⟨⟨by rw [p.length, ← h.2.2]; exact hP.nodes _ h.1, l, by rw [List.getElem?_eq_getElem lt, e], p.length ▸ p⟩, p.length⟩
theorem grows_K {a b : List k.K} {y : List K} (h : elsK b = elsK a ++ y) : Grows (fun _ => True) elK a b y := by
  obtain ⟨u, v, rfl, e1, e2⟩ := List.map_eq_append_iff.1 h
  exact ⟨v, by rw [List.map_injective_iff.2 elK_inj e1], fun _ _ => trivial, e2⟩
theorem joinedK (W : Words64) (P s x) (hP : All.Base P) (hs : Stands P s x) (L d) (w : Slice k.K) (u v : alloc.vec.Vec k.K)
    (h : Small checkK P x L) (e : L.dot = some d) (k : All.DotFits checkK P L d) (t1 : (x.points d.left.wire.val).There)
    (t2 : (x.points d.right.wire.val).There) (_ : ∀ a ∈ w.val, True) (hw : (asRead d 256).rows.val * d.outer.val ≤ w.val.length)
    (lu : u.val.length < 2 ^ 48) (lv : v.val.length < 2 ^ 48) : check.dots.bits P s L w u v ⦃ r u' v' =>
      Is (fun _ => True) elK r (overLanes gen d 256 (w.val.map elK) (plain checkK x L)) ∧
      Grows (fun _ => True) elK u.val u'.val (dotLefts checkK x.points (L, w.val.map elK)) ∧
      Grows (fun _ => True) elK v.val v'.val (dotRights checkK x.points (L, w.val.map elK)) ⦄ := by
  have r : L.ring = .Bit := h.ring
  refine spec_mono (joinsBits_holds W P s L d (fun a => (x.points a).ks) (L.public.elim [] fun p => (x.publics p.val).ks) w u v hP.terms
    ⟨e, k.sizes, k.room, fun a ha => ?_, k.alone.2.2.2⟩ ⟨fun a ha => ?_, fun p hp => ?_⟩ hw lu lv) ?_
  · obtain ⟨c, hc, hd⟩ := k.sides a ha
    have := has_bits hP hs (r ▸ hc) (by rcases List.mem_pair.1 ha with rfl | rfl <;> assumption)
    exact ⟨this.1, this.2 ▸ hd⟩
  · rcases List.mem_append.1 ha with m | m
    · have m : a.val ∈ formWires L.form := List.mem_append_right _ (List.mem_map_of_mem m)
      exact has_bits hP hs (h.form.1.2.2 _ m) (h.form.2 _ m)
    · exact has_bits hP hs (h.wire a (by simpa using m)).1 (h.wire a (by simpa using m)).2
  · obtain ⟨⟨h1, h2, h3, h4⟩, t⟩ := h.shown p hp
    obtain ⟨l, el, -, pl⟩ := IsVec.bit (h2 ▸ h3 ▸ hs.publics.at h1 h4) t
    have lt : p.val < s.publics.val.length := hs.publics.1 ▸ h1
    rw [getElem!_pos s.publics.val _ lt] at el
    rw [show L.public = some p from hp]
    exact ⟨⟨l, by rw [List.getElem?_eq_getElem lt, el], pl.length ▸ pl⟩, pl.length⟩
  · rintro ⟨a, u', v'⟩ ⟨h1, h2, h3⟩
    simp only [dotLefts, dotRights, e, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨⟨trivial, h1.trans (congrArg _ (funext fun i => ?_))⟩, grows_K h2, grows_K h3⟩
    simp only [linearAt, plain, entry_eq]
    cases L.public <;> rfl
theorem lawsK (W : Words64) : BigLaws checkK (fun _ => True) elK k.K.Insts.Seed_engineCheckBig where
  whole := Bits.wholeK W
  pairs := rfl
  pack := ⟨⟨_, rfl, by simp [k.K.Insts.Seed_engineCheckBig.PACK, checkK]⟩, by decide, le_rfl, by simp [checkK]⟩
  grouping := nofun
  rings := ringsK
  lanes := lanesK
  star _ _ _ _ _ _ _ _ _ h _ _ _ _ := (spec_ok _).2 (no_stars h nofun nofun nofun ..)
  rows P s x hP hs L w products hL _ hw := by
    have hl : Lined P x L := ⟨hL.count, fun a ha => ⟨hL.form.1.2.2 a ha, hL.form.2 a ha⟩, hL.wire, hL.shown⟩
    refine by_degree hP (fun M => check.bits.rows M P s L w products) fun M hM => ?_
    refine spec_mono (rows_spec W hP hs M hM L hl w products hw) fun r hr => ⟨trivial, hr.trans ?_⟩
    simp only [row_eq]
    rw [sum_subset (range_subset_range.2 (show L.count.val ≤ 256 * ((L.count.val + 255) / 256) by omega))
      fun j _ hj => by rw [row_past hs hl products (by simpa using hj), mul_zero], sum_groups]
    refine sum_congr rfl fun g hg => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hl : l < 256 := by simpa using hl
    have hg : g < w.val.length := lt_of_lt_of_le (mem_range.1 hg) hw
    rw [rowWeight, if_pos hL.ring, ← mul_assoc, ← elsK_getD _ hg]
    show _ = (elsK w.val).getD ((256 * g + l) / 256) 0 * gen ^ ((256 * g + l) % 256) * _
    rw [show (256 * g + l) / 256 = g by omega, show (256 * g + l) % 256 = l by omega]
  starless _ _ _ _ _ _ := rfl
  joined := joinedK W
  cross P s x hP hs g hg := by
    refine by_degree hP (fun M => check.bits.cross M P s g) fun M hM => ?_
    refine spec_mono (cross_spec W hP hs M hM g (fine_of hg)) fun r ⟨h1, h2⟩ => ⟨h1, fun _ _ => trivial, fun m hm n hn => ?_⟩
    rw [Nat.mul_comm m, ← elsK, elsK_getD _ (by omega), h2 m hm n hn]
    refine Eq.symm ((sum_groups _ _).trans (sum_congr rfl fun i hi => sum_congr rfl fun l hl => ?_))
    exact congrArg₂ (· * ·) (left_at (fine_of hg) m (by simpa using hi) (by simpa using hl)) (right_at n (by simpa using hi) (by simpa using hl))
  fold P s x hP hs g hg a b u v ha _ _ hb hu hv := by
    have hb : 1 ≤ b.val.length ∧ b.val.length ≤ 8 := by
      rcases hb with e | e
      · have := congrArg List.length e
        simp only [List.length_map, List.length_singleton] at this
        omega
      · omega
    refine by_degree hP (fun M => check.bits.fold M P s g a b u v) fun M hM => ?_
    refine spec_mono (fold_spec W hP hs M hM g (fine_of hg) a b ha hb.1 hb.2 u v hu hv rfl) ?_
    rintro ⟨u', v'⟩ ⟨h1, h2, h3⟩
    exact ⟨⟨fun _ _ => trivial, blend_of h1 (fun i l hl => left_once (fine_of hg) (by simpa using ha) i hl) fun i hi l hl => (h3 i hi l hl).1⟩,
      fun _ _ => trivial, blend_of h2 (fun i l hl => right_once (by simpa using ha) i hl) fun i hi l hl => (h3 i hi l hl).2⟩
  second P s x hP hs g hg _ a sums ha _ h64 _ :=
    by_degree hP (fun M => check.bits.second M P s g a sums) fun M hM => second_spec W hP hs M hM g (fine_of hg) a sums ha h64

end Refine.SeedEngine.Batch.Check.Proof
