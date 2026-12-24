import Refine.LargeEngine.Proof.Wedged.Rows
/-! The rows of the values that three holders share. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {p : Pool} [L : Laws B p.ρ] (hp : p.Ok)

theorem member_eq {all : List (Array U8 3#usize)} {x : ℕ} (hx : x / 3 < all.length) : member (all.map fun g => nats g.val) x =
    (all[x / 3]!.val[x % 3]!.val, all[x / 3]!.val[if x % 3 = 0 then 1 else 0]!.val, all[x / 3]!.val[if x % 3 = 2 then 1 else 2]!.val) := by
  simp only [member, List.getD_eq_getElem _ _ (show x / 3 < (all.map fun g => nats g.val).length by simpa), List.getElem_map, nats_getD!, bang hx]
include L hp
theorem draws_spec {d : supply.Dealt Self (UScalar ty)} (hc : d.count.val = p.count) (hf : d.first.val = p.first) {me deals w e : Usize}
    (hme : me.val < p.t.n.val) (hw : w.val = coords p.ρ) (hd : deals.val < 2 ^ 40) {all : alloc.vec.Vec (Array U8 3#usize)}
    (ha : all.val.map (fun g => nats g.val) = groupsOf p.t.n.val me.val) {l : alloc.vec.Vec Usize} (hl : Placed p me.val deals.val l.val)
    (he : e.val = 3 * all.val.length) {S : ℕ → ℕ → Source} {V : ℕ → List ℕ} (steps : ∀ x < 3 * all.val.length,
      Step p (coords p.ρ * deals.val) (member (groupsOf p.t.n.val me.val) x).1 (S (x / 3) (x % 3)) (V x) (S (x / 3) (x % 3 + 1)))
    {st : Slice mldsa.keccak.Stream} (hs : Taped st.val all.val.length (S · 0)) {up one : Planes Self (UScalar ty)}
    (hu : Holds p.ρ up (.zero (p.t.n.val * coords p.ρ) ((p.blocks me.val).length * deals.val)))
    (ho : one.data.val.length = wordsFor p.ρ (coords p.ρ * deals.val)) :
    wedge.rows_loop1 B p.t ⟨0#usize, e⟩ me st d deals p.t.n p.t.f p.t.slots p.t.base p.t.numbers w all l up up one ⦃ st' x y =>
      Taped st'.val all.val.length (S · 3) ∧
      Holds p.ρ x ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l => ∑ x ∈ range (3 * all.val.length),
        let z := member (groupsOf p.t.n.val me.val) x; onRow p me.val deals.val (z.1, z.2.1) z.2.2 (coords p.ρ) (fun i => ((V x).getD i 0 : ℕ)) k l⟩ ∧
      Holds p.ρ y ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l => ∑ x ∈ range (3 * all.val.length),
        let z := member (groupsOf p.t.n.val me.val) x; onRow p me.val deals.val (z.1, z.2.2) z.2.1 (coords p.ρ) (fun i => ((V x).getD i 0 : ℕ)) k l⟩ ⦄ := by
  have big := Calls.wide
  have r4 : coords p.ρ * deals.val ≤ 8 * 2 ^ 40 := Nat.mul_le_mul (coords_le _) hd.le
  unfold wedge.rows_loop1
  refine index_loop _ (fun i (s : Slice mldsa.keccak.Stream × Planes Self (UScalar ty) × Planes Self (UScalar ty) × Planes Self (UScalar ty)) =>
    Taped s.1.val all.val.length (fun j => S j (min 3 (i - 3 * j))) ∧
    Holds p.ρ s.2.1 ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l => ∑ x ∈ range i,
      let z := member (groupsOf p.t.n.val me.val) x; onRow p me.val deals.val (z.1, z.2.1) z.2.2 (coords p.ρ) (fun i => ((V x).getD i 0 : ℕ)) k l⟩ ∧
    Holds p.ρ s.2.2.1 ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l => ∑ x ∈ range i,
      let z := member (groupsOf p.t.n.val me.val) x; onRow p me.val deals.val (z.1, z.2.2) z.2.1 (coords p.ρ) (fun i => ((V x).getD i 0 : ℕ)) k l⟩ ∧
    s.2.2.2.data.val.length = wordsFor p.ρ (coords p.ρ * deals.val)) _ _ _ _ (by simp) ⟨hs.congr (by simp), hu, hu, ho⟩ ?_ ?_
  · rintro i it it' ⟨st, x, y, z⟩ hi nx ⟨p1, p2, p3, p4⟩
    have lt : i.val / 3 < all.val.length := by omega
    have em := member_eq lt
    have sp := steps i.val (by omega)
    rw [ha] at em
    have f := member_facts hme (by rwa [← ha, List.length_map]) em
    simp only [wedge.rows_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sum_range_succ, em, lift, L.ring, alloc.vec.Vec.deref_mut]
    rw [em] at sp
    step as ⟨i5, e5⟩
    simp only [vget' all i5 (by omega), bind_tc_ok, e5]
    step as ⟨i6, e6⟩
    simp only [aget (n := 3#usize) _ i6 (show _ < 3 by omega), bind_tc_ok, e6]
    step as ⟨i8, e8⟩
    have a1 : (UScalar.cast_fromBool .Usize (i8 = 0#usize)).val = if i.val % 3 = 0 then 1 else 0 := by
      rw [UScalar.cast_fromBool_val_eq]; split <;> simp [eq_val, *]
    simp only [aget (n := 3#usize) _ _ (show _ < 3 by rw [a1]; split <;> omega), bind_tc_ok, a1]
    step as ⟨i11, e11⟩
    have a2 : (UScalar.cast_fromBool .Usize (i11 = 2#usize)).val = if i.val % 3 = 2 then 1 else 0 := by
      rw [UScalar.cast_fromBool_val_eq]; split <;> simp [eq_val, *]
    refine spec_bind (Usize.sub_spec (by rw [a2]; split <;> simp)) fun i13 ⟨e13, _⟩ => ?_
    have e13 : i13.val = if i.val % 3 = 2 then 1 else 2 := by rw [e13, a2]; split <;> rfl
    simp only [aget (n := 3#usize) _ i13 (show _ < 3 by rw [e13]; split <;> omega), bind_tc_ok, e13]
    refine spec_bind (Supply.deals_spec B hp hc hf _ (by rw [wide_byte]; omega)) fun b hb => ?_
    rw [wide_byte] at hb
    unfold Step at sp
    split <;> rename_i c <;> rw [hb] at c
    · rw [if_pos c] at sp
      step as ⟨i15, e15⟩
      refine spec_bind (lend_slice p1 i15 (by omega)) fun ⟨s, back⟩ ⟨q1, q2⟩ => ?_
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i16 e16 => ?_
      rw [hw] at e16
      step as ⟨bits, eb⟩
      rw [e15, show min 3 (i.val - 3 * (i.val / 3)) = i.val % 3 by omega] at q1
      refine spec_bind (draw_plane B s _ z.data.slice i16 bits q1 eb (by omega) (e16 ▸ p4) (e16 ▸ sp)) fun ⟨s2, s3⟩ ⟨q3, q4⟩ => ?_
      rw [e16] at q4
      refine spec_bind (planes_spec B hp (v := ⟨s3⟩) hl hw q4 hd (by simp only [wide_byte]; omega) (by rwa [wide_byte]) (by simp only [wide_byte]; omega)
        (by simp only [wide_byte]; omega) p2 p3) fun ⟨x', y'⟩ ⟨q5, q6⟩ => (spec_ok _).2 ⟨_, rfl, (q2 _ _ q3).congr fun j _ => ?_, ?_, ?_, q4.length⟩
      · rw [Function.update_apply, e15]
        split
        · subst_vars; congr 1; omega
        · congr 1; omega
      · simpa only [wide_byte] using q5
      · simpa only [wide_byte] using q6
    · rw [if_neg c] at sp
      refine (spec_ok _).2 ⟨_, rfl, p1.congr fun j _ => ?_, p2.congr_int rfl rfl fun _ _ _ _ => by simp [onRow, sp.1],
        p3.congr_int rfl rfl fun _ _ _ _ => by simp [onRow, sp.1], p4⟩
      by_cases z : j = i.val / 3
      · rw [z, show min 3 (i.val - 3 * (i.val / 3)) = i.val % 3 by omega, ← sp.2]; congr 1; omega
      · congr 1; omega
  · rintro it it' ⟨st, x, y, z⟩ nx ⟨p1, p2, p3, _⟩
    simp only [wedge.rows_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [he] at p1 p2 p3
    exact (spec_ok _).2 ⟨_, rfl, p1.congr fun j _ => by congr 1; omega, p2, p3⟩
theorem rows_spec {d : supply.Dealt Self (UScalar ty)} (hc : d.count.val = p.count) (hf : d.first.val = p.first) (me deals : Usize)
    (hme : me.val < p.t.n.val) (hd : deals.val ≤ p.words) {st : Slice mldsa.keccak.Stream} {s : List Source} (hs : List.Forall₂ From st.val s)
    (hl : s.length = (groupsOf p.t.n.val me.val).length) {y} (h : p.wedgeRows me.val deals.val s = some y) :
    wedge.rows B (p.t, me) st d deals ⦃ (x, blocks) st' =>
      Holds p.ρ x y.1 ∧ blocks.val.map pairOf = p.blocks me.val ∧ List.Forall₂ From st'.val y.2 ⦄ := by
  have sz := sizes hp.1
  have z := sized hp
  have big := Calls.wide
  have b1 : p.t.n.val * coords p.ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) (coords_le _)
  have b2 : (p.blocks me.val).length * deals.val ≤ 2 * p.t.n.val * p.words := Nat.mul_le_mul (blocks_length ..) hd
  have b3 : 2 * p.t.n.val * p.words = 2 * (p.t.n.val * coords p.ρ * p.groups) := by unfold Pool.words; ring
  have b4 := z.all
  have b5 := hp.2.2.1
  have b6 := z.words
  have b7 : coords p.ρ * deals.val ≤ 8 * p.words := Nat.mul_le_mul (coords_le _) hd
  simp only [Pool.wedgeRows, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨got, hg, rfl⟩ := h
  obtain ⟨lg, hg⟩ := List.forall₂_iff_get.1 (mapM_some hg)
  rw [List.length_zip, hl, min_self] at lg
  have each (j : ℕ) : ∃ S : ℕ → Source, j < got.length → (got.getD j default).1.length = 3 ∧ S 0 = s.getD j default ∧ S 3 = (got.getD j default).2 ∧
      ∀ m < 3, Step p (coords p.ρ * deals.val) (((groupsOf p.t.n.val me.val).getD j []).getD m 0) (S m) ((got.getD j default).1.getD m []) (S (m + 1)) := by
    by_cases c : j < got.length
    · obtain ⟨a, b, c', e, -⟩ := group_shape hme (List.getElem_mem (lg ▸ c))
      have := hg j (by simp; omega) c
      simp only [List.get_eq_getElem, List.getElem_zip, e] at this
      obtain ⟨h1, S, h2⟩ := trio_steps this
      exact ⟨S, fun _ => by rw [List.getD_eq_getElem _ _ c, List.getD_eq_getElem _ [] (show j < _ by omega),
        List.getD_eq_getElem _ _ (show j < s.length by omega), e]; exact ⟨h1, h2⟩⟩
    · exact ⟨fun _ => default, fun h => absurd h c⟩
  choose S hS using each
  unfold wedge.rows
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  step as ⟨all, ha, cap⟩
  have b8 : (p.t.n.val - 1) * (p.t.n.val - 2) ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
  have la : all.val.length = got.length := by rw [← lg, ← ha, List.length_map]
  step as ⟨i, e0⟩
  step as ⟨l, el⟩
  step as ⟨i1, e1⟩
  refine spec_bind (blocks_spec B hp hc hf me deals i1 hme (by omega) e1 l (by simp [el, e0])) fun ⟨blocks, l'⟩ ⟨hb, hl'⟩ => ?_
  have lb : blocks.val.length = (p.blocks me.val).length := by rw [← hb, List.length_map]
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i2 e2 => spec_bind (Usize.mul_spec (by rw [vec_len_val, lb]; omega)) fun i4 e4 => ?_
  rw [hw] at e2
  rw [vec_len_val, lb] at e4
  refine spec_bind (Calls.Planes.new_spec B i2 i4 (by omega) (by omega)) fun up hu => ?_
  rw [e2, e4] at hu
  simp only [Calls.Planes.clone_eq _ _ _ L.clone, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i5 e5 => ?_
  rw [hw] at e5
  refine spec_bind (Calls.Planes.new_spec B _ i5 (by simp) (by omega)) fun one ho => ?_
  have ls := hs.length_eq
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i7 e7 => ?_
  refine spec_bind (draws_spec B hp hc hf hme hw (by omega) ha hl' (by simp [e7]; omega) (S := S)
    (V := fun x => (got.getD (x / 3) default).1.getD (x % 3) []) (fun x hx => (hS _ (by omega)).2.2.2 _ (by omega))
    (by rw [la, ← lg, ← hl]; exact (taped_iff.1 hs).congr fun j hj => (hS j (by omega)).2.1.symm) hu (by simpa [e5] using ho.length))
    fun ⟨st', x, y⟩ ⟨q1, q2, q3⟩ => ?_
  refine spec_bind L.minus fun m hm => spec_bind (Calls.Planes.add_scaled_spec B x _ q2 y _ q3 m _ hm rfl le_rfl) fun u hu' =>
    (spec_ok _).2 ⟨hu'.congr_int rfl rfl fun k _ q hq => ?_, hb, taped_iff.2 ?_⟩
  · have pos : 0 < deals.val := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hq)
    have lq : q / deals.val < (p.blocks me.val).length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have mem := (blocks_mem (List.getElem_mem lq) hme).2.2.2
    rw [← List.getD_eq_getElem _ (0, 0) lq] at mem
    have sh := shared_eq (V := got.map (·.1)) hme (by simp [lg]) fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      simpa [show j < got.length by simpa using hj] using (hS j (by simpa using hj)).1
    simp only [addScaled_val, sh, List.length_map, la, neg_one_mul, ← sub_eq_add_neg, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    have lx : x / 3 < got.length := by have := mem_range.1 hx; omega
    obtain ⟨⟨j, a, b⟩, ey⟩ : ∃ y, member (groupsOf p.t.n.val me.val) x = y := ⟨_, rfl⟩
    have f := member_facts hme (lg ▸ lx) ey
    simp only [ey, onRow, Nat.mod_lt k (coords_pos _), and_true, List.getD_eq_getElem _ _ lx,
      List.getD_eq_getElem _ [] (show x / 3 < (got.map (·.1)).length by simpa), List.getElem_map, Prod.ext_iff]
    congr 1 <;> exact if_congr (by omega) rfl rfl
  · rw [List.length_map, ← la]
    exact q1.congr fun j hj => by simp [(hS j (by omega)).2.2.1, List.getD_eq_getElem?_getD, show j < got.length by omega]

end Refine.LargeEngine.Proof.Wedge
