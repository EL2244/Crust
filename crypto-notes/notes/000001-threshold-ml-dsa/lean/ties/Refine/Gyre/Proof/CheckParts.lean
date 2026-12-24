import Refine.Gyre.Proof.Extension
import Rust.Gyre.Funs.Check
import Refine.Gyre.Proof.Poly
/-! # The parts of the check: claims, weights, extensions and the sums of a fold -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine

theorem check_values : check.CHECK_VALUES ⦃ n => n.val = 2944 ⦄ := by
  unfold check.CHECK_VALUES check.FOLD_VALUES
  step*
@[step] theorem claims_with_room_spec [Ext] (n : Usize) (h : n.val + 16 ≤ Usize.max) :
    check.Claims.with_room n ⦃ c => ClaimsAre c [] ⦄ := by
  unfold check.Claims.with_room
  step as ⟨i, hi⟩
  step as ⟨s, hs⟩
  step as ⟨i1, hi1⟩
  step as ⟨s1, hs1⟩
  step as ⟨i2, hi2⟩
  step as ⟨s2, hs2⟩
  exact ⟨by simp [Holds, Rust.nats, hs], by simp [Holds, Rust.nats, hs1], by simp [Holds, Rust.nats, hs2]⟩

/-! ## Claims -/
theorem clone_u32 (x : U32) : core.clone.CloneU32.clone x = ok x := rfl
/-- The claims after adding a round. -/
def added (cs : List (Claim Fq)) (r : Round Fq) (o : List Fq) : List (Claim Fq) :=
  cs ++ (gatesOf r).mapIdx fun i g => (g.1, g.2.1, held (o.getD i 0) g.2.2)
theorem added_length (cs : List (Claim Fq)) (r : Round Fq) (o : List Fq) :
    (added cs r o).length = cs.length + r.gates.length + r.plain.length := by
  simp [added, gatesOf, Nat.add_assoc]
theorem added_get (cs : List (Claim Fq)) (r : Round Fq) (o : List Fq) (i : ℕ) (hi : i < r.gates.length + r.plain.length) :
    (added cs r o).getD (cs.length + i) (0, 0, 0) = if i < r.gates.length then
      ((r.gates.getD i (0, 0, 0)).1, (r.gates.getD i (0, 0, 0)).2.1, o.getD i 0 + (r.gates.getD i (0, 0, 0)).2.2)
    else (0, 0, o.getD i 0 - r.plain.getD (i - r.gates.length) 0) := by
  rw [added, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_mapIdx]
  unfold gatesOf
  split_ifs with h
  · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
    simp [held, List.getElem?_eq_getElem h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    simp [held, List.getElem?_eq_getElem (show i - r.gates.length < r.plain.length by omega), sub_eq_add_neg]
theorem claimsAre_iff {c : check.Claims} {cs : List (Claim Fq)} : ClaimsAre c cs ↔
    Has c.x.val cs.length (fun i => (cs.getD i (0, 0, 0)).1) ∧ Has c.y.val cs.length (fun i => (cs.getD i (0, 0, 0)).2.1) ∧
    Has c.z.val cs.length (fun i => (cs.getD i (0, 0, 0)).2.2) := by
  have e (f : Claim Fq → Fq) (hf : f (0, 0, 0) = 0) (i : ℕ) : (cs.map f).getD i 0 = f (cs.getD i (0, 0, 0)) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases cs[i]? <;> simp [hf]
  simp only [ClaimsAre, holds_iff, List.length_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.congr fun i _ => e (·.1) rfl i, h2.congr fun i _ => e (·.2.1) rfl i, h3.congr fun i _ => e (·.2.2) rfl i⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.congr fun i _ => (e (·.1) rfl i).symm, h2.congr fun i _ => (e (·.2.1) rfl i).symm,
      h3.congr fun i _ => (e (·.2.2) rfl i).symm⟩

theorem claims_add [Ext] {c : check.Claims} {cs : List (Claim Fq)} {round : circuit.Round} {r : Round Fq}
    {opened : Slice U32} {o : List Fq} {at' : Usize} (hc : ClaimsAre c cs) (hr : RoundIs round r) (ho : Holds opened.val o)
    (hn : at'.val + r.gates.length + r.plain.length ≤ o.length) (hl : cs.length + r.gates.length + r.plain.length < 2 ^ 31) :
    check.Claims.add c round opened at' ⦃ c' => ClaimsAre c' (added cs r (o.drop at'.val)) ⦄ := by
  unfold check.Claims.add check.Claims.add_loop0 check.Claims.add_loop1
  obtain ⟨hx, hy, hl', hp⟩ := hr
  obtain ⟨cx, cy, cz⟩ := claimsAre_iff.1 hc
  set T := added cs r (o.drop at'.val)
  set n := r.gates.length
  have hT := added_length cs r (o.drop at'.val)
  have hgx := holds_iff.1 hx; have hgy := holds_iff.1 hy; have hgl := holds_iff.1 hl'; have hgp := holds_iff.1 hp
  simp only [List.length_map] at hgx hgy hgl
  have big := Rust.usize_big
  have get (i : ℕ) (hi : i < n + r.plain.length) := added_get cs r (o.drop at'.val) i hi
  have left (i : ℕ) (hi : i < cs.length) : T.getD i (0, 0, 0) = cs.getD i (0, 0, 0) := by
    simp only [T, added, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have gx (i : ℕ) (hi : i < n) : (T.getD (cs.length + i) (0, 0, 0)).1 = (r.gates.map (·.1)).getD i 0 := by
    rw [get i (by omega), if_pos hi]; simp [List.getElem?_eq_getElem (show i < r.gates.length from hi)]
  have gy (i : ℕ) (hi : i < n) : (T.getD (cs.length + i) (0, 0, 0)).2.1 = (r.gates.map (·.2.1)).getD i 0 := by
    rw [get i (by omega), if_pos hi]; simp [List.getElem?_eq_getElem (show i < r.gates.length from hi)]
  have gz (i : ℕ) (hi : i < n) : (T.getD (cs.length + i) (0, 0, 0)).2.2 =
      o.getD (at'.val + i) 0 + (r.gates.map (·.2.2)).getD i 0 := by
    rw [get i (by omega), if_pos hi]
    simp [List.getElem?_eq_getElem (show i < r.gates.length from hi), List.getD_eq_getElem?_getD, List.getElem?_drop]
  have px (i : ℕ) (hi : i < r.plain.length) : (T.getD (cs.length + (n + i)) (0, 0, 0)).1 = 0 := by
    rw [get (n + i) (by omega), if_neg (by omega)]
  have py (i : ℕ) (hi : i < r.plain.length) : (T.getD (cs.length + (n + i)) (0, 0, 0)).2.1 = 0 := by
    rw [get (n + i) (by omega), if_neg (by omega)]
  have pz (i : ℕ) (hi : i < r.plain.length) : (T.getD (cs.length + (n + i)) (0, 0, 0)).2.2 =
      o.getD (at'.val + n + i) 0 - r.plain.getD i 0 := by
    rw [get (n + i) (by omega), if_neg (by omega)]
    have e : n + i - r.gates.length = i := Nat.add_sub_cancel_left n i
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc, e]
  -- x and y take the gates' values.
  have lx := hgx.1; have ly := hgy.1; have lc := cx.1; have lcy := cy.1
  have ol : o.length ≤ Usize.max := ho.length ▸ opened.property
  have ln : (alloc.vec.Vec.len round.x).val = n := by simp [lx]; rfl
  have lp : (alloc.vec.Vec.len round.plain).val = r.plain.length := by simp [hgp.1]
  refine spec_bind (Rust.extend_spec' core.clone.CloneU32 clone_u32 c.x _ (by simp; omega)) fun v2 hv2 => ?_
  refine spec_bind (Rust.extend_spec' core.clone.CloneU32 clone_u32 c.y _ (by simp; omega)) fun v5 hv5 => ?_
  simp only [Rust.deref_val] at hv2 hv5
  have hx2 : Has v2.val (cs.length + n) fun i => (T.getD i (0, 0, 0)).1 := by
    rw [hv2]; exact (cx.congr fun i hi => by rw [left i hi]).append (hgx.congr fun i hi => (gx i hi).symm)
  have hy2 : Has v5.val (cs.length + n) fun i => (T.getD i (0, 0, 0)).2.1 := by
    rw [hv5]; exact (cy.congr fun i hi => by rw [left i hi]).append (hgy.congr fun i hi => (gy i hi).symm)
  -- z takes the gates' claims.
  refine spec_bind (index_loop _ (fun k (p : field.Shares × field.Shares) => p.2 = round.l ∧
      Has p.1.val (cs.length + k) fun i => (T.getD i (0, 0, 0)).2.2)
    (fun s => Has s.val (cs.length + n) fun i => (T.getD i (0, 0, 0)).2.2) _ _ _ (by simp)
    ⟨rfl, by have e0 : (0#usize).val = 0 := rfl; rw [e0, Nat.add_zero]; exact cz.congr fun i hi => by rw [left i hi]⟩ ?_ ?_) fun s2 hs2 => ?_
  · rintro i it it' ⟨s, s1⟩ hi e ⟨rfl, hs⟩
    have hi' : i.val < n := by simp at hi; omega
    simp only [check.Claims.add_loop0.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    refine spec_bind (read_slice ho.reads hk (by omega)) fun a ha => spec_bind (read_vec hgl.reads rfl hi') fun b hb =>
      spec_bind (add_is ha hb) fun d hd => spec_bind (push_has hs (hd.of_eq (gz i.val hi').symm) (by omega)) fun s' hs' => ?_
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [Nat.add_assoc] using hs'⟩
  · rintro it it' ⟨s, s1⟩ e ⟨-, hs⟩
    simp only [check.Claims.add_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ln ▸ hs⟩
  -- Then one claim for each plain value.
  refine spec_bind (index_loop _ (fun k (p : alloc.vec.Vec U32 × alloc.vec.Vec U32 × field.Shares) =>
      Has p.1.val (cs.length + n + k) (fun i => (T.getD i (0, 0, 0)).1) ∧
      Has p.2.1.val (cs.length + n + k) (fun i => (T.getD i (0, 0, 0)).2.1) ∧
      Has p.2.2.val (cs.length + n + k) fun i => (T.getD i (0, 0, 0)).2.2)
    (fun p => Has p.1.val T.length (fun i => (T.getD i (0, 0, 0)).1) ∧ Has p.2.1.val T.length (fun i => (T.getD i (0, 0, 0)).2.1) ∧
      Has p.2.2.val T.length fun i => (T.getD i (0, 0, 0)).2.2) _ _ _ (by simp) ⟨hx2, hy2, hs2⟩ ?_ ?_)
    fun p hp => (spec_ok _).2 (claimsAre_iff.2 hp)
  · rintro i it it' ⟨v3, v4, s⟩ hi e ⟨h3, h4, hs⟩
    have hi' : i.val < r.plain.length := lp ▸ hi
    simp only [check.Claims.add_loop1.body, e, bind_tc_ok]
    refine spec_bind (push_has h3 (is_zero.of_eq (by rw [Nat.add_assoc]; exact (px i.val hi').symm)) (by omega)) fun v3' h3' =>
      spec_bind (push_has h4 (is_zero.of_eq (by rw [Nat.add_assoc]; exact (py i.val hi').symm)) (by omega)) fun v4' h4' => ?_
    step as ⟨k1, hk1⟩
    step as ⟨k2, hk2⟩
    refine spec_bind (read_slice ho.reads (k := at'.val + n + i.val) (by rw [hk2, hk1, ln]) (by omega)) fun a ha => spec_bind (read_vec hgp.reads rfl hi') fun b hb =>
      spec_bind (sub_is ha hb) fun d hd => spec_bind (push_has hs (hd.of_eq ?_) (by omega)) fun s' hs' => ?_
    · rw [show cs.length + n + i.val = cs.length + (n + i.val) by omega, pz i.val hi']
    · exact (spec_ok _).2 ⟨_, rfl, h3', h4', hs'⟩
  · rintro it it' ⟨v3, v4, s⟩ e ⟨h3, h4, hs⟩
    simp only [check.Claims.add_loop1.body, e, bind_tc_ok]
    have : cs.length + n + (alloc.vec.Vec.len round.plain).val = T.length := by rw [lp, hT]
    rw [this] at h3 h4 hs
    exact (spec_ok _).2 ⟨_, rfl, h3, h4, hs⟩
/-- Adding a round's claims: one for each gate, `x y = opened + l`, then one for each plain value, `0 · 0 = opened - v`. -/
@[step] theorem claims_add_spec [Ext] {c : check.Claims} {cs : List (Claim Fq)} {round : circuit.Round} {r : Round Fq}
    {opened : Slice U32} {o : List Fq} {at' : Usize} (hc : ClaimsAre c cs) (hr : RoundIs round r) (ho : Holds opened.val o)
    (hn : at'.val + r.gates.length + r.plain.length ≤ o.length) (hl : cs.length + r.gates.length + r.plain.length < 2 ^ 31) :
    check.Claims.add c round opened at' ⦃ c' => ClaimsAre c' (cs ++ (gatesOf r).mapIdx fun i g =>
      (g.1, g.2.1, held ((o.drop at'.val).getD i 0) g.2.2)) ⦄ := claims_add hc hr ho hn hl
end Refine.Gyre
