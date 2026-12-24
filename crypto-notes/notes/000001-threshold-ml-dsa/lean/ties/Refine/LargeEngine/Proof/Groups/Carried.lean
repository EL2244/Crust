import Refine.LargeEngine.Proof.Groups.Facts
/-! # The calls roles, carried and pads -/
noncomputable section
namespace Refine.LargeEngine.Proof.Threes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs Setup
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem label_salt : Label "large-engine/group-salt" := by unfold Label; decide
theorem label_name : Label "large-engine/group-name" := by unfold Label; decide
theorem label_key : Label "large-engine/group-key" := by unfold Label; decide
theorem label_send : Label "large-engine/group-send" := by unfold Label; decide
theorem label_hash : Label "large-engine/group-hash" := by unfold Label; decide
theorem label_both : Label "large-engine/group-both" := by unfold Label; decide
theorem label_echo : Label "large-engine/group-echo" := by unfold Label; decide
/-- Lists of numbers, read as numbers. -/
def rows (v : alloc.vec.Vec (alloc.vec.Vec Usize)) : List (List ℕ) := v.val.map fun x => nats x.val
theorem rows_count {v : alloc.vec.Vec (alloc.vec.Vec Usize)} {n : ℕ} {f : ℕ → List ℕ} (e : rows v = (List.range n).map f) : v.val.length = n := by
  simpa [rows] using congrArg List.length e
theorem rows_at {v : alloc.vec.Vec (alloc.vec.Vec Usize)} {n : ℕ} {f : ℕ → List ℕ} (e : rows v = (List.range n).map f) {i : ℕ}
    (h : i < v.val.length) : nats v.val[i].val = f i := by
  have := congrArg (·[i]?) e
  simpa [rows, h, rows_count e ▸ h] using this
theorem rows_set {v : alloc.vec.Vec (alloc.vec.Vec Usize)} {n : ℕ} {f : ℕ → List ℕ} (e : rows v = (List.range n).map f)
    (l : Usize) (a : alloc.vec.Vec Usize) : rows (v.set l a) = (List.range n).map (Function.update f l.val (nats a.val)) := by
  have : rows (v.set l a) = (rows v).set l.val (nats a.val) := by simp [rows, List.map_set]
  rw [this, e]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_set, Function.update_apply, eq_comm]
/-- The list of groups as the call gives it. -/
def Lists (all : alloc.vec.Vec (Array U8 3#usize)) (n j : ℕ) : Prop := all.val.map (fun g => nats g.val) = groupsOf n j
theorem Lists.count {all n j} (h : Lists all n j) : all.val.length = (groupsOf n j).length := by simpa using congrArg List.length h
theorem Lists.at {all n j} (h : Lists all n j) {i : ℕ} (hi : i < all.val.length) : nats all.val[i].val = (groupsOf n j)[i]! := by
  rw [← h, getElem!_pos _ i (by simpa using hi)]; simp
theorem group_bytes (l : List U8) : bytes l = (nats l).flatMap (le 1) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [bytes_cons, ih, nats, nats, List.map_cons, List.flatMap_cons, le_one]; rfl

theorem vec_copy (v : alloc.vec.Vec Usize) : alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

variable [W : Fact Words64]
theorem roles_spec (g : Array U8 3#usize) : groups.roles g ⦃ r => nats r.val = [role (nats g.val) 0, role (nats g.val) 1, role (nats g.val) 2] ⦄ := by
  have := umax
  obtain ⟨x, y, z, e⟩ : ∃ x y z, g.val = [x, y, z] := List.length_eq_three.1 g.property
  have cast (u : U8) : (UScalar.cast .Usize u).val = u.val := by simp
  have get (i : ℕ) (h : i < g.val.length) : (g.val[i]).val = (nats g.val)[i]! := by rw [getElem!_pos _ i (by simpa using h)]; simp [nats]
  unfold groups.roles
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨s, hs⟩
  step as ⟨c, hc⟩
  step as ⟨s', hs'⟩
  step as ⟨f, hf⟩
  have ef : f.val = (nats g.val).sum % 3 := by simp [hf, hs', hs, ha, hb, hc, e, nats, Nat.add_assoc]
  step as ⟨r0, h0⟩
  step as ⟨f1, hf1⟩
  step as ⟨f1', hf1'⟩
  step as ⟨r1, h1⟩
  step as ⟨f2, hf2⟩
  step as ⟨f2', hf2'⟩
  step as ⟨r2, h2⟩
  simp only [Array.make, Array.from_val, nats, List.map_cons, List.map_nil, cast, h0, h1, h2, get, role]
  simp only [nats] at ef
  simp only [← ef, hf1', hf2', hf1, hf2, Nat.add_zero, Nat.mod_eq_of_lt (show f.val < 3 by omega)]
/-- The roles of the group at place i. -/
theorem roles_step {all n j} (h : Lists all n j) (i : Usize) (hi : i.val < all.val.length) : groups.roles all.val[i.val] ⦃ r =>
    (r.val[0]'(by simp)).val = role (groupsOf n j)[i.val]! 0 ∧ (r.val[1]'(by simp)).val = role (groupsOf n j)[i.val]! 1 ∧
    (r.val[2]'(by simp)).val = role (groupsOf n j)[i.val]! 2 ⦄ := by
  refine spec_mono (roles_spec _) fun r hr => ?_
  obtain ⟨x, y, z, e⟩ : ∃ x y z, r.val = [x, y, z] := List.length_eq_three.1 r.property
  rw [h.at hi] at hr
  simpa [e, nats] using hr
/-- The groups whose key goes from j to v, or from v to j. -/
def carry (n j : ℕ) (sends : Bool) (v : ℕ) : List ℕ := if sends then carriedBy n j j v else carriedBy n j v j
theorem carried_spec (n j : Usize) (sends : Bool) (h : 2 ≤ n.val) (h' : n.val ≤ 256) (hj : j.val < n.val) :
    groups.carried n j sends ⦃ r => rows r = (List.range n.val).map (carry n.val j.val sends) ⦄ := by
  have := umax; have := groups_small hj h'
  unfold groups.carried
  step as ⟨all, ha, _⟩
  have ha : Lists all n.val j.val := ha
  have la := ha.count
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneUsize) (alloc.vec.Vec.new Usize) n
    (vec_copy _) as ⟨out, ho, _⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ → Bool, p = fun v i => decide (role (groupsOf n.val j.val)[i]! 0 = (if sends then j.val else v) ∧
    role (groupsOf n.val j.val)[i]! 2 = if sends then v else j.val) := ⟨_, rfl⟩
  unfold groups.carried_loop
  refine index_loop _ (fun k x => rows x = (List.range n.val).map fun v => (List.range k).filter (p v)) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [rows, ho, nats]
  · intro i it it' x hi e hx
    have hi : i.val < all.val.length := by simpa using hi
    have lx := rows_count hx
    have ro := roles_at (la ▸ hi) hj
    simp only [groups.carried_loop.body, e, bind_tc_ok]
    step as ⟨g, hg⟩
    subst hg
    step with roles_step ha i hi as ⟨r, r0, r1, r2⟩
    step as ⟨a, ea⟩
    step as ⟨c, ec⟩
    rw [← ea] at r0; rw [← ec] at r2
    dsimp only at ro
    rw [← r0, ← r2] at ro
    obtain ⟨m, pick, hm⟩ : ∃ m : Usize, (if sends = true then ok a else ok c : Result Usize) = ok m ∧ m.val = if sends then a.val else c.val := by
      split <;> exact ⟨_, rfl, rfl⟩
    rw [pick, bind_tc_ok]
    split <;> rename_i d
    · have d : (if sends then a.val else c.val) = j.val := by rw [← d, hm]
      step as ⟨s, hs⟩
      step with Usize.sub_spec (x := s) (y := j) (by split at d <;> omega) as ⟨v, hv⟩
      have v1 : v.val < x.val.length := by split at d <;> omega
      step as ⟨y, back, hy, hb⟩
      have ey := rows_at hx v1
      have ly : y.val.length ≤ i.val := by rw [hy, ← nats_length, ey]; exact (List.length_filter_le ..).trans (by simp)
      step as ⟨y', hy'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb, rows_set hx]
      refine List.map_congr_left fun u _ => ?_
      have : p u i.val = decide (u = v.val) := by
        rw [hp]; dsimp only; rw [← r0, ← r2, decide_eq_decide]
        cases sends <;> simp only [Bool.false_eq_true, ↓reduceIte] at d ⊢ <;> omega
      rw [List.range_succ, List.filter_append, List.filter_singleton, this, Function.update_apply]
      split <;> rename_i c'
      · rw [hy', nats_append, hy, ey, c']; simp [nats]
      · simp [c']
    · refine (spec_ok _).2 ⟨_, rfl, hx.trans (List.map_congr_left fun u _ => ?_)⟩
      have : p u i.val = false := by
        rw [hp]; dsimp only; rw [← r0, ← r2, decide_eq_false_iff_not]
        cases sends <;> simp [UScalar.eq_equiv] at d hm ⊢ <;> omega
      rw [List.range_succ, List.filter_append, List.filter_singleton, this]; simp
  · intro it it' x e hx
    simp only [groups.carried_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx.trans (List.map_congr_left fun u _ => ?_)⟩
    rw [carry, carried_eq, carried_eq, hp, vec_len_val, la]
    cases sends <;> rfl
theorem pads_spec (s : groups.Setup) (a b : Usize) {n : ℕ} {pair : ℕ → Bytes} (e : keyList s.keys.pairs = (List.range n).map pair)
    (h : s.keys.me.val ≤ a.val + b.val) (h' : a.val + b.val - s.keys.me.val < n) (small : a.val + b.val < 2 ^ 32) : groups.Setup.pads s a b ⦃ r =>
      Gives r (prf (pair (a.val + b.val - s.keys.me.val)) "large-engine/group-send" (bytes s.keys.«name».val ++ two a.val b.val)) 0 ⦄ := by
  have := umax; have := keys_count e
  unfold groups.Setup.pads
  step as ⟨i, hi⟩
  step as ⟨l, hl⟩
  step as ⟨k, hk⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (prf_spec k _ _ label_send) fun r hr => ?_
  rw [hk, key_at e, hl, hi] at hr
  simpa [joined, parts, Array.make, ← two_cast] using hr

end Refine.LargeEngine.Proof.Threes
