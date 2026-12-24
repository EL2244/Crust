import Refine.SeedEngineFirm.Proof.Sheet.Run.Wanted
/-! # The vectors that have rows -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
open Vectors
variable {B : Plan} {r : ℕ} {l : Load} {c : Scene} {lines : List ℕ}

variable {U : Slice Bool} {X : Slice Place}
/-- The marks of the places under the lines, and the places of the check. -/
def Marked (c : Scene) (lines : List ℕ) (U : Slice Bool) (X : Slice Place) : Prop := U.val.length = c.P.steps.val.length ∧
  (∀ q < c.P.steps.val.length, (U.val[q]! = true ↔ ∃ i ∈ lines, Below (step c.P q) (line c.P i))) ∧ nats X.val = c.whole
theorem taken_spec (W : Words64) (h : Online c.P) (h1 : 1 ≤ r) (h2 : r ≤ rounds c.P) (M : Marked c lines U X) (all : Slice program.firm.Load)
    (ha : List.Forall₂ IsLoad all.val (loads c.P r)) (j : Usize) (hj : j.val = c.j) (j32 : c.j < 32) (u) (hu : u.val.length < 2 ^ 60) :
    firm.account.course.taken c.P all (U, X) j u ⦃ o v => nats o.val = c.taken lines r ∧ More u v (2 ^ 49)
      ((c.taken lines r).flatMap fun i => ((loads c.P r)[i]!.places c.P).flatMap fun a => readsOf (step c.P a.1)) ⦄ := by
  unfold firm.account.course.taken firm.account.course.taken_loop
  have la := ha.length_eq
  have := all.property
  have total := places_total h h1 h2
  simp only [uncurry_apply_pair]
  refine index_loop _ (fun k (y : alloc.vec.Vec Wire × alloc.vec.Vec Usize) => nats y.2.val = (List.range k).filter (c.Taken lines r) ∧
    More u y.1 (40 * (((loads c.P r).take k).map fun l => (l.places c.P).length).sum) (((List.range k).filter (c.Taken lines r)).flatMap fun i =>
      ((loads c.P r)[i]!.places c.P).flatMap fun a => readsOf (step c.P a.1))) _ _ _ _ (by simp) ⟨rfl, More.refl u⟩ ?_ ?_
  · rintro i it it' ⟨v, o⟩ hi e ⟨k1, k2⟩
    dsimp only at k1 k2
    have hi' : i.val < all.val.length := by simpa using hi
    have lt : i.val < (loads c.P r).length := la ▸ hi'
    have K := h.kind h1 h2 (List.getElem_mem lt)
    have A : IsLoad all.val[i.val] (loads c.P r)[i.val] := (List.forall₂_iff_get.1 ha).2 _ hi' lt
    have sum := (((loads c.P r).take_sublist (i.val + 1)).map fun l => (l.places c.P).length).sum_le_sum (by simp)
    have lo : o.val.length ≤ i.val := by rw [← nats_length, k1]; exact (List.length_filter_le ..).trans (by simp)
    rw [Signers.take_snoc lt, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at sum
    simp only [firm.account.course.taken_loop.body, e, bind_tc_ok, List.range_succ, List.filter_append, List.flatMap_append, Signers.take_snoc lt,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    step as ⟨a, ea⟩
    subst ea
    step with places_spec K A as ⟨s, hs⟩
    have ls : s.val.length = ((loads c.P r)[i.val].places c.P).length := by rw [← hs, List.length_map]
    have inside : ∀ k (hk : k < s.val.length), (s.val[k]).1.val < c.P.steps.val.length := fun k hk =>
      (K.places.2 _ (hs ▸ List.mem_map_of_mem (List.getElem_mem hk))).1
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∃ a ∈ (loads c.P r)[i.val].places c.P, a.1 ∈ c.whole ∨ ∃ n ∈ lines, Below (step c.P a.1) (line c.P n))
      ?_ fun b hb => ?_
    · unfold firm.account.course.touches firm.account.course.touches_loop
      refine index_loop _ (fun k b => b = true ↔ ∃ a ∈ ((loads c.P r)[i.val].places c.P).take k, a.1 ∈ c.whole ∨ ∃ n ∈ lines, Below (step c.P a.1) (line c.P n))
        _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro k it it' b hk e hb
        have hk' : k.val < s.val.length := by simpa using hk
        have : k.val < s.deref.val.length := by simpa using hk
        have q := inside _ hk'
        simp only [firm.account.course.touches_loop.body, e, bind_tc_ok]
        step as ⟨x, y, z, ex⟩
        have ex : s.val[k.val] = (x, y, z) := by simpa using ex.symm
        rw [ex] at q
        have : x.val < U.val.length := M.1 ▸ q
        step as ⟨m, hm⟩
        refine spec_bind (Pₘ := fun z : Bool => z = true ↔ m = true ∨ x.val ∈ c.whole) (by
          split
          · rename_i k; simp [k]
          · rw [contains_eq _ (fun _ _ => rfl), spec_ok, ← M.2.2]; simp_all [nats, ← UScalar.eq_equiv]) fun z' hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [Bool.or_eq_true, hb, hz, Signers.take_snoc (ls ▸ hk'), hm, ← getElem!_pos U.val, M.2.1 _ q]
        simp only [← hs, List.getElem_map, ex, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_comm]
      · intro it it' b e hb
        simp only [firm.account.course.touches_loop.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ls])] at hb⟩
    have T : c.Taken lines r i.val ↔ (loads c.P r)[i.val].senders.testBit c.j ∧ b = true := by rw [hb, Scene.Taken, getElem!_pos (loads c.P r) _ lt]; rfl
    have skip : ¬ c.Taken lines r i.val → nats o.val = (List.range i.val).filter (c.Taken lines r) ++ [i.val].filter (c.Taken lines r) ∧ More u v
        (40 * ((((loads c.P r).take i.val).map fun l => (l.places c.P).length).sum + ((loads c.P r)[i.val].places c.P).length))
        ((((List.range i.val).filter (c.Taken lines r)).flatMap fun i => ((loads c.P r)[i]!.places c.P).flatMap fun a => readsOf (step c.P a.1)) ++
          ([i.val].filter (c.Taken lines r)).flatMap fun i => ((loads c.P r)[i]!.places c.P).flatMap fun a => readsOf (step c.P a.1)) :=
      fun n => ⟨by simp [k1, n], k2.of (by omega) (by simp [n])⟩
    split
    swap; · rename_i n; exact (spec_ok _).2 ⟨_, rfl, skip fun k => n (T.1 k).2⟩
    step as ⟨a, ea⟩
    subst ea
    step as ⟨x, hx, _⟩
    step as ⟨y, hy, _⟩
    have bit := has_bit hx hy
    rw [A.fields.2.2.2.1, hj] at bit
    split
    swap; · rename_i n; exact (spec_ok _).2 ⟨_, rfl, skip fun k => n (bit.2 (T.1 k).1)⟩
    have t := T.2 ⟨bit.1 ‹_›, ‹_›⟩
    step as ⟨o1, ho⟩
    refine spec_bind (Pₘ := fun x => More v x (40 * s.val.length) (((loads c.P r)[i.val].places c.P).flatMap fun a => readsOf (step c.P a.1))) ?_
      fun x hx => (spec_ok _).2 ⟨_, rfl, by simp [ho, ← k1, t, nats], (k2.trans hx).of (by omega) (by simp [t, lt])⟩
    unfold firm.account.course.all_reads firm.account.course.all_reads_loop
    refine index_loop _ (fun k x => More v x (40 * k) ((((loads c.P r)[i.val].places c.P).take k).flatMap fun a => readsOf (step c.P a.1))) _ _ _ _
      (by simp) (More.refl v) ?_ ?_
    · intro k it it' x hk e hx
      have hk' : k.val < s.val.length := by simpa using hk
      have : k.val < s.deref.val.length := by simpa using hk
      have q := inside _ hk'
      simp only [firm.account.course.all_reads_loop.body, e, bind_tc_ok]
      step as ⟨a, y, z, ex⟩
      have ex : s.val[k.val] = (a, y, z) := by simpa using ex.symm
      rw [ex] at q
      step as ⟨t, ht⟩
      obtain rfl : t = step c.P a.val := by rw [ht, step, getElem!_pos c.P.steps.val _ q]
      refine spec_bind (reads_spec W h q x (by have := hx.1; have := k2.1; omega)) fun x1 h1 => (spec_ok _).2 ⟨_, rfl, (hx.trans h1).of (by omega) fun w => ?_⟩
      rw [Signers.take_snoc (ls ▸ hk'), List.flatMap_append]; simp [← hs, ex]
    · intro it it' x e hx
      simp only [firm.account.course.all_reads_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ls]), show s.deref.len.val = s.val.length by simp] at hx⟩
  · rintro it it' ⟨v, o⟩ e ⟨k1, k2⟩
    simp only [firm.account.course.taken_loop.body, e, bind_tc_ok, spec_ok]
    rw [show all.len.val = (loads c.P r).length from la, List.take_length] at *
    exact ⟨_, rfl, k1, k2.of (by omega) fun _ => Iff.rfl⟩

/-- The course of the code is that of the scene. -/
structure IsCourse (c : Scene) (lines : List ℕ) (last : ℕ) (k : Course) : Prop where
  plan : k.plan = c.P ∧ k.flat = c.flat
  check : k.check.map (·.val) = c.check ∧ k.commit.val = c.commit ∧ nats k.whole.val = c.whole
  rounds : k.rounds.val.length = last ∧ ∀ r (h : r < k.rounds.val.length),
    List.Forall₂ IsLoad k.rounds.val[r].all.val (loads c.P (r + 1)) ∧ nats k.rounds.val[r].taken.val = c.taken lines (r + 1)
theorem flat_spec (c : Scene) : firm.account.course.flat c.P ⦃ x => x = c.flat ⦄ := by
  unfold firm.account.course.flat firm.account.course.flat_loop
  rw [Clone.plan, bind_tc_ok]
  refine spec_mono (set_loop (fun x : Plan => x.steps.val) _ (fun i s => s = { step c.P i with dot := none, inner := none }) (fun x => x = { c.P with steps := x.steps })
    _ _ c.P (Nat.zero_le _) le_rfl rfl ?_ ?_) fun x ⟨k1, k0, k2, _⟩ => ?_
  · intro i it it' x _ hi e hl hx same
    have : i.val < x.steps.val.length := by rw [hl]; simpa using hi
    simp only [firm.account.course.flat_loop.body, e, bind_tc_ok, firm.account.course.drop_dots]
    step as ⟨s, back, hs, hb⟩
    exact ⟨_, _, rfl, by rw [hb, alloc.vec.Vec.set_val_eq], by rw [hs, ← getElem!_pos x.steps.val, same]; rfl, by rw [hx]⟩
  · intro it it' x e
    simp [firm.account.course.flat_loop.body, e]
  · rw [k0, Scene.flat]
    refine congrArg (fun v => { c.P with steps := v }) (Mirror.vec_eq (List.ext_getElem (k1.trans (List.length_map _).symm) fun i a b => ?_))
    rw [← getElem!_pos x.steps.val, k2 i (Nat.zero_le _) (by simpa using b), List.getElem_map, step, getElem!_pos c.P.steps.val]
theorem course_spec (W : Words64) (h : Online c.P) (s : Sheet) (hj : s.j.val = c.j) (j32 : c.j < 32) (x : Slice Usize) (hx : ∀ i ∈ nats x.val, i < c.P.lines.val.length)
    (hl : x.val.length < cap) (k : Option Usize) (hk : c.check = k.map (·.val)) (lt : ∀ n ∈ c.check, n < (tallies c.P).length) (done : Usize) :
    firm.account.sheet.Sheet.course s c.P x k done ⦃ y => let last := min done.val (rounds c.P)
      if c.commit ≤ last then ∃ a v, y = .Ok (a, v) ∧ IsCourse c (nats x.val) last a ∧ ∀ w, w ∈ nats v.val ↔ w ∈ c.wanted (nats x.val) last
      else y = .Err .Order ⦄ := by
  unfold firm.account.sheet.Sheet.course
  have few := h.facts.2.2.1
  simp only [cap] at hl
  step with under_spec W h x hx hl (alloc.vec.Vec.new _) rfl as ⟨U, v1, u1, u2, u3⟩
  refine spec_bind (checked_spec W h k hk lt v1 (by have := u3.1; simp at this; omega)) fun ⟨⟨commit, X⟩, v2⟩ ⟨c1, c2, c3⟩ => ?_
  simp only [uncurry_apply_pair] at c1 c2 c3 ⊢
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun l : Usize => l.val = min done.val (rounds c.P)) (by split <;> step* <;> scalar_tac) fun last hlast => ?_
  rw [← hlast]
  split
  · simp only [if_neg (show ¬ c.commit ≤ last.val by scalar_tac)]; exact (spec_ok _).2 rfl
  simp only [if_pos (show c.commit ≤ last.val by scalar_tac)]
  have M : Marked c (nats x.val) U.deref X.deref := ⟨by simpa using u1, by simpa using u2, by simpa using c2⟩
  have k2 := u3.trans c3
  have l2 : v2.val.length < 2 ^ 40 := by have := k2.1; simp [cap] at this; omega
  unfold firm.account.course.rounds firm.account.course.rounds_loop
  simp only [uncurry_apply_pair, bind_assoc]
  step as ⟨e, he⟩
  refine spec_bind (index_loop _ (fun r (y : alloc.vec.Vec Wire × alloc.vec.Vec Round) => y.2.val.length + 1 = r ∧ (∀ i (hi : i < y.2.val.length),
    List.Forall₂ IsLoad y.2.val[i].all.val (loads c.P (i + 1)) ∧ nats y.2.val[i].taken.val = c.taken (nats x.val) (i + 1)) ∧ More v2 y.1 (2 ^ 49 * (r - 1))
    ((List.range' 1 (r - 1)).flatMap fun r => (c.taken (nats x.val) r).flatMap fun i => ((loads c.P r)[i]!.places c.P).flatMap fun a => readsOf (step c.P a.1)))
    (fun y => y.1.val.length = last.val ∧ (∀ i (hi : i < y.1.val.length), List.Forall₂ IsLoad y.1.val[i].all.val (loads c.P (i + 1)) ∧
      nats y.1.val[i].taken.val = c.taken (nats x.val) (i + 1)) ∧ ∀ w, w ∈ nats y.2.val ↔ w ∈ c.wanted (nats x.val) last.val) _ _ _ (by simp; omega)
    ⟨rfl, nofun, More.refl v2⟩ ?_ ?_) fun ⟨o, v⟩ ⟨k1, k3, k4⟩ => ?_
  · rintro r it it' ⟨v, o⟩ hr e' ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have r2 : r.val ≤ rounds c.P := by omega
    have := Nat.mul_le_mul_left (2 ^ 49) (show r.val - 1 ≤ 256 by omega)
    simp only [firm.account.course.rounds_loop.body, e', bind_tc_ok]
    step with ((loads_holds W c.P h.laid).2.2 r (by omega) r2).1 as ⟨all, ha⟩
    refine spec_bind (taken_spec W h (by omega) r2 M all.deref (by simpa using ha) s.j hj j32 v (by have := a3.1; omega)) fun ⟨t, v'⟩ ⟨t1, t2⟩ => ?_
    simp only [uncurry_apply_pair] at t1 t2 ⊢
    have := usize_big
    step as ⟨o1, ho⟩
    refine ⟨_, rfl, by simp [ho, a1], fun i hi => ?_, (a3.trans t2).of (by rw [← a1]; simp; omega) fun w => ?_⟩
    · simp only [ho, List.getElem_append]
      split
      · exact a2 i ‹_›
      · obtain rfl : i = o.val.length := by simp [ho] at hi; omega
        simp only [Nat.sub_self, List.getElem_singleton, a1]; exact ⟨ha, t1⟩
    · rw [← a1, Nat.add_sub_cancel, Nat.add_sub_cancel, List.range'_concat, List.flatMap_append]; simp [Nat.add_comm]
  · rintro it it' ⟨v, o⟩ e' ⟨a1, a2, a3⟩
    simp only [firm.account.course.rounds_loop.body, e', bind_tc_ok, spec_ok]
    rw [he, Nat.add_sub_cancel] at a3
    exact ⟨_, rfl, by dsimp only at a1 ⊢; omega, a2, fun w => by rw [(k2.trans a3).2]; simp [Scene.wanted, readsOf, or_assoc, show nats ([] : List Wire) = [] from rfl]⟩
  · simp only [uncurry_apply_pair]
    step with flat_spec c as ⟨f, hf⟩
    exact ⟨_, _, rfl, ⟨⟨rfl, hf⟩, ⟨hk.symm, c1, c2⟩, k1, k3⟩, k4⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run
