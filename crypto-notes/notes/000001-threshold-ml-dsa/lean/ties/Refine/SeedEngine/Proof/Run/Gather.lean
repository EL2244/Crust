import Refine.SeedEngine.Proof.Run.Part
/-! # A run: the parts before their pads -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}
namespace Gather

/-- The target sends a part for the place. -/
def Due (x : Party) (p : ℕ) : Prop := Sends (step x.plan p) x.me ∧ (step x.plan p).packed = none
theorem padBytes_le {ring : Ring} (h : RingOk ring) (c : ℕ) : padBytes ring c ≤ 1312 * c := by
  have := ringBytes_le h c
  unfold padBytes
  split <;> omega
/-- After a refusal the core stands, on a memory with the same public vectors. -/
def Left (r : run.Run) (x : Party) : Prop := ∃ m : Mem, m.publics = x.mem.publics ∧ Core r { x with mem := m }

theorem others_bit {U V a b c d : U32} {j : ℕ} (hj : j < 32) (ha : a.val = 1 <<< j % U32.size) (hb : b = ~~~a)
    (hc : c.val = (U &&& b).val) (hd : d.val = (V ||| c).val) (i : ℕ) :
    d.val.testBit i ↔ V.val.testBit i ∨ (i ≠ j ∧ U.val.testBit i) := by
  have m := without_eq hj ha hb hc
  rw [hd, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
  refine or_congr_right ?_
  by_cases g : i < 32
  · have : i ∈ members c.val ↔ i ∈ (members U.val).erase j := by rw [m]
    simpa [members, g] using this
  · have f (z : U32) : z.val.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le z.bv.isLt (Nat.pow_le_pow_right (by norm_num) (by simpa using Nat.le_of_not_lt g)))
    simp [f]

theorem gather_spec (W : Words64) (h : Regular x.plan) (R : Core r x) (hz : Powers x.plan r.z.val) (p : Usize) (hp : p.val < x.plan.steps.val.length)
    (hf : Sends (step x.plan p.val) x.me → ∀ f ∈ (step x.plan p.val).form,
      ∀ a ∈ reads f ++ dotWires (step x.plan p.val) ++ nats (step x.plan p.val).parts.val, (x.mem.points a).There)
    (lt : x.mem.stars.length < 2 ^ 60) {l : List ℕ} {v : List Vec} {m : run.Mine} (G : Gathered x l v m) (hl : l.length < cap)
    (hs : ((l ++ [p.val]).map fun p => (step x.plan p).count.val).sum < cap) :
    run.Run.gather r p m ⦃ o r' m' => Frame r r' ∧
      if ((step x.plan p.val).packed.isSome → ∀ a ∈ (step x.plan p.val).mask, (x.mem.points a.val).There) ∧
          (Due x p.val → Own x.mem (step x.plan p.val) (x.mem.handed p.val)) then
        o = .Ok () ∧ if Due x p.val then Core r' (more (x.hand p.val .none) (keptStar x.mem.points (step x.plan p.val))) ∧
          Gathered x (l ++ [p.val]) (v ++ [partAt x.plan x.me x.mem (step x.plan p.val) (x.mem.handed p.val)]) m' else r' = r ∧ m' = m
      else o = .Err .Order ∧ Left r' x ⦄ := by
  have me := R.me_lt32 h
  have um := umax W
  have ce := cap_eq
  have hc : (step x.plan p.val).count.val < cap := (h.steps _ hp).2.2.1
  have sa : cell r.plan.steps p ⦃ t => t = step x.plan p.val ⦄ := by rw [R.fixed.1]; exact step_at p hp
  unfold run.Run.gather
  step with sa as ⟨t, ht⟩
  step with sa as ⟨t1, ht1⟩
  subst ht ht1
  refine ite_spec (fun g => ?_) fun g => ?_
  · have g : (step x.plan p.val).packed.isSome := g
    have nd : ¬ Due x p.val := fun d => by simp [d.2] at g
    step with sa as ⟨t, ht⟩
    subst ht
    step with masked_spec h R.store hp as ⟨b, hb⟩
    refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ?_
    · refine (spec_ok _).2 ⟨.refl _, ?_⟩
      simp only [nd, ← hb, c]
      simp
    · refine ⟨.refl _, ?_⟩
      simp only [nd, ← hb, g, c]
      have : Left r x := ⟨_, rfl, R⟩
      simpa using this
  have g : (step x.plan p.val).packed = none := by
    cases e : (step x.plan p.val).packed
    · rfl
    · exact (g (by rw [e]; rfl)).elim
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have bit := bit_one ha hb
  rw [R.fixed.2.1] at bit
  refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ?_
  swap
  · have nd : ¬ Due x p.val := fun d => c (UScalar.eq_of_val_eq (by rw [bit, show _ = true from d.1]; rfl))
    exact ⟨.refl _, by simp [nd, g]⟩
  have sd : Sends (step x.plan p.val) x.me := by
    have : b.val = 1 := by rw [c]; rfl
    unfold Sends
    cases e : (step x.plan p.val).senders.val.testBit x.me <;> simp_all
  have due : Due x p.val := ⟨sd, g⟩
  step with part_spec W h R hz p hp (valued h hp) (hf sd) lt as ⟨o, r1, f1, ks, ek, R1, go⟩
  by_cases own : Own x.mem (step x.plan p.val) (x.mem.handed p.val)
  swap
  · rw [Gave, if_neg own] at go
    subst go
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fromRes]
    refine (spec_ok _).2 ⟨f1, ?_⟩
    simp only [due, own]
    have : Left r1 x := ⟨(more (x.hand p.val .none) ks).mem, rfl, R1⟩
    simpa using this
  rw [Gave, if_pos own] at go
  obtain rfl := ek own
  obtain ⟨q, rfl, hq⟩ := go
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have l1 : m.places.val.length = l.length := by simpa using congrArg List.length G.places
  have l2 := G.parts.1
  have room := G.room
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
  step as ⟨i2, hi2⟩
  have key : (if ((step x.plan p.val).senders != i2) = true then (do
      let i3 ← terms.Part.pad_bytes q
      let i4 ← m.room + i3
      ok { m with room := i4 }) else ok m : Result run.Mine) ⦃ m1 => m1.places = m.places ∧ m1.parts = m.parts ∧ m1.others = m.others ∧
        m1.room.val ≤ m.room.val + 1312 * (step x.plan p.val).count.val ⦄ := by
    refine ite_spec (fun _ => ?_) fun _ => (spec_ok _).2 ⟨rfl, rfl, rfl, by omega⟩
    step with (padsParts_holds W _ _ q _ hc hq).1 as ⟨i3, hi3⟩
    have := padBytes_le (h.sized hp).ring (step x.plan p.val).count.val
    step as ⟨i4, hi4⟩
    omega
  step with key as ⟨m1, e1, e2, e3, e4⟩
  rw [e1, e2, e3]
  step as ⟨u, hu⟩
  step as ⟨u1, hu1⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have ob := others_bit me hi3 hi4 hi5 hi6
  rw [if_pos ⟨by simp [g], fun _ => own⟩, if_pos due]
  refine ⟨f1, R1, by dsimp only; rw [hu1, nats_append, G.places]; rfl, ⟨by simp [hu, l2], by simp [G.parts.2.1], fun i hi => ?_⟩, fun j => ?_, ?_⟩
  · simp only [hu, List.length_append, List.length_singleton] at hi ⊢
    have l3 := G.parts.2.1
    by_cases c : i < m.parts.val.length
    · have := G.parts.2.2 i c
      rw [List.getElem_append_left c]
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (l2 ▸ c), List.getElem?_append_left (l3 ▸ l2 ▸ c)] using this
    · obtain rfl : i = l.length := by omega
      rw [List.getElem_append_right (by omega)]
      simpa [List.getElem!_eq_getElem?_getD, l2, List.getElem?_append_right l3.le, l3] using hq
  · rw [ob, G.others, R.fixed.2.1]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, and_or_left]
    rfl
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- The state after the parts of the places l. -/
def cleared (x : Party) (l : List ℕ) : Party := { x with
  mem.handed := fun p => if p ∈ l then .none else x.mem.handed p
  mem.stars := x.mem.stars ++ (l.map (step x.plan)).flatMap (keptStar x.mem.points) }
theorem cleared_le (l : List ℕ) : (cleared x l).mem.stars.length ≤ x.mem.stars.length + l.length := by
  have := List.sum_le_card_nsmul ((l.map (step x.plan)).map fun t => (keptStar x.mem.points t).length) 1 fun a ha => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha; exact keptStar_le ..
  simp only [cleared, List.length_append, List.length_flatMap]
  simpa using this
theorem cleared_hand (l : List ℕ) (p : ℕ) :
    more ((cleared x l).hand p .none) (keptStar x.mem.points (step x.plan p)) = cleared x (l ++ [p]) := by
  simp only [cleared, Party.hand, more, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton, List.append_assoc]
  congr 2
  funext q
  by_cases e : q = p <;> simp [e]
end Gather
open Gather

theorem gather_all_spec (W : Words64) (hP : Regular x.plan) (R : Core r x) (hz : Powers x.plan r.z.val) (hd : x.done < rounds x.plan)
    (need : ∀ p ∈ places x.plan (x.done + 1), Sends (step x.plan p) x.me → ∀ f ∈ (step x.plan p).form,
      ∀ w ∈ reads f ++ dotWires (step x.plan p) ++ nats (step x.plan p).parts.val, (x.mem.points w).There) (lt : x.mem.stars.length < 2 ^ 57) (m : run.Mine) (hm : Gathered x [] [] m) :
    run.Run.gather_all r m ⦃ o r' m' => Frame r r' ∧ if ∃ p ∈ places x.plan (x.done + 1), ¬ x.Owed p then o = .Err .Order ∧ Left r' x
      else o = .Ok () ∧ Core r' (cleared x x.mine) ∧
        Gathered x x.mine (x.mine.map x.part) m' ⦄ := by
  have h1 : 1 ≤ x.done + 1 := by omega
  generalize hL : places x.plan (x.done + 1) = L at need
  have mine : x.mine = L.filter fun p => Due x p := by rw [Party.mine, hL]; exact List.filter_congr fun p _ => decide_eq_decide.2 Iff.rfl
  have nd : L.Nodup := hL ▸ (hP.places_sorted h1 hd).imp Nat.ne_of_lt
  have ra {r : run.Run} {l} (R : Core r (cleared x l)) : cell r.plan.rounds r.done ⦃ v => nats v.val = L ⦄ := by
    rw [show r.plan = x.plan from R.fixed.1, ← hL]
    exact places_at r.done R.view.2.1 h1 hd
  have R0 : Core r (cleared x []) := by simpa [cleared] using R
  unfold run.Run.gather_all
  step with ra R0 as ⟨v0, hv0⟩
  have l0 : v0.val.length = L.length := by simpa using congrArg List.length hv0
  unfold run.Run.gather_all_loop
  refine span_loop stepsSize _ (fun k (a : run.Run × run.Mine) => let l := (L.take k).filter fun p => Due x p
    (∀ p ∈ L.take k, x.Owed p) ∧ Core a.1 (cleared x l) ∧ Gathered x l (l.map x.part) a.2 ∧ Frame r a.1) _ _ _ _
    ⟨by simp, R0, hm, .refl _⟩ ?_ ?_
  · rintro i it it' ⟨r1, m1⟩ - hi e ⟨I1, I2, I3, I4⟩
    have hi : i.val < L.length := by simpa [l0] using hi
    dsimp only at I2 I3 I4
    simp only [run.Run.gather_all_loop.body, e, bind_tc_ok]
    step with ra I2 as ⟨v, hv⟩
    have lv : v.val.length = L.length := by simpa using congrArg List.length hv
    step as ⟨p, ep⟩
    have ep : p.val = L[i.val] := by simp [ep, ← hv, nats]
    have mem : p.val ∈ L := ep ▸ List.getElem_mem hi
    have hp := ((hP.mem_places h1 hd).1 (hL ▸ mem)).1
    have tk : L.take (i.val + 1) = L.take i.val ++ [p.val] := by rw [ep, List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    have new : p.val ∉ (L.take i.val).filter fun p => Due x p := fun c => by
      have := (nd.sublist (List.take_sublist (i.val + 1) L))
      rw [tk, List.nodup_append] at this
      exact this.2.2 _ (List.mem_filter.1 c).1 _ (List.mem_singleton_self _) rfl
    have sub : (((L.take i.val).filter fun p => Due x p) ++ [p.val]).Sublist (places x.plan (x.done + 1)) :=
      by rw [hL]; exact (List.filter_sublist.append_right _).trans (tk ▸ List.take_sublist (i.val + 1) L)
    have len := (sub.length_le.trans (hP.places_le h1 hd)).trans_lt hP.lengths.2.1
    have G' : Gathered (cleared x ((L.take i.val).filter fun p => Due x p)) _ _ m1 := ⟨I3.places, I3.parts, I3.others, I3.room⟩
    step with gather_spec W (x := cleared x _) hP I2 (by rw [I4]; exact hz) p hp (need _ mem)
      ((cleared_le _).trans_lt (by rw [List.length_append, cap_eq] at len; omega)) G' (by simp at len ⊢; omega) (hP.counts_lt h1 hd sub)
      as ⟨o, r2, m2, f2, post⟩
    have hh : (cleared x ((L.take i.val).filter fun p => Due x p)).mem.handed p.val = x.mem.handed p.val := if_neg new
    have owed : x.Owed p.val ↔ ((step x.plan p.val).packed.isSome → ∀ a ∈ (step x.plan p.val).mask, (x.mem.points a.val).There) ∧
        (Due x p.val → Gather.Own x.mem (step x.plan p.val) (x.mem.handed p.val)) := by
      rw [Party.Owed, mine, List.mem_filter]
      simp only [mem, true_and, decide_eq_true_eq]
      rfl
    rw [hh] at post
    by_cases c : x.Owed p.val
    · rw [if_pos (by exact owed.1 c)] at post
      obtain ⟨rfl, post⟩ := post
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      dsimp only
      rw [tk, List.filter_append]
      refine ⟨fun q hq => (List.mem_append.1 hq).elim (I1 q) fun e => List.mem_singleton.1 e ▸ c, ?_⟩
      by_cases d : Due x p.val
      · rw [if_pos (by exact d)] at post
        replace post := And.intro (cleared_hand _ p.val ▸ post.1 : Core r2 (cleared x (_ ++ [p.val]))) post.2
        rw [show [p.val].filter (fun p => Due x p) = [p.val] by simp [d], List.map_append]
        exact ⟨post.1, ⟨post.2.places, post.2.parts, post.2.others, post.2.room⟩, I4.trans f2⟩
      · rw [if_neg (by exact d)] at post
        rw [show [p.val].filter (fun p => Due x p) = [] by simp [d], List.append_nil, post.1, post.2]
        exact ⟨I2, I3, I4⟩
    · rw [if_neg (by exact fun g => c (owed.2 g))] at post
      obtain ⟨rfl, u, a1, a⟩ := post
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fromRes]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      dsimp only [uncurry']
      rw [if_pos ⟨_, mem, c⟩]
      exact ⟨I4.trans f2, rfl, u, a1, a⟩
  · rintro it it' ⟨r1, m1⟩ e ⟨I1, I2, I3, I4⟩
    simp only [run.Run.gather_all_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have : L.take (max (0#usize).val v0.len.val) = L := List.take_of_length_le (by simp [l0])
    dsimp only [uncurry'] at I2 I3 ⊢
    rw [this] at I1 I2 I3
    rw [if_neg fun ⟨p, a, b⟩ => b (I1 p a), mine]
    exact ⟨I4, rfl, I2, I3⟩

end Refine.SeedEngine.Batch.Proof
