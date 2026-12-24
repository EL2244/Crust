import Refine.Yedoma.Proof.Coordinator.Shares
/-! # The free functions of the planning -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical Planning
open Refine.SeedEngine (Matches Words64)

theorem bind_with {α β : Type} {m : Result α} {k : α → Result β} {post : β → Prop} (P : α → Prop) (h : m ⦃ P ⦄)
    (hk : ∀ a, P a → k a ⦃ post ⦄) : (m >>= k) ⦃ post ⦄ := by
  obtain ⟨a, e, ha⟩ := spec_imp_exists h
  rw [e, bind_tc_ok]; exact hk a ha
theorem max64 (hw : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have : System.Platform.numBits = 64 := hw
  simp [Usize.max, Usize.numBits, UScalarTy.numBits, this]
theorem sat_val (a b : Usize) : (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, Nat.zero_max]
  exact usize_mk_val _ (by scalar_tac)
theorem nats_get {l : List Usize} {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by
  simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem nats_len (l : List Usize) : (nats l).length = l.length := by simp [nats]
/-- Lists of lists of places. -/
def placesIn (l : List (alloc.vec.Vec Usize)) : List (List ℕ) := l.map (nats ·.val)
theorem places_get {l : List (alloc.vec.Vec Usize)} {i : ℕ} (h : i < l.length) : (placesIn l)[i]! = nats l[i].val := by
  simp [placesIn, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem places_len (l : List (alloc.vec.Vec Usize)) : (placesIn l).length = l.length := by simp [placesIn]
theorem nats_bump {l : List Usize} {c : ℕ} {x : Usize} (h : c < l.length) (hx : x.val = l[c].val + 1) :
    nats (l.set c x) = (nats l).modify c (· + 1) := by
  apply List.ext_getElem (by simp [nats])
  intro i h1 h2
  simp only [nats, List.getElem_map, List.getElem_modify, List.getElem_set]
  split
  · next e => subst e; exact hx
  · rfl

@[step] theorem lesser_spec (a b : Usize) : coordinator.lesser a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold coordinator.lesser; split <;> simp <;> scalar_tac
@[step] theorem whole_spec (n s : Usize) (h : 0 < s.val) (hn : n.val + s.val ≤ Usize.max) :
    coordinator.whole n s ⦃ r => r.val = whole n.val s.val ⦄ := by
  unfold coordinator.whole
  have := Nat.div_mul_le_self (n.val + s.val - 1) s.val
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  · rw [hi]; omega
  simp [hr, hi, whole, upTo]
@[step] theorem total_spec (l : Slice Usize) (h : (nats l.val).sum ≤ Usize.max) : coordinator.total l ⦃ r => r.val = (nats l.val).sum ⦄ := by
  unfold coordinator.total coordinator.total_loop
  refine index_loop _ (fun k (x : Usize) => x.val = ((nats l.val).take k).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi' : i.val < l.val.length := by simpa using hi
    have e1 : ((nats l.val).take (i.val + 1)).sum = ((nats l.val).take i.val).sum + l.val[i.val].val := by
      rw [List.sum_take_succ _ _ (by simpa [nats])]; simp [nats]
    have := List.sum_take_add_sum_drop (nats l.val) (i.val + 1)
    simp only [coordinator.total_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    exact ⟨_, rfl, by rw [hb, ha]; omega⟩
  · intro it it' x e hx
    simp only [coordinator.total_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hx, List.take_of_length_le (by simp [nats])]⟩
@[step] theorem freed_spec (l : Slice Usize) (h : (nats l.val).sum ≤ 64) :
    coordinator.freed l ⦃ r => r.val = ((nats l.val).map (2 * · / 3)).sum ∧ r.val ≤ 64 ⦄ := by
  unfold coordinator.freed coordinator.freed_loop
  have big := usize_big
  refine index_loop _ (fun k (x : Usize) => x.val = (((nats l.val).map (2 * · / 3)).take k).sum ∧ x.val ≤ ((nats l.val).take k).sum)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨hx, hx'⟩
    have hi' : i.val < l.val.length := by simpa using hi
    have e1 : ((nats l.val).take (i.val + 1)).sum = ((nats l.val).take i.val).sum + l.val[i.val].val := by
      rw [List.sum_take_succ _ _ (by simpa [nats])]; simp [nats]
    have e2 : (((nats l.val).map (2 * · / 3)).take (i.val + 1)).sum =
        (((nats l.val).map (2 * · / 3)).take i.val).sum + 2 * l.val[i.val].val / 3 := by
      rw [List.sum_take_succ _ _ (by simpa [nats])]; simp [nats]
    have := List.sum_take_add_sum_drop (nats l.val) (i.val + 1)
    simp only [coordinator.freed_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    exact ⟨_, rfl, by rw [hd, hc, hb, ha]; omega, by rw [hd, hc, hb, ha]; omega⟩
  · rintro it it' x e ⟨hx, hx'⟩
    simp only [coordinator.freed_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [nats])] at hx hx'
    exact ⟨_, rfl, hx, by omega⟩
@[step] theorem least_spec (l : Slice Usize) (turn : Usize) (h : 0 < l.val.length) (hb : turn.val + l.val.length ≤ 64) :
    coordinator.least l turn ⦃ r => r.val = least (nats l.val) turn.val ∧ r.val < l.val.length ⦄ := by
  unfold coordinator.least coordinator.least_loop
  have big := usize_big
  step as ⟨o, ho⟩
  refine spec_mono (fold_loop _ (fun x : Usize => x.val) (fun out i => if (nats l.val)[(turn.val + i) % l.val.length]! < (nats l.val)[out]!
    then (turn.val + i) % l.val.length else out) (fun _ x => x.val < l.val.length) _ _ o (by simp)
    (by rw [ho]; exact Nat.mod_lt _ h) ?_ ?_) ?_
  · intro i it it' x _ hi e hx
    have hi' : i.val < l.val.length := by simpa using hi
    simp only [coordinator.least_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb' : b.val < l.val.length := by rw [hb]; exact Nat.mod_lt _ h
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have eb : (turn.val + i.val) % l.val.length = b.val := by simp [hb, ha]
    rw [eb, nats_get hb', nats_get hx, ← hc, ← hd]
    split
    · next lt =>
      step as ⟨f, hf⟩
      step as ⟨g, hg⟩
      have : g.val = b.val := by simp [hg, hf, hb, ha]
      exact ⟨_, rfl, by rw [if_pos (by scalar_tac), this], by omega⟩
    · next lt => exact ⟨_, rfl, by rw [if_neg (by scalar_tac)], hx⟩
  · intro it it' x e; simp [coordinator.least_loop.body, e]
  · rintro r ⟨h1, h2⟩
    exact ⟨by simpa [least, nats_len, ho, List.range_eq_range'] using h1, h2⟩
theorem served_spec (K F : alloc.vec.Vec (alloc.vec.Vec Usize)) (ahead : Bool) (most size : Usize) (h : F.val.length = K.val.length) :
    coordinator.served (Array.make 2#usize [K, F]) ahead most size ⦃ r =>
      nats r.val = served size.val (placesIn K.val) (placesIn F.val) ahead most.val ⦄ := by
  unfold coordinator.served coordinator.served_loop
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  have hv1' : v1 = K := by simpa using hv1
  subst hv1'
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize × Usize) =>
    nats x.1.val = servedTo size.val (placesIn v1.val) (placesIn F.val) ahead most.val k ∧ x.2.val = (nats x.1.val).sum)
    _ _ _ _ (by simp) (by simp [servedTo, nats]) ?_ ?_
  · rintro i it it' ⟨load, sum⟩ hi e ⟨hx, hs⟩
    have hi' : i.val < v1.val.length := by simpa using hi
    obtain ⟨a, b, -⟩ := servedTo_facts size.val (placesIn v1.val) (placesIn F.val) ahead most.val i.val
    dsimp only at hx hs
    rw [← hx] at a b
    rw [nats_len] at a
    simp only [coordinator.served_loop.body, e, bind_tc_ok]
    refine bind_with (fun both : Usize => both.val = if ahead then min (placesIn v1.val)[i.val]!.length (placesIn F.val)[i.val]!.length
      else (placesIn v1.val)[i.val]!.length) ?_ fun both hb => ?_
    · rw [places_get hi', places_get (by omega), nats_len, nats_len]
      split
      · step as ⟨a1, h1⟩
        step as ⟨a2, h2⟩
        step as ⟨a3, h3⟩
        obtain rfl : a3 = F := by simpa using h3
        step as ⟨a4, h4⟩
        step as ⟨a5, h5⟩
        simp [h5, h4, h2, h1]
      · step as ⟨a1, h1⟩
        step as ⟨a2, h2⟩
        simp [h2, h1]
    have := v1.property
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨j, hj⟩
    have ej : j = f := by simp [hj, hg, ← a]
    step as ⟨k, hk⟩
    refine ⟨_, rfl, ?_, by simp [hk, hg, ej, nats] at hs ⊢; exact hs⟩
    rw [servedTo_succ, ← hx, ← hb]
    simp [hg, nats, hf, hc, hd, hs]
  · rintro it it' ⟨load, sum⟩ e ⟨hx, -⟩
    simp only [coordinator.served_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [served_eq, places_len] using hx⟩
theorem gaps_spec (load : Slice Usize) (free : Slice (alloc.vec.Vec Usize)) (h : free.val.length = load.val.length) :
    coordinator.gaps load free ⦃ new left => nats new.val = List.zipWith (· - ·.length) (nats load.val) (placesIn free.val) ∧
      nats left.val = List.zipWith (fun l f => f.length - l) (nats load.val) (placesIn free.val) ⦄ := by
  unfold coordinator.gaps coordinator.gaps_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize × alloc.vec.Vec Usize) => x.1.val.length = k ∧ x.2.val.length = k ∧
    nats x.1.val = (List.zipWith (· - ·.length) (nats load.val) (placesIn free.val)).take k ∧
    nats x.2.val = (List.zipWith (fun l f => f.length - l) (nats load.val) (placesIn free.val)).take k) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi' : i.val < load.val.length := by simpa using hi
    have := load.property
    dsimp only at h1 h2 h3 h4
    simp only [coordinator.gaps_loop.body, e, bind_tc_ok, lift]
    step*
    refine ⟨_, rfl, by simp [*], by simp [*], ?_, ?_⟩
    · rw [List.take_add_one, ← h3, List.getElem?_eq_getElem (by simp [nats, placesIn]; omega)]
      simp [*, nats, placesIn, sat_val]
    · rw [List.take_add_one, ← h4, List.getElem?_eq_getElem (by simp [nats, placesIn]; omega)]
      simp [*, nats, placesIn, sat_val]
  · rintro it it' ⟨a, b⟩ e ⟨-, -, h3, h4⟩
    simp only [coordinator.gaps_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [nats])] at h3 h4
    exact ⟨_, rfl, h3, h4⟩

end Refine.Yedoma.Proof.Coordinator
