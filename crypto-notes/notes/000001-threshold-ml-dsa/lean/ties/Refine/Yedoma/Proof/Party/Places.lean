import Refine.Yedoma.Proof.Party.Start
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]

def pairs (l : List (Usize × Usize)) : List (ℕ × ℕ) := l.map fun x => (x.1.val, x.2.val)

omit X in
theorem lastWith_mem {α : Type} {p : α → Prop} {l : List α} {i : ℕ} (h : lastWith p l = some i) : ∃ x ∈ l[i]?, p x := by
  have := List.mem_of_getLast? h
  simpa using (List.mem_filter.1 this).2
omit X in
theorem find_spec (B : Below) (x : pool.Pool) (y : items.Name) : pool.find (alloc.vec.Vec.deref x.parts) y ⦃ o =>
    o.map (·.val) = Pool.find (Pool.of x).parts (.of y) ∧ ∀ k ∈ o, k.val < x.parts.val.length ⦄ := by
  refine spec_mono ((B.reads B.words).2.1 _ _ Part.of (alloc.vec.Vec.deref x.parts) y) fun o h => ⟨by simpa [Pool.of] using h, ?_⟩
  rintro k rfl
  obtain ⟨z, hz, -⟩ := lastWith_mem h.symm
  simpa using (List.getElem?_eq_some_iff.1 hz).1

theorem facts_spec (B : Below) (x : party.Party) (i : Usize) (h : i.val < x.pool.attempts.val.length) :
    party.Party.facts x i ⦃ o => Matches (Facts.of · = ·) o (orElse .Used ((Pool.of x.pool).facts i.val)) ⦄ := by
  unfold party.Party.facts
  step as ⟨a, ha⟩
  step with find_spec B x.pool a.kept as ⟨o, ho, hk⟩
  have e : (Pool.of x.pool).attempts[i.val]? = some (.of a) := by simp [Pool.of, ha, h]
  cases o with
  | none =>
    have ho : Pool.find (Pool.of x.pool).parts (Pool.Attempt.of a).kept = none := ho.symm
    simp [Pool.facts, e, ho, Matches, orElse]
  | some k =>
    have ho : Pool.find (Pool.of x.pool).parts (Pool.Attempt.of a).kept = some k.val := ho.symm
    have hk := hk k rfl
    dsimp only
    step as ⟨z, hz⟩
    have e' : (Pool.of x.pool).parts[k.val]? = some (.of .of z) := by simp [Pool.of, hz, hk]
    simp only [Pool.facts, e, ho, e', Option.bind_eq_bind, Option.bind_some, Option.pure_def, orElse, Matches]
    rfl

omit X in
theorem mapM_snoc {α β : Type} (f : α → Option β) (l : List α) (a : α) :
    (l ++ [a]).mapM f = (l.mapM f).bind fun m => (f a).map (m ++ [·]) := by
  rw [List.mapM_append]
  cases l.mapM f <;> cases h : f a <;> simp [h]
omit X in
theorem nats_take (l : List Usize) (i : ℕ) (h : i < l.length) : (nats l).take (i + 1) = (nats l).take i ++ [l[i].val] := by
  rw [List.take_add_one]; simp [nats, h]

theorem all_facts_spec (B : Below) (x : party.Party) (places : Slice Usize) (h : ∀ i ∈ places.val, i.val < x.pool.attempts.val.length) :
    party.Party.all_facts x places ⦃ o => Matches (fun a y => a.val.map Facts.of = y) o
      (orElse .Used ((nats places.val).mapM (Pool.of x.pool).facts)) ⦄ := by
  unfold party.Party.all_facts party.Party.all_facts_loop
  have key : loop (fun (iter1, out1, good1) => party.Party.all_facts_loop.body x places iter1 out1 good1)
      (⟨0#usize, places.len⟩, alloc.vec.Vec.with_capacity sign.Facts places.len, true) ⦃ r =>
        (nats places.val).mapM (Pool.of x.pool).facts = if r.2 then some (r.1.val.map Facts.of) else none ⦄ := by
    refine index_loop _ (fun k (s : alloc.vec.Vec sign.Facts × Bool) => s.1.val.length ≤ k ∧
      ((nats places.val).take k).mapM (Pool.of x.pool).facts = if s.2 then some (s.1.val.map Facts.of) else none) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · rintro i it it' ⟨out, good⟩ hi e ⟨hl, hm⟩
      have hi : i.val < places.val.length := by simpa using hi
      simp only [party.Party.all_facts_loop.body, e, bind_tc_ok]
      step as ⟨k, hk⟩
      step with facts_spec B x k (h _ (hk ▸ List.getElem_mem _)) as ⟨r, hr⟩
      dsimp only at hl hm
      cases r with
      | Ok f =>
        cases hf : (Pool.of x.pool).facts k.val with
        | none => simp [hf, Matches, orElse] at hr
        | some g =>
          obtain rfl : Facts.of f = g := by simpa [hf, Matches, orElse] using hr
          dsimp only
          step as ⟨o, ho⟩
          refine ⟨_, rfl, by simp [ho]; omega, ?_⟩
          rw [nats_take _ _ hi, mapM_snoc, hm, ← hk, hf]
          cases good <;> simp [ho]
      | Err w =>
        cases hf : (Pool.of x.pool).facts k.val with
        | some g => simp [hf, Matches, orElse] at hr
        | none =>
          refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ?_⟩
          rw [nats_take _ _ hi, mapM_snoc, hm, ← hk, hf]
          cases good <;> simp
    · rintro it it' ⟨out, good⟩ e ⟨-, hm⟩
      simp only [party.Party.all_facts_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp [nats])] at hm
  step with key as ⟨out, good, hr⟩
  cases good <;> simp_all [Matches, orElse]

theorem claim0_spec (x : party.Party) (places : Slice Usize) (h : ∀ i ∈ places.val, i.val < x.pool.attempts.val.length) :
    party.Party.claim_loop0 ⟨0#usize, places.len⟩ x places ⦃ y => y = { x with pool := { x.pool with attempts := y.pool.attempts } } ∧
      y.pool.attempts.val.map Pool.Attempt.of =
        (nats places.val).foldl (·.modify · ({ · with started := true })) (x.pool.attempts.val.map .of) ⦄ := by
  unfold party.Party.claim_loop0
  refine index_loop _ (fun k (y : party.Party) => y = { x with pool := { x.pool with attempts := y.pool.attempts } } ∧
    y.pool.attempts.val.length = x.pool.attempts.val.length ∧ y.pool.attempts.val.map Pool.Attempt.of =
      ((nats places.val).take k).foldl (·.modify · ({ · with started := true })) (x.pool.attempts.val.map .of)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨hy, hl, hm⟩
    have hi : i.val < places.val.length := by simpa using hi
    simp only [party.Party.claim_loop0.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    have hk' : k.val < y.pool.attempts.val.length := hl ▸ h _ (hk ▸ List.getElem_mem _)
    step as ⟨a, back, ha, hb⟩
    refine ⟨_, rfl, by rw [hy], by simp [hb, hl], ?_⟩
    rw [nats_take _ _ hi, List.foldl_append, ← hm, ← hk]
    simp [hb, ha, List.modify_eq_set_getElem?, hk', List.map_set, Pool.Attempt.of]
  · rintro it it' y e ⟨hy, -, hm⟩
    simp only [party.Party.claim_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hy, ?_⟩
    rwa [List.take_of_length_le (by simp [nats])] at hm

theorem claim1_spec (x : party.Party) (locks : Slice Usize) (h : ∀ i ∈ locks.val, i.val < x.pool.gates.val.length) :
    party.Party.claim_loop1 ⟨0#usize, locks.len⟩ x locks ⦃ y => y = { x with pool := { x.pool with gates := y.pool.gates } } ∧
      y.pool.gates.val.map (Pool.Held.of Gate.of) =
        (nats locks.val).foldl (Pool.mark · · .locked) (x.pool.gates.val.map (.of .of)) ⦄ := by
  unfold party.Party.claim_loop1
  refine index_loop _ (fun k (y : party.Party) => y = { x with pool := { x.pool with gates := y.pool.gates } } ∧
    y.pool.gates.val.length = x.pool.gates.val.length ∧ y.pool.gates.val.map (Pool.Held.of Gate.of) =
      ((nats locks.val).take k).foldl (Pool.mark · · .locked) (x.pool.gates.val.map (.of .of))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨hy, hl, hm⟩
    have hi : i.val < locks.val.length := by simpa using hi
    simp only [party.Party.claim_loop1.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    have hk' : k.val < y.pool.gates.val.length := hl ▸ h _ (hk ▸ List.getElem_mem _)
    step as ⟨a, back, ha, hb⟩
    refine ⟨_, rfl, by rw [hy], by simp [hb, hl], ?_⟩
    rw [nats_take _ _ hi, List.foldl_append, ← hm, ← hk]
    simp [hb, ha, Pool.mark, List.modify_eq_set_getElem?, hk', List.map_set, Pool.Held.of, Pool.State.of]
  · rintro it it' y e ⟨hy, -, hm⟩
    simp only [party.Party.claim_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hy, ?_⟩
    rwa [List.take_of_length_le (by simp [nats])] at hm

theorem claim_spec (x : party.Party) (places locks : Slice Usize) (h : ∀ i ∈ places.val, i.val < x.pool.attempts.val.length)
    (h' : ∀ i ∈ locks.val, i.val < x.pool.gates.val.length) :
    party.Party.claim x places locks ⦃ y => y = { x with pool := y.pool } ∧
      Pool.of y.pool = (Pool.of x.pool).claim (nats places.val) (nats locks.val) ⦄ := by
  unfold party.Party.claim
  step with claim0_spec x places h as ⟨y, hy, ha⟩
  refine spec_mono (claim1_spec y locks (by rw [hy]; exact h')) ?_
  rintro z ⟨hz, hg⟩
  refine ⟨by rw [hz, hy], ?_⟩
  rw [hy] at hg
  rw [hz, hy]
  simp only [Pool.of, Pool.claim] at *
  rw [ha, hg]

omit X in
theorem place_lt {P : Pool} {y i k} (h : P.place y = some (i, k)) :
    ∃ a ∈ P.attempts[i]?, a.name = y ∧ Pool.find P.parts a.kept = some k ∧ ∃ z ∈ P.parts[k]?, z.name = a.kept := by
  simp only [Pool.place, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨i', hi, a, ha, k', hk, rfl, rfl⟩ := h
  obtain ⟨a', ha', e⟩ := lastWith_mem hi
  obtain rfl : a' = a := Option.some.inj ((Option.mem_def.1 ha').symm.trans ha)
  exact ⟨a', ha, e, hk, lastWith_mem hk⟩
omit X in
theorem while_get {α : Type} {l : List (Option α)} {j : ℕ} {z : α} (h : ((l.takeWhile (·.isSome)).filterMap id)[j]? = some z) :
    l[j]? = some (some z) := by
  induction l generalizing j with
  | nil => simp at h
  | cons a l ih => cases a <;> cases j <;> simp_all
omit X in
theorem places_get {P : Pool} {names : List Name} {j : ℕ} {z} (h : (P.places names)[j]? = some z) :
    ∃ y ∈ names[j]?, P.place y = some z := by
  simpa using while_get h
omit X in
theorem while_snoc {α : Type} (l : List (Option α)) (a : Option α) :
    let g := fun l : List (Option α) => (l.takeWhile (·.isSome)).filterMap id
    (g l).length ≤ l.length ∧ g (l ++ [a]) = if (g l).length = l.length then g l ++ a.toList else g l := by
  induction l with
  | nil => cases a <;> simp
  | cons b l ih =>
    cases b with
    | none => simp
    | some b =>
      obtain ⟨h1, h2⟩ := ih
      simp only [List.cons_append, List.takeWhile_cons, Option.isSome_some, if_true, List.filterMap_cons, id, List.length_cons,
        Nat.add_right_cancel_iff] at *
      exact ⟨by omega, by rw [h2]; split <;> rfl⟩

theorem place_spec (B : Below) (x : party.Party) (y : items.Name) :
    party.Party.place x y ⦃ o => o.map (fun z => (z.1.val, z.2.val)) = (Pool.of x.pool).place (.of y) ⦄ := by
  unfold party.Party.place
  step with ((B.reads B.words).2.2.2 x.pool).1 y as ⟨o, ho⟩
  cases o with
  | none =>
    have ho : (Pool.of x.pool).attempt (.of y) = none := ho.symm
    simp [Pool.place, ho]
  | some i =>
    have ho : (Pool.of x.pool).attempt (.of y) = some i.val := ho.symm
    obtain ⟨_, hz, -⟩ := lastWith_mem ho
    have hi : i.val < x.pool.attempts.val.length := by simpa [Pool.of] using (List.getElem?_eq_some_iff.1 hz).1
    simp only [branch_some, bind_tc_ok]
    step as ⟨a, ha⟩
    step with find_spec B x.pool a.kept as ⟨o, hk, _⟩
    have e : (Pool.of x.pool).attempts[i.val]? = some (.of a) := by simp [Pool.of, ha, hi]
    have hk : Pool.find (Pool.of x.pool).parts (Pool.Attempt.of a).kept = o.map (·.val) := hk.symm
    cases o <;> simp [Pool.place, ho, e, hk]

theorem places_spec (B : Below) (x : party.Party) (names : Slice items.Name) :
    party.Party.places x names ⦃ r => pairs r.val = (Pool.of x.pool).places (names.val.map .of) ⦄ := by
  unfold party.Party.places party.Party.places_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec (Usize × Usize)) =>
    pairs out.val = (Pool.of x.pool).places ((names.val.map .of).take k)) _ _ _ _ (by simp) (by simp [pairs, Pool.places]) ?_ ?_
  · rintro i it it' out hi e hm
    have hi : i.val < names.val.length := by simpa using hi
    simp only [party.Party.places_loop.body, e, bind_tc_ok]
    step as ⟨n, hn⟩
    step with place_spec B x n as ⟨o, ho⟩
    have t : (names.val.map Name.of).take (i.val + 1) = (names.val.map Name.of).take i.val ++ [.of n] := by
      rw [List.take_add_one]; simp [hi, hn]
    obtain ⟨h1, h2⟩ := while_snoc (((names.val.map Name.of).take i.val).map (Pool.of x.pool).place) ((Pool.of x.pool).place (.of n))
    beta_reduce at h1 h2
    have len : (((names.val.map Name.of).take i.val).map (Pool.of x.pool).place).length = i.val := by simp; omega
    have next : (Pool.of x.pool).places ((names.val.map Name.of).take (i.val + 1)) =
        if out.val.length = i.val then pairs out.val ++ (o.map fun z => (z.1.val, z.2.val)).toList else pairs out.val := by
      rw [t, ho, hm, Pool.places, List.map_append, List.map_singleton, h2, len, show out.val.length = (pairs out.val).length by simp [pairs],
        hm]
      rfl
    have le : out.val.length ≤ i.val := by
      rw [show out.val.length = (pairs out.val).length by simp [pairs], hm]; exact h1.trans len.le
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, by rw [next]; simp⟩
    | some z =>
      dsimp only
      split
      · next c =>
        have c : out.val.length = i.val := by rw [← c]; simp
        step as ⟨v, hv⟩
        exact ⟨_, rfl, by rw [next, if_pos c, hv]; simp [pairs]⟩
      · next c =>
        have c : out.val.length ≠ i.val := fun c' => c (UScalar.eq_of_val_eq (by simpa using c'))
        exact (spec_ok _).2 ⟨_, rfl, by rw [next, if_neg c]⟩
  · rintro it it' out e hm
    simp only [party.Party.places_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at hm

theorem spend_spec (B : Below) (x : party.Party) (places : Slice (Usize × Usize)) (listed : Slice Usize)
    (h : ∀ z ∈ places.val, z.2.val < x.pool.parts.val.length) :
    party.Party.spend x places listed ⦃ y => y = { x with pool := y.pool } ∧
      Pool.of y.pool = (Pool.of x.pool).spend (pairs places.val) (nats listed.val) ⦄ := by
  unfold party.Party.spend party.Party.spend_loop
  refine index_loop _ (fun k (y : party.Party) => y = { x with pool := y.pool } ∧ y.pool.parts.val.length = x.pool.parts.val.length ∧
    Pool.of y.pool = (Pool.of x.pool).spend ((pairs places.val).take k) (nats listed.val)) _ _ _ _ (by simp) (by simp [Pool.spend]) ?_ ?_
  · rintro i it it' y hi e ⟨hy, hl, hm⟩
    have hi : i.val < places.val.length := by simpa using hi
    have next : (Pool.of x.pool).spend ((pairs places.val).take (i.val + 1)) (nats listed.val) =
        if i.val ∈ nats listed.val then (Pool.of y.pool).spendPart places.val[i.val].2.val else Pool.of y.pool := by
      rw [hm, List.take_add_one]
      simp [Pool.spend, pairs, hi, List.zipIdx_append, Nat.min_eq_left hi.le]
    simp only [party.Party.spend_loop.body, e, bind_tc_ok]
    step with holds_spec listed i as ⟨b, hb⟩
    split
    · next c =>
      step with (B.sets B.words).1 y.limits rule.SPEND_KEPT as ⟨b', hb'⟩
      rw [if_pos hb']
      step as ⟨j, k, hk⟩
      have hk' : k.val < y.pool.parts.val.length := hl ▸ h (j, k) (hk ▸ List.getElem_mem _)
      step as ⟨a, back, ha, hback⟩
      refine ⟨_, rfl, by rw [hy], by simp [hback, hl], ?_⟩
      rw [next, if_pos (hb.1 c), ← hk]
      simp [Pool.of, Pool.spendPart, hback, ha, Pool.mark, List.modify_eq_set_getElem?, hk', List.map_set, Pool.Held.of, Pool.State.of]
    · next c => exact (spec_ok _).2 ⟨_, rfl, hy, hl, by rw [next, if_neg (mt hb.2 c)]⟩
  · rintro it it' y e ⟨hy, -, hm⟩
    simp only [party.Party.spend_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hy, ?_⟩
    rwa [List.take_of_length_le (by simp [pairs])] at hm

theorem drop_listed_spec (B : Below) (x : party.Party) (b : Slice U8) :
    party.Party.drop_listed x b ⦃ y => y = { x with pool := y.pool } ∧ Pool.of y.pool = (Pool.of x.pool).dropAll (bytes b.val) ⦄ := by
  unfold party.Party.drop_listed party.Party.drop_listed_loop
  step as ⟨n, hn⟩
  have hn : n.val = b.val.length / 10 := by simpa using hn
  refine index_loop _ (fun k (y : party.Party) => y = { x with pool := y.pool } ∧ Pool.of y.pool =
    (List.range k).foldl (fun P i => P.dropNamed (((bytes b.val).drop (10 * i)).take 10)) (Pool.of x.pool)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨hy, hm⟩
    have := b.property
    simp only [party.Party.drop_listed_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨s, hs, hl⟩
    step with (B.changes B.words y.pool y.limits).2.2.1 s (by simp at hl; omega) as ⟨p, hp⟩
    refine ⟨_, rfl, by rw [hy], ?_⟩
    rw [hp, List.range_succ, List.foldl_append, ← hm, hs]
    simp [List.slice, h1, h2, h3, bytes_take, bytes_drop]
  · rintro it it' y e ⟨hy, hm⟩
    simp only [party.Party.drop_listed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy, by simpa [Pool.dropAll, hn] using hm⟩

end Refine.Yedoma.PartyProof
