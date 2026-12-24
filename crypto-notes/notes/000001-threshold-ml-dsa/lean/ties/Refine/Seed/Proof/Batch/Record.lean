import Refine.Seed.Proof.Batch.World

/-! # The record of posts -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}

open _root_.Seed.Phase (note late recorded)

/-- The record holds the first posts, and marks the parties tw. -/
def Rec (st : setup.Setup) (first : Step → F → Option Log.Message) (tw : Finset F) (x : varve_keys.blame.Record) : Prop :=
  Recorded st { out := ∅, twice := tw } { first := first } x
theorem rec_iff {x} : Recorded st m t x ↔ Rec st t.first m.twice x := Iff.rfl

variable [varve_keys.Ext] {first : Step → F → Option Log.Message} {tw : Finset F} {x : varve_keys.blame.Record}

/-- A record's entry as the tuple that Recorded reads. -/
def tup (e : varve_keys.blame.Seen) : ℕ × ℕ × Dig × List ℕ := (e.step.val, e.sender.val, dig e.id, octets e.body)
/-- The noted steps. -/
def six : List Step := [.join, .deal, .state, .spread, .gather, .decide]
/-- The tuples that a record of the first posts holds. -/
def tups (st : setup.Setup) (first : Step → F → Option Log.Message) : List (ℕ × ℕ × Dig × List ℕ) :=
  six.flatMap fun s => (present (parties st) (first s)).map fun y => (number s, y.1.val, y.2.id, y.2.body)

omit [varve_keys.Ext] in
theorem rec_def : Rec st first tw x ↔ (x.val.map tup).Perm (tups st first) ∧ ∀ j, j ∈ tw ↔ ∃ e ∈ x.val, e.twice ∧ pt e.sender = j :=
  Iff.rfl

omit [varve_keys.Ext] in
theorem mem_six {s : Step} : s ∈ six ↔ s.noted := by cases s <;> simp [six, Step.noted]

omit [varve_keys.Ext] in
theorem mem_committee_parties {j : F} : j ∈ committee st ↔ j ∈ parties st := List.mem_toFinset

omit [varve_keys.Ext] in
theorem mem_tups {z} : z ∈ tups st first ↔ ∃ s, s.noted ∧ ∃ j ∈ committee st, ∃ y, first s j = some y ∧
    z = (number s, j.val, y.id, y.body) := by
  simp only [tups, List.mem_flatMap, List.mem_map, mem_six, mem_committee_parties]
  constructor
  · rintro ⟨s, hs, ⟨j, y⟩, hy, rfl⟩
    obtain ⟨a, e⟩ := mem_present.1 hy
    exact ⟨s, hs, j, a, y, e, rfl⟩
  · rintro ⟨s, hs, j, a, y, e, rfl⟩
    exact ⟨s, hs, (j, y), mem_present.2 ⟨a, e⟩, rfl⟩

omit [varve_keys.Ext] in
theorem tups_nodup (hn : st.n.val ≤ 128) (first : Step → F → Option Log.Message) : (tups st first).Nodup := by
  have pn : (parties st).Nodup := (parties_rises hn).nodup
  refine List.nodup_flatMap.2 ⟨fun s _ => ?_, ?_⟩
  · have n1 : ((present (parties st) (first s)).map (·.1)).Nodup := by rw [present_fst]; exact pn.filter _
    refine (n1.of_map _).map_on fun y hy z hz e => ?_
    have e1 : y.1 = z.1 := ZMod.val_injective _ (by simpa using congrArg (·.2.1) e)
    exact List.inj_on_of_nodup_map n1 hy hz e1
  · refine List.Pairwise.imp_of_mem (R := fun a b => number a ≠ number b) (fun {a b} ha hb d => ?_) (by decide)
    refine List.disjoint_left.2 fun z h1 h2 => d ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, -, e⟩ := List.mem_map.1 h2
    simpa using (congrArg Prod.fst e).symm

omit [varve_keys.Ext] in
theorem Rec.length (hn : st.n.val ≤ 128) (h : Rec st first tw x) : x.val.length ≤ 6 * 128 := by
  have := h.1.length_eq
  rw [List.length_map] at this
  rw [this, List.length_flatMap]
  simp only [List.length_map, six, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have : ∀ s, (present (parties st) (first s)).length ≤ 128 := fun s => by
    have := congrArg List.length (present_fst (parties st) (first s))
    rw [List.length_map] at this
    rw [this]; exact (List.length_filter_le _ _).trans (by rw [parties_length]; exact hn)
  linarith [this .join, this .deal, this .state, this .spread, this .gather, this .decide]

theorem find_loop (s : varve_keys.batch.Step) (j : U16) :
    varve_keys.blame.Record.find x s j ⦃ o => (o = none → ∀ i (hi : i < x.val.length),
      ¬ (x.val[i].step.val = number (toStep s) ∧ x.val[i].sender = j)) ∧
      ∀ i ∈ o, ∃ hi : i.val < x.val.length, x.val[i.val].step.val = number (toStep s) ∧ x.val[i.val].sender = j ⦄ := by
  unfold varve_keys.blame.Record.find varve_keys.blame.Record.find_loop
  refine index_loop _ (fun k (o : Option Usize) => (o = none → ∀ i (hi : i < x.val.length), i < k →
      ¬ (x.val[i].step.val = number (toStep s) ∧ x.val[i].sender = j)) ∧
      ∀ i ∈ o, ∃ hi : i.val < x.val.length, x.val[i.val].step.val = number (toStep s) ∧ x.val[i.val].sender = j) _ _ _ _
    (by simp) ⟨fun _ i _ h => absurd h (by simp), by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨a1, a2⟩
    have hi : i.val < x.val.length := by simpa using hi
    unfold varve_keys.blame.Record.find_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨z, hz⟩
    simp only [lift, bind_tc_ok]
    have hc := bstep8 s
    generalize IScalar.hcast .U8 (read_discriminant s : Isize) = c at hc ⊢
    have ez : z = x.val[i.val] := by simpa using hz
    subst ez
    by_cases d : x.val[i.val].step = c
    · rw [if_pos d]
      step as ⟨z, hz⟩
      have ez : z = x.val[i.val] := by simpa using hz
      subst ez
      by_cases d' : x.val[i.val].sender = j
      · rw [if_pos d']
        refine ⟨_, rfl, ?_⟩
        refine ⟨fun h => absurd h (by simp), fun i' hi' => ?_⟩
        obtain rfl := Option.some.inj hi'
        exact ⟨hi, by rw [d, hc], d'⟩
      · rw [if_neg d']
        refine ⟨_, rfl, ?_⟩
        refine ⟨fun h i' hi' hk g => ?_, a2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        exacts [a1 h i' hi' hk g, d' g.2]
    · rw [if_neg d]
      refine ⟨_, rfl, ?_⟩
      refine ⟨fun h i' hi' hk g => ?_, a2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      exacts [a1 h i' hi' hk g, d (UScalar.eq_of_val_eq (by rw [g.1, hc]))]
  · rintro it it' o e ⟨a1, a2⟩
    unfold varve_keys.blame.Record.find_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, fun h i hi => a1 h i hi (by simpa using hi), a2⟩

theorem find_spec (hn : st.n.val ≤ 128) (hf : ∀ s j y, first s j = some y → j ∈ committee st) (h : Rec st first tw x)
    (s : varve_keys.batch.Step) (hs : (toStep s).noted) (j : U16) (hj : j.val < 3329) :
    varve_keys.blame.Record.find x s j ⦃ o => match o with
      | none => first (toStep s) (pt j) = none
      | some i => ∃ hi : i.val < x.val.length, ∃ y, first (toStep s) (pt j) = some y ∧ x.val[i.val].sender = j ∧
          dig x.val[i.val].id = y.id ∧ octets x.val[i.val].body = y.body ⦄ := by
  have jv : (pt j).val = j.val := val_cast hj
  refine spec_mono (find_loop s j) fun o ⟨a1, a2⟩ => ?_
  cases o with
  | none =>
    by_contra d
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 d
    have := (mem_tups (first := first)).2 ⟨_, hs, pt j, hf _ _ _ hy, y, hy, rfl⟩
    obtain ⟨e, he, ee⟩ := List.mem_map.1 (h.1.mem_iff.2 this)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [tup, Prod.mk.injEq] at ee
    exact a1 rfl i hi ⟨ee.1, UScalar.eq_of_val_eq (by rw [ee.2.1, jv])⟩
  | some i =>
    obtain ⟨hi, b1, b2⟩ := a2 i rfl
    have := h.1.mem_iff.1 (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
    obtain ⟨s', hs', j', -, y, hy, ee⟩ := mem_tups.1 this
    simp only [tup, Prod.mk.injEq] at ee
    obtain rfl : s' = toStep s := number_inj (ee.1.symm.trans b1)
    obtain rfl : j' = pt j := ZMod.val_injective _ (by rw [jv, ← ee.2.1, b2])
    exact ⟨hi, y, hy, b2, ee.2.2.1, ee.2.2.2⟩

omit [varve_keys.Ext] in
theorem rec_mark (h : Rec st first tw x) {i : ℕ} (hi : i < x.val.length) {y : varve_keys.blame.Record}
    (hy : y.val = x.val.set i { x.val[i] with twice := true }) : Rec st first (tw ∪ {pt x.val[i].sender}) y := by
  obtain ⟨h1, h2⟩ := rec_def.1 h
  refine rec_def.2 ⟨?_, fun j => ?_⟩
  · have : y.val.map tup = x.val.map tup := by
      rw [hy]
      refine List.ext_getElem (by simp) fun k _ _ => ?_
      simp only [List.getElem_map, List.getElem_set]
      split
      · subst i; rfl
      · rfl
    rw [this]; exact h1
  · rw [mem_union, h2 j, hy, mem_singleton]
    simp only [List.mem_iff_getElem, List.length_set]
    constructor
    · rintro (⟨_, ⟨k, hk, rfl⟩, e1, e2⟩ | rfl)
      · refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
        rw [List.getElem_set]
        split
        · subst i; exact ⟨rfl, e2⟩
        · exact ⟨e1, e2⟩
      · exact ⟨_, ⟨i, hi, rfl⟩, by rw [List.getElem_set_self], by rw [List.getElem_set_self]⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, e1, rfl⟩
      rw [List.getElem_set] at e1 ⊢
      split
      · subst i; exact .inr rfl
      · rename_i c
        rw [if_neg c] at e1
        exact .inl ⟨_, ⟨k, hk, rfl⟩, e1, rfl⟩

/-- The trail's first posts, with the post v of j at the step s if it had none. -/
noncomputable def upd (first : Step → F → Option Log.Message) (s : Step) (j : F) (v : Log.Message) : Step → F → Option Log.Message :=
  fun s' j' => if s' = s ∧ j' = j then (first s j <|> some v) else first s' j'

omit [varve_keys.Ext] in
theorem rec_push (hn : st.n.val ≤ 128) (h : Rec st first tw x) {s : Step} (hs : s.noted) {j : F} (hj : j ∈ committee st)
    (hf : first s j = none) (v : Log.Message) {e : varve_keys.blame.Seen} (he : tup e = (number s, j.val, v.id, v.body))
    (hp : pt e.sender = j) {y : varve_keys.blame.Record} (hy : y.val = x.val ++ [e]) :
    Rec st (upd first s j v) (tw ∪ if e.twice then {j} else ∅) y := by
  have m1 : ∀ z, z ∈ tups st (upd first s j v) ↔ z ∈ tups st first ∨ z = tup e := fun z => by
    simp only [mem_tups, upd, he]
    constructor
    · rintro ⟨s', hs', j', hj', w, hw, rfl⟩
      split_ifs at hw with c
      · obtain ⟨rfl, rfl⟩ := c; rw [hf] at hw; obtain rfl := Option.some.inj hw; exact .inr rfl
      · exact .inl ⟨s', hs', j', hj', w, hw, rfl⟩
    · rintro (⟨s', hs', j', hj', w, hw, rfl⟩ | rfl)
      · refine ⟨s', hs', j', hj', w, ?_, rfl⟩
        split_ifs with c
        · obtain ⟨rfl, rfl⟩ := c; rw [hf] at hw; cases hw
        · exact hw
      · exact ⟨s, hs, j, hj, v, by rw [if_pos ⟨rfl, rfl⟩, hf]; rfl, rfl⟩
  have fresh : tup e ∉ tups st first := fun c => by
    obtain ⟨s', -, j', -, w, hw, ee⟩ := mem_tups.1 c
    rw [he] at ee
    simp only [Prod.mk.injEq] at ee
    obtain rfl := number_inj ee.1
    obtain rfl : j' = j := ZMod.val_injective _ ee.2.1.symm
    rw [hf] at hw; cases hw
  obtain ⟨h1, h2⟩ := rec_def.1 h
  refine rec_def.2 ⟨?_, fun i => ?_⟩
  · rw [hy, List.map_append, List.map_singleton]
    refine (h1.append_right _).trans ((List.perm_ext_iff_of_nodup ?_ (tups_nodup hn _)).2 fun z => ?_)
    · exact (tups_nodup hn _).append (List.nodup_singleton _) (List.disjoint_singleton.2 fresh)
    · rw [List.mem_append, List.mem_singleton, m1]
  · rw [mem_union, h2 i, hy]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨e', he', e1, e2⟩ | c)
      · exact ⟨e', .inl he', e1, e2⟩
      · split_ifs at c with d
        · rw [mem_singleton] at c; subst c; exact ⟨e, .inr rfl, d, hp⟩
        · simp at c
    · rintro ⟨e', he' | rfl, e1, e2⟩
      · exact .inl ⟨e', he', e1, e2⟩
      · right; rw [if_pos e1, mem_singleton, ← e2, hp]

theorem add_spec (hn : st.n.val ≤ 128) (hf : ∀ s j y, first s j = some y → j ∈ committee st) (h : Rec st first tw x)
    (s : varve_keys.batch.Step) (hs : (toStep s).noted) (b : Slice U8) (p : log.Post) (hp : pt p.sender ∈ committee st)
    (hv : p.sender.val < 3329) (hw : Within b.val p.body) :
    varve_keys.blame.Record.add x s p b ⦃ x' => Rec st (upd first (toStep s) (pt p.sender) (msgOf b.val p))
      (tw ∪ if p.twice ∨ ∃ y ∈ first (toStep s) (pt p.sender), y.id ≠ dig p.id then {pt p.sender} else ∅) x' ⦄ := by
  have lx := h.length hn
  unfold varve_keys.blame.Record.add
  refine spec_bind (find_spec hn hf h s hs p.sender hv) fun o ho => ?_
  cases o with
  | none =>
    obtain ⟨w1, w2⟩ := hw
    step as ⟨sl, e1, e2⟩
    rw [to_vec_eq]
    simp only [lift, bind_tc_ok]
    step as ⟨v, hv'⟩
    have := rec_push hn h hs hp ho (msgOf b.val p) (by
      simp only [tup, bstep8, msgOf, Prod.mk.injEq, true_and]
      exact ⟨(val_cast hv).symm, by rw [octets, vec_mk_val, e1, span_slice]⟩) rfl hv'
    simpa [ho] using this
  | some i =>
    obtain ⟨hi, y, hy, b1, b2, b3⟩ := ho
    have ev : upd first (toStep s) (pt p.sender) (msgOf b.val p) = first := funext fun s' => funext fun j' => by
      unfold upd; split_ifs with c
      · obtain ⟨rfl, rfl⟩ := c; rw [hy]; rfl
      · rfl
    rw [ev, hy]
    dsimp only
    split
    · rename_i c
      step as ⟨z, back, e1, e2⟩
      rw [if_pos (.inl c), ← b1]
      exact rec_mark h hi (by rw [e2]; simp [e1])
    · rename_i c
      step as ⟨z, hz⟩
      rw [array_ne]
      simp only [bind_tc_ok]
      have ez : z = x.val[i.val] := by simpa using hz
      subst ez
      split
      · rename_i d
        step as ⟨z, back, e1, e2⟩
        rw [if_pos (.inr ⟨y, rfl, fun a => by rw [← b2] at a; exact (of_decide_eq_true d) (dig_inj a.symm)⟩), ← b1]
        exact rec_mark h hi (by rw [e2]; simp [e1])
      · rename_i d
        refine ret ?_
        rw [if_neg fun a => a.elim (fun g => c (by simpa using g)) fun ⟨y', hy', g⟩ => by
          obtain rfl := Option.some.inj hy'
          rw [← b2, show p.id = x.val[i.val].id by simpa using d] at g; exact g rfl, union_empty]
        exact h

/-- Noting posts of distinct senders. -/
theorem note_spec (hn : st.n.val ≤ 128) (hf : ∀ s j y, first s j = some y → j ∈ committee st) (h : Rec st first tw x)
    (s : varve_keys.batch.Step) (hs : (toStep s).noted) {A : Finset F} (hA : A ⊆ committee st) {b : Slice U8}
    (ps : Slice log.Post) {u : F → Option Log.Message} (hp : Sees st A b ps.val u) :
    varve_keys.blame.Record.note x s ps b ⦃ x' =>
      Rec st (fun s' j => if s' = toStep s then (first s' j <|> u j) else first s' j)
        (tw ∪ {j ∈ A | ∃ y ∈ u j, y.twice ∨ ∃ z ∈ first (toStep s) j, z.id ≠ y.id}) x' ⦄ := by
  obtain ⟨⟨H', run, step, keys, hr⟩, ha⟩ := hp
  unfold varve_keys.blame.Record.note varve_keys.blame.Record.note_loop
  let G (k : ℕ) (j : F) : Prop := ∃ p ∈ ps.val.take k, pt p.sender = j
  refine index_loop _ (fun k x' => Rec st (fun s' j => if s' = toStep s ∧ G k j then (first s' j <|> u j) else first s' j)
    (tw ∪ {j ∈ A | G k j ∧ ∃ y ∈ u j, y.twice ∨ ∃ z ∈ first (toStep s) j, z.id ≠ y.id}) x') _ _ _ _ (by simp)
    (by simpa [G] using h) ?_ ?_
  · rintro i it it' v hi e a
    have hi : i.val < ps.val.length := by simpa using hi
    unfold varve_keys.blame.Record.note_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨p, ep⟩
    have mem : p ∈ ps.val := ep ▸ List.getElem_mem hi
    have up := hr.at hn mem
    have fresh : ¬ G i.val (pt p.sender) := by
      rintro ⟨q, hq, d⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_take_iff_getElem.1 hq
      have := hr.inj hn (List.getElem_mem _) mem d
      have lt := List.pairwise_iff_getElem.1 hr.rise l i.val (by omega) hi (by omega)
      rw [this, ep] at lt; omega
    have next : ∀ j, G (i.val + 1) j ↔ G i.val j ∨ j = pt p.sender := fun j => by
      simp only [G, take_succ _ hi, List.mem_append, List.mem_singleton, ← ep]
      exact ⟨fun ⟨q, hq, d⟩ => hq.elim (fun c => .inl ⟨q, c, d⟩) fun c => .inr (by rw [← d, c]),
        fun c => c.elim (fun ⟨q, hq, d⟩ => ⟨q, .inl hq, d⟩) fun d => ⟨p, .inr rfl, d.symm⟩⟩
    (try dsimp only); refine spec_bind (add_spec hn (fun s' j y hy => by
      split_ifs at hy with c
      · cases d : first s' j with
        | some z => exact hf _ _ _ d
        | none => obtain ⟨q, hq, rfl⟩ := c.2; exact hA (ha q (List.mem_of_mem_take hq))
      · exact hf _ _ _ hy) a s hs b p (hA (ha p mem)) (by have := hr.range p mem; omega) (hr.within p mem).1) ?_; rintro v1 h1
    refine ret ⟨_, rfl, ?_⟩
    rw [if_neg fun c : _ ∧ _ => fresh c.2] at h1
    convert h1 using 1
    · funext s' j
      simp only [upd, next]
      by_cases c : s' = toStep s ∧ j = pt p.sender
      · obtain ⟨rfl, rfl⟩ := c
        simp [fresh, up]
      · rw [if_neg c]
        by_cases d : s' = toStep s
        · simp only [d, true_and] at c ⊢; simp only [c, or_false]
        · simp [d]
    · ext j
      simp only [mem_union, mem_filter, next]
      by_cases c : j = pt p.sender
      · subst c
        have := ha p mem
        have iff : (∃ y ∈ u (pt p.sender), y.twice ∨ ∃ z ∈ first (toStep s) (pt p.sender), z.id ≠ y.id) ↔
            (p.twice ∨ ∃ y ∈ first (toStep s) (pt p.sender), y.id ≠ dig p.id) := by rw [up]; simp [msgOf]
        rw [iff]
        split_ifs with d <;> simp only [fresh, this, d, mem_singleton, notMem_empty, false_and, and_false, or_false, or_true,
          and_true, false_or, and_self]
      · split_ifs <;> simp [c]
  · rintro it it' v e a
    unfold varve_keys.blame.Record.note_loop.body
    simp only [e, bind_tc_ok]
    refine ret ⟨_, rfl, ?_⟩
    have all : ∀ j, (u j).isSome → G ps.len.val j := fun j c => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 c
      obtain ⟨p, hp, d, -⟩ := (hr.inbox j y).1 hy
      exact ⟨p, by rwa [List.take_of_length_le (by simp)], d⟩
    convert a using 1
    · funext s' j
      by_cases c : G ps.len.val j
      · simp only [c, and_true]
      · have : u j = none := by by_contra d; exact c (all j (Option.isSome_iff_ne_none.2 d))
        simp [this, c]
    · ext j
      simp only [mem_union, mem_filter]
      exact or_congr_right (and_congr_right fun _ => ⟨fun g => ⟨all j (by obtain ⟨y, hy, -⟩ := g; rw [hy]; rfl), g⟩, (·.2)⟩)

/-- The posts of step s that repeat a noted digest and say something else. -/
def RepeatsAt (H : Calls) (γ : Ground) (π : Process) (m : Member F (types st)) (c : session.Carry) (t : Trail) (b : List ℕ)
    (s : Step) : Prop := ∃ j, let k := contexts H st γ π m c t b s
  ∃ y ∈ postOf H st π m c b k s j, Differs st m t s j y.id (k, (bodyOf H st π m s j y).1)

/-- The state n has noted some steps of the round from m on the delivery b, but not s. -/
structure Before (H : Calls) (γ : Ground) (π : Process) (m : Member F (types st)) (c : session.Carry) (t : Trail) (b : List ℕ)
    (n : Member F (types st)) (s : Step) : Prop where
  out : n.out = m.out
  seen : n.seen s = m.seen s
  kept : ∀ s j, ((trailTo H st γ π m c t b n).first s j).isSome = (n.seen s j).isSome

theorem before_start (h : Inv H st γ π c m t) (b s) : Before H γ π m c t b m s ∧ (trailTo H st γ π m c t b m).first = t.first := by
  have e : (trailTo H st γ π m c t b m).first = t.first := funext fun s => funext fun j => by
    simp only [trailTo]
    cases d : t.first s j with
    | some y => rfl
    | none => simp [h.unseen s j d]
  refine ⟨⟨rfl, rfl, fun s j => ?_⟩, e⟩
  rw [e]
  cases d : t.first s j with
  | some y => obtain ⟨-, k, a, -⟩ := h.first s j y d; rw [a]; rfl
  | none => rw [h.unseen s j d]; rfl

omit [varve_keys.Ext] in
theorem postOf_active {b k s j y} (e : postOf H st π m c b k s j = some y) : j ∈ activeOf st m := by
  unfold postOf at e; split_ifs at e; assumption

omit [varve_keys.Ext] in
theorem trail_active (hI : Inv H st γ π c m t) {b n s j y} (hy : (trailTo H st γ π m c t b n).first s j = some y) :
    j ∈ activeOf st m := by
  simp only [trailTo] at hy
  cases d : t.first s j with
  | some z => exact (hI.first s j z d).1
  | none =>
    rw [d] at hy
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.ite_none_right_eq_some] at hy
    exact postOf_active hy.2

/-- Noting the posts of a step: the record follows the trail, and it marks the machine's parties unless a post repeats. -/
theorem note_model (hs : SetupOk st) (hI : Inv H st γ π c m t) {b : Slice U8} {n : Member F (types st)}
    (s : varve_keys.batch.Step) (hn : (toStep s).noted) (h : Before H γ π m c t (nats b.val) n (toStep s)) {k}
    (hk : contexts H st γ π m c t (nats b.val) (toStep s) = k) (ps : Slice log.Post)
    (hp : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) k (toStep s)))
    (hx : Rec st (trailTo H st γ π m c t (nats b.val) n).first tw x) (ht : tw ⊆ activeOf st m) :
    varve_keys.blame.Record.note x s ps b ⦃ x' =>
      let n' := note (planOf H st γ m) n (inboxOf H st γ π m c t (nats b.val)) k (toStep s)
      (∀ u ≠ toStep s, Before H γ π m c t (nats b.val) n u → Before H γ π m c t (nats b.val) n' u) ∧
      ∃ tw' ⊆ activeOf st m, Rec st (trailTo H st γ π m c t (nats b.val) n').first tw' x' ∧
        (tw = n.twice → ¬ RepeatsAt H γ π m c t (nats b.val) (toStep s) → tw' = n'.twice) ⦄ := by
  generalize hS : toStep s = S at *
  generalize hb : nats b.val = B at *
  have an : active (planOf H st γ m) n = activeOf st m := (active_planOf ..).trans (active_congr h.out)
  have u1 : ∀ j, (_root_.Seed.Phase.under (inboxOf H st γ π m c t B) k).1 S j =
      (postOf H st π m c B k S j).map (bodyOf H st π m S j) := fun j => by
    simp only [_root_.Seed.Phase.under, inboxOf, inboxAt, hk]
    cases postOf H st π m c B k S j <;> simp
  have f0 : ∀ j, (trailTo H st γ π m c t B n).first S j = t.first S j := fun j => by
    simp only [trailTo, h.seen]
    cases d : t.first S j with
    | some y => rfl
    | none => simp [hI.unseen S j d]
  have s0 : ∀ j, (n.seen S j).isSome = (t.first S j).isSome := fun j => by rw [← h.kept, f0]
  have s1 : ∀ j, (note (planOf H st γ m) n (inboxOf H st γ π m c t B) k S).seen S j =
      (n.seen S j <|> (postOf H st π m c B k S j).map fun y => (k, (bodyOf H st π m S j y).1)) := fun j => by
    simp only [note, Function.update_self, u1, an]
    cases d : postOf H st π m c B k S j with
    | none => simp
    | some y => simp [postOf_active d]
  have f1 : (trailTo H st γ π m c t B (note (planOf H st γ m) n (inboxOf H st γ π m c t B) k S)).first = fun s' j =>
      if s' = S then ((trailTo H st γ π m c t B n).first s' j <|> postOf H st π m c B k S j)
      else (trailTo H st γ π m c t B n).first s' j := funext fun s' => funext fun j => by
    split
    · subst s'
      rw [f0]
      simp only [trailTo, s1, hk]
      have := s0 j
      cases d : t.first S j with
      | some y => rfl
      | none =>
        rw [d] at this
        rw [Option.not_isSome_iff_eq_none.1 (by simp [this] : ¬ (n.seen S j).isSome)]
        cases postOf H st π m c B k S j <;> simp
    · rename_i d
      simp only [trailTo, note, Function.update_of_ne d]
  refine spec_mono (note_spec hs.2.1 (fun s j y hy => active_sub m (trail_active hI hy)) hx s (hS ▸ hn) (active_sub m) ps
    hp) ?_
  intro x' hx'
  rw [hS] at hx'
  refine ⟨fun u hu g => ⟨g.out, (by simp only [note, Function.update_of_ne hu]; exact g.seen), fun s' j => ?_⟩, _,
    union_subset ht (filter_subset _ _), f1 ▸ hx', fun e1 e2 => ?_⟩
  · rw [f1]
    dsimp only
    split
    · subst s'
      rw [s1, f0]
      have := s0 j
      cases d : n.seen S j <;> cases d' : t.first S j <;> simp [d, d'] at this ⊢
    · rename_i d
      simp only [note, Function.update_of_ne d]
      exact g.kept s' j
  · ext j
    simp only [note, e1, mem_union, mem_filter, an, f0, u1, h.seen]
    refine or_congr_right (and_congr_right fun a => ?_)
    simp only [_root_.Seed.Phase.under, inboxOf, inboxAt, hk]
    cases d : postOf H st π m c B k S j with
    | none => simp
    | some y =>
      have ne : ∀ z : Body F (types st), z ≠ if z = .malformed S 0 then .malformed S 1 else .malformed S 0 := fun z => by
        split
        · subst z; intro c; cases congrFun (Body.malformed.inj c).2 0
        · assumption
      by_cases g : y.twice ∨ ∃ z ∈ t.first S j, z.id ≠ y.id
      · refine iff_of_true ⟨y, rfl, g⟩ ⟨_, rfl, .inl ⟨_, ?_, ne _⟩⟩
        rw [Option.filter_some, if_pos (decide_eq_true g)]
        simp
      · refine iff_of_false (fun ⟨z, hz, g'⟩ => g (Option.some.inj hz ▸ g')) ?_
        rintro ⟨_, ⟨⟩, ⟨z, hz, -⟩ | ⟨z, hz, g'⟩⟩
        · simp only [Option.filter_some, decide_eq_false g] at hz; simp at hz
        · cases d' : t.first S j with
          | none => rw [hI.unseen S j d'] at hz; cases hz
          | some v =>
            refine e2 ⟨j, y, hk ▸ d, v, d', by by_contra c; exact g (.inr ⟨v, d', c⟩), ?_⟩
            rw [hk, Option.mem_def.1 hz]
            exact fun c => g' (Option.some.inj c).symm

/-- The digest of the dealings that the record holds. -/
theorem counted_first (hs : SetupOk st) (hI : Inv H st γ π c m t) (hH : CallsAre H) {fr} (hf : Framed H st γ m fr)
    (hx : Rec st first tw x) (hc : ∀ s j y, first s j = some y → j ∈ committee st) (he : first .deal = t.first .deal) :
    varve_keys.blame.Record.counted x fr ⦃ d => dig d = recorded (planOf H st γ m) m ⦄ := by
  have big := usize_big
  obtain ⟨a1, a2, a3, -⟩ := hf.many.sizes hs
  have em : Is fr.members.val (rising (activeOf st m)) := Is.of_numbers hf.members
  have lm := em.len
  rw [rising_length] at lm
  let g (i : F) : List ℕ := ((t.first .deal i).map fun y => i.val :: Log.bytesOf y.id).getD []
  have gl : ∀ i, (g i).length ≤ 49 := fun i => by
    simp only [g]; cases t.first .deal i <;> simp [bytesOf_length]
  unfold varve_keys.blame.Record.counted varve_keys.blame.Record.counted_loop
  refine spec_bind (index_loop _ (fun k (z : varve_keys.blame.Record × alloc.vec.Vec U8) => z.1 = x ∧ z.2.val.length ≤ 49 * k ∧
    nats z.2.val = ((rising (activeOf st m)).take k).flatMap g) (fun l => nats l.val = (rising (activeOf st m)).flatMap g)
    _ _ _ (by simp) ⟨rfl, by simp, rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨y, l⟩ hi e ⟨rfl, b1, b2⟩
    have hi : i.val < fr.members.val.length := by simpa using hi
    have hi' : i.val < (rising (activeOf st m)).length := by rw [rising_length]; omega
    dsimp only at b1 b2
    unfold varve_keys.blame.Record.counted_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, ej⟩
    have pj : pt j = (rising (activeOf st m))[i.val] := by
      have := em.getD i.val
      rwa [getElem!_pos fr.members.val i.val hi, ← ej, List.getD_eq_getElem _ _ hi'] at this
    have jl : j.val < 3329 := em.red j (ej ▸ List.getElem_mem hi)
    have ja : pt j ∈ activeOf st m := pj ▸ mem_rising.1 (List.getElem_mem hi')
    have jv : (pt j).val = j.val := val_cast jl
    have jn := (mem_committee' a3).1 (hf.many.1 ja)
    (try dsimp only); refine spec_bind (find_spec a3 hc hx .Deal rfl j jl) ?_; rintro o ho
    rw [show first (toStep .Deal) = t.first .deal from he] at ho
    rw [take_succ _ hi', List.flatMap_append, List.flatMap_singleton, ← pj, ← b2]
    cases o with
    | none => exact ret ⟨_, rfl, rfl, by dsimp only; omega, by simp only [g, show t.first .deal (pt j) = none from ho]; simp⟩
    | some a =>
      obtain ⟨ha, v, c1, -, c2, -⟩ := ho
      step as ⟨j', ej'⟩
      obtain rfl : j' = j := ej'.trans ej.symm
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      step as ⟨l1, e1⟩
      step as ⟨z, ez⟩
      (try dsimp only); refine spec_bind (extend_spec' core.clone.CloneU8 (fun _ => rfl) l1 _ (by simp [e1]; omega)) ?_; rintro l2 e2
      refine ret ⟨_, rfl, rfl, by simp [e2, e1]; omega, ?_⟩
      simp only [g, show t.first .deal (pt j') = some v from c1, Option.map_some, Option.getD_some, ← c2, ← ez, bytesOf_dig, jv]
      rw [e2, e1, Rust.nats_append, Rust.nats_append, List.append_assoc, to_slice_val]
      exact congrArg (fun a => nats l.val ++ a :: nats z.id.val) (cast8' j' (by omega))
  · rintro it it' ⟨y, l⟩ e ⟨-, -, b2⟩
    unfold varve_keys.blame.Record.counted_loop.body
    simp only [e, bind_tc_ok]
    exact ret ⟨_, rfl, by rwa [List.take_of_length_le (by simp [rising_length, lm])] at b2⟩
  intro l hl
  refine spec_mono (CallsAre.counted_is hH.1 _ _) fun d hd => hd.trans ?_
  rw [Rust.deref_val, hl, hf.run]
  refine congrArg (H.S.counted _) ?_
  obtain ⟨J, hJ, hj, -⟩ := hf.joined
  have key : ∀ X : F → Option Dig, (∀ i, X i = (t.first .deal i).map (·.id)) → (rising (activeOf st m)).flatMap g =
      (present (parties st) X).flatMap fun y => y.1.val :: Log.bytesOf y.2 := fun X e => by
    rw [funext e, present_congr (parties_rises a3) (rising_rises (activeOf st m)) (y := fun i => (t.first .deal i).map (·.id))
      fun j a => and_congr_left fun c => by
        obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 c
        have := (hI.first _ _ y hy).1
        exact iff_of_true (mem_committee_parties.1 (hf.many.1 this)) (mem_rising.2 this), Params.present_flat]
    exact List.flatMap_congr fun j _ => by simp only [g, Option.map_map]; rfl
  refine key _ fun i => ?_
  cases d : t.first .deal i with
  | none => rw [hI.unseen _ _ d]; simp
  | some y =>
    obtain ⟨b1, k, b2, b3, -, rfl⟩ := hI.first _ _ y d
    rw [if_pos (active_planOf m m ▸ b1), b2]
    have r2 : (runOf (planOf H st γ m) m).2 = activeOf st m := by
      simp only [runOf, _root_.Seed.Phase.Frame.run, frameOf, Option.mem_def.1 hJ]
      exact run_members hf.many hj ..
    have := fun d e => noted_deal (γ := γ) (π := π) (d := d) hs hf.many b1 b3 r2 e 0 0
    revert this
    unfold bodyOf
    dsimp only
    split
    · exact fun a => congrArg some (a _ rfl).symm
    · exact fun _ => rfl

theorem counted_model (hs : SetupOk st) (hI : Inv H st γ π c m t) (hH : CallsAre H) {fr} (hf : Framed H st γ m fr)
    (hx : Rec st t.first tw x) : varve_keys.blame.Record.counted x fr ⦃ d => dig d = recorded (planOf H st γ m) m ⦄ :=
  counted_first hs hI hH hf hx (fun s j y hy => hf.many.1 (hI.first s j y hy).1) rfl

end Refine.Seed.Batch.Proof
