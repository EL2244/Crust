import Refine.ChainBoard.Proof.Sizes
import Refine.Seed.Proof.Session.Words

/-! # The calls that read a session -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Refine.Seed Finset Rust Classical

theorem deref {T : Type} (A : Type) (x : alloc.sync.Arc T) : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref A x = ok x.val :=
  rfl

theorem cut {α β : Type} {m : Result α} {k : α → Result β} {Q : β → Prop} (P : α → Prop) (h : m ⦃ P ⦄)
    (hk : ∀ x, P x → k x ⦃ Q ⦄) : (m >>= k) ⦃ Q ⦄ := spec_bind h hk

theorem wide_val (j : U16) : (core.convert.num.FromUsizeU16.from j).val = j.val := by
  simp

theorem places_succ (l : List (Option board.Place)) (i : ℕ) : places l (i + 1) = l[i]?.join.map place := by simp [places]

theorem places_at {l : List (Option board.Place)} {i : ℕ} (h : i < l.length) : places l (i + 1) = l[i].map place := by
  simp [places, h]

theorem places_out {l : List (Option board.Place)} {j : ℕ} (h : j = 0 ∨ l.length < j) : places l j = none := by
  rcases h with rfl | h
  · rfl
  · simp [places, List.getElem?_eq_none (show l.length ≤ j - 1 by omega)]

theorem stage_eq (a b : board.Stage) :
    board.Stage.Insts.CoreCmpPartialEqStage.eq a b = ok (decide (stage a = stage b)) := by
  cases a <;> cases b <;> simp [board.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant, board.Stage.read_discriminant, stage]

theorem stage_ne (a b : board.Stage) : core.cmp.PartialEq.ne.trait_default board.Stage.Insts.CoreCmpPartialEqStage a b =
    ok (!decide (stage a = stage b)) := ne_of_eq _ (stage_eq a b)

variable {H : Calls} {c : board.Session}

theorem Formed.n128 (hc : Formed c) : c.setup.val.n.val ≤ 128 := hc.1.1.2.1

theorem done_spec : board.Session.done c ⦃ b => b = true ↔ (session H c).Done ⦄ := by
  unfold board.Session.done Session.Done
  simp only [deref, bind_tc_ok, session, roots, rulesOf, Option.isSome_map]
  split_ifs <;> simp_all [UScalar.eq_equiv]

theorem listed_spec (hc : Formed c) (j : U16) :
    board.Session.listed c j ⦃ b => b = true ↔ (session H c).Listed j.val ⦄ := by
  have := Formed.n128 hc
  have w := wide_val j
  unfold board.Session.listed Session.Listed
  simp only [deref, lift, bind_tc_ok, session, rulesOf]
  split_ifs with h1 h2
  · refine spec_bind (only_parties j (by scalar_tac) (by scalar_tac)) fun x hx => ret ?_
    rw [bne_zero_iff, parties_and, hx]
    have : 1 ≤ j.val ∧ j.val ≤ c.setup.val.n.val := by scalar_tac
    simp [this, ← nonempty_iff_ne_empty, Finset.Nonempty]
  · exact ret (by simp; scalar_tac)
  · exact ret (by simp; scalar_tac)

theorem post_spec (j : U16) : board.Session.post c j ⦃ a => a.map place = (session H c).posts j.val ⦄ := by
  have w := wide_val j
  unfold board.Session.post
  simp only [lift, bind_tc_ok, session]
  split_ifs with h1 h2
  · exact ret (places_out (.inl (by scalar_tac))).symm
  · exact ret (places_out (.inr (by scalar_tac))).symm
  · step as ⟨i, hi⟩
    step as ⟨o, ho⟩
    refine ret ?_
    rw [show j.val = i.val + 1 by scalar_tac, places_at (by scalar_tac), ho]

theorem held_spec (x : U128) : board.Session.held c x ⦃ b => b = true ↔ (session H c).Held (parties x) ⦄ := by
  unfold board.Session.held Session.Held
  refine spec_bind (count_spec x) fun i hi => ?_
  simp only [deref, lift, bind_tc_ok, session, rulesOf]
  exact ret (by rw [← hi]; simp)

/-- The tests of posts. -/
def test (s : Session) : board.Test → Place → Prop
  | .Any => fun _ => True
  | .Bound => fun a => BoundStep a.post.step
  | .Parted => fun a => 0 < s.rules.maxPart a.post.step
  | .HeadLacks => fun a => ¬ s.Held a.heads
  | .Stands => fun a => s.Held a.heads ∧ #a.owed ≤ s.rules.f
  | .Owes => fun a => a.owed ≠ ∅
  | .Unshown => fun a => a.owed ≠ ∅ ∧ a.shown = none
  | .Shown => fun a => a.shown.isSome
  | .BundleLacks => fun a => a.shown.isSome ∧ ¬ s.Held a.bundles
  | .Counts => fun a => a.owed = ∅ ∨ s.Held a.bundles

theorem passes_spec (hw : Wide) (hc : Formed c) (t : board.Test) (a : board.Place) :
    board.Session.passes c t a ⦃ b => b = true ↔ test (session H c) t (place a) ⦄ := by
  unfold board.Session.passes
  cases t <;> simp only [test, deref, lift, bind_tc_ok]
  · exact ret (by simp)
  · exact bound_spec _
  · refine spec_bind (max_part_spec hw hc.1.1 _) fun i hi => ret ?_
    show _ ↔ 0 < maxPart _ a.post.step.val
    rw [← hi]; simp [UScalar.lt_equiv]
  · exact spec_bind (held_spec (H := H) _) fun b hb => ret (by simp only [place, ← hb]; simp)
  · refine spec_bind (held_spec (H := H) _) fun b hb => ?_
    split_ifs with h
    · refine spec_bind (count_spec _) fun i hi => ret ?_
      have : (session H c).Held (place a).heads := hb.1 h
      simp only [this, true_and]
      show _ ↔ #(parties a.owed) ≤ c.setup.val.f.val
      rw [← hi]; simp
    · exact ret (by simp only [place, ← hb]; simp [h])
  · exact ret (bne_zero_iff _)
  · split_ifs with h
    · exact ret (by simp [place, (bne_zero_iff _).1 h])
    · exact ret (by have := mt (bne_zero_iff _).2 h; simp only [place]; simp_all)
  · exact ret (by simp [place])
  · split_ifs with h
    · exact spec_bind (held_spec (H := H) _) fun b hb => ret (by simp only [place, ← hb]; simp_all)
    · exact ret (by simp only [place]; simp_all)
  · split_ifs with h
    · exact ret (by simp [place, (eq_zero_iff _).1 h])
    · refine spec_mono (held_spec (H := H) _) fun b hb => ?_
      have := mt (eq_zero_iff _).2 h
      simp only [place, hb, this, false_or]

theorem those_spec (hw : Wide) (hc : Formed c) (t : board.Test) :
    board.Session.those c t ⦃ x => parties x = (session H c).those (test (session H c) t) ⦄ := by
  have n128 := Formed.n128 hc
  have len : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
  unfold board.Session.those board.Session.those_loop
  refine index_loop _ (fun k x => parties x = (Icc 1 k).filter fun j => ∃ a ∈ places c.posts.val j, test (session H c) t a)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < c.posts.val.length := by simpa using hi
    have step : ∀ p : Prop, (p ↔ ∃ a ∈ places c.posts.val (i.val + 1), test (session H c) t a) → ∀ y : U128,
        parties y = (if p then parties x ∪ {i.val + 1} else parties x) →
        parties y = (Icc 1 (i.val + 1)).filter fun j => ∃ a ∈ places c.posts.val j, test (session H c) t a := by
      intro p hp y hy
      rw [hy, hx, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), filter_insert]
      simp only [← hp]
      split_ifs
      · rw [insert_eq, union_comm]
      · rfl
    unfold board.Session.those_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨o, ho⟩
    rw [places_at hi, ← ho] at step
    cases o with
    | none => exact ret ⟨_, rfl, step False (by simp) x (by simp)⟩
    | some a =>
      refine spec_bind (passes_spec (H := H) hw hc t a) fun b hb => ?_
      split_ifs with h
      · refine only_at i (by omega) _ _ fun y hy => ?_
        simp only [lift, bind_tc_ok]
        exact ret ⟨_, rfl, step True (by simp [hb.1 h]) _ (by simp [hy])⟩
      · exact ret ⟨_, rfl, step False (by simp [mt hb.2 h]) x (by simp)⟩
  · intro it it' x e hx
    unfold board.Session.those_loop.body
    simp only [e, bind_tc_ok]
    refine ret ⟨_, rfl, ?_⟩
    rw [hx]
    simp [Session.those, session, rulesOf, len]

theorem bound_set (hw : Wide) (hc : Formed c) : board.Session.bound c ⦃ x => parties x = (session H c).bound ⦄ := by
  unfold board.Session.bound Session.bound
  refine spec_bind (those_spec (H := H) hw hc .Bound) fun x hx => spec_bind (count_spec x) fun i hi => ?_
  simp only [deref, lift, bind_tc_ok]
  change parties x = (session H c).those fun a => BoundStep a.post.step at hx
  rw [← hx, ← hi]
  show _ ⦃ y => parties y = if c.setup.val.f.val < _ then _ else _ ⦄
  split_ifs with h1 h2 h3
  · exact ret rfl
  · exact absurd (by scalar_tac) h2
  · exact absurd (by scalar_tac) h1
  · exact ret parties_zero

theorem follows_spec (hc : Formed c) (round j : U16) (step : U8) (h1 : 1 ≤ j.val) (h2 : j.val ≤ c.setup.val.n.val) :
    board.Session.follows c round j step ⦃ b => b = true ↔ (session H c).Follows round.val j.val step.val ⦄ := by
  have w := wide_val j
  have len : c.steps.val.length = c.setup.val.n.val := hc.2.1
  have ws : (core.convert.num.FromU16U8.from step).val = step.val := by simp
  unfold board.Session.follows Session.Follows
  simp only [sums, casts, lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨last, hl⟩
  have e : (session H c).steps j.val = last.val := by
    have : j.val - 1 = i.val := by omega
    simp [session, show j.val ≠ 0 by omega, this, nats, hl, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i.val < c.steps.val.length by omega)]
  have t : (session H c).roots.table.isSome = c.roots.table.isSome := by simp [session, roots]
  rw [e, t]
  simp only [nums]
  split_ifs
  any_goals (refine ret ?_; simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff, true_iff]; scalar_tac)
  step as ⟨x, hx⟩
  simp only [decide_eq_true_eq]
  scalar_tac

theorem owes_spec (hw : Wide) (hc : Formed c) (j : U16) (size : U32) : board.Session.owes c j size ⦃ b => b = true ↔
    ∃ a ∈ (session H c).posts j.val, a.owed ≠ ∅ ∧ a.shown = none ∧
      size.val ≤ #a.owed * (4 + (session H c).rules.maxPart a.post.step) ⦄ := by
  unfold board.Session.owes
  refine spec_bind (post_spec (H := H) j) fun o ho => ?_
  rw [← ho]
  cases o with
  | none => exact ret (by simp)
  | some a =>
    refine spec_bind (count_spec _) fun i hi => ?_
    simp only [deref, lift, bind_tc_ok]
    refine spec_bind (max_part_spec hw hc.1.1 _) fun i2 h2 => ?_
    have l := max_part_le hc.1.1 a.post.step.val
    have four : (4#usize).val = 4 := rfl
    refine spec_bind (uadd hw (by omega)) fun i3 h3 => ?_
    have : (UScalar.cast .Usize i).val * i3.val ≤ 128 * 2 ^ 37 := by
      rw [hi]; gcongr; exact card_le _; omega
    refine spec_bind (umul hw (by omega)) fun most hm => ?_
    have e : most.val = #(place a).owed * (4 + (session H c).rules.maxPart (place a).post.step) := by
      rw [hm, hi, h3, h2]; rfl
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', ← e]
    split_ifs with g1 g2
    · refine ret ?_
      have := (bne_zero_iff _).1 g1
      simp only [place]; simp_all [UScalar.le_equiv]
    · exact ret (by simp only [place]; simp_all)
    · exact ret (by have := mt (bne_zero_iff _).2 g1; simp only [place]; simp_all)

theorem cast32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by simp

theorem outside {x y : U128} : x &&& ~~~y = 0#u128 ↔ parties x ⊆ parties y := by
  rw [eq_zero_iff, parties_and, parties_not, ← disjoint_iff_inter_eq_empty, disjoint_left]
  simp only [mem_sdiff, not_and, not_not]
  exact ⟨fun h a ha => h ha (parties_sub x ha), fun h a ha _ => h ha⟩

theorem apart {x y : U128} {j : ℕ} (h : parties y = {j}) : x &&& y = 0#u128 ↔ j ∉ parties x := by
  rw [eq_zero_iff, parties_and, h, ← disjoint_iff_inter_eq_empty, disjoint_singleton_right]

theorem head_fits (hw : Wide) (hc : Formed c) (p : board.Post) :
    (do let i ← board.max_head c.setup.val p.step; ok (decide (UScalar.cast .Usize p.size ≤ i))) ⦃ b =>
      b = true ↔ (post p).size ≤ (session H c).rules.maxHead (post p).step ⦄ := by
  refine spec_bind (max_head_spec hw hc.1.1 _) fun i hi => ret ?_
  show _ ↔ p.size.val ≤ maxHead _ p.step.val
  rw [← hi, ← cast32]; simp only [decide_eq_true_eq, UScalar.le_equiv]

theorem table_ne (a : Option (Array U8 48#usize)) (r : Array U8 48#usize) :
    core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
      (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8)) a (some r) ⦃ b =>
        b = true ↔ a.map dig ≠ some (dig r) ⦄ := by
  obtain ⟨b, e, rfl⟩ := spec_imp_exists (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec
    (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8) (fun x y => by convert array_eq x y) a (some r))
  rw [ne_of_eq _ e]
  refine ret ?_
  cases a with
  | none => simp
  | some a => simpa using not_congr ⟨congrArg dig, Refine.Seed.Session.Proof.dig_inj⟩

/-- The tests that all signed entries meet first. -/
theorem opening (hc : Formed c) (r j : U16) (g : board.Stage) (rest : Result Bool) (Q : Prop)
    (h : 1 ≤ j.val → j.val ≤ c.setup.val.n.val → rest ⦃ b => b = true ↔ Q ⦄) :
    (if r != c.round then ok false else do
      let b ← core.cmp.PartialEq.ne.trait_default board.Stage.Insts.CoreCmpPartialEqStage g c.stage
      if b then ok false else do
        let b1 ← board.Session.listed c j
        if b1 then do
          let b2 ← board.Session.done c
          if b2 then ok false else rest
        else ok false) ⦃ b => b = true ↔
      (r.val = (session H c).round ∧ stage g = (session H c).stage ∧ (session H c).Listed j.val) ∧
        ¬ (session H c).Done ∧ Q ⦄ := by
  have e1 : (session H c).round = c.round.val := rfl
  have e2 : (session H c).stage = stage c.stage := rfl
  rw [e1, e2, stage_ne]
  simp only [bind_tc_ok]
  split_ifs with h1 h2
  · exact ret (by simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at h1; simp [h1])
  · exact ret (by simp_all)
  · have h1 : r.val = c.round.val := by simpa [UScalar.eq_equiv] using h1
    have h2 : stage g = stage c.stage := by simpa using h2
    refine spec_bind (listed_spec (H := H) hc j) fun b1 g1 => ?_
    split_ifs with k1
    · refine spec_bind (done_spec (H := H)) fun b2 g2 => ?_
      have l := g1.1 k1
      split_ifs with k2
      · exact ret (by simp [g2.1 k2])
      · exact spec_mono (h l.1 l.2.1) fun b hb => by simp [hb, h1, h2, l, mt g2.2 k2]
    · exact ret (by simp [mt g1.2 k1])

theorem admits_spec (hw : Wide) (hc : Formed c) (e : board.Entry) :
    board.Session.admits c e ⦃ b => b = true ↔ (session H c).Admits (entry e) ⦄ := by
  have n128 := Formed.n128 hc
  unfold board.Session.admits Session.Admits
  cases e <;> simp only [board.Entry.place, bind_tc_ok, entry, Entry.place, Option.mem_def, Option.some.injEq,
    forall_eq', deref, lift, uncurry_apply_pair, reduceCtorEq, false_imp_iff, implies_true, true_and]
  · rename_i r j p s
    refine opening hc r j .Posts _ _ fun h1 h2 => spec_bind (post_spec (H := H) j) fun o ho => ?_
    split_ifs with k1
    · refine spec_bind (follows_spec (H := H) hc r j p.step h1 h2) fun b hb => ?_
      have : (session H c).posts j.val = none := by rw [← ho]; simpa using k1
      split_ifs with k2
      · exact spec_mono (head_fits (H := H) hw hc p) fun b' hb' => by simp [hb', this, show Session.Follows _ _ _ (post p).step from hb.1 k2]
      · exact ret (by simp [show ¬ Session.Follows _ _ _ (post p).step from mt hb.2 k2])
    · have : (session H c).posts j.val ≠ none := by
        rw [← ho]; cases o
        · simp at k1
        · simp
      exact ret (by simp [this])
  · rename_i r j hd pt s
    refine opening hc r j .Heads _ _ fun h1 h2 => spec_bind (only_parties j h1 (by omega)) fun i hi => ?_
    simp only [apart hi]
    split_ifs with k1
    · exact ret (by simp [show j.val ∈ (session H c).readers from k1])
    · refine spec_bind (those_spec (H := H) hw hc .Any) fun i2 h2 => ?_
      simp only [outside]
      change parties i2 = (session H c).senders at h2
      rw [h2]
      split_ifs with k2
      · refine spec_bind (bound_set (H := H) hw hc) fun i5 h5 => ret ?_
        simp [show j.val ∉ (session H c).readers from k1, k2, h5]
      · exact ret (by simp [k2])
  · rename_i r j z d s
    exact opening hc r j .Shows _ _ fun _ _ => owes_spec hw hc j z
  · rename_i r j bs s
    refine opening hc r j .Bundles _ _ fun h1 h2 => spec_bind (only_parties j h1 (by omega)) fun i hi => ?_
    simp only [apart hi]
    split_ifs with k1
    · exact ret (by simp [show j.val ∈ (session H c).readers from k1])
    · refine spec_bind (those_spec (H := H) hw hc .Shown) fun i2 h2 => ret ?_
      change parties i2 = (session H c).shown at h2
      simp [outside, h2, show j.val ∉ (session H c).readers from k1]
  · refine spec_bind (done_spec (H := H)) fun b hb => ?_
    split_ifs with k
    · exact ret (by simp [hb.1 k])
    · exact spec_mono (table_ne _ _) fun b' hb' => by rw [hb']; exact (and_iff_right (mt hb.2 k)).symm

theorem fits_spec (hw : Wide) (hc : Formed c) (r j : U16) (p : board.Post) (h1 : 1 ≤ j.val)
    (h2 : j.val ≤ c.setup.val.n.val) : board.Session.fits c r j p ⦃ b => b = true ↔
      ((post p).step = 17 ∧ 0 < (session H c).rules.keys ∧ 7 < r.val ∨
        ((session H c).stage ≠ .posts ∨ ((session H c).posts j.val).isSome) ∧
          (session H c).Follows r.val j.val (post p).step) ∧ (post p).size ≤ (session H c).rules.maxHead (post p).step ⦄ := by
  unfold board.Session.fits
  simp only [sums, casts, lift, bind_tc_ok, deref]
  refine cut (fun x : board.Session × Bool => x.1 = c ∧ (x.2 = true ↔ (post p).step = 17 ∧ 0 < (session H c).rules.keys ∧ 7 < r.val))
    ?_ ?_
  · show _ ⦃ (x : board.Session × Bool) => x.1 = c ∧ (x.2 = true ↔ p.step.val = 17 ∧ 0 < c.setup.val.plan.count.val ∧ 7 < r.val) ⦄
    simp only [nums]
    split_ifs <;> simp_all
  rintro ⟨c', joins⟩ ⟨e, hj⟩
  obtain rfl : c = c' := e.symm
  simp only [stage_ne, bind_tc_ok, uncurry_apply_pair]
  refine cut (fun b => b = true ↔ (session H c).stage ≠ .posts ∨ ((session H c).posts j.val).isSome) ?_ ?_
  · have e : (session H c).stage = stage c.stage := rfl
    have e' : stage .Posts = .posts := rfl
    rw [e, e']
    split_ifs with k
    · exact ret (by simp_all)
    · exact spec_bind (post_spec (H := H) j) fun o ho => ret (by
        have k : stage c.stage = .posts := by simpa using k
        rw [← ho, k]; simp)
  intro posted hp
  dsimp only at hj
  rw [← hj, ← hp]
  split_ifs with k1 k2
  · exact spec_mono (head_fits (H := H) hw hc p) fun b hb => by simp [hb, k1]
  · refine spec_bind (follows_spec (H := H) hc r j p.step h1 h2) fun b hb => ?_
    split_ifs with k3
    · exact spec_mono (head_fits (H := H) hw hc p) fun b' hb' => by
        simp [hb', k2, show Session.Follows _ _ _ (post p).step from hb.1 k3]
    · exact ret (by simp [k1, show ¬ Session.Follows _ _ _ (post p).step from mt hb.2 k3])
  · exact ret (by simp [k1, k2])

theorem rank_cast (g : board.Stage) : (IScalar.hcast .U8 (read_discriminant g : Isize)).val = rank (stage g) := by
  cases g <;> simp [read_discriminant, board.Stage.read_discriminant, stage, rank, IScalar.hcast_val_eq]

/-- The tests that an entry for a later stage meets first. -/
theorem coming (hc : Formed c) (r j : U16) (g : board.Stage) (rest : Result Bool) (Q : Prop)
    (h : 1 ≤ j.val → j.val ≤ c.setup.val.n.val → rest ⦃ b => b = true ↔ Q ⦄) :
    (do
      let later : Bool ← if r > c.round then ok true else if r = c.round then
        ok (decide (IScalar.hcast .U8 (read_discriminant g : Isize) > IScalar.hcast .U8 (read_discriminant c.stage : Isize)))
        else ok false
      if later then do
        let i ← r - c.round
        if i > 1#u16 then ok false else do
          let b ← board.Session.listed c j
          if b then do
            let b1 ← board.Session.done c
            if b1 then ok false else rest
          else ok false
      else ok false) ⦃ b => b = true ↔
      (r.val = (session H c).round + 1 ∨ r.val = (session H c).round ∧ rank (session H c).stage < rank (stage g)) ∧
        (session H c).Listed j.val ∧ ¬ (session H c).Done ∧ Q ⦄ := by
  have e1 : (session H c).round = c.round.val := rfl
  have e2 : (session H c).stage = stage c.stage := rfl
  rw [e1, e2]
  refine cut (fun b => b = true ↔ c.round.val < r.val ∨ r.val = c.round.val ∧
    rank (stage c.stage) < rank (stage g)) ?_ fun later hl => ?_
  · simp only [nums, rank_cast]
    split_ifs <;> simp_all
  split_ifs with k
  · have := hl.1 k
    step as ⟨i, hi⟩
    split_ifs with k1
    · exact ret (by simp only [Bool.false_eq_true, false_iff]; scalar_tac)
    · have m : r.val = c.round.val + 1 ∨ r.val = c.round.val ∧ rank (stage c.stage) < rank (stage g) := by scalar_tac
      refine spec_bind (listed_spec (H := H) hc j) fun b1 g1 => ?_
      split_ifs with k2
      · refine spec_bind (done_spec (H := H)) fun b2 g2 => ?_
        have l := g1.1 k2
        split_ifs with k3
        · exact ret (by simp [g2.1 k3])
        · exact spec_mono (h l.1 l.2.1) fun b hb => by simp [hb, m, l, mt g2.2 k3]
      · exact ret (by simp [mt g1.2 k2])
  · have := mt hl.2 k
    exact ret (by simp only [Bool.false_eq_true, false_iff]; omega)

theorem ahead_spec (hw : Wide) (hc : Formed c) (e : board.Entry) :
    board.Session.ahead c e ⦃ b => b = true ↔ (session H c).Ahead (entry e) ⦄ := by
  unfold board.Session.ahead Session.Ahead
  cases e <;> simp only [board.Entry.place, bind_tc_ok, entry, Entry.place, Option.mem_def, Option.some.injEq,
    exists_eq_left', lift, uncurry_apply_pair, reduceCtorEq, false_and, exists_false]
  · rename_i r j p s
    exact coming hc r j .Posts _ _ (fits_spec hw hc r j p)
  · exact coming hc _ _ .Heads _ _ fun _ _ => ret (by simp)
  · exact coming hc _ _ .Shows _ _ fun _ _ => ret (by simp)
  · exact coming hc _ _ .Bundles _ _ fun _ _ => ret (by simp)
  · exact ret (by simp)

theorem awaits_spec (hw : Wide) (hc : Formed c) (e : board.Entry) : board.Session.awaits c e ⦃ b =>
    b = true ↔ (session H c).Ahead (entry e) ∨ (session H c).Admits (entry e) ⦄ := by
  unfold board.Session.awaits
  refine spec_bind (ahead_spec (H := H) hw hc e) fun b hb => ?_
  split_ifs with k
  · exact ret (by simp [hb.1 k])
  · exact spec_mono (admits_spec (H := H) hw hc e) fun b' hb' => by simp [hb', mt hb.2 k]

end Refine.ChainBoard.Proof
