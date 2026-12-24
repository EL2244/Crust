import Refine.SeedEngineFirm.Proof.Account.Levels
/-! # The message of the prover -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend lend' fits_spec)
open Refine.Mldsa (Gives)
open Sheet (kept_on rules)

theorem matched_spec (W : Words64) (B : Prove.Books) {a b own shadow} (k) (ha : IsSheet a own) (hb : IsSheet b shadow) :
    firm.account.prover.matched k a b ⦃ r => (r = true ↔ own.owner = ownerOf (some k) ∧ own.j = k.me.val ∧ shadow.j = own.j ∧ shadow.owner = none ∧
      own.book.shape = shadow.book.shape ∧ own.named = shadow.named) ⦄ := by
  unfold firm.account.prover.matched
  refine spec_bind (fits_spec ha _) fun f hf => spec_bind (Pₘ := fun x => x.1 = a ∧ x.2.1 = b ∧ (x.2.2 = true ↔ own.owner = ownerOf (some k) ∧
    own.j = k.me.val ∧ shadow.j = own.j ∧ shadow.owner = none)) ?_ ?_
  · rw [← hf, ← ha.fixed.2.1, ← hb.fixed.2.1, ← hb.fixed.2.2.1]
    split_ifs <;> simp_all [nums]
  rintro ⟨_, _, g⟩ ⟨rfl, rfl, hg⟩
  simp only [uncurry_apply_pair]
  split
  · refine spec_bind (((B W).2 _ _ ha.book.1 ha.book.2.1).2.2.1 _ _ hb.book.1 hb.book.2.1).1 fun l hl => ?_
    have := hg.1 ‹_›
    split
    · rw [vec_eq, spec_ok, decide_eq_true_eq, ← ha.fixed.2.2.2, ← hb.fixed.2.2.2, bytes_inj]
      exact ⟨fun e => ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, hl.1 ‹_›, e ▸ rfl⟩, fun e => alloc.vec.Vec.ext _ _ e.2.2.2.2.2⟩
    · exact (spec_ok _).2 (by tauto)
  · exact (spec_ok _).2 (by tauto)
theorem proves_of (H : Prove.Piled) (B : Prove.Books) (M : Masks) (S : Signers) : Proves := by
  intro W X aes hX sg pen k kid case a b own shadow y hsg ha hb on on' hy
  have := umax W
  have := sig_val
  have small : entries own.book < 2 ^ 30 := by have := on.2.2.2.1; omega
  have small' : entries shadow.book < 2 ^ 30 := by have := on'.2.2.2.1; omega
  suffices q : ∀ n sig, (∀ z, y = .ok z → pen.Gives (claimText (bytes kid.val) .Summary pen.me z.2 []) n sig) → firm.account.prover.prove sg k kid case a b
      ⦃ r sg' => match y with
        | .error e => r = .Err e ∧ sg' = sg
        | .ok z => (∃ v, r = .Ok v ∧ bytes v.val = z.1 ++ sig) ∧ IsSigner sg' { pen with uses := n } ⦄ by
    rcases y with e | z
    exacts [q 0 [] nofun, fun n sig g => q n sig fun _ e => by cases e; exact g]
  intro n sig gives
  unfold firm.account.prover.prove firm.account.prover.proved
  refine spec_bind (of_spec W B ha.book.1 ha.book.2.1 small) fun o ho => ?_
  rw [proved] at hy
  rcases e : shapeOf own.book with _ | s <;> rw [e] at ho hy <;> rcases o with v | c
  · cases ho
  · obtain rfl : c = .Order := ho
    obtain rfl := Option.some.inj hy
    simp only [branch_err, passed_on, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  swap
  · cases ho
  replace ho : IsShape v s := ho
  have := parts_le ho
  have lp := (parts_small ho).1
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (matched_spec W B k ha hb) fun f hf => ?_
  split
  swap
  · rw [Option.filter_some, if_neg fun c => ‹¬ f = true› (hf.2 (by have := of_decide_eq_true c; tauto))] at hy
    obtain rfl := Option.some.inj hy
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hf.1 ‹_›
  refine spec_bind (most_spec W).2 fun m hm => ?_
  split
  · rw [Option.filter_some, if_neg fun c => by have := (of_decide_eq_true c).2.2.2.2.2.2; rw [bytes_length] at this; scalar_tac] at hy
    obtain rfl := Option.some.inj hy
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  rw [Option.filter_some, if_pos (decide_eq_true ⟨m1, m2, m3, m4, m5, m6, by rw [bytes_length]; scalar_tac⟩)] at hy
  obtain ⟨_, z0, -⟩ | ⟨_, z0, hy⟩ := bind_some hy <;> cases lift_some z0
  obtain ⟨b1, b2⟩ := shape_blocks e
  have sz : own.book.sizes = shadow.book.sizes ∧ own.book.shorts = shadow.book.shorts := ⟨congrArg (·.1) m5, congrArg (·.2.1) m5⟩
  have t1 : own.terms = shadow.terms := on.2.1.trans on'.2.1.symm
  have same := same_add ha.book.2.1 hb.book.2.1 ha.book.2.2.1 hb.book.2.2.1 m5 ha.book.2.2.2 (t1 ▸ hb.book.2.2.2)
  have ok := same.ok ha.book.2.1
  have len := shortInner_length ok
  have same' := same_enter ok len (own.book.add shadow.book).inner
  refine spec_bind (statement_spec W B kid case hb small') fun st hst => spec_bind (parts_spec W ho) fun parts hp =>
    spec_bind (all_bytes_spec W ho parts.deref (by rwa [deref_val]) _ (by omega)) fun room _ => spec_bind (masks_spec W M X hX ho on.1 a.j st) fun μ hμ => ?_
  rw [hst, ha.fixed.2.1, ← deref_val μ] at hμ
  refine spec_bind ((((B W).2 _ _ ha.book.1 ha.book.2.1).2.2.1 _ _ hb.book.1 hb.book.2.1).2 m5 ?_) fun bk hbk => ?_
  · have := same.parts.1.length_eq
    rw [List.map_congr_left ha.book.2.2.2, List.map_congr_left hb.book.2.2.2, List.map_const', List.map_const', t1]
    simpa using congrArg (List.replicate · (degreeOf shadow.terms)) (by simpa [Book.shape] using congrArg (·.2.2.2.2.1.length) m5)
  obtain ⟨-, -, -, -, c5, c6, -⟩ := (B W).2 _ _ hbk ok
  refine spec_bind c5 fun inner ⟨u, d, i1, i2, i3⟩ => ?_
  rw [← to_slice_val] at i1
  have li (i) (hi : i < 6) : pick (fun _ _ l => l.length) (own.book.add shadow.book).inner i = s.inputs[1 + i]! := by
    rw [b2]; interval_cases i <;> exact List.length_map _
  simp only [lift, bind_tc_ok]
  refine spec_bind (put_inputs_spec W H ho inner.to_slice μ.deref i1 i2 i3 (by rw [len, b2]; rfl) li hμ _ rfl) fun o1 ⟨e1, l1⟩ => ?_
  refine spec_bind (c6 inner.to_slice _ d _ (own.book.add shadow.book).inner i1 (.inl ⟨u, rfl, i2⟩) len ?_ ?_) fun bk' hbk' => ?_
  · obtain ⟨_, _, _, _, _, _, e, h0, h1, h2, h3, h4, h5⟩ := i3
    exact ⟨_, _, _, _, _, _, e, .inl h0, .inl h1, .inl h2, .inl h3, .inl h4, .inl h5⟩
  · exact .cons (List.length_map _).ge (.cons (List.length_map _).ge (.cons (List.length_map _).ge (.cons (List.length_map _).ge
      (.cons (List.length_map _).ge (.cons (List.length_map _).ge .nil)))))
  refine spec_bind ((B W).2 _ _ hbk' (same'.ok ok)).2.2.2.2.2.2.1 fun g hg => ?_
  dsimp only at hy
  split
  swap
  · rw [if_pos (mt hg.2 ‹_›)] at hy
    obtain rfl := Option.some.inj hy
    refine kept_on rules.2.1 _ ?_
    simp only [Bool.false_eq_true, if_false]
    exact spec_bind (wipe_words _ ⟨_, rfl⟩ _) fun _ _ => (spec_ok _).2 ⟨rfl, rfl⟩
  rw [if_neg (not_not.2 (hg.1 ‹_›)), ← e1] at hy
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => spec_bind (step_spec st _) fun g0 e0 => spec_bind (lasts_spec W H ho _ hμ) fun last hl =>
    spec_bind (coins_spec g0) fun s0 hs0 => ?_
  rw [deref_val, hst] at e0
  rw [← e0] at hy
  obtain ⟨c, z3, rfl⟩ | ⟨first, z3, hy⟩ := bind_some hy <;> obtain ⟨q, z4, hw⟩ := weigh_spec W B hbk' (same'.ok ok) (same'.closed (same.closed ha.book.2.2.1))
    (b1.trans (by rw [Book.blocks, Book.blocks, same'.sizes, same.sizes])) hs0 last hl a.without z3 <;> cases z4
  refine spec_bind hw fun ⟨c, _⟩ ⟨w1, w2⟩ => ?_
  obtain ⟨c', z5, rfl⟩ | ⟨⟨c', g1, out⟩, z5, hy⟩ := bind_some hy <;> refine spec_bind (levels_spec W H ho w1 w2 μ.deref hμ g0 o1 l1 z5) ?_ <;>
    rintro ⟨r, c1, o2⟩ f1
  · obtain rfl : r = _ := f1
    simp only [branch_err, passed_on, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain ⟨⟨_, rfl⟩, f2, f3, f4, f5⟩ := f1
  have all : (s.parts.map partBytes).sum = o2.val.length + partBytes s.parts[1 + s.levels]! := by
    rw [f5, get_eq (by omega), ← List.sum_singleton (x := partBytes _), ← List.map_singleton, ← List.sum_append, ← List.map_append,
      ← List.take_succ_eq_append_getElem, List.take_of_length_le (by omega)]
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (put_lefts_spec W H ho f2 f3 o2 (by omega)) fun o3 ⟨e3, l3⟩ => ?_
  step as ⟨_, _⟩
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => ?_
  dsimp only at f4 hy
  rw [← f4, ← e3, ← deref_val o3] at hy
  obtain ⟨c', z6, rfl⟩ | ⟨t, z6, hy⟩ := bind_some hy <;> refine spec_bind (tail_of_spec W H ho B kid case hb small' ⟨by rw [b1, Book.blocks, sz.1]; rfl,
    by rw [b2, sz.1, sz.2]⟩ o3.deref (by rw [deref_val]; omega) z6) fun r hr => ?_ <;> rcases r with t' | c''
  · cases hr
  · simp only [branch_err, passed_on, bind_tc_ok]
    exact (spec_ok _).2 ⟨congrArg _ hr, rfl⟩
  swap
  · cases hr
  obtain rfl := Option.some.inj hy
  obtain ⟨rfl, -⟩ := hr
  have g := gives _ rfl
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (summary_spec kid case _) fun sm hsm => ?_
  rw [deref_val] at hsm
  refine spec_bind (((S W).2 sg pen hsg).2.2.2 kid sm _ _ n sig (by simp) (hsm ▸ g)) fun ⟨w, sg'⟩ ⟨s1, s2⟩ => ?_
  have l := Claims.gives_length g
  rw [← s1, bytes_length] at l
  exact spec_bind (add_bytes W o3 _ (by rw [deref_val]; omega)) fun o4 e4 => (spec_ok _).2 ⟨⟨o4, rfl, by rw [e4.1, deref_val, deref_val, s1]⟩, s2⟩

end Refine.SeedEngineFirm.Proof.Account
