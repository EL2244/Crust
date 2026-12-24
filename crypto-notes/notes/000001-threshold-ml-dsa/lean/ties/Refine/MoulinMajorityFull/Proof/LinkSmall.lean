import Refine.MoulinMajorityFull.Proof.LinkMath
import Refine.MoulinMajorityFull.Proof.StreamHash
import Rust.MoulinMajorityFull.Funs.Link
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.LinkMath
theorem link.same_loop_spec (a b : Slice U8) (hab : a.val.length = b.val.length) (d : U8) (k : Usize)
    (hk : k.val ≤ a.val.length) (hd : d.bv = differ (a.val.map (·.bv)) (b.val.map (·.bv)) k.val) :
    link.same_loop a b d k ⦃ r => r.bv = differ (a.val.map (·.bv)) (b.val.map (·.bv)) a.val.length ⦄ := by
  unfold link.same_loop
  refine loop.spec_decr_nat (fun x => a.val.length - x.2.val)
    (fun x => x.2.val ≤ a.val.length ∧ x.1.bv = differ (a.val.map (·.bv)) (b.val.map (·.bv)) x.2.val) _ _ _ ?_ ⟨hk, hd⟩
  rintro ⟨d', k'⟩ ⟨a1, a2⟩
  unfold link.same_loop.body
  dsimp only at *
  split
  · step*
    have hk' : k'.val < a.val.length := by scalar_tac
    have hk'' : k'.val < b.val.length := hab ▸ hk'
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [k1_post, differ_succ, ← a2]
    simp only [differ1_post1, i3_post1, i1_post, i2_post]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk'']
  · step*
@[step] theorem link.same_spec (a b : Slice U8) : link.same a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold link.same
  dsimp only
  split
  · rename_i ne
    simp only [spec_ok]
    have hne : a.val.length ≠ b.val.length := by simp at ne; scalar_tac
    simp only [false_eq_decide_iff]
    intro e; exact hne (e ▸ rfl)
  · rename_i eq
    have hab : a.val.length = b.val.length := by scalar_tac
    step with link.same_loop_spec a b hab 0#u8 0#usize (by simp) (by simp [differ_zero]) as ⟨d, hd⟩
    simp only [core.hint.black_box, bind_tc_ok, spec_ok]
    refine decide_eq_decide.mpr ?_
    have e := differ_length_eq_zero (a.val.map (·.bv)) (b.val.map (·.bv)) (by simp [hab])
    rw [List.length_map] at e
    rw [UScalar.eq_equiv_bv_eq]
    simp only [hd, show (0#u8).bv = 0 from rfl, e]
    exact List.map_inj_right fun x y h => (UScalar.eq_equiv_bv_eq x y).mpr h
@[step] theorem link.tag_of_spec [X : MoulinMajority.Rust.Ext] (key nm i j : Slice U8) (digest : Array U8 64#usize) (x : Slice U8) :
    link.tag_of key nm i j digest x ⦃ r => bytes r.val =
      (X.prfOf (bytes key.val) "echo" [bytes nm.val, bytes i.val, bytes j.val, bytes digest.val, bytes x.val]).read 0 32 ⦄ := by
  unfold link.tag_of
  have sp := spells_toStr "echo" (by decide +kernel)
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  step with prf_spec key sp s1 as ⟨s2, hs2⟩
  step with ReadsAt.bytes hs2.at 32#usize (by norm_num) as ⟨a, st, ha, hst⟩
  have e : parts s1.val = [bytes nm.val, bytes i.val, bytes j.val, bytes digest.val, bytes x.val] := by
    subst hs1 hs; simp [parts, Array.make, Array.to_slice]
  rw [← e]; simpa using ha
@[step] theorem link.lower_first_spec (p o : Usize) :
    link.lower_first p o ⦃ r => r.val.map (·.val) = [min p.val o.val, max p.val o.val] ⦄ := by
  unfold link.lower_first
  split <;> simp <;> scalar_tac
theorem link.others_loop_spec (e place : Usize) (ps : alloc.vec.Vec Usize) (o : Usize) {a : ℕ} (ha : a ≤ o.val)
    (he : o.val ≤ e.val) (hps : ps.val.map (·.val) = othersUpTo a (o.val - a) place.val) :
    link.others_loop e place ps o ⦃ r => r.val.map (·.val) = othersUpTo a (e.val - a) place.val ⦄ := by
  unfold link.others_loop
  refine loop.spec_decr_nat (fun x => e.val - x.2.val) (fun x => a ≤ x.2.val ∧ x.2.val ≤ e.val ∧
    x.1.val.map (·.val) = othersUpTo a (x.2.val - a) place.val) _ _ _ ?_ ⟨ha, he, hps⟩
  rintro ⟨qs, q⟩ ⟨a1, a2, a3⟩
  unfold link.others_loop.body
  dsimp only at *
  have hl : qs.val.length ≤ q.val - a := by
    have := congrArg List.length a3; simp only [List.length_map] at this; rw [this]
    exact (List.length_filter_le _ _).trans (by simp)
  split
  · rename_i lt
    split
    · rename_i ne
      step as ⟨qs', hqs⟩
      step as ⟨q', hq⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have ne' : q.val ≠ place.val := by
        intro e; simp only [bne_iff_ne, ne_eq] at ne; exact ne (by scalar_tac)
      rw [hqs, List.map_append, a3, hq, show q.val + 1 - a = q.val - a + 1 by omega, othersUpTo_succ,
        show a + (q.val - a) = q.val by omega, if_pos ne']
      rfl
    · rename_i eq
      step as ⟨q', hq⟩
      have eq' : q.val = place.val := by simp at eq; scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [a3, hq, show q.val + 1 - a = q.val - a + 1 by omega, othersUpTo_succ,
        show a + (q.val - a) = q.val by omega, if_neg (by simpa using eq'), List.append_nil]
  · have : q.val = e.val := by scalar_tac
    simp only [spec_ok]; rw [a3, this]
@[step] theorem link.others_spec (places : core.ops.range.Range Usize) (place : Usize)
    (h : places.start.val ≤ places.end.val) :
    link.others places place ⦃ r => r.val.map (·.val) = othersUpTo places.start.val (places.end.val - places.start.val) place.val ⦄ := by
  unfold link.others
  step
  exact link.others_loop_spec _ _ _ _ le_rfl h (by simp [othersUpTo_zero, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
@[step] theorem link.block_spec (keys : Slice U8) (k : Usize) (h : 64 * k.val ≤ keys.val.length) :
    link.block keys k ⦃ r => r.val = (keys.val.drop (64 * k.val)).take 64 ⦄ := by
  unfold link.block
  simp only [link.RUN_KEY]
  step*
  split
  · step*
    have hl : (↑keys.len : ℕ) = keys.val.length := by simp
    rw [r_post, List.slice, i3_post, hl,
      List.take_of_length_le (by simp), List.take_of_length_le (by simp; scalar_tac)]
  · step*
    rw [r_post, List.slice, i3_post, end_post, x_post]
    congr 1; omega
theorem link.entries_loop_spec (data0 : alloc.vec.Vec (alloc.vec.Vec U8)) (d : alloc.vec.Vec (alloc.vec.Vec U8))
    (es : alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8))) (i : Usize) (hi : i.val ≤ d.val.length)
    (hl : d.val.length = data0.val.length) (hd : d.val.drop i.val = data0.val.drop i.val)
    (he : es.val = data0.val.take i.val) :
    link.entries_loop d es i ⦃ r => r.val = data0.val ⦄ := by
  unfold link.entries_loop
  refine loop.spec_decr_nat (fun x => d.val.length - x.2.2.val) (fun x => x.2.2.val ≤ d.val.length ∧
    x.1.val.length = data0.val.length ∧ x.1.val.drop x.2.2.val = data0.val.drop x.2.2.val ∧
    x.2.1.val = data0.val.take x.2.2.val) _ _ _ ?_ ⟨hi, hl, hd, he⟩
  rintro ⟨d', es', i'⟩ ⟨a1, a2, a3, a4⟩
  unfold link.entries_loop.body
  dsimp only at *
  have sn : ∀ {T : Type} (W : secret.Wipe T) (x : T), secret.Secret.new W x = ok x := fun _ _ => rfl
  split
  · have h1 : i'.val < d'.val.length := by scalar_tac
    have h2 : i'.val < data0.val.length := a2 ▸ h1
    have hx : d'.val[i'.val]? = data0.val[i'.val]? := by
      have := congrArg (fun l => l[0]?) a3; simpa using this
    step*
    subst index_mut_back_post
    simp only [sn, bind_tc_ok]
    step as ⟨es'', hes⟩
    step as ⟨i'', hi''⟩
    refine ⟨by scalar_tac, by rw [alloc.vec.Vec.set_val_eq, List.length_set, a2], ?_, ?_, by scalar_tac⟩
    · rw [hi'', alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (by omega),
        ← List.drop_drop, a3, List.drop_drop]
    · rw [hes, a4, hi'', List.take_add_one, v_post, List.getElem?_eq_getElem h2]
      simp only [Option.toList]
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hx
      rw [Option.some.inj hx]
  · have e : i'.val = data0.val.length := by scalar_tac
    simp only [spec_ok]; rw [a4, e, List.take_of_length_le le_rfl]
@[step] theorem link.entries_spec (data : alloc.vec.Vec (alloc.vec.Vec U8)) :
    link.entries data ⦃ r => r.val = data.val ⦄ := by
  unfold link.entries
  exact link.entries_loop_spec data data _ 0#usize (by simp) rfl rfl (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
theorem link.take_listed_loop_spec (data0 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8))) (listed : Slice Usize)
    (hl : ∀ i ∈ listed.val, i.val < data0.val.length) (hd : (listed.val.map (·.val)).Nodup)
    (d : alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8)))
    (tk : alloc.vec.Vec (Usize × secret.Secret (alloc.vec.Vec U8))) (k : Usize) (hk : k.val ≤ listed.val.length)
    (hlen : d.val.length = data0.val.length)
    (hkeep : ∀ j, j ∉ (listed.val.take k.val).map (·.val) → d.val[j]? = data0.val[j]?)
    (ht : tk.val = (listed.val.take k.val).map fun i => (i, data0.val.getD i.val data0.val[0]!)) :
    link.take_listed_loop d listed tk k ⦃ r => r.val = listed.val.map fun i => (i, data0.val.getD i.val data0.val[0]!) ⦄ := by
  unfold link.take_listed_loop
  refine loop.spec_decr_nat (fun x => listed.val.length - x.2.2.val) (fun x => x.2.2.val ≤ listed.val.length ∧
    x.1.val.length = data0.val.length ∧
    (∀ j, j ∉ (listed.val.take x.2.2.val).map (·.val) → x.1.val[j]? = data0.val[j]?) ∧
    x.2.1.val = (listed.val.take x.2.2.val).map fun i => (i, data0.val.getD i.val data0.val[0]!)) _ _ _ ?_
    ⟨hk, hlen, hkeep, ht⟩
  rintro ⟨d', tk', k'⟩ ⟨a1, a2, a3, a4⟩
  unfold link.take_listed_loop.body
  dsimp only at *
  split
  · have hk' : k'.val < listed.val.length := by scalar_tac
    have hi : listed.val[k'.val].val < data0.val.length := hl _ (List.getElem_mem hk')
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s, back, hs, hback⟩
    simp only [core.mem.take]
    step*
    simp only [secret.Secret.Insts.CoreDefaultDefault.default]
    step*
    · have := congrArg List.length a4; simp at this; scalar_tac
    subst hback hi1 hi2
    have hn : listed.val[k'.val].val ∉ (listed.val.take k'.val).map (·.val) := by
      intro hm
      have e : (listed.val.map (·.val)) = (listed.val.take k'.val).map (·.val) ++ (listed.val.drop k'.val).map (·.val) := by
        rw [← List.map_append, List.take_append_drop]
      rw [e] at hd
      refine List.disjoint_of_nodup_append hd hm ?_
      rw [List.mem_map]; exact ⟨listed.val[k'.val], List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩, rfl⟩
    have hd' : d'.val[listed.val[k'.val].val]? = data0.val[listed.val[k'.val].val]? := a3 _ hn
    have hlen' : listed.val[k'.val].val < d'.val.length := a2 ▸ hi
    have hs' : s = data0.val[listed.val[k'.val].val] := by
      rw [hs]; rw [List.getElem?_eq_getElem hlen', List.getElem?_eq_getElem hi] at hd'; exact Option.some.inj hd'
    refine ⟨by scalar_tac, by simp [alloc.vec.Vec.set_val_eq, a2], ?_, ?_, by scalar_tac⟩
    · intro j hj
      rw [k1_post, List.take_add_one, List.getElem?_eq_getElem hk'] at hj
      simp only [Option.toList, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
        not_or] at hj
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (fun e => hj.2 e.symm)]
      exact a3 j hj.1
    · rw [taken1_post, a4, k1_post, List.take_add_one, List.getElem?_eq_getElem hk']
      simp only [Option.toList, List.map_append, List.map_cons, List.map_nil, hs',
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · have e : k'.val = listed.val.length := by scalar_tac
    simp only [spec_ok]; rw [a4, e, List.take_of_length_le le_rfl]

@[step] theorem link.take_listed_spec (data : alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8))) (listed : Slice Usize)
    (hl : ∀ i ∈ listed.val, i.val < data.val.length) (hd : (listed.val.map (·.val)).Nodup) :
    link.take_listed data listed ⦃ r => r.val = listed.val.map fun i => (i, data.val.getD i.val data.val[0]!) ⦄ := by
  unfold link.take_listed
  exact link.take_listed_loop_spec data listed hl hd data _ 0#usize (by simp) rfl (fun _ _ => rfl)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])

def tagNameOf : wire.Route → Option wire.Name
  | .Echo n => some n | .Spread n => some n | _ => none
@[step] theorem link.tag_name_spec (route : wire.Route) : link.tag_name route ⦃ r => r = tagNameOf route ⦄ := by
  cases route <;> simp [link.tag_name, tagNameOf]
@[step] theorem link.is_listed_spec (route : wire.Route) :
    link.is_listed route ⦃ r => r = (route matches .Listed ∨ route matches .Echo _) ⦄ := by
  cases route <;> simp [link.is_listed]
@[step] theorem link.is_echo_spec (route : wire.Route) : link.is_echo route ⦃ r => r = (route matches .Echo _) ⦄ := by
  cases route <;> simp [link.is_echo]

@[step] theorem link.in_range_spec (b : Bool) :
    link.in_range b ⦃ r => r = if b then .Ok () else .Err (.Failed .Encoding) ⦄ := by
  cases b <;> simp [link.in_range, check, holds]

@[step] theorem link.Link.note_spec (x : link.Link) (c : U32) (hc : c.val < 64) (o : core.result.Result Unit End) :
    x.note c o ⦃ r => r.1 = o ∧ r.2 = { x with passed := ⟨x.passed.bv ||| bitOf o.ok? c.val⟩ } ⦄ := by
  unfold link.Link.note
  simp only [core.hint.black_box, bind_tc_ok]
  step*
  congr 1
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  refine i3_post1.trans ?_
  show x.passed.bv ||| i2.bv = x.passed.bv ||| bitOf o.ok? c.val
  congr 1
  have hi : i1.bv = if o.ok? then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have : i1.bv.toNat = i1.val := rfl
    rw [this, i1_post, b_post]
    cases o.ok? <;> simp
  refine i2_post1.trans ?_
  unfold bitOf
  congr 1

theorem link.Link.owes_loop_spec (checks : Slice U32) (hc : ∀ c ∈ checks.val, c.val < 64) (o : U64) (k : Usize)
    (hk : k.val ≤ checks.val.length) (ho : o.bv = owed ((checks.val.map (·.val)).take k.val)) :
    link.Link.owes_loop checks o k ⦃ r => r.bv = owed (checks.val.map (·.val)) ⦄ := by
  unfold link.Link.owes_loop
  refine loop.spec_decr_nat (fun x => checks.val.length - x.2.val)
    (fun x => x.2.val ≤ checks.val.length ∧ x.1.bv = owed ((checks.val.map (·.val)).take x.2.val)) _ _ _ ?_ ⟨hk, ho⟩
  rintro ⟨o', k'⟩ ⟨a1, a2⟩
  unfold link.Link.owes_loop.body
  dsimp only at *
  split
  · have hk' : k'.val < checks.val.length := by scalar_tac
    have h64 : checks.val[k'.val].val < 64 := hc _ (List.getElem_mem hk')
    step*
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [k1_post, owed_take_succ _ _ (by simpa using hk')]
    simp only [owed1_post1, i2_post1, a2, i1_post, bitOf, if_true, List.getElem_map]
    rfl
  · step*
    have e : k'.val = checks.val.length := by scalar_tac
    rw [a2, e, List.take_of_length_le (by simp)]

@[step] theorem link.Link.owes_spec (x : link.Link) (checks : Slice U32) (hc : ∀ c ∈ checks.val, c.val < 64) :
    x.owes checks ⦃ r => r = if x.passed.bv = owed (checks.val.map (·.val)) then .Ok () else .Err .Source ⦄ := by
  unfold link.Link.owes
  step with link.Link.owes_loop_spec checks hc 0#u64 0#usize (by simp) (by simp [owed]) as ⟨ow, how⟩
  simp only [core.hint.black_box, bind_tc_ok]
  have key : (x.passed = ow) ↔ x.passed.bv = owed (checks.val.map (·.val)) := by
    rw [UScalar.eq_equiv_bv_eq]; constructor
    · intro h; exact h.trans how
    · intro h; exact h.trans how.symm
  split <;> rename_i h <;> simp only [spec_ok]
  · rw [if_pos (key.mp h)]
  · rw [if_neg (fun h' => h (key.mpr h'))]
end Refine.MoulinMajorityFull
