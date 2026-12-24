import Refine.Freshet.Proof.Prepare.Tabulates.Base
/-! # The table from the entries -/
noncomputable section
namespace Refine.Freshet.Prepare.Tabulate
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ modB WordsK)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Replies A64 Strings vget sget vempty vpush vfill vmut dext aext vext less more times
  yes no party_loop upto_succ one_yes one_no mem_upto upto_get upto_ext owned_get nats_get new_val flat_loop take_succ! set_get! idx_get
  get_mem mem_nats flatMap_const bytes_eq_nil range_cut)
open Refine.RangeKeys.Spec (Vals cut zeros seedBytes padFrom robust)
variable {O : Oracles} {g : Group} {grp : shape.Group}


/-- The entries that are not empty, at the places from a on and below e. -/
def left (E : List Bytes) (a e : ℕ) : List Bytes := ((List.range' a (e - a)).map (E[·]!)).filter (· ≠ [])
theorem left_step (E : List Bytes) {a e : ℕ} (h : a < e) :
    left E a e = if E[a]! = [] then left E (a + 1) e else E[a]! :: left E (a + 1) e := by
  rw [left, left, show e - a = e - (a + 1) + 1 by omega, List.range'_succ, List.map_cons, List.filter_cons]
  by_cases c : E[a]! = []
  · rw [if_pos c, if_neg (by simpa using c)]
  · rw [if_neg c, if_pos (by simpa using c)]
theorem left_nil (E : List Bytes) {a e : ℕ} (h : e ≤ a ∨ E.length ≤ a) : left E a e = [] := by
  refine List.filter_eq_nil_iff.2 fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range'_1] at hk
  rw [getElem!_neg E k (by omega)]
  exact fun c => of_decide_eq_true c rfl
theorem skip_spec (E : Strings) (a e : Usize) : coordinator.skip E a e ⦃ r => left (owned E.val) r.val e.val = left (owned E.val) a.val e.val ∧
    (r.val < e.val → r.val < E.val.length → (owned E.val)[r.val]! ≠ []) ⦄ := by
  unfold coordinator.skip coordinator.skip_loop
  refine loop.spec_decr_nat (fun u => e.val - u.val) (fun u => left (owned E.val) u.val e.val = left (owned E.val) a.val e.val) _ _ _ ?_ rfl
  intro u hu
  unfold coordinator.skip_loop.body
  split
  swap
  · exact (spec_ok _).2 ⟨hu, fun c => by scalar_tac⟩
  have h1 : u.val < e.val := by scalar_tac
  dsimp only
  split
  swap
  · exact (spec_ok _).2 ⟨hu, fun _ c => by scalar_tac⟩
  have h2 : u.val < E.val.length := by scalar_tac
  simp only [sget E rfl h2, vempty, bind_tc_ok]
  split
  · obtain ⟨j, ej, hj⟩ := more u (by scalar_tac)
    rw [ej, bind_tc_ok]
    refine (spec_ok _).2 ⟨?_, by omega⟩
    rw [hj, ← hu, left_step _ h1, if_pos (by rw [owned_get, bytes_eq_nil]; exact of_decide_eq_true ‹_›)]
  · rename_i c
    exact (spec_ok _).2 ⟨hu, fun _ _ => by rw [owned_get, Ne, bytes_eq_nil]; exact fun z => c (decide_eq_true z)⟩

theorem entries_spec (hw : Wide) (E : Strings) (hE : ∀ e ∈ E.val, e.val.length < 2 ^ 40) (views span : Usize) (h1 : 1 ≤ span.val)
    (h2 : span.val ≤ 1024) (h3 : views.val ≤ 16384) :
    coordinator.Tabling.close_loop0 ⟨0#usize, views⟩ span E (alloc.vec.Vec.new U8) 0#usize ⦃ r =>
      bytes r.val = ((List.range views.val).flatMap fun v => ((((List.range' (v / span.val * span.val) span.val).map
        ((owned E.val)[·]!)).filter (· ≠ []))[v % span.val]?).getD (be 4 noNonce ++ zeros 770)) ∧ r.val.length ≤ 2 ^ 54 ⦄ := by
  have w := max_eq hw
  obtain ⟨block, hb⟩ : ∃ b : ℕ → List Bytes, ∀ v, b v = left (owned E.val) (v / span.val * span.val) ((v / span.val + 1) * span.val) :=
    ⟨_, fun _ => rfl⟩
  have piece : ∀ v, (((List.range' (v / span.val * span.val) span.val).map ((owned E.val)[·]!)).filter (· ≠ [])) = block v := fun v => by
    rw [hb, left, Nat.succ_mul, Nat.add_sub_cancel_left]
  simp only [piece]
  unfold coordinator.Tabling.close_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × Usize) =>
    bytes s.1.val = ((List.range k).flatMap fun v => (block v)[v % span.val]?.getD (be 4 noNonce ++ zeros 770)) ∧
      s.1.val.length ≤ 2 ^ 40 * k ∧ (k % span.val ≠ 0 →
        (block k).drop (k % span.val) = left (owned E.val) s.2.val ((k / span.val + 1) * span.val))) _ _ _ _ (by simp)
    ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro v it it' ⟨all, next⟩ hv e' ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have dm := Nat.div_add_mod' v.val span.val
    have ml := Nat.mod_lt v.val h1
    unfold coordinator.Tabling.close_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, e1⟩
    have : i1.val ≤ v.val := e1 ▸ Nat.div_le_self _ _
    step as ⟨i2, e2⟩
    have e3 : i2.val * span.val = v.val / span.val * span.val + span.val := by rw [e2, e1, Nat.succ_mul]
    step as ⟨stop, e4⟩
    replace e4 : stop.val = (v.val / span.val + 1) * span.val := by rw [e4, e2, e1]
    step as ⟨i3, e5⟩
    refine spec_bind (Pₘ := fun a : Usize => (block v.val).drop (v.val % span.val) = left (owned E.val) a.val stop.val) ?_ ?_
    · split
      · have z : v.val % span.val = 0 := by scalar_tac
        exact (spec_ok _).2 (by rw [z, List.drop_zero, hb, e4, show v.val / span.val * span.val = v.val by omega])
      · exact (spec_ok _).2 (by rw [e4]; exact a3 (by scalar_tac))
    intro a ha
    apply spec_bind (skip_spec E a stop); rintro n ⟨n1, n2⟩
    rw [← n1] at ha
    have fin : ∀ (all' : alloc.vec.Vec U8) (next' : Usize), all'.val.length ≤ all.val.length + 2 ^ 40 →
        bytes all'.val = bytes all.val ++ (left (owned E.val) n.val stop.val).head?.getD (be 4 noNonce ++ zeros 770) →
        (left (owned E.val) n.val stop.val).tail = left (owned E.val) next'.val stop.val →
        bytes all'.val = ((List.range (v.val + 1)).flatMap fun v => (block v)[v % span.val]?.getD (be 4 noNonce ++ zeros 770)) ∧
        all'.val.length ≤ 2 ^ 40 * (v.val + 1) ∧ ((v.val + 1) % span.val ≠ 0 → (block (v.val + 1)).drop ((v.val + 1) % span.val) =
          left (owned E.val) next'.val (((v.val + 1) / span.val + 1) * span.val)) := fun all' next' l1 l2 l3 => by
      refine ⟨?_, by omega, fun c => ?_⟩
      · rw [l2, List.range_succ, List.flatMap_append, ← a1, List.flatMap_singleton, ← ha, List.head?_drop]
      · have d : (v.val + 1) / span.val = v.val / span.val := Nat.succ_div_of_not_dvd fun z => c (Nat.mod_eq_zero_of_dvd z)
        have m : (v.val + 1) % span.val = v.val % span.val + 1 := by
          have := Nat.div_add_mod' (v.val + 1) span.val
          rw [d] at this; omega
        rw [hb, d, ← hb, m, ← e4, ← l3, ← ha, List.tail_drop]
    have none : left (owned E.val) n.val stop.val = [] → (do
        let all1 ← table.Entry.put_none all
        ok (cont (it', all1, n)) : Result (ControlFlow (Span × alloc.vec.Vec U8 × Usize) (alloc.vec.Vec U8))) ⦃ r => ∃ s', r = cont (it', s') ∧
          bytes s'.1.val = ((List.range (v.val + 1)).flatMap fun v => (block v)[v % span.val]?.getD (be 4 noNonce ++ zeros 770)) ∧
          s'.1.val.length ≤ 2 ^ 40 * (v.val + 1) ∧ ((v.val + 1) % span.val ≠ 0 → (block (v.val + 1)).drop ((v.val + 1) % span.val) =
            left (owned E.val) s'.2.val (((v.val + 1) / span.val + 1) * span.val)) ⦄ := fun z => by
      apply spec_bind (put_none_spec hw all (by unfold Short; omega)); rintro all1 ⟨p1, p2⟩
      exact (spec_ok _).2 ⟨_, rfl, fin all1 n (by omega) (by rw [p1, z, List.append_assoc]; rfl) (by rw [z]; rfl)⟩
    split
    swap
    · exact none (left_nil _ (.inl (by scalar_tac)))
    have lt : n.val < stop.val := by scalar_tac
    split
    swap
    · exact none (left_nil _ (.inr (by simp only [owned, List.length_map]; scalar_tac)))
    have lE : n.val < E.val.length := by scalar_tac
    have big := hE _ (get_mem lE)
    have z := (left_step _ lt).trans (if_neg (n2 lt lE))
    simp only [sget E rfl lE, bind_tc_ok]
    apply spec_bind (dext all _ (by omega)); rintro all1 ⟨p1, p2⟩
    obtain ⟨j, ej, hj⟩ := more n (by scalar_tac)
    rw [ej, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fin all1 j (by omega) (by rw [p1, z, owned_get]; rfl) (by rw [z, hj]; rfl)⟩
  · rintro it it' ⟨all, next⟩ e' ⟨a1, a2, -⟩
    unfold coordinator.Tabling.close_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, a1, by dsimp only at a2; omega⟩

theorem base_spec (S : alloc.vec.Vec U8) (t : Usize) (h : t.val ≤ S.val.length) (h' : t.val ≤ 128) :
    coordinator.Tabling.close_loop1 ⟨0#usize, t⟩ S (alloc.vec.Vec.new U32) ⦃ r =>
      nats r.val = (nats S.val).take t.val ∧ r.val.length = t.val ⦄ := by
  have big := usize_big
  unfold coordinator.Tabling.close_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec U32) => nats s.val = (nats S.val).take k ∧ s.val.length = k) _ _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro b it it' s hb e ⟨a1, a2⟩
    unfold coordinator.Tabling.close_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, vget S rfl (show b.val < _ by omega)]
    apply spec_bind (vpush s _ (by omega)); rintro s1 ⟨p1, p2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    rw [p1, nats_append, a1, take_succ! _ (by rw [nats_length]; omega), nats_get]
    simp [nats]
  · rintro it it' s e h
    unfold coordinator.Tabling.close_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem tabling_close_spec [X : Ext] (U : At X O grp g) (x : coordinator.Tabling) (hx : TablingGood g x) (rs : Strings)
    (began : (checkingOf x.planned.counted.dealt).Began g O) (hE : ∀ e ∈ rs.val, e.val.length < 2 ^ 40) :
    x.close grp rs ⦃ r => Gives faultOf (fun y => (tableOf y.1, bytes y.2.val))
      (fun y => TableGood y.1) r ((tablingOf x).close O g (owned rs.val)) ⦄ := by
  have w := max_eq U.wide
  obtain ⟨hp, lk, lo, -⟩ := hx
  have hf := (passing_facts hp).2.2.2.2
  have hs := U.group.setting
  obtain ⟨-, f2, f3, f4, -, f6, -⟩ := hf.sizes hs.ok
  have ln : x.planned.counted.dealt.shape.note.val.length ≤ 255 := by rw [← bytes_length]; exact hf.2.2.1
  have lt : g.s.t ≤ x.planned.counted.dealers.val.length := by rw [← nats_length]; exact hp.1.2.2.1
  have t128 : g.s.t ≤ 128 := (Nat.sub_le _ _).trans hs.ok.2
  have et := hs.t
  unfold coordinator.Tabling.close
  rw [began_on U hp.1.1 began, bind_tc_ok, if_pos rfl]
  apply spec_bind (entries_spec U.wide rs hE _ _ f3 f4 f2); rintro all ⟨a1, a2⟩
  apply spec_bind (base_spec _ _ (by omega) (by omega)); rintro base ⟨b1, b2⟩
  simp only [vec_clone, bind_tc_ok]
  apply spec_bind (dext _ all (by omega)); rintro req ⟨r1, -⟩
  apply spec_bind (table_from_spec U _ _ _ _ _ (by rw [deref_val, deref_val]; omega))
  have hS : (tablingOf x).close O g (owned rs.val) = match tableFrom O g (shapeOf x.planned.counted.dealt.shape)
      (bytes x.planned.digest.val) (bytes x.keys.val) (nats base.val) (bytes all.val) with
    | .ok T => .ok (T, bytes req.val) | .error _ => .error .request := by
    rw [r1, b1, a1, et]; rfl
  rw [hS, deref_val, deref_val]
  rintro (T | k) hr
  · rw [hr.1]; exact (spec_ok _).2 ⟨rfl, hr.2.1⟩
  · rw [show tableFrom O g _ _ _ _ _ = _ from hr]; exact (spec_ok _).2 rfl

end Refine.Freshet.Prepare.Tabulate
