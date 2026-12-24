import Rust.NunatakStatelessKeygen.Funs.KeygenDisk
import Refine.StatelessKeygen.Proof.SeedsTake
import Refine.StatelessKeygen.Proof.KeyTags
/-! # The tests of a restored disk -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open ControlFlow
variable [Outside] {E : Setting} (law : Laws E.toCalls)

omit [Outside] in
theorem parts_loop (a : Std.Array (Option keygen.seeds.Part) 4#usize) (b : Bool) :
    keygen.disk.Disk.sound_loop ⟨0#usize, params.PARTIES⟩ a b ⦃ r =>
      r = true ↔ b = true ∧ ∀ j, ∀ x ∈ toParts a j, x.draw < 4 ⦄ := by
  have h4 := parties
  unfold keygen.disk.Disk.sound_loop
  refine spec_mono (all_loop _ (fun j => ∀ x ∈ toParts a j, x.draw < 4) 0#usize params.PARTIES b (by simp) ?_ ?_) ?_
  · rintro j it it' x - hj e
    simp only [keygen.disk.Disk.sound_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨o, eo⟩
    have at' : toParts a j.val = o.map toPart := by
      rw [toParts, eo, List.getElem?_eq_getElem (by scalar_tac)]; rfl
    rw [at']
    cases o <;> cases x <;> simp [toPart, draws]
    omega
  · rintro it it' x e
    simp [keygen.disk.Disk.sound_loop.body, e]
  · intro r hr
    rw [hr]
    refine and_congr_right fun _ => ⟨fun h j => ?_, fun h j _ _ => h j⟩
    by_cases c : j < 4
    · exact h j (by simp) (by omega)
    · simp [toParts, List.getElem?_eq_none (show a.val.length ≤ j by simp; omega)]
include law
theorem disk_sound_spec (d : keygen.disk.Disk) (ids) (hi : owned ids.val = E.ids) (hp : bytes d.purpose.val = E.π)
    (g : GoodDisk d) : keygen.disk.Disk.sound d ids ⦃ r => r = true ↔ E.SoundDisk (toDisk d) ⦄ := by
  unfold keygen.disk.Disk.sound
  have first : (if core.option.Option.is_none d.last then ok true else ok (core.option.Option.is_some d.committed) : Result Bool) =
      ok (decide ((toDisk d).last.isSome → (toDisk d).commits.isSome)) := by
    cases h1 : d.last <;> cases h2 : d.committed <;> simp [toDisk, h1, h2]
  simp only [first, bind_tc_ok]
  step with parts_loop d.parts _ as ⟨b2, e2⟩
  have mark : (match d.marked with
      | none => ok b2
      | some m => if b2 then do
          let b1 ← keygen.seeds.list_valid ids d.purpose m.list
          if b1 then
            let b2 ← keygen.seeds.holds d.purpose m.list d.me m.bytes
            if b2 then
              let a ← keygen.seeds.list_digest d.purpose m.list
              keygen.seeds.Certificate.valid m.certificate ids d.purpose d.named.deref a
            else ok false
          else ok false
        else ok false : Result Bool) ⦃ r => r = true ↔ b2 = true ∧ ∀ m ∈ (toDisk d).mark,
          E.ValidList m.1 ∧ (∀ x ∈ needed m.1 d.me.val, ∃ y ∈ m.2.1 x.1 x.2, E.Meets m.1 x y) ∧
            E.Certifies (toDisk d).named (E.lambda m.1) m.2.2 ⦄ := by
    have gm := g.mark
    simp only [toDisk]
    revert gm
    cases d.marked with
    | none => simp
    | some m =>
      intro gm
      obtain ⟨f1, -, f3⟩ := gm m rfl
      simp only [Option.map_some, Option.mem_some_iff, forall_eq']
      cases b2
      · simp
      simp only [if_true, true_and]
      step with list_valid_spec law ids d.purpose m.list hi hp as ⟨b1, eb1⟩
      cases b1
      · exact (spec_ok _).2 ⟨nofun, fun x => by simpa using eb1.2 x.1⟩
      simp only [if_true]
      step with holds_spec law d.purpose m.list d.me m.bytes hp f1 (eb1.1 rfl) as ⟨b, eb⟩
      cases b
      · exact (spec_ok _).2 ⟨nofun, fun x => by simpa using eb.2 x.2.1⟩
      simp only [if_true]
      step with list_digest_spec law d.purpose m.list hp (by simpa [toList] using f1.1) as ⟨a, ea⟩
      refine spec_mono (certificate_valid_spec law m.certificate ids d.purpose d.named.deref a hi hp f3) fun r er => ?_
      rw [er, ea, deref_val]
      exact ⟨fun x => ⟨eb1.1 rfl, eb.1 rfl, x⟩, fun x => x.2.2⟩
  step with mark as ⟨b3, e3⟩
  have gc := g.commits
  have me : (toDisk d).me = d.me.val := rfl
  have ps : (toDisk d).parts = toParts d.parts := rfl
  simp only [decide_eq_true_eq] at e2
  refine spec_mono (P₀ := fun r => r = true ↔ b3 = true ∧ ∀ m ∈ (toDisk d).commits,
    E.ValidList m.1 ∧ (∀ x ∈ needed m.1 d.me.val, ∃ y ∈ m.2.1 x.1 x.2, E.Meets m.1 x y) ∧
      E.Enough 3 "commit" (E.lambda m.1) m.2.2) ?_ fun r er => by
    simp only [er, e3, e2, Setting.SoundDisk, me, ps, and_assoc]
  simp only [toDisk]
  revert gc
  cases d.committed with
  | none => simp
  | some m =>
    intro gc
    obtain ⟨f1, -, f3⟩ := gc m rfl
    simp only [Option.map_some, Option.mem_some_iff, forall_eq']
    cases b3
    · simp
    simp only [if_true, true_and]
    step with list_valid_spec law ids d.purpose m.list hi hp as ⟨b1, eb1⟩
    cases b1
    · exact (spec_ok _).2 ⟨nofun, fun x => by simpa using eb1.2 x.1⟩
    simp only [if_true]
    step with holds_spec law d.purpose m.list d.me m.bytes hp f1 (eb1.1 rfl) as ⟨b, eb⟩
    cases b
    · exact (spec_ok _).2 ⟨nofun, fun x => by simpa using eb.2 x.2.1⟩
    simp only [if_true]
    step as ⟨s, es⟩
    step with list_digest_spec law d.purpose m.list hp (by simpa [toList] using f1.1) as ⟨a, ea⟩
    step as ⟨s1, es1⟩
    rw [commits, bind_tc_ok]
    refine spec_mono (enough_spec law ids d.purpose m.commits s s1 3#usize hi hp (by simp [es]) (by simp [es1])) fun r er => ?_
    rw [er "commit" (by rw [es]; rfl), show bytes s1.val = E.lambda (toList m.list) by simpa [es1] using ea]
    exact ⟨fun x => ⟨eb1.1 rfl, eb.1 rfl, x⟩, fun x => x.2.2⟩
theorem finals_loop (v : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) (ids purpose) (me : Usize) (body : Slice U8) (b : Bool)
    (hi : owned ids.val = E.ids) (hp : bytes purpose.val = E.π) (hb : body.val.length ≤ 2 ^ 30) :
    keygen.disk.Last.sound_loop0 ⟨0#usize, v.len⟩ v ids purpose me body false b ⦃ own r =>
      (own = true ↔ me.val ∈ (toSigs v).map (·.1)) ∧
      (r = true ↔ b = true ∧ ∀ x ∈ toSigs v, E.Signed x.1 "final" (bytes body.val) x.2) ⦄ := by
  unfold keygen.disk.Last.sound_loop0
  refine index_loop _ (fun k (x : Bool × Bool) => (x.1 = true ↔ me.val ∈ ((toSigs v).take k).map (·.1)) ∧
      (x.2 = true ↔ b = true ∧ ∀ y ∈ (toSigs v).take k, E.Signed y.1 "final" (bytes body.val) y.2))
    _ 0#usize v.len (false, b) (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨own, x⟩ hk e ⟨h1, h2⟩
    have hk' : k.val < v.val.length := by simpa using hk
    dsimp only at h1 h2
    simp only [keygen.disk.Last.sound_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have next : (toSigs v).take (k.val + 1) = (toSigs v).take k.val ++ [((v.val[k.val]).1.val, bytes (v.val[k.val]).2.val)] := by
      rw [List.take_add_one]; simp [toSigs, List.getElem?_eq_getElem hk']
    have one : (if own then ok true else do
        let (i, _) ← v.index_usize k
        ok (decide (i = me)) : Result Bool) ⦃ r => r = true ↔ me.val ∈ ((toSigs v).take (k.val + 1)).map (·.1) ⦄ := by
      rw [next, List.map_append, List.mem_append, ← h1]
      cases own
      · simp only [Bool.false_eq_true, if_false]
        step as ⟨i, y, ei⟩
        simp [← ei, UScalar.eq_equiv, eq_comm]
      · simp
    simp only [alloc.vec.Vec.index_slice_index]
    step with one as ⟨own1, e1⟩
    rw [next, List.forall_mem_append, ← and_assoc, ← h2] at *
    cases x
    · exact (spec_ok _).2 ⟨_, rfl, e1, by simp⟩
    simp only [if_true]
    step as ⟨i, y, ei⟩
    step as ⟨s, es⟩
    step as ⟨i', y', ei'⟩
    step with signed_spec law ids purpose i s body y'.deref hi hp (by simp [es]) hb as ⟨r, er⟩
    refine ⟨_, rfl, e1, ?_⟩
    have a1 : i = (v.val[k.val]).1 := by rw [← ei]
    have a2 : y' = (v.val[k.val]).2 := by rw [← ei']
    simp [er "final" (by rw [es]; rfl), a1, a2]
  · rintro it it' ⟨own, x⟩ e ⟨h1, h2⟩
    simp only [keygen.disk.Last.sound_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [toSigs])] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem sets_row (t : RustSets) (s : RustSums) (me : Usize) (kd) (b : Bool) (w : Usize) (g : GoodSets t s) (hm : me.val < 4)
    (hw : w.val < 4) : keygen.disk.Last.sound_loop1_loop0 ⟨0#usize, params.PARTIES⟩ t s me kd b w ⦃ r => r = true ↔ b = true ∧
      ∀ j < 4, ∀ x ∈ toSets t s w.val j, E.setHash (bytes kd.val) me.val w.val x.1 = x.2 ⦄ := by
  have h4 := parties
  unfold keygen.disk.Last.sound_loop1_loop0
  refine spec_mono (all_loop _ (fun j => ∀ x ∈ toSets t s w.val j, E.setHash (bytes kd.val) me.val w.val x.1 = x.2)
    0#usize params.PARTIES b (by simp) ?_ ?_) fun r hr => by simpa [h4] using hr
  · rintro j it it' x - hj e
    have hj' : j.val < 4 := by omega
    simp only [keygen.disk.Last.sound_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨o, eo⟩
    have gs := g _ hw _ hj'
    simp only [toSets, hw, hj', and_self, if_true, ← Take.cell hw hj' ea eo] at gs ⊢
    cases o with
    | none => simp
    | some sum =>
      dsimp only
      step as ⟨a3, ea3⟩
      step as ⟨v, ev⟩
      simp only [← Take.cell hw hj' ea3 ev, reduceCtorEq, if_false] at gs ⊢
      step with tag_bytes_spec v.deref (by simp [gs.1]) (by simpa using gs.2) as ⟨u, eu, lu⟩
      cases x
      · simp [Stateless.vec_wipe]
      simp only [if_true]
      step with tags_digest_spec law kd me w u.deref hm hw (by simp [lu, gs.1]) as ⟨a4, ea4⟩
      step as ⟨s2, es2⟩
      step as ⟨s3, es3⟩
      step as ⟨c, ec⟩
      rw [Stateless.vec_wipe]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [deref_val] at ea4 eu
      simp [ec, es2, es3, ea4, eu]
  · rintro it it' x e
    simp [keygen.disk.Last.sound_loop1_loop0.body, e]
theorem last_sound_spec (l : keygen.disk.Last) (ids purpose) (me : Usize) (kd) (body : Slice U8) (f : Final)
    (hi : owned ids.val = E.ids) (hp : bytes purpose.val = E.π) (hm : me.val < 4) (g : GoodLast l)
    (hk : bytes kd.val = f.kd) (hb : bytes body.val = E.body f) :
    keygen.disk.Last.sound l ids purpose me kd body ⦃ r => r = true ↔ E.SoundLast me.val f (toLast l) ⦄ := by
  have h4 := parties
  have lb : body.val.length ≤ 2 ^ 30 := by
    have := congrArg List.length hb
    simp [Setting.body, Calls.finalBody, ← hk] at this; omega
  unfold keygen.disk.Last.sound
  step with distinct_spec l.finals as ⟨b, eb⟩
  have first : (if b then if l.finished then do
        let i1 ← keygen.seeds.QUORUM
        ok (decide (l.finals.len ≥ i1)) else ok true else ok false : Result Bool) =
      ok (decide (b = true ∧ (l.finished = true → 3 ≤ l.finals.val.length))) := by
    cases b <;> cases l.finished <;> simp [quorum]
  simp only [first, bind_tc_ok]
  step with finals_loop law l.finals ids purpose me body _ hi hp lb as ⟨own, b2, e1, e2⟩
  have rows : keygen.disk.Last.sound_loop1 ⟨0#usize, params.PARTIES⟩ l.tags l.sums me kd b2 ⦃ r => r = true ↔ b2 = true ∧
      ∀ W g, ∀ x ∈ toSets l.tags l.sums W g, E.setHash (bytes kd.val) me.val W x.1 = x.2 ⦄ := by
    unfold keygen.disk.Last.sound_loop1
    refine spec_mono (all_loop _ (fun W => ∀ j < 4, ∀ x ∈ toSets l.tags l.sums W j, E.setHash (bytes kd.val) me.val W x.1 = x.2)
      0#usize params.PARTIES b2 (by simp) ?_ ?_) fun r hr => ?_
    · rintro w it it' x - hw e
      simp only [keygen.disk.Last.sound_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with sets_row law l.tags l.sums me kd x w g.2.2 hm (by omega) as ⟨y, ey⟩
      exact ⟨_, rfl, ey⟩
    · rintro it it' x e
      simp [keygen.disk.Last.sound_loop1.body, e]
    · rw [hr]
      refine and_congr_right fun _ => ⟨fun h W j x hx => ?_, fun h W _ _ j _ => h W j⟩
      have : W < 4 ∧ j < 4 := by by_contra c; simp [toSets, c] at hx
      exact h W (by simp) (by omega) j this.2 x hx
  step with rows as ⟨b3, e3⟩
  simp only [decide_eq_true_eq, eb, hb] at e2
  have len : (toSigs l.finals).length = l.finals.val.length := by simp [toSigs]
  simp only [Setting.SoundLast, toLast, len, ← hk, ← e1]
  cases own
  · simp
  · refine (spec_ok _).2 ?_
    rw [e3, e2]; tauto

end Refine.StatelessKeygen
