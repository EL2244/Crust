import Refine.SeedEngine.Proof.Sealed.Form
import Refine.SeedEngine.Proof.Setup.Seal
import Refine.SeedEngine.Proof.Setup.Encapsulate
/-! # Sealed keys: the process, and values under the key of a seal -/
noncomputable section
namespace Refine.SeedEngine.Proof.Sealed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Seal Store
open Common (Bytes)
open Refine.Mldsa (read squeeze_spec)
variable {k : keys.Keys} {s : sealed.Hedge} {on : Option family.Family} {p : sealed.Process} {q : Process}

theorem starts_holds : Seal.Starts := fun _ => by
  simp only [sealed.Process.new, zeroize.Zeroizing.new, bind_tc_ok, spec_ok]
  exact ⟨rfl, rfl, rfl, rfl, le_rfl⟩
theorem next_spec (L : Lives p q) : sealed.Process.next p ⦃ r p' => if q.Spent then r = .Err .Order ∧ p' = p
    else r = .Ok (⟨p.build, p.made⟩, p.names.deref) ∧ Lives p' q.next ⦄ := by
  unfold sealed.Process.next Process.Spent
  have h := U32.checked_add_bv_spec p.made 1#u32
  have b : p.made.val < 2 ^ 32 := p.made.hBounds
  have m := L.made
  simp only [lift, bind_tc_ok]
  cases e : p.made.checked_add 1#u32 <;> rw [e] at h <;>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok, uncurry'_pair]
  · exact (if_pos (by scalar_tac)).mpr ⟨rfl, trivial⟩
  · exact (if_neg (by scalar_tac)).mpr ⟨trivial, L.build, h.2.1.trans (congrArg (· + 1) m), L.names, L.digests, L.few.trans (Nat.le_succ _)⟩
theorem Lives.lengths (L : Lives p q) : p.names.val.length = q.held.length ∧ p.digests.val.val.length = q.held.length :=
  ⟨by simpa [Process.names] using congrArg List.length L.names, by simpa using congrArg List.length L.digests⟩
theorem knows_spec (L : Lives p q) (x : Id × Usize) (d : Id) : sealed.Process.knows p x d ⦃ known other =>
    (known = true ↔ (bytes x.1.val, x.2.val) ∈ q.names) ∧ (other = true ↔ ∃ y ∈ q.held, y.1 = (bytes x.1.val, x.2.val) ∧ y.2 ≠ bytes d.val) ⦄ := by
  obtain ⟨l1, l2⟩ := Lives.lengths L
  unfold sealed.Process.knows sealed.Process.knows_loop
  refine index_loop _ (fun i (r : Bool × Bool) => (r.1 = true ↔ ∃ y ∈ q.held.take i, y.1 = (bytes x.1.val, x.2.val)) ∧
    (r.2 = true ↔ ∃ y ∈ q.held.take i, y.1 = (bytes x.1.val, x.2.val) ∧ y.2 ≠ bytes d.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨known, other⟩ hi e ⟨h1, h2⟩
    have hi : i.val < q.held.length := by simpa [l1] using hi
    dsimp only at h1 h2
    simp only [sealed.Process.knows_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨y, hy⟩
    have e1 : q.held[i.val].1 = (bytes y.1.val, y.2.val) := by
      have := congrArg (·[i.val]?) L.names
      simp only [Process.names, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (l1 ▸ hi)] at this
      exact hy ▸ (Option.some.inj this).symm
    have same : y = x ↔ q.held[i.val].1 = (bytes x.1.val, x.2.val) := e1 ▸ Setup.held_inj.eq_iff.symm
    rw [Setup.held_eq, bind_tc_ok, List.take_succ_eq_append_getElem hi]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← h1, ← h2, ← same]
    split <;> rename_i c
    · have c : y = x := by simpa using c
      split <;> rename_i o
      · obtain ⟨z, hz, ez, -⟩ := h2.1 o
        exact (spec_ok _).2 ⟨_, rfl, by simp [h1.2 ⟨z, hz, ez⟩], by simp [o]⟩
      · step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        have e2 : q.held[i.val].2 = bytes a.val := by
          have := congrArg (·[i.val]?) L.digests
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (l2 ▸ hi)] at this
          exact ha ▸ (Option.some.inj this).symm
        exact ⟨_, rfl, by simp [c], by simp [c, o, e2, hb]⟩
    · have c : ¬ y = x := by simpa using c
      exact (spec_ok _).2 ⟨_, rfl, by simp [c], by simp [c]⟩
  · rintro it it' ⟨known, other⟩ e ⟨h1, h2⟩
    simp only [sealed.Process.knows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [l1])] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1.trans List.mem_map.symm, h2⟩
theorem hold_spec (W : Words64) (L : Lives p q.next) (few : q.held.length ≤ q.made) (left : ¬ q.Spent) (h : Either k) :
    sealed.Process.hold p k ⦃ r p' => Matches (· = ·) r (q.takes k).1 ∧ Lives p' (q.takes k).2 ⦄ := by
  have big := usize_max W
  have l1 : p.names.val.length = q.held.length := (Lives.lengths L).1
  have l2 : p.digests.val.val.length = q.held.length := (Lives.lengths L).2
  have m : p.made.val = q.made + 1 := L.made
  have b : p.made.val < 2 ^ 32 := p.made.hBounds
  unfold sealed.Process.hold Process.takes
  step with delta_spec W h.fit.by h.marks.1 as ⟨d, hd⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new,
    bind_tc_ok, uncurry_apply_pair, if_neg left]
  step with knows_spec L as ⟨known, other, h1, h2⟩
  rw [hd] at h2
  change _ ↔ _ ∈ q.names at h1
  change _ ↔ ∃ y ∈ q.held, _ at h2
  split <;> rename_i o
  · rw [if_pos (h2.1 o)]
    exact (spec_ok _).2 ⟨rfl, L⟩
  rw [if_neg (mt h2.2 o)]
  split <;> rename_i c
  · rw [if_pos (h1.1 c)]
    exact (spec_ok _).2 ⟨rfl, L⟩
  rw [if_neg (mt h1.2 c)]
  step as ⟨i, _⟩
  step with extend_spec' (core.clone.CloneArray 64#usize core.clone.CloneU8) array_clone (alloc.vec.Vec.with_capacity Id i) p.digests.val.deref
    (by simp) as ⟨v, hv⟩
  step with alloc.vec.Vec.push_spec v d.val (by simp [hv]; omega) as ⟨u, hu⟩
  step as ⟨w, hw⟩
  refine ⟨rfl, L.build, L.made, ?_, ?_, by simpa [Process.next] using few⟩
  · simpa [hw, Process.names, Process.next] using L.names
  · simpa [hu, hv, hd, Process.next] using L.digests

theorem filled_spec (a : Key) : sealed.filled a ⦃ r => r = if bytes a.val = List.replicate 32 0 then .Err .Order else .Ok () ⦄ := by
  have z : bytes (Array.repeat 32#usize 0#u8).val = List.replicate 32 0 := rfl
  unfold sealed.filled
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  rw [to_slice_val, to_slice_val, ← bytes_inj, z] at hb
  split <;> rename_i c
  exacts [(spec_ok _).2 (if_pos (hb.1 c)).symm, (spec_ok _).2 (if_neg (mt hb.2 c)).symm]
theorem zero_ids (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) (Array.repeat 64#usize 0#u8) n
    ⦃ v => v.val = List.replicate n.val (Array.repeat 64#usize 0#u8) ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n (array_clone _)) fun _ h => h.1
theorem blank_spec (n : Usize) : sealed.Hedge.blank n ⦃ y => y.key = Array.repeat 32#usize 0#u8 ∧
    y.marks.val = List.replicate n.val (Array.repeat 64#usize 0#u8) ∧ y.print = Array.repeat 64#usize 0#u8 ∧ y.drawn.val = 0 ⦄ := by
  unfold sealed.Hedge.blank
  step with zero_ids as ⟨v, hv⟩
  exact ⟨hv, rfl⟩
theorem printed_spec (W : Words64) (h : FitBy on (bare k)) (hs : s.marks.val.length = k.terms.n.val) (birth : sealed.Birth) :
    sealed.printed k s birth ⦃ r => ∃ a z, r = { k with «seal» := some { s with print := a, drawn := z } } ∧
      Printed r (bytes birth.build.val) (2 ^ 32 * birth.number.val) ⦄ := by
  have b : birth.number.val < 2 ^ 32 := birth.number.hBounds
  unfold sealed.printed
  step with delta_spec W (k := { k with «seal» := some s }) h (fun y hy => by cases hy; exact hs.trans h.pairs.symm) as ⟨d, hd⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok, whole]
  step with digest_spec "seed-engine/print-keys" _ (by unfold Label; decide) as ⟨a, ha⟩
  step as ⟨z, hz⟩
  refine ⟨a, z, rfl, fun y hy => ?_⟩
  cases hy
  refine ⟨by rw [ha, Deal.joined_two, to_slice_val, to_slice_val, hd]; rfl, ?_⟩
  rw [hz, U32.cast_U64_val_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega), Nat.mul_comm]
theorem close_spec (W : Words64) (h : FitBy on (bare k)) (lasting : Key) (m : Slice Id) (hm : m.val.length = k.terms.n.val) (birth : sealed.Birth) :
    sealed.close k lasting m birth ⦃ r => ∃ s, r = { k with «seal» := some s } ∧ s.marks.val = m.val ∧ Under r (bytes lasting.val) ∧
      Printed r (bytes birth.build.val) (2 ^ 32 * birth.number.val) ⦄ := by
  unfold sealed.close
  step with blank_spec as ⟨y, _, hy, _⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with short_spec lasting "seed-engine/kept" _ (by unfold Label; decide) as ⟨a, ha⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ y.marks.slice m (by
    rw [show y.marks.slice.length = y.marks.val.length from rfl, hy, List.length_replicate, ← hm]) as ⟨u, hu⟩
  subst hu
  refine spec_mono (printed_spec W (s := { y with key := a, marks := ⟨u⟩ }) h hm birth) ?_
  rintro _ ⟨c, z, rfl, P⟩
  refine ⟨_, rfl, rfl, fun y hy => ?_, P⟩
  cases hy
  rw [ha, Deal.joined_two, ← who_eq]; simp
theorem either_sealed (F : Fit (bare k)) (hs : s.marks.val.length = k.terms.n.val)
    (own : (s.marks.val.map (bytes ·.val))[k.me.val]! = List.replicate 64 0) : Sealed { k with «seal» := some s } :=
  ⟨⟨F, fun y hy => by cases hy; exact hs.trans F.pairs.symm, fun _ => own⟩, rfl⟩
/-- The number, the seal and the note, where f forms the sealed keys. -/
theorem admit_spec (W : Words64) (L : Lives p q) (f : sealed.Birth → Result keys.Keys) (Q : keys.Keys → Prop)
    (hf : f ⟨p.build, p.made⟩ ⦃ k => Q k ∧ Sealed k ∧ Printed k (bytes p.build.val) (2 ^ 32 * p.made.val) ⦄) : (do
      let (r, p1) ← sealed.Process.next p
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue x =>
        let (birth, _) := x
        let k ← f birth
        sealed.Process.hold p1 k
      | .Break residual =>
        let r ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual keys.Keys (core.convert.FromSame Abort) residual
        ok (r, p1)) ⦃ r p' => ∃ k, Q k ∧ Gave r p' q k ⦄ := by
  obtain ⟨k, e, hq, S, P⟩ := spec_imp_exists hf
  rw [L.build, L.made] at P
  step with next_spec L as ⟨r, p1, N⟩
  split at N <;> obtain ⟨rfl, N⟩ := N
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok, uncurry'_pair]
    refine ⟨k, hq, S, P, ?_⟩
    rw [Process.takes, if_pos ‹_›, N]
    exact ⟨rfl, L⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, e]
    exact spec_mono (hold_spec W N L.few ‹_› S.1) fun _ h => ⟨k, hq, S, P, h⟩
theorem attaches_holds : Attaches := by
  intro W p q L k lasting H
  have refuse (c : k.origin = .Run ∨ k.tag.digest.val ≠ [] ∨ k.«seal».isSome ∨ bytes lasting.val = List.replicate 32 0) {R : Prop} :
      if k.origin = .Run ∨ k.tag.digest.val ≠ [] ∨ k.«seal».isSome ∨ bytes lasting.val = List.replicate 32 0 then
        (core.result.Result.Err Abort.Order : core.result.Result keys.Keys Abort) = .Err .Order ∧ p = p else R := (if_pos c).mpr ⟨rfl, rfl⟩
  unfold sealed.attach
  simp only [keys.Keys.impl.origin, origin_eq, family_eq, family_empty, sealed_eq, bind_tc_ok, decide_eq_true_eq]
  split
  · exact (spec_ok _).2 (refuse (.inl ‹_›))
  split
  swap
  · exact (spec_ok _).2 (refuse (.inr (.inl ‹_›)))
  split
  · exact (spec_ok _).2 (refuse (.inr (.inr (.inl ‹_›))))
  rename_i c1 c2 c3
  step with filled_spec as ⟨r, hr⟩
  split at hr <;> subst hr <;> rw [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  · simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
    exact (spec_ok _).2 (refuse (.inr (.inr (.inr ‹_›))))
  dsimp only
  have F : Fit (bare k) := by
    rcases H with H | ⟨G, H⟩
    · exact H.fit
    · have := tag_length H
      simp [c2] at this
  step with zero_ids as ⟨m, hm⟩
  refine spec_mono (admit_spec W L (sealed.close k lasting m.deref) (fun k' => ∃ s, k' = { k with «seal» := some s } ∧
    Under k' (bytes lasting.val) ∧ ∀ l < k.terms.n.val, markOf k' l = List.replicate 64 0) ?_) ?_
  · refine spec_mono (close_spec W F.by lasting _ (by simp [hm]) _) ?_
    rintro _ ⟨s, rfl, e, U, P⟩
    have z : ∀ l < k.terms.n.val, (s.marks.val.map (bytes ·.val))[l]! = List.replicate 64 0 := fun l hl => by
      rw [e, deref_val, hm, List.map_replicate, getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]; rfl
    exact ⟨⟨s, rfl, U, z⟩, either_sealed F (by simp [e, hm]) (z _ F.me), P⟩
  · rintro ⟨r, p'⟩ ⟨_, ⟨s, rfl, U, z⟩, G⟩
    exact (if_neg (not_or.2 ⟨c1, not_or.2 ⟨not_not.2 c2, not_or.2 ⟨c3, ‹_›⟩⟩⟩)).mpr ⟨s, U, z, G⟩

theorem derives_holds : Derives := fun k g => ⟨by
    unfold sealed.Keys.own
    cases k.«seal» with
    | none => simp
    | some s =>
      simp only [lift, bind_tc_ok, zeroize.Zeroizing.new]
      step with short_spec s.key "seed-engine/own" _ (by unfold Label; decide) as ⟨a, ha⟩
      simp [ha, ← who_eq, joined, Rust.parts], fun place out => by
    unfold sealed.Keys.private
    cases k.«seal» with
    | none => simp
    | some s =>
      simp only [lift, bind_tc_ok]
      step with prf_spec s.key "seed-engine/private" _ (by unfold Label; decide) as ⟨st, G⟩
      step with squeeze_spec st out G as ⟨_, y, _, hy, _⟩
      simp [hy, ← who_eq, joined, Rust.parts]⟩
theorem salts_holds : Seal.Salts := by
  intro k kid share fresh
  unfold name.Salt.sealed sealed.Keys.next_salt
  cases e : k.«seal» with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some s =>
    have b : s.drawn.val < 2 ^ 64 := s.drawn.hBounds
    have low : (UScalar.cast .U32 s.drawn).val = s.drawn.val % 2 ^ 32 := UScalar.cast_val_eq ..
    simp only [lift, bind_tc_ok, bind_assoc, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, whole, Array.to_slice_mut]
    step with digest_spec "seed-engine/print" _ (by unfold Label; decide) as ⟨d, hd⟩
    split <;> rename_i c
    · have c : s.drawn.val % 2 ^ 32 = 2 ^ 32 - 1 := by rw [← low, c]; rfl
      rw [Option.filter_some_neg (by simpa using c)]
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    have c : s.drawn.val % 2 ^ 32 ≠ 2 ^ 32 - 1 := fun h => c (UScalar.eq_of_val_eq (low.trans h))
    rw [Option.filter_some_pos (by simpa using c)]
    simp only [bind_assoc]
    step as ⟨z, hz⟩
    step with prf_spec s.key "seed-engine/sealed-salt" _ (by unfold Label; decide) as ⟨st, G⟩
    refine spec_bind (squeeze_array st _ G) ?_
    rintro ⟨_, y⟩ ⟨hy, -⟩
    simp only [uncurry_apply_pair, bind_assoc]
    step as ⟨a, ha⟩
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, sealed.Keys.print, zeroize.Zeroizing.new,
      spec_ok, uncurry'_pair]
    refine ⟨_, z, rfl, rfl, hz, by omega, rfl, rfl, by simp [saltPrint, printOf, e], ?_⟩
    rw [ha, hy, saltAt]
    simp [hd, ← who_eq, joined, Rust.parts, u64_to_le]

end Refine.SeedEngine.Proof.Sealed
