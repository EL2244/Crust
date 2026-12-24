import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.LinkKeys
import Refine.MoulinMajorityFull.Proof.PartyRefMaps
import Refine.MoulinMajorityFull.Proof.SteerBase
open Common
open MoulinMajority moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
namespace RefWords
open Refine.MoulinMajorityFull.Code

section
variable {B W : Type} (q : SignerQ B W)
theorem takeBack_none : Words.takeBack q (fun _ => False) = q := by
  rcases q with ⟨⟨h, r, k, ms, wv, ap, wt, rd, st⟩, n, rh, t, kg, msg⟩
  unfold Words.takeBack
  dsimp only
  simp only [SignerQ.mk.injEq, PartyQ.mk.injEq, and_true, true_and]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · funext a; simp
  · funext x; cases wv x <;> simp
  · funext a; simp
theorem takeBack_twice (A C : Dig → Prop) :
    Words.takeBack (Words.takeBack q A) C = Words.takeBack q (fun a => A a ∨ C a) := by
  unfold Words.takeBack
  dsimp only
  simp only [SignerQ.mk.injEq, PartyQ.mk.injEq, and_true, true_and]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · funext a; by_cases hA : A a <;> by_cases hC : C a <;> simp [hA, hC]
  · funext r; cases q.party.phases r with
    | none => rfl
    | some a => by_cases hA : A a <;> by_cases hC : C a <;> simp [hA, hC]
  · funext a; by_cases hA : A a <;> by_cases hC : C a <;> simp [hA, hC]
end

theorem items_loop {K V σ β : Type} (l : List (K × V))
    (body : alloc.collections.btree.map.Iter K V × σ → Result (ControlFlow (alloc.collections.btree.map.Iter K V × σ) β))
    (I : List (K × V) → σ → Prop) (post : β → Prop) (s : σ) (h0 : I [] s)
    (hs : ∀ pre x rest s, pre ++ x :: rest = l → I pre s →
      body (⟨x :: rest⟩, s) ⦃ r => ∃ s', r = .cont (⟨rest⟩, s') ∧ I (pre ++ [x]) s' ⦄)
    (hd : ∀ s, I l s → body (⟨[]⟩, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨l⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => x.1.items.length) (fun x => ∃ pre, pre ++ x.1.items = l ∧ I pre x.2) _ _ _ ?_
    ⟨[], by simp, h0⟩
  rintro ⟨⟨items⟩, s⟩ ⟨pre, e, hI⟩
  dsimp only at e hI ⊢
  cases items with
  | nil =>
    rw [List.append_nil] at e; subst e
    exact spec_mono (hd s hI) fun r ⟨y, ey, hy⟩ => by subst ey; exact hy
  | cons x rest =>
    refine spec_mono (hs pre x rest s e hI) fun r ⟨s', er, h'⟩ => ?_
    subst er
    exact ⟨⟨pre ++ [x], by simp [← e], h'⟩, by simp⟩
variable [X : Rust.Ext]

omit [Rust.Ext] in
theorem dig_eq_shared (a b : Std.Array U8 64#usize) :
    (core.cmp.PartialEqShared (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)).eq a b = ok (decide (a = b)) := by
  simp only [core.cmp.impls.PartialEqShared.eq, array_eq]
  congr 2
  exact propext ⟨fun e => Aeneas.Std.Array.ext _ _ ((Rust.fixed_inj a.property b.property).1 e), fun e => e ▸ rfl⟩

omit [Rust.Ext] in
theorem withdraw_loop_spec (waves : alloc.collections.btree.map.BTreeMap participant.Run (Std.Array U8 64#usize) Global)
    (hw : @Map.Rises _ _ Rel.runOrder waves.items) (a : Std.Array U8 64#usize)
    (l : List (participant.Run × (participant.Run × Usize × host.Chain participant.runs.Done))) (hl : l.length < Usize.max) :
    Participant.withdraw_loop ⟨l⟩ waves a (alloc.vec.Vec.new participant.Run) ⦃ g =>
      g.val = (l.filter fun e => @Map.look _ _ Rel.runOrder waves.items e.1 = some a).map (·.1) ⦄ := by
  unfold Participant.withdraw_loop
  refine items_loop l _ (fun pre g => g.val = (pre.filter fun e => @Map.look _ _ Rel.runOrder waves.items e.1 = some a).map (·.1))
    _ _ rfl ?_ ?_
  · intro pre x rest g e hg
    unfold Participant.withdraw_loop.body
    simp only [alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    obtain ⟨run, v⟩ := x
    change (do
      let o1 ← alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket participant.Run)
        Run.Insts.CoreCmpOrd Run.Insts.CoreCmpOrd waves run
      let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq
        (core.cmp.PartialEqShared (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)) o1 (some a)
      if b = true then do
          let gone1 ← g.push run
          ok (ControlFlow.cont ((⟨rest⟩ : alloc.collections.btree.map.Iter _ _), gone1))
        else ok (ControlFlow.cont ((⟨rest⟩ : alloc.collections.btree.map.Iter _ _), g))) ⦃ _ ⦄
    rw [@Map.get_eq participant.Run (Std.Array U8 64#usize) Global Rel.runOrder _ _ (fun _ => rfl) _ _ Rel.run_cmp _ hw, bind_tc_ok]
    refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ dig_eq_shared _ _) fun b hb => ?_
    subst hb
    have hpre : pre.length < Usize.max := by
      have := congrArg List.length e; simp at this; omega
    by_cases c : @Map.look _ _ Rel.runOrder waves.items run = some a
    · rw [if_pos (by simpa using c)]
      refine spec_bind (alloc.vec.Vec.push_spec g run (by rw [hg]; simp; have := List.length_filter_le (fun e => decide (@Map.look _ _ Rel.runOrder waves.items e.1 = some a)) pre; omega)) fun g' hg' => ?_
      exact (spec_ok _).2 ⟨g', rfl, by rw [hg', hg]; simp [c]⟩
    · rw [if_neg (by simpa using c)]
      exact (spec_ok _).2 ⟨g, rfl, by rw [hg]; simp [c]⟩
  · intro g hg
    unfold Participant.withdraw_loop.body
    simp only [alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    exact (spec_ok _).2 ⟨g, rfl, hg⟩

omit [Rust.Ext] in
theorem spec_both {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) : m ⦃ fun x => P x ∧ Q x ⦄ := by
  obtain ⟨x, e, hp⟩ := spec_imp_exists h1
  obtain ⟨y, e', hq⟩ := spec_imp_exists h2
  rw [e] at e'
  obtain rfl := Result.ok_injective e'
  rw [e]; exact (spec_ok _).2 ⟨hp, hq⟩

omit [Rust.Ext] in
theorem filter_two_le {α : Type} (p r : α → Bool) (hd : ∀ x, p x = true → r x = false) :
    ∀ l : List α, (l.filter p).length + (l.filter r).length ≤ l.length
  | [] => le_refl _
  | x :: l => by
    have ih := filter_two_le p r hd l
    by_cases hp : p x = true
    · have hr := hd x hp
      simp only [List.filter_cons, hp, hr, if_true, List.length_cons]
      simp at *; omega
    · simp only [List.filter_cons, List.length_cons]
      split <;> split <;> simp_all <;> omega

omit [Rust.Ext] in
theorem remove_length {V : Type} (m : alloc.collections.btree.map.BTreeMap participant.Run V Global)
    (hm : @Map.Rises _ _ Rel.runOrder m.items) (k : participant.Run) :
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket participant.Run)
      Run.Insts.CoreCmpOrd Run.Insts.CoreCmpOrd m k ⦃ r => r.2.items.length ≤ m.items.length ⦄ := by
  simp only [alloc.collections.btree.map.BTreeMap.remove,
    @Map.at_eq participant.Run V Global Rel.runOrder (core.borrow.Borrow.Blanket participant.Run) (fun _ => rfl) _ Rel.run_cmp m hm k,
    bind_tc_ok]
  refine (spec_ok _).2 ?_
  simp only [List.length_append]
  refine filter_two_le _ _ (fun x hx => ?_) m.items
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hx ⊢
  exact not_lt_of_gt hx

omit [Rust.Ext] in
theorem forget_spec {V' : Type} {R : (participant.Run × Usize × host.Chain participant.runs.Done) → V' → Prop}
    (pm : Participant) {f : ℕ → Option V'} (hw : Rel.MapIs Rel.runOrder Rel.num R pm.waiting f) (runs : Slice participant.Run) :
    Participant.forget pm runs ⦃ pm' => pm' = { pm with waiting := pm'.waiting } ∧
      Rel.MapIs Rel.runOrder Rel.num R pm'.waiting (fun r => if ∃ k ∈ runs.val, Rel.num k = r then none else f r) ∧
      pm'.waiting.items.length ≤ pm.waiting.items.length ⦄ := by
  unfold Participant.forget Participant.forget_loop
  refine Fips.range_loop _ runs.val.length (fun i st => st = { pm with waiting := st.waiting } ∧
    Rel.MapIs Rel.runOrder Rel.num R st.waiting (fun r => if ∃ k ∈ runs.val.take i, Rel.num k = r then none else f r) ∧
    st.waiting.items.length ≤ pm.waiting.items.length)
    _ _ _ (by simp) (by simp) ⟨rfl, by simpa using hw, le_refl _⟩ ?_ ?_
  · rintro i it it' st hi e ⟨hst, hm, hl⟩
    simp only [Participant.forget_loop.body, e, bind_tc_ok]
    change (do
      let r ← runs.index_usize i
      let (_, bm) ← alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket participant.Run) Run.Insts.CoreCmpOrd Run.Insts.CoreCmpOrd st.waiting r
      ok (ControlFlow.cont (it', { st with waiting := bm }))) ⦃ _ ⦄
    refine spec_bind (Slice.index_usize_spec runs i hi) fun k hk => ?_
    refine spec_bind (spec_both (Rel.MapIs.remove Rel.num_inj Rel.run_cmp hm k) (remove_length _ hm.rises k)) fun res hres => ?_
    obtain ⟨o, bm⟩ := res
    obtain ⟨⟨-, hbm⟩, hlen⟩ := hres
    refine (spec_ok _).2 ⟨{ st with waiting := bm }, rfl, by rw [hst], ?_, le_trans hlen hl⟩
    convert hbm using 1
    funext r
    rw [List.take_succ_eq_append_getElem hi, ← hk]
    by_cases c : Rel.num k = r
    · subst c; simp
    · simp only [List.mem_append, List.mem_singleton, Function.update_of_ne (Ne.symm c)]
      by_cases d : ∃ k' ∈ List.take i.val runs.val, Rel.num k' = r
      · rw [if_pos d, if_pos (by obtain ⟨k', hk', e'⟩ := d; exact ⟨k', .inl hk', e'⟩)]
      · rw [if_neg d, if_neg (by rintro ⟨k', hk' | rfl, e'⟩; exacts [d ⟨k', hk', e'⟩, c e'])]
  · rintro it st e ⟨hst, hm, hl⟩
    simp only [Participant.forget_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨st, rfl, hst, ?_, hl⟩
    simpa [List.take_of_length_le] using hm

end RefWords
end Refine.MoulinMajorityFull
