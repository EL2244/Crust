import Refine.SeedEngineFirm.Proof.Sheet.Run.Kinds
import Refine.SeedEngineFirm.Proof.Words
import Refine.SeedEngineFirm.Proof.Sheet.Row
import Refine.SeedEngineFirm.Proof.Sketch.Signers
/-! # Words that wait in a mirror -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
open seed_engine.firm.mirror (Mirror)
open seed_engine.firm.words (Ask)
abbrev Entry3 := alloc.vec.Vec U8 × Usize × alloc.vec.Vec store.Data

def titleOf (r : ℕ) (label : Bytes) (marks : List Bool) : Bytes := le 4 r ++ label ++ marks.flatMap (le 1 ·.toNat)
theorem title_inj {r r' label label' marks marks'} (h : r < 2 ^ 32) (h' : r' < 2 ^ 32) (l : label.length = 64) (l' : label'.length = 64)
    (e : titleOf r label marks = titleOf r' label' marks') : r = r' ∧ label = label' ∧ marks = marks' := by
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [l, l'])
  obtain ⟨e0, e1⟩ := List.append_inj e1 (by simp)
  have := congrArg number e0
  rw [number_le, number_le, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  refine ⟨this, e1, ?_⟩
  have one : ∀ l : List Bool, l.flatMap (le 1 ·.toNat) = l.map fun b => if b then 1 else 0 := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ih]; cases a <;> rfl
  rw [one, one] at e2
  exact List.map_injective_iff.2 (by rintro (_ | _) (_ | _) <;> decide) e2
theorem title_spec (W : Words64) (r : Usize) (label : Array U8 64#usize) (ask : Slice Bool) (h : ask.val.length < 2 ^ 40) :
    firm.account.sides.title r label ask ⦃ v => bytes v.val = titleOf r.val (bytes label.val) ask.val ⦄ := by
  unfold firm.account.sides.title firm.account.sides.title_loop
  have := umax W
  step as ⟨i, hi⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 h1 => spec_bind (extend_spec _ _ (by simp [h1]; omega)) fun o2 h2 => ?_
  refine spec_mono (push_loop (fun v : alloc.vec.Vec U8 => v.val) _ (fun i y => [byte y] = le 1 (ask.val[i]!).toNat) (fun _ _ => True) _ _ o2 (by simp) trivial
    (fun k it it' v _ hk e hl _ => ?_) fun it it' v e => by simp [firm.account.sides.title_loop.body, e]) fun v ⟨_, z, z1, z2⟩ => ?_
  · have hk' : k.val < ask.val.length := by simpa using hk
    have : v.val.length < Usize.max := by simp [h2, h1] at hl; omega
    simp only [firm.account.sides.title_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨b, hb⟩
    step as ⟨o, ho⟩
    exact ⟨_, _, rfl, ho, by rw [getElem!_pos ask.val _ hk', ← hb]; cases b <;> rfl⟩
  · have : bytes z = ask.val.flatMap (le 1 ·.toNat) := by
      have e := map_of_rel (f := fun y => [byte y]) z2
      rw [show bytes z = (z.map fun y => [byte y]).flatten by clear z1 z2 e; induction z <;> simp_all [bytes], e, List.flatMap_def]
      congr 1
      exact List.ext_getElem (by simp) fun i a b => by simp at b; simp [b]
    rw [z1, h2, h1, bytes_append, this, bytes_append, bytes_append, to_slice_val, u32_to_le, low_four]; simp [titleOf]
theorem same_eq (v : alloc.vec.Vec U8) (n : Slice U8) {β : Type} (f : Bool → Result β) : (do
    let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s n
    f b) = f (decide (v.val = n.val)) := by
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = ok v.slice from rfl, bind_tc_ok, slice_eq, bind_tc_ok]; rfl
theorem take_eq (v : alloc.vec.Vec store.Data) : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault store.Data) v = ok (v, alloc.vec.Vec.new _) := by
  simp [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
theorem waiting_spec (all : Slice Entry3) (n : Slice U8) (j : Usize) : firm.account.sides.waiting all n j ⦃ o => ∀ i ∈ o, ∃ h : i.val < all.val.length,
    all.val[i.val].1.val = n.val ∧ all.val[i.val].2.1 = j ∧ all.val[i.val].2.2.val ≠ [] ⦄ := by
  unfold firm.account.sides.waiting firm.account.sides.waiting_loop
  refine span_scan stepsSize _ (fun _ => True) _ _ _ trivial ?_ ?_
  · rintro i it it' - hi e -
    have hi' : i.val < all.val.length := by simpa using hi
    simp only [firm.account.sides.waiting_loop.body, e, bind_tc_ok]
    step as ⟨u, h⟩
    obtain ⟨x, y, z⟩ := u
    simp only [firm.account.sides.waits, uncurry_apply_pair, same_eq, alloc.vec.Vec.is_empty, bind_tc_ok]
    by_cases a : x.val = n.val ∧ y = j ∧ z.val ≠ []
    · simp only [a.1, a.2.1, decide_true, if_true, bind_tc_ok, List.isEmpty_iff, a.2.2, not_false_eq_true, spec_ok]
      exact .inr ⟨_, rfl, by rintro _ ⟨⟩; exact ⟨hi', h ▸ a⟩⟩
    · refine spec_bind (Pₘ := fun b => b = false) (by split_ifs <;> simp_all) ?_
      rintro _ rfl
      exact (spec_ok _).2 (.inl rfl)
  · intro it it' e _
    simp [firm.account.sides.waiting_loop.body, e]
theorem seen_spec (all : Slice Entry3) (n : Slice U8) : firm.account.sides.seen all n ⦃ _ => True ⦄ := by
  unfold firm.account.sides.seen firm.account.sides.seen_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial (fun i it it' b hi e _ => ?_) fun it it' b e _ => by simp [firm.account.sides.seen_loop.body, e]
  have hi' : i.val < all.val.length := by simpa using hi
  simp only [firm.account.sides.seen_loop.body, e, bind_tc_ok]
  step as ⟨x, y, z, h⟩
  simp only [same_eq, spec_ok]
  exact ⟨_, rfl⟩
theorem leave_spec (into : alloc.vec.Vec Entry3) (n : Slice U8) (l : Slice Usize) (all : Slice (alloc.vec.Vec store.Data)) (j : Usize)
    (Good : ℕ → List store.Data → Prop) (h : List.Forall₂ (fun d q => Good q d.val) all.val (nats l.val)) (nd : (nats l.val).Nodup) (hj : j.val ∈ nats l.val)
    (room : into.val.length + l.val.length < Usize.max) : firm.account.sides.leave into n l all j ⦃ v x _ => Good j.val v.val ∧
      x.val.length = into.val.length + l.val.length ∧ ∀ e ∈ x.val, e ∈ into.val ∨ e.1.val = n.val ∧ (e.2.2.val = [] ∨ Good e.2.1.val e.2.2.val) ⦄ := by
  unfold firm.account.sides.leave firm.account.sides.leave_loop
  have la : all.val.length = l.val.length := by simpa using h.length_eq
  refine index_loop _ (fun k (y : alloc.vec.Vec Entry3 × Slice (alloc.vec.Vec store.Data) × alloc.vec.Vec store.Data) => y.2.1.val.length = all.val.length ∧
    (∀ i, k ≤ i → y.2.1.val[i]? = all.val[i]?) ∧ (j.val ∈ (nats l.val).take k → Good j.val y.2.2.val) ∧ y.1.val.length = into.val.length + k ∧
    ∀ e ∈ y.1.val, e ∈ into.val ∨ e.1.val = n.val ∧ (e.2.2.val = [] ∨ Good e.2.1.val e.2.2.val)) _ _ _ _ (by simp)
    ⟨rfl, fun _ _ => rfl, by simp, rfl, fun _ => .inl⟩ ?_ ?_
  · rintro i it it' ⟨x, a, o⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have hi' : i.val < l.val.length := by simpa using hi
    have : i.val < a.val.length := by omega
    have g : Good l.val[i.val].val a.val[i.val].val := by
      have := h2 _ le_rfl
      rw [List.getElem?_eq_getElem ‹_›, List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
      simpa [this, nats] using (List.forall₂_iff_get.1 h).2 i.val (by omega) (by simpa)
    simp only [firm.account.sides.leave_loop.body, e, bind_tc_ok, to_vec_eq]
    step as ⟨v, back, hv, hb⟩
    step as ⟨q, hq⟩
    subst hv hq
    refine spec_bind (Pₘ := fun y : alloc.vec.Vec store.Data × alloc.vec.Vec store.Data => if l.val[i.val] = j then y.1 = a.val[i.val] ∧ y.2.val = []
      else y = (o, a.val[i.val])) (by unfold firm.account.sides.own; split <;> simp [take_eq, *]) fun ⟨o1, v1⟩ k => ?_
    simp only [uncurry_apply_pair]
    step as ⟨q, hq⟩
    have : i.val < (back v1).val.length := by simp [hb]; omega
    step as ⟨v3, back1, hv3, hb1⟩
    simp only [take_eq, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x1, hx⟩
    have e3 : v3 = v1 := by simp [hv3, hb]
    refine ⟨_, rfl, by simp [hb1, hb, h1], fun u hu => by simp [hb1, hb, List.getElem?_set_ne (show i.val ≠ u by omega), h2 u (by omega)], fun m => ?_,
      by simp [hx, h4]; omega, fun y hy => ?_⟩
    · rw [Signers.take_snoc (by simpa), List.mem_append, List.mem_singleton] at m
      split at k
      · rename_i c; obtain rfl : o1 = _ := k.1; exact c ▸ g
      · rename_i c
        obtain ⟨rfl, -⟩ := Prod.mk.inj k
        exact h3 (m.resolve_right fun m => c (UScalar.eq_of_val_eq (by simpa [nats] using m.symm)))
    · rcases List.mem_append.1 (hx ▸ hy) with y0 | y0
      · exact h5 y y0
      · rw [List.mem_singleton.1 y0, e3, hq]
        refine .inr ⟨rfl, ?_⟩
        split at k
        · exact .inl k.2
        · exact .inr ((Prod.mk.inj k).2 ▸ g)
  · rintro it it' ⟨x, a, o⟩ e ⟨-, -, h3, h4, h5⟩
    simp only [firm.account.sides.leave_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h3 (by rwa [List.take_of_length_le (by simp)]), by simpa using h4, h5⟩
/-- asked gives the words of j that are marked, and keeps the rule on words that wait. -/
theorem asked_spec (W : Words64) [X : Ext] {aes} (hA : Aes X aes) (keys : Option keys.Keys) (M : Mirror) (h : Online M.plan) (hk : Serves M.plan keys)
    (hw : Waiting aes keys M.plan M) (few : M.words.val.length < 2 ^ 41) (views : Slice (Array U8 64#usize)) (r j : Usize) (h1 : 1 ≤ r.val)
    (h2 : r.val ≤ rounds M.plan) (hv : r.val ≤ views.val.length) (hj : j.val ∈ members (preparers M.plan)) (a : Slice Ask) (ha : a.val = asks M.plan r.val)
    (m : Slice Bool) (hm : m.val.length = a.val.length) : firm.account.sides.asked keys M views (r, j) (a, m) ⦃ d M' =>
      (∀ k ∈ keys, true ∈ m.val → AreWords aes k (wordLabel (bytes views.val[0]!.val) r.val (bytes views.val[r.val - 1]!.val)) (preparers M.plan) a.val m.val j.val d.val) ∧
      (∃ x, M' = { M with words := x } ∧ x.val.length ≤ M.words.val.length + 32) ∧ Waiting aes keys M.plan M' ⦄ := by
  unfold firm.account.sides.asked
  have U := umax W
  simp only [uncurry_apply_pair, contains_eq core.cmp.PartialEqBool (fun _ _ => rfl), bind_tc_ok]
  rcases keys with _ | k
  · exact (spec_ok _).2 ⟨nofun, ⟨_, rfl, by omega⟩, hw⟩
  dsimp only
  split
  swap; · rename_i c; exact (spec_ok _).2 ⟨fun _ _ t => absurd (by simpa using t) c, ⟨_, rfl, by omega⟩, hw⟩
  obtain ⟨seeded, terms⟩ := hk k rfl
  have ok' : AsksOk k.terms (preparers M.plan) a.val := by rw [terms, ha]; exact h.asks W h2
  have la : a.val.length < 2 ^ 32 := by
    have := List.card_nsmul_le_sum (a.val.map fun x => x.count.val + 8) 1 (by simp)
    have := ok'.2.1
    simp [cap] at *; omega
  have jn : j.val < k.terms.n.val := Finset.mem_range.1 (members_subset ok'.1 hj)
  have j32 := (mem_members.1 hj).1
  have r32 := h.facts.2.2.1
  step as ⟨g0, e0⟩
  step as ⟨i, hi⟩
  step as ⟨g1, e1⟩
  step with (wordCalls_holds W).1 g0 g1 r as ⟨label, hl⟩
  rw [e0, e1, ← getElem!_pos views.val, ← getElem!_pos views.val, hi] at hl
  simp only [Option.mem_def, Option.some.injEq, forall_eq', ← show bytes label.val = _ from hl]
  obtain ⟨one, many⟩ := (wordCalls_holds W).2 X aes hA k label M.plan.parties.preparers a m seeded ok' (Finset.card_pos.2 ⟨_, hj⟩) hm.ge
  unfold firm.account.sides.drawn
  simp only [uncurry_apply_pair]
  step with title_spec W r label m (by omega) as ⟨n, hn⟩
  step with waiting_spec M.words.deref n.deref j as ⟨o, ho⟩
  rcases o with _ | i
  · have alone : (do let v ← firm.words.words k label M.plan.parties.preparers a m j; ok (v, M)) ⦃ d M' => (true ∈ m.val →
        AreWords aes k (bytes label.val) (preparers M.plan) a.val m.val j.val d.val) ∧ (∃ x, M' = { M with words := x } ∧ x.val.length ≤ M.words.val.length + 32) ∧
        Waiting aes (some k) M.plan M' ⦄ := spec_bind (one j jn) fun v hv => (spec_ok _).2 ⟨fun _ => hv, ⟨_, rfl, by omega⟩, hw⟩
    refine spec_bind (seen_spec _ _) fun b _ => ?_
    split
    · exact alone
    step as ⟨x, hx, _⟩
    step as ⟨y, hy, _⟩
    split
    · exact alone
    have bit : M.provers.val.testBit j.val := (has_bit hx hy).1 (by
      have : y.val ≤ 1 := by rw [hy, UScalar.val_and]; exact Nat.and_le_right
      scalar_tac)
    have sub : M.provers.val < 2 ^ k.terms.n.val := (hw.1 ▸ Nat.and_le_right).trans_lt ok'.1
    step with many M.provers sub as ⟨all, hall⟩
    step as ⟨l, hl'⟩
    have ll : l.val.length ≤ 32 := by rw [← nats_length, hl']; exact (List.length_filter_le ..).trans (by simp)
    simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    refine spec_bind (leave_spec M.words n.deref l.deref all.slice j (AreWords aes k (bytes label.val) (preparers M.plan) a.val m.val) (by rw [deref_val, hl']; exact hall)
      (by rw [deref_val, hl']; exact Spots.listed_nodup _) (by rw [deref_val, hl']; exact Signers.in_listed.2 ⟨j32, bit⟩) (by simp; omega))
      fun ⟨v, z, _⟩ ⟨k1, k2, k3⟩ => (spec_ok _).2 ⟨fun _ => k1, ⟨_, rfl, by simp at k2; omega⟩, hw.1, fun e he ne k' e' => ?_⟩
    cases e'
    rcases k3 e he with c | ⟨c1, c2⟩
    · exact hw.2 e c ne k rfl
    · exact ⟨r.val, by omega, _, m.val, by simp, by rw [c1, deref_val, hn]; rfl, ha ▸ c2.resolve_left ne⟩
  · obtain ⟨lt, a1, a2, a3⟩ := ho i rfl
    simp only [deref_val] at lt a1 a2 a3
    obtain ⟨r', b1, label', marks, b2, b3, b4⟩ := hw.2 _ (List.getElem_mem lt) a3 k rfl
    obtain ⟨rfl, rfl, rfl⟩ := title_inj b1 (by omega) b2 (by simp) (show titleOf _ _ _ = _ from b3.symm.trans (a1 ▸ hn))
    dsimp only
    step with lend' M.words i lt as ⟨v, q, d, back, e, hb⟩
    simp only [uncurry_apply_pair, take_eq, bind_tc_ok, spec_ok, uncurry'_pair]
    rw [← e] at a2 b4
    refine ⟨fun _ => by rw [ha, ← a2]; exact b4, ⟨_, rfl, by simp [hb]⟩, hw.1, fun y hy ne => ?_⟩
    rcases List.mem_or_eq_of_mem_set (hb _ ▸ hy) with c | rfl
    · exact hw.2 y c ne
    · exact absurd rfl ne

end Refine.SeedEngineFirm.Proof.Sheet.Run
