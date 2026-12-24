import Refine.ChainLocked.Proof.Files.Repair
import Refine.ChainLocked.Proof.Notes
import Refine.Freshet.Proof.Table
import Refine.Freshet.Proof.Setting
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open prepare
open _root_.Consensus (ascii)
open Refine.RangeKeys (Wide A64 zmut zref znew vext aext sto sfrom srange)
open Refine.RangeKeys.Spec (cut)
open Refine.Freshet (max_eq Short TableGood tableOf number_spec u32_to_be u64_to_be numberAt_lt be_mod)
open Refine.Freshet.Spec (be numberAt)
/-! # Files and their erasure -/
namespace Files
variable {S O R}


theorem differs (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default
    (chain_locked.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (!decide (a.val = b.val)) := ne_of_eq _ (slice_eq a b)
theorem afull {N} (a : Std.Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
theorem digest_len : wire.DIGEST = 48#usize := by unfold wire.DIGEST; rfl
theorem digest_spec [X : Ext] (U : Runs X S O R) (x : Slice U8) :
    wire.digest wire.FILE x ⦃ r => bytes r.val = (S.hash (ascii "freshet/file") (bytesOf x)).1 ⦄ := by
  have e : bytesOf wire.FILE = ascii "freshet/file" := by unfold wire.FILE; decide
  have l : wire.FILE.val.length = 12 := by unfold wire.FILE; rfl
  refine spec_mono (U.digest wire.FILE x (List.ne_nil_of_length_pos (by omega)) (by omega)) fun r hr => ?_
  rw [← e, ← hr]; rfl

theorem file_spec [X : Ext] (U : Runs X S O R) (a b : Slice U8) (ha : Small a.val) (hb : Small b.val) : rules.file a b ⦃ r =>
    ownedOf r.val = file (fun x => (S.hash (ascii "freshet/file") x).1) (bytesOf a) (bytesOf b) ⦄ := by
  have w := max_eq U.wide
  unfold Small at ha hb
  unfold rules.file file
  rw [digest_len]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  simp only [znew, zmut, zref, lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (aext 4 _ _ (by simp; omega)) fun v1 ⟨h1, l1⟩ => ?_
  simp only [with_capacity_val, List.length_nil] at h1 l1
  refine spec_bind (vext v1 a (by omega)) fun v2 ⟨h2, l2⟩ => ?_
  refine spec_bind (vext v2 b (by omega)) fun v3 ⟨h3, l3⟩ => ?_
  refine spec_bind (digest_spec U v3.deref) fun d hd => ?_
  refine spec_bind (aext 48 v3 d (by omega)) fun v4 ⟨h4, _⟩ => ?_
  have e : bytes v3.val = be 4 (bytesOf a).length ++ bytesOf a ++ bytesOf b := by
    rw [h3, h2, h1, u32_to_be, UScalar.cast_val_eq, ← be_mod 4 (bytesOf a).length]; simp
  refine (spec_ok _).2 ?_
  show bytes v4.val = _
  rw [h4, hd, ← e]; simp [bytesOf]

theorem epoch_spec (x : Slice U8) : rules.epoch_of x ⦃ r => r.map (·.val) = epochIn (bytesOf x) ⦄ := by
  unfold rules.epoch_of epochIn
  dsimp only
  split
  · rw [if_pos (by rw [bytes_length]; scalar_tac)]; simp
  · rw [if_neg (by rw [bytes_length]; scalar_tac)]
    step with number_spec x 0#usize 8#usize (by scalar_tac) (by simp) as ⟨e, he⟩
    simp [he]

theorem read_spec [X : Ext] (U : Runs X S O R) (a b : Slice U8) (hb : Small b.val) (n : Usize) : rules.read n a b ⦃ r =>
    r.map (fun y => (y.1.val, tableOf y.2.1, ownedOf y.2.2.val)) =
      loadFile O (fun x => (S.hash (ascii "freshet/file") x).1) n.val (bytesOf a) (bytesOf b) ∧ ∀ y ∈ r, TableGood y.2.1 ⦄ := by
  have w := max_eq U.wide
  unfold Small at hb
  unfold rules.read loadFile
  rw [digest_len]
  dsimp only
  step as ⟨i, hi⟩
  split
  · rw [if_pos (.inl (by rw [bytes_length]; scalar_tac))]; simp
  have h52 : 52 ≤ b.val.length := by scalar_tac
  step as ⟨stop, hs⟩
  step with number_spec b 0#usize 4#usize (by scalar_tac) (by simp) as ⟨m, hm⟩
  have lt := numberAt_lt (bytes b.val) 0 4
  have hc : (UScalar.cast .Usize m).val = m.val := by scalar_tac
  simp only [lift, bind_tc_ok]
  step as ⟨p, hp⟩
  have es : (bytesOf b).length - 48 = stop.val := by simp [hs]
  have ep : 4 + numberAt (bytesOf b) 0 4 = p.val := by rw [hp, hc, hm]
  have top : stop.val + 48 = b.val.length := by scalar_tac
  rw [es, ep]
  refine spec_bind (sto b stop (by scalar_tac)) fun s ⟨h1, _⟩ => ?_
  refine spec_bind (digest_spec U s) fun d hd => ?_
  rw [afull, bind_tc_ok]
  refine spec_bind (sfrom b stop (by scalar_tac)) fun t ⟨h2, _⟩ => ?_
  have same : d.to_slice.val = t.val ↔ (S.hash (ascii "freshet/file") ((bytesOf b).take stop.val)).1 = (bytesOf b).drop stop.val := by
    rw [← bytes_take, ← h1, ← hd, ← bytes_drop, ← h2, bytes_inj, to_slice_val]
  rw [differs, bind_tc_ok]
  split
  · rename_i c
    rw [if_pos (.inr (.inl fun e => by simp [same.2 e] at c))]; simp
  rename_i c
  have ok1 := same.1 (by simpa using c)
  split
  · rw [if_pos (.inr (.inr (.inl (by scalar_tac))))]; simp
  have le : p.val ≤ stop.val := by scalar_tac
  step with Refine.Freshet.setting_new_spec n as ⟨r, hr⟩
  split at hr
  · obtain ⟨y, rfl, hy⟩ := hr
    rw [if_neg (by simp [ok1, hy.ok]; omega)]
    simp only [core.result.Result.ok, bind_tc_ok, branch_some]
    refine spec_bind (srange b 4#usize p (p.val - 4) (by simp; omega) (by omega)) fun u ⟨h3, l3⟩ => ?_
    refine spec_bind (Refine.Freshet.table_decode_spec ⟨U.wide, U.locks, hy⟩ u (by simp only [Short]; omega)) fun r hr => ?_
    rw [show cut (bytesOf b) 4 (p.val - 4) = bytes u.val by rw [h3, Refine.RangeKeys.bytes_cut]; rfl]
    cases r with
    | Err _ => simp [show _ = _ from hr, Except.toOption]
    | Ok T =>
      simp only [bind_tc_ok, branch_some, hr.1, Except.toOption]
      refine spec_bind (epoch_spec a) fun o ho => ?_
      rw [← ho]
      cases o with
      | none => simp
      | some e =>
        simp only [branch_some, bind_tc_ok]
        refine spec_bind (srange b p stop (stop.val - p.val) (by omega) (by omega)) fun v ⟨h4, _⟩ => ?_
        simp [to_vec_eq, znew, ownedOf, h4, Refine.RangeKeys.bytes_cut, hr.2.1]
  · subst hr
    rw [if_pos (.inr (.inr (.inr ‹_›)))]
    simp [core.result.Result.ok]

theorem spare_spec (T : freshet.table.Table) (card : Option (Slice U8)) (h : ∀ c ∈ card, 64 ≤ c.val.length) :
    rules.spare T card ⦃ b => b = true ↔ ∀ c ∈ card.map bytesOf, c.take 64 ≠ bytes T.tab.val ⦄ := by
  unfold rules.spare
  cases card with
  | none => simp
  | some c =>
    simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
    refine spec_bind (sto c 64#usize (h c rfl)) fun s ⟨hs, _⟩ => ?_
    simp [afull, differs, hs, ← bytes_take]
theorem surplus_spec (kept : Slice (alloc.sync.Arc freshet.table.Table × zeroize.Zeroizing (alloc.vec.Vec U8)))
    (card : Option (Slice U8)) (h : ∀ c ∈ card, 64 ≤ c.val.length) : rules.surplus kept card ⦃ r =>
      r.map (·.val) = surplus (kept.val.map fun y => bytes y.1.val.tab.val) (card.map bytesOf) ⦄ := by
  let P (tab : Bytes) : Bool := decide (∀ c ∈ card.map bytesOf, c.take 64 ≠ tab)
  let tabs := kept.val.map fun y => bytes y.1.val.tab.val
  have walk : rules.surplus_loop kept card 0#usize ⦃ r => r.val = tabs.findIdx P ⦄ := by
    unfold rules.surplus_loop
    refine loop.spec_decr_nat (fun k => kept.val.length - k.val) (fun k => k.val ≤ tabs.findIdx P) _ _ _ ?_ (by simp)
    intro k hk
    have top : tabs.findIdx P ≤ kept.val.length := by simpa [tabs] using List.findIdx_le_length (p := P) (xs := tabs)
    unfold rules.surplus_loop.body
    dsimp only
    split
    · have hl : k.val < kept.val.length := by scalar_tac
      have ht : k.val < tabs.length := by simpa [tabs] using hl
      rw [show Slice.index_usize kept k = ok kept.val[k.val] by simp [Slice.index_usize, hl]]
      simp only [bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
      refine spec_bind (spare_spec kept.val[k.val].1.val card h) fun b hb => ?_
      have hb' : b = P tabs[k.val] := by rw [Bool.eq_iff_iff, hb]; simp [P, tabs]
      split
      · refine (spec_ok _).2 (le_antisymm hk ?_)
        by_contra c
        exact List.not_of_lt_findIdx (not_le.1 c) |>.symm.trans (hb' ▸ ‹b = true›) |> Bool.noConfusion
      · step as ⟨j, hj⟩
        refine ⟨?_, by omega⟩
        rcases hk.lt_or_eq with c | c
        · omega
        · have := List.findIdx_getElem (p := P) (xs := tabs) (w := c ▸ ht)
          simp only [← c] at this
          exact absurd (hb'.trans this) ‹_›
    · exact (spec_ok _).2 (by scalar_tac)
  unfold rules.surplus surplus rules.KEPT
  step with walk as ⟨k, hk⟩
  rw [show List.findIdx? _ _ = tabs.findIdx? P from rfl, List.findIdx?_eq_guard_findIdx_lt, ← hk]
  by_cases c : k.val < kept.val.length <;> by_cases d : 2 < kept.val.length <;> simp [Option.guard, tabs, Option.filter, nums, c, d]
  exact ⟨k, rfl, rfl⟩

theorem name_spec (e : U64) (tab : A64) : rules.name e tab ⦃ r => ownedOf r = fileName e.val (bytes tab.val) ⦄ := by
  have big := usize_big
  unfold rules.name fileName
  simp only [lift, bind_tc_ok, to_vec_eq]
  refine spec_mono (aext 64 _ tab (by simp; omega)) fun r hr => ?_
  show bytes r.val = _
  rw [hr.1]; simp [u64_to_be]
theorem span_spec (least : U64) (stop : Option U64) (spared : alloc.vec.Vec U8) (x : Slice U8) :
    (rules.Erasure.Span least stop spared).takes x ⦃ b => b = true ↔
      Takes (fun k y => Inside least stop k ∧ y ≠ ownedOf spared) (bytesOf x) ⦄ := by
  unfold rules.Erasure.takes Takes
  step with epoch_spec x as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some e =>
    have : rules.within e least stop ⦃ b => b = true ↔ Inside least stop e.val ⦄ := by
      unfold rules.within Inside
      cases stop <;> simp only [] <;> (try split) <;> simp <;> scalar_tac
    dsimp only
    step with this as ⟨b, hb⟩
    split
    · simp [Reads.vfull, differs, hb.1 ‹_›, show spared.slice.val = spared.val from rfl]
    · simp [← hb, ‹¬ b = true›]
theorem one_spec (one : alloc.vec.Vec U8) (x : Slice U8) :
    (rules.Erasure.One one).takes x ⦃ b => b = true ↔ Takes (fun _ y => y = ownedOf one) (bytesOf x) ⦄ := by
  unfold rules.Erasure.takes Takes
  step with epoch_spec x as ⟨o, ho⟩
  rw [← ho]
  cases o <;> simp [Reads.vfull, slice_eq, show one.slice.val = one.val from rfl]
/-- Two rules that agree on names with an epoch take the same names. -/
theorem takes_congr {P Q : ℕ → Bytes → Prop} {x : Bytes} (h : ∀ k < 2 ^ 64, x ≠ [] → (P k x ↔ Q k x)) : Takes P x ↔ Takes Q x := by
  unfold Takes epochIn
  split
  · simp
  · simpa using h _ (numberAt_lt x 0 8) fun c => by simp_all
theorem next_inside (least e : U64) {k : ℕ} (hk : k < 2 ^ 64) : Inside least (U64.checked_add e 1#u64) k ↔ least.val ≤ k ∧ k ≤ e.val := by
  have := U64.checked_add_bv_spec e 1#u64
  unfold Inside
  cases h : U64.checked_add e 1#u64 <;> simp [h] at this ⊢ <;> scalar_tac
theorem above_spec (e : U64) (x : Slice U8) :
    (rules.Erasure.above e >>= (·.takes x)) ⦃ b => b = true ↔ Takes (fun k _ => e.val < k) (bytesOf x) ⦄ := by
  have := U64.checked_add_bv_spec e 1#u64
  simp only [rules.Erasure.above, lift, bind_tc_ok]
  cases h : U64.checked_add e 1#u64 <;> simp only [h, bind_tc_ok] at this ⊢
  · exact spec_mono (one_spec ..) fun b hb => hb.trans (takes_congr fun k hk hx => by simp [ownedOf, hx]; scalar_tac)
  · exact spec_mono (span_spec ..) fun b hb => hb.trans (takes_congr fun k _ hx => by simp [Inside, ownedOf, hx]; scalar_tac)
end Files
open Files

theorem files (S O R) : Files S O R := fun U => ⟨fun a b ha hb => ⟨file_spec U a b ha hb, read_spec U a b hb⟩, surplus_spec,
  fun e tab x => ⟨name_spec e tab, by
    simp only [rules.Erasure.all, bind_tc_ok]
    exact spec_mono (span_spec ..) fun b hb => hb.2 ((takes_congr (Q := fun _ _ => True) fun k _ hx => by
      simp [Inside, ownedOf, hx]).2 fun _ _ => trivial), by
    simp only [rules.Erasure.below, bind_tc_ok]
    exact spec_mono (span_spec ..) fun b hb => hb.trans (takes_congr fun k _ hx => by simp [Inside, ownedOf, hx]), above_spec e x, by
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (name_spec e tab)
    simp only [rules.Erasure.recorded, lift, bind_tc_ok, ev]
    refine spec_mono (span_spec ..) fun b hb => hb.trans (takes_congr fun k hk _ => ?_)
    rw [next_inside _ _ hk, hv, ← le_antisymm_iff, eq_comm], by
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (name_spec e tab)
    simp only [rules.Erasure.running, lift, bind_tc_ok, ev]
    refine spec_mono (span_spec ..) fun b hb => hb.trans (takes_congr fun k hk _ => ?_)
    rw [next_inside _ _ hk, hv]; simp, fun runs => by
    rcases runs with _ | ⟨r, t⟩
    · simp only [rules.Erasure.begin, bind_tc_ok]
      exact spec_mono (span_spec ..) fun b hb => hb.trans (takes_congr fun k _ hx => by simp [Inside, ownedOf, hx])
    · obtain ⟨v, ev, hv⟩ := spec_imp_exists (name_spec r t)
      simp only [rules.Erasure.begin, uncurry_apply_pair, bind_tc_ok, ev]
      exact spec_mono (span_spec ..) fun b hb =>
        hb.trans (takes_congr fun k _ _ => by simp [Inside, hv]), fun one => one_spec one x⟩,
  fair_spec, fun _ _ _ _ => fetches_spec⟩

end Refine.ChainLocked
