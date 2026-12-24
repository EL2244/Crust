import Refine.Frazil.Proof.Party.Base
import Refine.SeedEngine.Proof.Name
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party)
open frazil.stock (Held Mark)
open seed_engine (Abort)

/-- Item number i of a List. -/
def itemAt (s : Store) (b : Common.Bytes) (i : ℕ) : Except Abort Ident := do
  let item := b.drop (2 + 8 * byteAt b 0 + 3 * i)
  need (byteAt item 0 < byteAt b 0) .Malformed
  let h ← orElse .Used (s.held ((b.drop (1 + 8 * byteAt item 0)).take 8))
  pure (bytes h.digest.val, number ((item.drop 1).take 2))
theorem each_le (p : Profile) : 1 ≤ Memory.each p ∧ Memory.each p ≤ 2 := by unfold Memory.each; split <;> omega
theorem mapM_succ {α : Type} (f : ℕ → Except Abort α) (k : ℕ) :
    (List.range (k + 1)).mapM f = (do let l ← (List.range k).mapM f; let x ← f k; pure (l ++ [x])) := by
  simp [List.range_succ, List.mapM_append]

theorem nodup_snoc {α : Type} (l : List α) (x : α) : (l ++ [x]).Nodup ↔ l.Nodup ∧ x ∉ l := by
  rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons, and_comm]
theorem offers_snoc (p : Profile) (m : Memory) (l : List (Ident × Ident)) (x : Ident × Ident) : m.Offers p (l ++ [x]) ↔ m.Offers p l ∧
    m.store.attemptMark x.1 = some .Free ∧ (Three p → m.store.kitMark x.2 = some .Free) ∧ x.1 ∉ l.map (·.1) ∧ (Three p → x.2 ∉ l.map (·.2)) := by
  simp only [Memory.Offers, List.forall_mem_append, List.forall_mem_singleton, List.map_append, List.map_singleton, nodup_snoc]
  tauto

variable [X : Ext]
theorem each_spec (s : list.Signer) {β : Type} (f : Usize → Result β) (post : β → Prop)
    (h : ∀ e : Usize, e.val = Memory.each s.share.group.profile → f e ⦃ post ⦄) :
    (do let b ← party.three s; let i ← lift (UScalar.cast_fromBool .Usize b); let e ← 1#usize + i; f e) ⦃ post ⦄ := by
  simp only [three_eq, bind_tc_ok, lift]
  refine spec_bind (Usize.add_spec (by by_cases t : Three s.share.group.profile <;> simp [t] <;> scalar_tac)) fun e he => h e ?_
  by_cases t : Three s.share.group.profile <;> simp [t, Memory.each] at he ⊢ <;> omega

theorem name_spec (P : Party) (b B item : Slice U8) (i : ℕ) (hb : 1 + 8 * byteAt (bytes b.val) 0 ≤ b.val.length)
    (hB : B.val = List.slice 1 (1 + 8 * byteAt (bytes b.val) 0) b.val) (hi : bytes item.val = (bytes b.val).drop (2 + 8 * byteAt (bytes b.val) 0 + 3 * i))
    (hl : 3 ≤ item.val.length) : Party.name P B item ⦃ r => Matches (fun x y => ident x = y) r (itemAt P.stock.val (bytes b.val) i) ⦄ := by
  unfold Party.name itemAt
  rw [← hi]
  have lB : B.val.length = 8 * byteAt (bytes b.val) 0 := by simp [hB, List.slice]; omega
  have := byteAt_lt (bytes b.val) 0
  step as ⟨k, hk⟩
  have hk : k.val = byteAt (bytes item.val) 0 := hk
  have := k.hBounds
  simp only [lift, bind_tc_ok, ← hk]
  step as ⟨f, hf⟩
  have hf : f.val = 8 * k.val := by simpa using hf
  split
  · have : ¬ k.val < byteAt (bytes b.val) 0 := by scalar_tac
    simp [need, this, Matches, Bind.bind, Except.bind]
  have c : k.val < byteAt (bytes b.val) 0 := by scalar_tac
  step as ⟨g, hg⟩
  step as ⟨s, hs⟩
  have hs' : bytes s.val = ((bytes b.val).drop (1 + 8 * k.val)).take 8 := by
    rw [hs, hB, hg, hf, ← bytes_drop, ← bytes_take, bytes_inj]
    simp only [List.slice, List.drop_take, List.take_take, List.drop_drop]
    congr 1
    omega
  refine spec_bind (batch_spec _ s (by simp [hs, List.slice]; omega)) fun o ho => ?_
  rw [hs'] at ho
  simp only [need, if_pos c, Store.held, ← ho]
  cases o with
  | none => simp [Matches, orElse, Bind.bind, Except.bind]
  | some a =>
    have ha : a.val < P.stock.val.length := batch_lt ho.symm
    step as ⟨h, hh⟩
    subst hh
    step as ⟨t, ht⟩
    step as ⟨n, hn⟩
    rw [ht, bytes_drop] at hn
    simp [Matches, orElse, Bind.bind, Except.bind, pure, Except.pure, ha, ident, hn]

theorem names_spec' (P : Party) (b : Slice U8) : let p := P.signer.share.group.profile
    Party.names P b ⦃ r => Matches (fun v l => v.val.map ident = l ∧ ∃ n, 1 ≤ n ∧ n ≤ 16 ∧ l.length = 1 + Memory.each p * n) r
      ((memory P).names p (bytes b.val)) ⦄ := by
  have most_positions_is := Proof.MOST_POSITIONS_val; have held_is := held_val
  intro p
  unfold Party.names
  refine each_spec _ _ _ fun each he => ?_
  have he' := each_le p
  have hβ := byteAt_lt (bytes b.val) 0
  have bad (c : ¬ (1 ≤ byteAt (bytes b.val) (1 + 8 * byteAt (bytes b.val) 0) ∧ byteAt (bytes b.val) (1 + 8 * byteAt (bytes b.val) 0) ≤ 16 ∧
      b.val.length = 2 + 8 * byteAt (bytes b.val) 0 + 3 * (1 + Memory.each p * byteAt (bytes b.val) (1 + 8 * byteAt (bytes b.val) 0)))) :
      (memory P).names p (bytes b.val) = .error .Malformed := by
    simp only [Memory.names, bytes_length, need, if_neg c]; rfl
  step as ⟨e, hem⟩
  split
  · rw [bad (by have : b.val.length = 0 := by simp_all
                omega)]; simp [Matches]
  have h0 : 0 < b.val.length := List.length_pos_iff.2 (by simp_all)
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (byte_spec b 0#usize (by simpa using h0))
  have hk : (UScalar.cast .Usize k).val = byteAt (bytes b.val) 0 := by simpa using hk
  simp only [ek, lift, bind_tc_ok]
  generalize UScalar.cast .Usize k = β at hk
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (Usize.mul_spec (x := 8#usize) (y := β) (by scalar_tac))
  have ha : a.val = 8 * β.val := by simpa using ha
  simp only [ea, bind_tc_ok]
  step as ⟨a5, ha5⟩
  split
  · rw [bad (by scalar_tac)]; simp [Matches]
  step as ⟨a2, ha2⟩
  step as ⟨items, hitems⟩
  step as ⟨a1, ha1⟩
  step as ⟨n', hn⟩
  have hn : (UScalar.cast .Usize n').val = byteAt (bytes b.val) (1 + 8 * byteAt (bytes b.val) 0) := by
    rw [← hk, ← ha, ← ha1]; simpa using hn
  generalize UScalar.cast .Usize n' = n at hn
  have li : items.val.length + 2 + 8 * β.val = b.val.length := by simp [hitems]; scalar_tac
  split
  · rw [bad (by scalar_tac)]; simp [Matches]
  split
  · rw [bad (by scalar_tac)]; simp [Matches]
  have n16 : 1 ≤ n.val ∧ n.val ≤ 16 := by scalar_tac
  have mul : each.val * n.val ≤ 32 := by rw [he]; nlinarith
  obtain ⟨en, een, hen⟩ := spec_imp_exists (Usize.mul_spec (x := each) (y := n) (by scalar_tac))
  obtain ⟨all, eall, hall⟩ := spec_imp_exists (Usize.add_spec (x := 1#usize) (y := en) (by scalar_tac))
  have hall' : all.val = 1 + en.val := hall
  have hall : all.val = 1 + Memory.each p * n.val := by rw [hall, hen, he]; rfl
  rw [he] at mul
  simp only [een, eall, bind_tc_ok]
  step as ⟨t, ht⟩
  split
  · rw [bad (by rw [← hn, ← hk, ← hall]; scalar_tac)]; simp [Matches]
  have lt : items.val.length = 3 * all.val := by scalar_tac
  have ok' : (memory P).names p (bytes b.val) = (List.range all.val).mapM (itemAt P.stock.val (bytes b.val)) := by
    simp only [Memory.names, bytes_length, need, ← hn, ← hall]
    rw [if_pos (by rw [← hk]; omega)]
    rfl
  rw [ok']
  refine spec_bind (Pₘ := fun r => match r.2 with
    | none => (List.range all.val).mapM (itemAt P.stock.val (bytes b.val)) = .ok (r.1.val.map ident) ∧ r.1.val.length = all.val
    | some e => (List.range all.val).mapM (itemAt P.stock.val (bytes b.val)) = .error e) ?_ ?_
  · unfold Party.names_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec view.Name × Option Abort) => match r.2 with
      | none => (List.range k).mapM (itemAt P.stock.val (bytes b.val)) = .ok (r.1.val.map ident) ∧ r.1.val.length = k
      | some e => (List.range k).mapM (itemAt P.stock.val (bytes b.val)) = .error e) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨out, fault⟩ hi en h
      simp only [Party.names_loop.body, en, bind_tc_ok, uncurry_apply_pair]
      cases fault with
      | some e =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, spec_ok]
        exact ⟨_, rfl, by rw [mapM_succ, show _ = Except.error e from h]; rfl⟩
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, if_true, ea, bind_tc_ok]
        step as ⟨a1', ha1'⟩
        step as ⟨B, hB⟩
        step as ⟨i3, hi3⟩
        step as ⟨item, hitem⟩
        refine spec_bind (name_spec _ b B item i.val (by omega) (by rw [hB, ha1', ha, hk])
          (by rw [hitem, hitems, bytes_drop, bytes_drop, List.drop_drop, ha2, ha, hk, hi3]) (by simp [hitem]; omega)) fun r hr => ?_
        rw [mapM_succ, h.1]
        rcases hy : itemAt P.stock.val (bytes b.val) i.val with e' | y <;> rw [hy] at hr <;> rcases r with x | e <;> simp only [Matches] at hr
        · subst hr; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
        · obtain ⟨w, ew, hw⟩ := push_eq out x (by
            have := usize_big; have e : out.val.length = i.val := h.2
            have : all.val ≤ 33 := by rw [hall', hen, he]; omega
            omega)
          simp only [ew, bind_tc_ok, spec_ok]
          exact ⟨_, rfl, by simp [hw, hr, Bind.bind, Except.bind, pure, Except.pure], by simp [hw, h.2]⟩
    · rintro it it' ⟨out, fault⟩ en h
      simp only [Party.names_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h⟩
  · rintro ⟨out, fault⟩ h
    cases fault with
    | none => simp only [uncurry_apply_pair, spec_ok]; rw [h.1]; exact ⟨rfl, n.val, n16.1, n16.2, by simp [h.2, hall]⟩
    | some e => simp only [uncurry_apply_pair, spec_ok]; rw [show _ = Except.error e from h]; rfl

theorem pairs_spec (p : Profile) (l : Slice view.Name) (each : Usize) (n : ℕ) (he : each.val = Memory.each p) (hn : n ≤ 16)
    (hl : l.val.length = 1 + each.val * n) :
    party.pairs l each ⦃ r => both r.val = Memory.pairs p (l.val.map ident) ∧ r.val.length = n ⦄ := by
  have he' := he ▸ each_le p
  have mul : each.val * n ≤ 32 := by nlinarith
  unfold party.pairs party.pairs_loop Memory.pairs
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  have hc : c.val = n := by rw [hc, ha]; simp only [Slice.len_val, Slice.length, hl]; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]
  have hq : ((l.val.map ident).length - 1) / Memory.each p = n := by
    rw [List.length_map, hl, ← he, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]
  rw [hq, ← he]
  refine index_loop _ (fun k (r : alloc.vec.Vec (view.Name × view.Name)) => both r.val = (List.range k).map
    (fun i => ((l.val.map ident)[1 + each.val * i]!, (l.val.map ident)[each.val * (i + 1)]!)) ∧ r.val.length = k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' out hi en ⟨h1, h2⟩
    have b1 : each.val * (i.val + 1) ≤ each.val * n := Nat.mul_le_mul_left _ (by omega)
    have b2 : each.val * (i.val + 1) = each.val * i.val + each.val := by ring
    simp only [party.pairs_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [slice_index_eq l y (by omega), bind_tc_ok]
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    have hu : u.val = each.val * (i.val + 1) := by rw [hu, hz]
    have hy : y.val = 1 + each.val * i.val := by rw [hy, hx]
    rw [slice_index_eq l u (by omega), bind_tc_ok]
    obtain ⟨w, ew, hw⟩ := push_eq out (l.val[y.val], l.val[u.val]) (by have := usize_big; omega)
    simp only [ew, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_, by simp [hw, h2]⟩
    rw [List.range_succ, List.map_append, ← h1, hw, List.map_singleton, ← hu, ← hy]
    simp [show y.val < l.val.length by omega, show u.val < l.val.length by omega]
  · rintro it it' out en h
    simp only [party.pairs_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hc ▸ h⟩

theorem name_ne (a b : view.Name) : core.cmp.PartialEq.ne.trait_default view.Name.Insts.CoreCmpPartialEqName a b = ok (!decide (ident a = ident b)) := by
  refine ne_of_eq _ (eq_of_spec (spec_mono (Proof.name_eq_spec a b) fun r h => ?_))
  rw [Bool.eq_iff_iff, h, decide_eq_true_eq, ident_inj]
theorem distinct_spec (l : Slice (view.Name × view.Name)) (i : Usize) (loose : Bool) (hi : i.val < l.val.length) :
    party.distinct l i loose ⦃ r => (r = true ↔ ident l.val[i.val].1 ∉ ((both l.val).take i.val).map (·.1) ∧
      (loose = false → ident l.val[i.val].2 ∉ ((both l.val).take i.val).map (·.2))) ⦄ := by
  unfold party.distinct party.distinct_loop
  refine index_loop _ (fun k (r : Bool) => r = true ↔ ident l.val[i.val].1 ∉ ((both l.val).take k).map (·.1) ∧
      (loose = false → ident l.val[i.val].2 ∉ ((both l.val).take k).map (·.2))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' out hk en h
    have hk' : k.val < l.val.length := by omega
    simp only [party.distinct_loop.body, en, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hk', slice_index_eq _ _ hi]
    rw [List.take_succ_eq_append_getElem (by simpa using hk')]
    rcases hx : l.val[k.val] with ⟨a, b⟩
    rcases hy : l.val[i.val] with ⟨c, d⟩
    rw [hy] at h
    simp only [uncurry_apply_pair, name_ne, bind_tc_ok, spec_ok, List.getElem_map, hx, List.map_append, List.mem_append, not_or]
    refine ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, h]
    simp only [List.map_singleton, List.mem_singleton, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      @eq_comm _ (ident a), @eq_comm _ (ident b)]
    cases loose <;> tauto
  · intro it it' out en h
    simp only [party.distinct_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem offered_eq (s : list.Signer) (st : stock.Stock) (x : view.Name) : party.offered s st x =
    ok (if Store.attemptMark st.val (ident x) = some .Free then (Store.attempt st.val (ident x)).map (·.1.d) else none) := by
  unfold party.offered Store.attemptMark
  rw [attempt_eq]
  rcases Store.attempt st.val (ident x) with _ | ⟨a, h⟩
  · simp
  · simp only [bind_tc_ok, branch_some, uncurry_apply_pair, mark_eq, holds_ok Proof.rule_FREE]
    by_cases c : a.mark = .Free <;> simp [c]
theorem serves_eq (k : Option Mark) (t : Prop) : party.serves k (decide t) (!decide t) = ok (decide (t → k = some .Free)) := by
  by_cases t <;> rcases k with _ | k <;> simp [party.serves, mark_eq, *]
  split <;> simp_all

/-- d_a and the kit of each position. -/
abbrev digests (s : Store) (l : List (Ident × Ident)) : List (Common.Bytes × Ident) :=
  l.map fun y => (((s.attempt y.1).map (bytes ·.1.d.val)).getD [], y.2)
theorem free_spec (P : Party) (l : Slice (view.Name × view.Name)) (hl : l.val.length ≤ 16) :
    party.free P.signer P.stock l (.new _) ⦃ r v => (r = true ↔ (memory P).Offers P.signer.share.group.profile (both l.val)) ∧ v.val.length ≤ 16 ∧
      (r = true → v.val.map (fun x => (bytes x.1.val, ident x.2)) = digests P.stock.val (both l.val)) ⦄ := by
  unfold party.free party.free_loop
  have hloose : (if decide (Three P.signer.share.group.profile) = true then (do let i ← rule.KIT_MARK; let b ← list.Signer.holds P.signer i; ok (decide (¬ b = true)))
      else ok true : Result Bool) = ok (!decide (Three P.signer.share.group.profile)) := by
    rw [holds_ok Proof.rule_KIT_MARK]; by_cases t : Three P.signer.share.group.profile <;> simp [t]
  simp only [three_eq, bind_tc_ok]
  rw [hloose, bind_tc_ok]
  refine index_loop _ (fun k (r : alloc.vec.Vec (Digest × view.Name) × Bool) => (r.2 = true ↔ (memory P).Offers P.signer.share.group.profile ((both l.val).take k)) ∧
    r.1.val.length ≤ k ∧ (r.2 = true → r.1.val.map (fun x => (bytes x.1.val, ident x.2)) = digests P.stock.val ((both l.val).take k))) _ _ _ _ (by simp)
    (by simp [Memory.Offers]) ?_ ?_
  · rintro i it it' ⟨v, out⟩ hi en ⟨h1, h2, h3⟩
    have hi : i.val < l.val.length := by simpa using hi
    obtain ⟨d, ed, hd⟩ := spec_imp_exists (distinct_spec l i (!decide (Three P.signer.share.group.profile)) hi)
    simp only [party.free_loop.body, en, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hi]
    rw [List.take_succ_eq_append_getElem (by simpa using hi)]
    rcases hx : l.val[i.val] with ⟨a, b⟩
    rw [hx] at hd
    have off : (memory P).Offers P.signer.share.group.profile ((both l.val).take i.val ++ [(ident a, ident b)]) ↔ (memory P).Offers P.signer.share.group.profile ((both l.val).take i.val) ∧
        Store.attemptMark P.stock.val (ident a) = some .Free ∧ (Three P.signer.share.group.profile → Store.kitMark P.stock.val (ident b) = some .Free) ∧ d = true := by
      rw [offers_snoc, hd]
      simp only [memory, Bool.not_eq_false', decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_false]
    simp only [uncurry_apply_pair, offered_eq, bind_tc_ok, kit_mark_eq, List.getElem_map, hx, off]
    by_cases c : Store.attemptMark P.stock.val (ident a) = some .Free
    · obtain ⟨y, hy⟩ : ∃ y, Store.attempt P.stock.val (ident a) = some y := by
        unfold Store.attemptMark at c; cases h : Store.attempt P.stock.val (ident a) <;> simp_all
      obtain ⟨w, ew, hw⟩ := push_eq v (y.1.d, b) (by have := usize_big; dsimp only at h2; omega)
      simp only [c, if_true, hy, Option.map_some, ew, bind_tc_ok, uncurry_apply_pair, serves_eq, holds_ok Proof.rule_DISTINCT, ed, spec_ok]
      refine ⟨_, rfl, by simp [← h1, imp_iff_not_or], by dsimp only at h2; simp [hw]; omega, fun z => ?_⟩
      have z' : out = true := by simp_all
      simp [hw, h3 z', hy]
    · simp only [c, if_false, bind_tc_ok, uncurry_apply_pair, serves_eq, holds_ok Proof.rule_DISTINCT, ed, spec_ok]
      exact ⟨_, rfl, by simp, by dsimp only at h2 ⊢; omega, by simp⟩
  · rintro it it' ⟨v, out⟩ en ⟨h1, h2, h3⟩
    simp only [party.free_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at h1 h3
    exact ⟨_, rfl, h1, by simp at h2; exact h2.trans hl, h3⟩

theorem list_items_spec (P : Party) (l : Slice (view.Name × view.Name)) : Party.list_items P l ⦃ P' => P' = { P with stock := P'.stock } ∧
    P'.stock.val = (both l.val).foldl (Memory.listed P.signer.share.group.profile) P.stock.val ⦄ := by
  unfold Party.list_items Party.list_items_loop
  refine index_loop _ (fun k (Q : Party) => Q = { P with stock := Q.stock } ∧
    Q.stock.val = ((both l.val).take k).foldl (Memory.listed P.signer.share.group.profile) P.stock.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' Q hi en ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    have hs : Q.signer = P.signer := by rw [h1]
    simp only [Party.list_items_loop.body, en, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hi, three_eq, hs]
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, ← h2]
    rcases hx : l.val[i.val] with ⟨a, b⟩
    simp only [uncurry_apply_pair, List.getElem_map, hx, List.foldl_cons, List.foldl_nil, Memory.listed]
    refine spec_bind (mark_attempt_spec _ _ _) fun s hs' => ?_
    by_cases t : Three P.signer.share.group.profile <;> simp only [t, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    · refine spec_bind (mark_kit_spec _ _ _) fun s' hs'' => ?_
      exact (spec_ok _).2 ⟨_, rfl, by rw [h1], by rw [hs'', hs']⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [h1], hs'⟩
  · rintro it it' Q en h
    simp only [Party.list_items_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at h
    exact ⟨_, rfl, h⟩

omit X in
theorem below_iff (S m : U32) (n : ℕ) (hn : n ≤ 32) (hm : m.val = 2 ^ n - 1) : S &&& ~~~m = 0#u32 ↔ S.val < 2 ^ n := by
  rw [UScalar.eq_equiv, UScalar.val_and]
  have e : (~~~m).val = 2 ^ 32 - 2 ^ n := by
    have : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos hn
    have := Nat.two_pow_pos n
    show (~~~m.bv).toNat = _
    rw [BitVec.toNat_not, show m.bv.toNat = m.val from rfl, hm]
    omega
  have hS : S.val < 2 ^ 32 := S.hBounds
  rw [e]
  constructor
  · intro h
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    by_cases c : i < 32
    · have := congrArg (·.testBit i) h
      rw [show 2 ^ 32 - 2 ^ n = 2 ^ n * (2 ^ (32 - n) - 1) by rw [Nat.mul_sub_one, ← pow_add]; congr 2; omega] at this
      simpa [Nat.testBit_and, Nat.testBit_two_pow_mul, hi, show i - n < 32 - n by omega] using this
    · exact Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [show 2 ^ 32 - 2 ^ n = 2 ^ n * (2 ^ (32 - n) - 1) by rw [Nat.mul_sub_one, ← pow_add]; congr 2; omega]
    by_cases c : n ≤ i
    · simp [Nat.testBit_and, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos c))]
    · simp [Nat.testBit_and, Nat.testBit_two_pow_mul, c]

theorem approved_spec (P : Party) (A : party.Approval) (S : U32) (h : ShareOn Served P.signer.share) : let g := P.signer.share.group
    Party.approved P A S ⦃ r => (r = true ↔ Signs g.profile P.signer.share.me.val S.val ∧ A.key = (g.kid, g.tr) ∧ A.signers.val = S.val ∧
      (memory P).lists.length < 64) ⦄ := by
  have most_positions_is := Proof.MOST_POSITIONS_val; have held_is := held_val
  intro g
  have hz := h.group.row.sizes
  have hme := h.me
  unfold Party.approved
  refine spec_bind (Proof.all_on h.group.row.toTabled) fun m hm => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.1 = g.profile ∧ (r.2 = true ↔ (rising S.val).length = g.profile.t.val ∧ S.val < 2 ^ g.profile.n.val ∧
    S.val.testBit P.signer.share.me.val)) ?_ ?_
  · have e := below_iff S m _ (by omega) hm
    split
    swap; · exact (spec_ok _).2 ⟨rfl, nofun, fun c => absurd (e.2 c.2.1) ‹_›⟩
    refine spec_bind (Refine.SeedEngine.Proof.count_members_spec S) fun c hc => ?_
    have hc' : (UScalar.cast .Usize c).val = (rising S.val).length := by rw [Proof.rising_length, ← hc]; scalar_tac
    refine spec_bind (Pₘ := fun r => (r = true ↔ (rising S.val).length = g.profile.t.val ∧ S.val < 2 ^ g.profile.n.val ∧
      S.val.testBit P.signer.share.me.val)) ?_ fun _ y => (spec_ok _).2 ⟨rfl, y⟩
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd (UScalar.eq_of_val_eq (hc'.trans c.1)) ‹_›⟩
    step as ⟨x, hx⟩
    have : (x &&& 1#u32 = 1#u32) ↔ S.val.testBit P.signer.share.me.val := by
      rw [UScalar.eq_equiv, UScalar.val_and, hx, Nat.testBit, Nat.and_comm]; simp [Nat.one_and_eq_mod_two]
    rw [decide_eq_true_eq, this]
    exact ⟨fun c => ⟨hc'.symm.trans (congrArg _ ‹_›), e.1 ‹_›, c⟩, fun c => c.2.2⟩
  · rintro ⟨_, fits⟩ ⟨rfl, hf⟩
    have hk : Pair.Insts.CoreCmpPartialEqPair.eq (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) A.key (g.kid, g.tr) = ok (decide (A.key = (g.kid, g.tr))) := by
      rcases A.key with ⟨a, b⟩
      by_cases c : a = g.kid <;> simp [Pair.Insts.CoreCmpPartialEqPair.eq, array_eq, c]
    have fx := Proof.fixed_eq g.profile
    simp only [uncurry_apply_pair, fx] at hf ⊢
    rw [hk, show Signs g.profile P.signer.share.me.val S.val ↔ fits = true ∧ (Fixed g.profile → S.val = g.profile.signers.val) by
      rw [hf, Signs]; tauto]
    have l : (alloc.vec.Vec.len P.lists < party.MOST_HELD) ↔ (memory P).lists.length < 64 := by simp only [memory, List.length_map]; scalar_tac
    by_cases c : A.key = (g.kid, g.tr) <;> by_cases d : A.signers = S <;> by_cases u : Fixed g.profile <;> by_cases v : S = g.profile.signers <;>
      cases fits <;> simp [c, d, l, u, v, ← UScalar.eq_equiv] <;> simp_all [← UScalar.eq_equiv]

end Refine.Frazil.Holder
