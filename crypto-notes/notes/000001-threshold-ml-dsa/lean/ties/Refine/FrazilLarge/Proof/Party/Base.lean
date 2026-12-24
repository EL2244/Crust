import Refine.FrazilLarge.Proof.Party.Fit
import Refine.FrazilLarge.Proof.KeyCalls
import Refine.FrazilLarge.Proof.View
import Refine.FrazilLarge.Proof.Stock
import Refine.FrazilLarge.Proof.List
import Refine.Frazil.Proof.Stock
/-! # Small calls of party.rs -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.keys (Salt Request)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq push_eq remove_eq succ_eq vec_ext bytes_eq findIdx_take)

theorem eq_of_spec {α : Type} {m : Result α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := (spec_imp_exists h).elim fun _ h => h.2 ▸ h.1
theorem ok_then {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
theorem err_then {α β : Type} (e : Abort) (f : α → Except Abort β) : (Except.error e >>= f) = .error e := rfl
theorem matches_cases {α β : Type} {rel : α → β → Prop} {r : core.result.Result α Abort} {x : Except Abort β} (h : Matches rel r x) :
    (∃ e, r = .Err e ∧ x = .error e) ∨ ∃ a b, r = .Ok a ∧ x = .ok b ∧ rel a b := by
  cases r <;> cases x <;> simp_all [Matches]
alias tryBranch := core.result.Result.Insts.CoreOpsTry.branch.eq_def
alias tryBack := core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual.eq_def
theorem holds_eq (s : Signer) (i : U64) : Signer.holds s i = ok true := by
  rcases hw : s.without with ⟨a, b⟩
  simp [Signer.holds, hw, rule.holds]
theorem held_val : party.MOST_HELD.val = 64 := by simp [party.MOST_HELD]
theorem loads_val : party.MOST_LOADS.val = 8 := by simp [party.MOST_LOADS]
theorem entries_val : party.MOST_ENTRIES.val = 1024 := by simp [party.MOST_ENTRIES]
theorem close_val : view.CLOSE.val = 4 := by simp [view.CLOSE]
theorem spend_val : view.SPEND.val = 5 := by simp [view.SPEND]
theorem drop_val : view.DROP.val = 6 := by simp [view.DROP]
theorem show_val : view.SHOW.val = 7 := by simp [view.SHOW]
theorem release_val : view.RELEASE.val = 2 := by simp [view.RELEASE]
theorem byteAt_eq {l : List U8} {i : ℕ} (h : i < l.length) : byteAt (bytes l) i = l[i].val := bytes_getD h
theorem byteAt_lt (b : Bytes) (i : ℕ) : byteAt b i < 256 := (b.getD i 0).isLt
theorem byteAt_drop (b : Bytes) (n i : ℕ) : byteAt (b.drop n) i = byteAt b (n + i) := by simp [byteAt, List.getD_eq_getElem?_getD]
theorem byteAt_out {b : Bytes} {i : ℕ} (h : b.length ≤ i) : byteAt b i = 0 := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem byte_spec (b : Slice U8) (i : Usize) (h : i.val < b.val.length) :
    Slice.index_usize b i ⦃ r => r.val = byteAt (bytes b.val) i.val ⦄ := by
  rw [slice_index_eq b i h, spec_ok, byteAt_eq h]
/-- The first n bytes, and the bytes from place n on. -/
theorem upto_eq (b : Slice U8) (n : Usize) (h : n.val ≤ b.val.length) : ∃ s : Slice U8,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) b ⟨n⟩ = ok s ∧
      bytes s.val = (bytes b.val).take n.val ∧ s.val.length = n.val := by
  obtain ⟨s, e, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ b (by simpa using h))
  exact ⟨s, e, by simp [hs, List.slice, bytes_take], by simp [hs, List.slice, h]⟩
theorem from_eq (b : Slice U8) (n : Usize) (h : n.val ≤ b.val.length) : ∃ s : Slice U8,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨n⟩ = ok s ∧
      bytes s.val = (bytes b.val).drop n.val ∧ s.val.length = b.val.length - n.val := by
  obtain ⟨s, e, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨n⟩ b (by simpa using h))
  exact ⟨s, e, by simp [hs, bytes_drop], by simp [hs]⟩
theorem lt_len {T : Type} (v : alloc.vec.Vec T) (i : Usize) : i < alloc.vec.Vec.len v ↔ i.val < v.val.length := by scalar_tac
theorem batch_lt {m : Store} {first b} (h : m.batch first = some b) : b < m.length := (List.findIdx?_eq_some_iff_getElem.1 h).1
theorem load_lt {m : List Load} {first b} (h : loadAt m first = some b) : b < m.length := (List.findIdx?_eq_some_iff_getElem.1 h).1
theorem batch_eq (s : stock.Stock) (first : Slice U8) (h : first.val.length ≤ 64) :
    ∃ o, stock.Stock.batch s first = ok o ∧ o.map (·.val) = Store.batch s.val (bytes first.val) :=
  spec_imp_exists ((stocks_holds.2.2 s).1 first h)
theorem set_modify {α : Type} (v : alloc.vec.Vec α) (i : Usize) (f : α → α) (h : i.val < v.val.length) :
    (v.set i (f v.val[i.val])).val = v.val.modify i.val f := by simp [List.modify_eq_set_get _ h]
theorem set_putAt {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α) : v.set i x = putAt v i.val x := vec_ext (by simp)
theorem names_at (x : Position) : ∃ a b, x.names.val = [a, b] ∧ attemptName x = ident a ∧ kitName x = ident b ∧
    Array.index_usize x.names 0#usize = ok a ∧ Array.index_usize x.names 1#usize = ok b := by
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show x.names.val.length = 2 by simp)
  exact ⟨a, b, e, by simp [attemptName, e], by simp [kitName, e], by simp [Array.index_usize, e], by simp [Array.index_usize, e]⟩

theorem index_spec (b : Slice U8) (h : 2 ≤ b.val.length) : party.index b ⦃ r => r.val = number ((bytes b.val).take 2) ⦄ := by
  obtain ⟨x, y, l, e⟩ : ∃ x y l, b.val = x :: y :: l := by
    match b.val, h with
    | x :: y :: l, _ => exact ⟨x, y, l, rfl⟩
  unfold party.index
  rw [slice_index_eq b 0#usize (by simpa using by omega), slice_index_eq b 1#usize (by simpa using by omega)]
  simp only [bind_tc_ok, lift]
  have hx := x.hBounds
  have hy := y.hBounds
  simp only [e]
  step*
  simp [number, Nat.ofDigits, *]
theorem settles_eq (b : Slice U8) (i : Usize) : party.settles b i = ok (decide (¬ byteAt ((bytes b.val).drop i.val) 0 < 4)) := by
  have := close_val
  unfold party.settles
  rw [byteAt_drop, Nat.add_zero]
  by_cases c : i.val < b.val.length
  · have c' : i < Slice.len b := by scalar_tac
    simp only [if_pos c', slice_index_eq b i c, bind_tc_ok, byteAt_eq c]
    congr 1
    rw [decide_eq_decide]
    scalar_tac
  · have c' : ¬ i < Slice.len b := by scalar_tac
    rw [if_neg c', byteAt_out (b := bytes b.val) (i := i.val) (by simpa using c)]
    simp
theorem holds_at {T : Type} (l : Slice (Option T)) (i : Usize) : party.holds l i = ok (l.val[i.val]?.join).isSome := by
  unfold party.holds
  by_cases c : i.val < l.val.length
  · simp [slice_index_eq l i c, c]
  · simp [c]
theorem named_eq (x : view.Name) (first : Slice U8) (h : first.val.length ≤ 10) :
    party.named x first = ok (decide (bytes first.val <+: nameBytes 8 (ident x))) := by
  refine eq_of_spec ?_
  unfold party.named
  refine spec_bind (View.name_bytes_spec x 8#usize (by simp)) fun v ⟨hv, lv⟩ => ?_
  step as ⟨s, hs⟩
  rw [slice_eq, spec_ok, decide_eq_decide, List.prefix_iff_eq_take, bytes_length, ← show bytes v.val = nameBytes 8 (ident x) from hv,
    ← bytes_take, bytes_inj, hs, eq_comm]
  simp [List.slice]
theorem names_spec (l : list.List) (first : Slice U8) (h : first.val.length ≤ 10) (hl : l.positions.val.length ≤ 16) :
    party.names l first ⦃ r => (r = true ↔ Names (bytes first.val) (opened l)) ⦄ := by
  unfold party.names party.names_loop
  simp only [named_eq _ _ h, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : n.val = 2 * l.positions.val.length := by simpa using hn
  let hit (y : Ident) := bytes first.val <+: nameBytes 8 y
  let at' (k : ℕ) := ∃ x ∈ l.positions.val[k / 2]?, hit (if k % 2 = 0 then attemptName x else kitName x)
  refine index_loop _ (fun k (o : Bool) => o = true ↔ hit (ident l.name) ∨ ∃ i < k, at' i) _ _ _ _ (by simp) (by simp [hit]) ?_ ?_
  · intro k it it' o hk en ho
    simp only [party.names_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i, hi⟩
    have lt : i.val < l.positions.val.length := by omega
    rw [index_eq' _ _ lt, bind_tc_ok]
    step as ⟨r, hr⟩
    obtain ⟨a, b, -, ea, eb, fa, fb⟩ := names_at l.positions.val[i.val]
    have e : ∃ y, Array.index_usize l.positions.val[i.val].names r = ok y ∧ (at' k.val ↔ hit (ident y)) := by
      have g : l.positions.val[k.val / 2]? = some l.positions.val[i.val] := by rw [← hi]; simp
      obtain c | c : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
      · exact ⟨a, by rw [show r = 0#usize by scalar_tac, fa], by simp [at', g, c, ea]⟩
      · exact ⟨b, by rw [show r = 1#usize by scalar_tac, fb], by simp [at', g, c, eb]⟩
    obtain ⟨y, ey, hy⟩ := e
    simp only [ey, named_eq _ _ h, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [Nat.exists_lt_succ_right, hy, ← or_assoc, ← ho]
    simp [hit]
  · intro it it' o en ho
    simp only [party.names_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ho.trans (or_congr Iff.rfl ⟨?_, ?_⟩)⟩
    · rintro ⟨i, -, x, hx, c⟩
      exact ⟨x, List.mem_of_getElem? hx, by split at c; exacts [.inl c, .inr c]⟩
    · rintro ⟨x, hx, c⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi : i < l.positions.val.length := hi
      rcases c with c | c
      · exact ⟨2 * i, by omega, _, by rw [show 2 * i / 2 = i by omega]; exact List.getElem?_eq_getElem hi, by rw [if_pos (by omega)]; exact c⟩
      · exact ⟨2 * i + 1, by omega, _, by rw [show (2 * i + 1) / 2 = i by omega]; exact List.getElem?_eq_getElem hi,
          by rw [if_neg (by omega)]; exact c⟩

theorem erase_spec {p : Profile} (h : Held) (f : FitHeld p h) (i : Usize) (all : Bool) (c : Prop) (hc : all = true ↔ c) :
    party.erase h i all ⦃ r => r = erased (fun k => c ∨ k = i.val) h ⦄ := by
  obtain ⟨s1, s2, s3, s4⟩ := f.sizes
  unfold party.erase party.erase_loop
  step as ⟨n, hn⟩
  have hn : n.val = h.attempts.val.length + h.kits.val.length := by simpa using hn
  let g {α : Type} (k : ℕ) (v : alloc.vec.Vec (Option α)) := v.val.mapIdx fun t y => if t < k ∧ (c ∨ t = i.val) then none else y
  have len {α : Type} (k : ℕ) (v : alloc.vec.Vec (Option α)) : (g k v).length = v.val.length := by simp [g]
  have none' {α : Type} (v : alloc.vec.Vec (Option α)) : v.val = g 0 v := List.ext_getElem (by simp [g]) fun t _ _ => by simp [g]
  have hit {α : Type} (k : ℕ) (v : alloc.vec.Vec (Option α)) (z : c ∨ k = i.val) : g (k + 1) v = (g k v).set k none := by
    refine List.ext_getElem (by simp [g]) fun t _ _ => ?_
    simp only [g, List.getElem_mapIdx, List.getElem_set]
    by_cases e : k = t
    · subst e; simp [z]
    · simp [e, show t < k + 1 ↔ t < k by omega]
  have miss {α : Type} (k : ℕ) (v : alloc.vec.Vec (Option α)) (z : ¬ (c ∨ k = i.val) ∨ v.val = []) : g (k + 1) v = g k v := by
    refine List.ext_getElem (by simp [g]) fun t h1 _ => ?_
    simp only [g, List.getElem_mapIdx]
    by_cases e : k = t
    · subst e
      rcases z with z | z
      · simp [z]
      · simp [len, z] at h1
    · simp [show t < k + 1 ↔ t < k by omega]
  have last {α : Type} (v w : alloc.vec.Vec (Option α)) (z : v.val.length ≤ n.val) (e : w.val = g n.val v) :
      w = remap v fun k y => if c ∨ k = i.val then none else y := by
    refine vec_ext (e.trans (List.ext_getElem (by simp [g]) fun t h1 _ => ?_))
    simp [g, show t < n.val by rw [len] at h1; omega]
  refine spec_bind (Pₘ := fun r => r.1.val = g n.val h.attempts ∧ r.2.1.val = g n.val h.coins ∧ r.2.2.val = g n.val h.kits) ?_ ?_
  · refine index_loop _ (fun k (r : alloc.vec.Vec (Option Attempt) × _ × alloc.vec.Vec (Option Kit) × Bool) => r.1.val = g k h.attempts ∧
      r.2.1.val = g k h.coins ∧ r.2.2.1.val = g k h.kits ∧ r.2.2.2 = all) _ _ _ _ (by simp) ⟨none' _, none' _, none' _, rfl⟩ ?_ ?_
    · rintro k it it' ⟨a, co, ki, al⟩ hk en ⟨h1, h2, h3, rfl⟩
      dsimp only at h1 h2 h3
      have la := h1 ▸ len k.val h.attempts
      have lc := h2 ▸ len k.val h.coins
      have lk := h3 ▸ len k.val h.kits
      have e : k = i ↔ k.val = i.val := UScalar.eq_equiv ..
      simp only [party.erase_loop.body, en, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.is_empty]
      by_cases z : c ∨ k.val = i.val
      · have z' : k = i ∨ al = true := by rw [e, show al = true ↔ c from hc]; exact z.symm
        by_cases u : h.kits.val = []
        · have u' : ki.val = [] := List.eq_nil_of_length_eq_zero (by simp [lk, u])
          have u'' : h.kits.val.length = 0 := by simp [u]
          have g1 : (a.set k none).val = g (k.val + 1) h.attempts := by simp [hit _ _ z, h1]
          have g2 : (co.set k none).val = g (k.val + 1) h.coins := by simp [hit _ _ z, h2]
          simp only [u', List.isEmpty_nil, if_true, index_mut_eq a k (by omega), index_mut_eq co k (by omega), bind_tc_ok, uncurry_apply_pair]
          split_ifs with d1 d2 <;> first | exact (spec_ok _).2 ⟨_, rfl, g1, g2, by rw [miss _ _ (.inr u), h3], by simp [*]⟩ | exact (z'.elim d1 d2).elim
        · have u' : ki.val.isEmpty = false := by
            rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, lk, List.length_pos_iff]; exact u
          have v : h.attempts.val = [] := s4.resolve_right u
          have v' : h.coins.val = [] := List.eq_nil_of_length_eq_zero (by simp [s2, v])
          have v'' : h.attempts.val.length = 0 := by simp [v]
          have g3 : (ki.set k none).val = g (k.val + 1) h.kits := by simp [hit _ _ z, h3]
          simp only [u', Bool.false_eq_true, if_false, index_mut_eq ki k (by omega), bind_tc_ok, uncurry_apply_pair]
          split_ifs with d1 d2 <;>
            first | exact (spec_ok _).2 ⟨_, rfl, by rw [miss _ _ (.inr v), h1], by rw [miss _ _ (.inr v'), h2], g3, by simp [*]⟩ | exact (z'.elim d1 d2).elim
      · have d : ¬ k = i := fun d => z (.inr (e.1 d))
        have d' : al = false := by cases al <;> simp_all
        simp only [d, d', Bool.false_eq_true, if_false, spec_ok]
        exact ⟨_, rfl, by rw [miss _ _ (.inl z), h1], by rw [miss _ _ (.inl z), h2], by rw [miss _ _ (.inl z), h3], rfl⟩
    · rintro it it' ⟨a, co, ki, al⟩ en ⟨h1, h2, h3, -⟩
      simp only [party.erase_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h1, h2, h3⟩
  · rintro ⟨a, co, ki⟩ ⟨h1, h2, h3⟩
    simp only [uncurry_apply_pair, spec_ok]
    rw [last _ a (by omega) h1, last _ co (by omega) h2, last _ ki (by omega) h3]
    unfold erased
    congr!

theorem list_spec (P : Party) (b : Slice U8) (h : 10 ≤ b.val.length) : Party.list P b ⦃ r => match r with
    | none => (memory P).list (bytes b.val) = none
    | some i => ∃ h : i.val < P.lists.val.length, (memory P).list (bytes b.val) = some (i.val, opened P.lists.val[i.val]) ⦄ := by
  unfold Party.list Party.list_loop
  let f (o : Opened) := decide (nameBytes 8 o.label = (bytes b.val).take 10)
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) = ((P.lists.val.map opened).take k).findIdx? f) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < P.lists.val.length := by simpa using hi
    simp only [Party.list_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    rw [findIdx_take _ _ _ (by simpa using hi), ← ho]
    cases o with
    | some x => simp
    | none =>
      obtain ⟨s, es, hs, ls⟩ := upto_eq b 10#usize h
      have g : party.named P.lists.val[i.val].name s = ok (f (opened P.lists.val[i.val])) := by
        rw [named_eq _ _ ls.le, hs]
        refine congrArg ok (decide_eq_decide.2 ⟨fun c => (c.eq_of_length ?_).symm, fun c => c ▸ List.prefix_rfl⟩)
        simp [nameBytes, ident, h]
      simp only [core.option.Option.is_none, Option.isNone_none, if_true, es, g, bind_tc_ok, List.getElem_map]
      cases f (opened P.lists.val[i.val]) <;> simp
  · intro it it' o e ho
    simp only [Party.list_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at ho
    have lt : ∀ i ∈ o, i.val < P.lists.val.length := by
      rintro i rfl
      simpa using (List.findIdx?_eq_some_iff_getElem.1 ho.symm).1
    refine ⟨_, rfl, ?_⟩
    rw [Memory.list, show List.findIdx? _ (memory P).lists = _ from ho.symm]
    cases o with
    | none => rfl
    | some i => exact ⟨lt i rfl, by simp [lists_at P (lt i rfl)]⟩

theorem sweep_spec (P : Party) (h : P.lists.val.length ≤ 64 ∧ ∀ l ∈ P.lists.val, l.positions.val.length ≤ 16) :
    Party.sweep P ⦃ P' => Same P P' (memory P).sweep ⦄ := by
  unfold Party.sweep Party.sweep_loop0
  have big := usize_big
  let f (l : list.List) := l.positions.val.map fun x => (attemptName x).1
  refine spec_bind (Pₘ := fun r => r.val.map (bytes ·.val) = P.lists.val.flatMap f) ?_ fun lent hl => ?_
  · refine index_loop _ (fun k (r : alloc.vec.Vec Digest) => r.val.map (bytes ·.val) = (P.lists.val.take k).flatMap f ∧ r.val.length ≤ 16 * k)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' v hi e ⟨h1, h2⟩
      have hi : i.val < P.lists.val.length := by simpa using hi
      have h16 := h.2 _ (List.getElem_mem hi)
      simp only [Party.sweep_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
      refine spec_bind (Pₘ := fun r => r.val.map (bytes ·.val) = v.val.map (bytes ·.val) ++ f P.lists.val[i.val] ∧ r.val.length ≤ v.val.length + 16) ?_
        fun r ⟨g1, g2⟩ => (spec_ok _).2 ⟨_, rfl, by
          rw [g1, h1, List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton], by omega⟩
      unfold Party.sweep_loop0_loop0
      refine index_loop _ (fun k (r : alloc.vec.Vec Digest) => r.val.map (bytes ·.val) = v.val.map (bytes ·.val) ++ (f P.lists.val[i.val]).take k ∧
        r.val.length = v.val.length + k) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro k it it' w hk e ⟨g1, g2⟩
        have hk : k.val < P.lists.val[i.val].positions.val.length := by simpa using hk
        obtain ⟨a, b, -, ea, -, fa, -⟩ := names_at P.lists.val[i.val].positions.val[k.val]
        obtain ⟨u, eu, hu⟩ := push_eq w a.batch (by omega)
        simp only [Party.sweep_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, index_eq _ _ hk, fa, eu, spec_ok]
        refine ⟨_, rfl, ?_, by simp [hu, g2, Nat.add_assoc]⟩
        rw [hu, List.map_append, g1, List.take_succ_eq_append_getElem (by simpa [f] using hk)]
        simp [f, ea, ident]
      · intro it it' w e ⟨g1, g2⟩
        simp only [Party.sweep_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        rw [List.take_of_length_le (by simp [f])] at g1
        exact ⟨_, rfl, g1, by simp at g2; omega⟩
    · intro it it' v e ⟨h1, _⟩
      simp only [Party.sweep_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa using h1⟩
  · refine spec_bind ((stocks_holds.2.2 P.stock).2.2 lent.deref) fun s hs => (spec_ok _).2 ⟨rfl, ?_⟩
    simp only [memory, Memory.sweep, hs, deref_val, hl, List.flatMap_map]
    rfl
theorem sweep_fit {p j} {P : Party} (h : FitMemory p j (memory P)) : Party.sweep P ⦃ P' => Same P P' (memory P).sweep ⦄ :=
  sweep_spec P ⟨lists_length P ▸ h.lists.1, fun l hl => (h.lists.2 _ (List.mem_map_of_mem hl)).positions.2.1⟩

end Refine.FrazilLarge.Holder
