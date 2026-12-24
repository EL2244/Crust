import Refine.FrazilLarge.Proof.Party.Base
import Refine.FrazilLarge.Proof.Party.Lend
/-! # List -/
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

theorem vec_slice_eq {T : Type} [DecidableEq T] (inst : core.cmp.PartialEq T T) (h : ∀ x y, inst.eq x y = ok (decide (x = y)))
    (v : alloc.vec.Vec T) (s : Slice T) : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global inst v s = ok (decide (v.val = s.val)) := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
  split
  · exact core.cmp.listEq_lawful inst h ..
  · rw [decide_eq_false fun e => ‹¬ _› (by rw [e])]
def nat (x : Usize × view.Name) : Item := (x.1.val, x.2)
theorem nat_inj : Function.Injective nat := fun ⟨_, _⟩ ⟨_, _⟩ e => by
  simpa only [nat, Prod.mk.injEq, ← UScalar.eq_equiv] using e

theorem find_spec (P : Party) (b : Slice U8) (h : 10 ≤ b.val.length) : Party.find P b ⦃ r => match r with
    | .Ok x => (memory P).find (bytes b.val) = some (nat x)
    | .Err e => e = .Used ∧ (memory P).find (bytes b.val) = none ⦄ := by
  unfold Party.find
  obtain ⟨s, es, hs, ls⟩ := upto_eq b 8#usize (by simp; omega)
  obtain ⟨t, et, ht, lt⟩ := from_eq b 8#usize (by simp; omega)
  obtain ⟨u, eu, hu⟩ := batch_eq P.stock s (by simp [ls])
  have hs : bytes s.val = (bytes b.val).take 8 := hs
  have ht : bytes t.val = (bytes b.val).drop 8 := ht
  rw [hs] at hu
  simp only [es, et, eu, bind_tc_ok, Memory.find, memory, ← hu]
  cases u with
  | none => simp
  | some i =>
    have hi : i.val < P.stock.val.length := batch_lt hu.symm
    simp only [index_eq _ _ hi, bind_tc_ok]
    refine spec_bind (index_spec t (by simp [lt]; omega)) fun k hk => (spec_ok _).2 ?_
    have lt := number_lt ((bytes t.val).take 2)
    have : LargeEngine.word (number (((bytes b.val).drop 8).take 2)) = k :=
      UScalar.eq_of_val_eq (by rw [← ht, hk]; exact View.word_val (lt.trans_le (le_trans (Nat.pow_le_pow_right (by omega) (List.length_take_le 2 _)) (by norm_num))))
    simp [hi, this, nat]

theorem lend_spec (P : Party) (x y : Usize × view.Name) (l : alloc.vec.Vec Position) {a k} (ha : aAt P.stock.val (nat x) = some a)
    (hk : kAt P.stock.val (nat y) = some k) (hl : l.val.length < 16) : Party.lend P x y l ⦃ P' l' => P' = { P with stock := P'.stock } ∧
      P'.stock.val = Memory.lent P.stock.val (nat x, nat y) ∧ l'.val = l.val ++ [⟨.from [x.2, y.2] (by simp), a, k⟩] ⦄ := by
  obtain ⟨i, n⟩ := x
  obtain ⟨j, n'⟩ := y
  obtain ⟨i1, i2, i3⟩ := at_some (g := (·.attempts.val)) ha
  let f (h : Held) : Held := { h with attempts := putAt h.attempts n.index.val none }
  have e := set_modify P.stock i f i1
  have hk : kAt (P.stock.set i (f P.stock.val[i.val])).val (nat (j, n')) = some k := by
    rw [e, ← hk]; exact at_modify _ _ _ _ _ fun _ _ => rfl
  obtain ⟨k1, k2, k3⟩ := at_some (g := (·.kits.val)) hk
  obtain ⟨w, ew, hw⟩ := push_eq l ⟨Array.make 2#usize [n, n'], a, k⟩ (by have := usize_big; omega)
  dsimp only [nat, f] at i1 i2 i3 k1 k2 k3
  unfold Party.lend
  simp only [index_mut_eq _ _ i1, index_mut_eq _ _ i2, bind_tc_ok, uncurry_apply_pair, core.option.Option.take, set_putAt _ n.index,
    index_mut_eq _ _ k1, index_mut_eq _ _ k2, i3, k3, ew, spec_ok, set_putAt _ n'.index]
  refine ⟨rfl, ?_, hw⟩
  exact (set_modify _ j (fun h => { h with kits := putAt h.kits n'.index.val none }) k1).trans (congrArg (List.modify · _ _) e)

variable [X : frazil.Ext]
theorem attempt_eq (hX : Real X) (P : Party) (x : Usize × view.Name) (h : x.1.val < P.stock.val.length) :
    Party.holds_attempt P x.1 x.2.index = ok ((memory P).attemptAt (nat x)).isSome := by
  unfold Party.holds_attempt Memory.attemptAt
  simp only [index_eq _ _ h, bind_tc_ok, Frazil.get_eq, memory, nat, List.getElem?_eq_getElem h, Option.bind_some]
  rcases P.stock.val[x.1.val].attempts.val[x.2.index.val]? with _ | _ | a
  · rfl
  · rfl
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (((signers_holds.2.2 hX).2 P.signer).1 a.load.to_slice (by simp))
  rw [to_slice_val] at ho
  by_cases c : a.w.val = [] <;> cases o <;> simp [alloc.vec.Vec.is_empty, c, lift, eo, ← ho, Option.filter]
theorem look_spec (hX : Real X) (P : Party) (b : Slice U8) (i : ℕ) (kit : Bool) (hk : kit = true ↔ i % 2 = 1) (v : alloc.vec.Vec (Usize × view.Name))
    (h : 10 ≤ b.val.length) (hv : v.val.length < 32) : Party.look P b kit v ⦃ r w => match (memory P).find (bytes b.val) with
      | none => r = false ∧ w = v
      | some x => w.val.map nat = v.val.map nat ++ [x] ∧ (r = true ↔ x ∉ v.val.map nat ∧ Has (memory P) i x) ⦄ := by
  unfold Party.look
  refine spec_bind (find_spec P b h) fun r hr => ?_
  rcases r with ⟨j, n⟩ | e
  swap; · simp [hr.2]
  have hr : (memory P).find (bytes b.val) = some (nat (j, n)) := hr
  obtain ⟨_, g, -⟩ := find_found hr
  have hj : j.val < P.stock.val.length := (List.getElem?_eq_some_iff.1 g).1
  obtain ⟨w, ew, hw⟩ := push_eq v (j, n) (by have := usize_big; omega)
  have ec := contains_eq (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqUsize view.Name.Insts.CoreCmpPartialEqName) (fun x y => eq_of_spec (by
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (View.name_eq_spec x.2 y.2)
    refine spec_mono (Pair.Insts.CoreCmpPartialEqPair.eq_spec _ _ x y (decide (x.1 = y.1)) c (by simp) ec) fun r e => ?_
    rw [e, Bool.eq_iff_iff]; simp [hc, Prod.ext_iff])) v.deref (j, n)
  have mem : nat (j, n) ∈ v.val.map nat ↔ (j, n) ∈ v.val := List.mem_map_of_injective nat_inj
  simp only [uncurry_apply_pair, ec, ew, bind_tc_ok, hr, index_eq _ _ hj, holds_at, show Party.holds_attempt P j n.index = _ from attempt_eq hX P (j, n) hj,
    Has, ← hk, mem, deref_val]
  cases kit <;> simp [hw, Memory.kitAt, memory, nat, hj]

theorem look_loop (hX : Real X) (P : Party) (items : Slice U8) (B : Bytes) (n m : Usize) (hn : n.val ≤ 32) (hl : items.val.length = 10 * n.val)
    (hB : bytes items.val = B.take (10 * n.val)) (free : Bool) : let s := P.signer; let g := s.share.group; let p := g.profile
    let F (i : ℕ) := (memory P).find (B.drop (10 * i))
    Party.start_loop0 ⟨0#usize, n⟩ p.t p.terms p.panels p.digits p.chain p.groups p.absent p.few g.setup g.kid g.pk g.t g.a g.tr s.share.me s.share.own
      s.share.vectors s.share.keys s.keys s.layer s.table s.readers s.loads s.without P.salt P.drawn P.seen P.work P.stock P.lists P.used items
      (.with_capacity _ m) free ⦃ v r => if r then free = true ∧ Good (memory P) F n.val (v.val.map nat) else
        ¬ (free = true ∧ ∃ l, Good (memory P) F n.val l) ⦄ := by
  intro s g p F
  unfold Party.start_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Usize × view.Name) × Bool) => r.1.val.length ≤ k ∧ if r.2 then free = true ∧
    Good (memory P) F k (r.1.val.map nat) else ¬ (free = true ∧ ∃ l, Good (memory P) F k l)) _ _ _ _ (by simp)
    ⟨by simp, by cases free <;> simp [Good]⟩ ?_ ?_
  · rintro i it it' ⟨v, r⟩ hi en ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [Party.start_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, hj⟩
    obtain ⟨t, et, ht, lt⟩ := from_eq items j (by omega)
    rw [show core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨j⟩ items = ok t from et, bind_tc_ok]
    step as ⟨k, hk⟩
    refine spec_bind (look_spec hX P t i.val _ (by rw [decide_eq_true_eq, UScalar.eq_equiv, hk]; rfl) v (by omega) (by omega)) ?_
    rintro ⟨c, w⟩ h
    have e : (memory P).find (bytes t.val) = F i.val := by rw [ht, hB, List.drop_take, hj, find_take _ _ (by omega)]
    rw [e] at h
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rcases ex : F i.val with _ | x <;> simp only [ex, uncurry'_pair] at h
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨by dsimp only; omega, ?_⟩
      rw [if_neg (by simp)]
      rintro ⟨-, l, hl⟩
      obtain ⟨_, _, -, -, z, -⟩ := good_succ hl
      cases ex.symm.trans z
    have lw := congrArg List.length h.1
    simp only [List.length_map, List.length_append, List.length_singleton] at lw
    refine ⟨by dsimp only; omega, ?_⟩
    dsimp only
    rw [h.1]
    cases r with
    | false =>
      rw [if_neg (by simp)]
      rintro ⟨z, l, hl⟩
      obtain ⟨_, _, -, u, -⟩ := good_succ hl
      exact h2 ⟨z, _, u⟩
    | true =>
      obtain ⟨z, h2⟩ := h2
      rw [Bool.true_and]
      split
      · exact ⟨z, good_snoc.2 ⟨h2, ex, h.2.1 ‹_›⟩⟩
      · rintro ⟨-, l, hl⟩
        obtain ⟨_, _, -, u, u', u''⟩ := good_succ hl
        cases ex.symm.trans u'
        exact ‹¬ _› (h.2.2 (h2.unique u ▸ u''))
  · rintro it it' ⟨v, r⟩ en ⟨-, h⟩
    simp only [Party.start_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

omit X in
theorem lend_loop {p j} (P : Party) (hP : FitMemory p j (memory P)) (v : alloc.vec.Vec (Usize × view.Name)) (items : List (Item × Item)) (n m : Usize)
    (hn : n.val = items.length) (h16 : n.val ≤ 16) (hv : v.val.map nat = flat items) (nd : (flat items).Nodup) (hf : ∀ x ∈ flat items, Found P.stock.val x)
    (ha : ∀ x ∈ items, ((memory P).attemptAt x.1).isSome ∧ ((memory P).kitAt x.2).isSome) :
    Party.start_loop1 ⟨0#usize, n⟩ P v (.with_capacity _ m) ⦃ Q l => Q = { P with stock := Q.stock } ∧ Q.stock.val = items.foldl Memory.lent P.stock.val ∧
      items.mapM (placed (memory P)) = some l.val ∧ l.val.length = n.val ∧ ∀ y ∈ l.val, FitPosition p y ∧ Lent P.stock.val (attemptName y) ⦄ := by
  unfold Party.start_loop1
  refine index_loop _ (fun k (r : Party × alloc.vec.Vec Position) => r.1 = { P with stock := r.1.stock } ∧
    r.1.stock.val = (items.take k).foldl Memory.lent P.stock.val ∧ (items.take k).mapM (placed (memory P)) = some r.2.val ∧ r.2.val.length = k ∧
      ∀ y ∈ r.2.val, FitPosition p y ∧ Lent P.stock.val (attemptName y)) _ _ _ _ (by simp) ⟨rfl, rfl, rfl, rfl, nofun⟩ ?_ ?_
  · rintro i it it' ⟨Q, l⟩ hi en ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have big := usize_big
    have lt : i.val < items.length := by omega
    obtain ⟨f1, f2⟩ := flat_at items i.val
    rw [← hv, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.map_eq_some_iff] at f1 f2
    obtain ⟨x, gx, ex⟩ := f1
    obtain ⟨y, gy, ey⟩ := f2
    obtain ⟨a, ea, hb⟩ := spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := i) (by simp; omega))
    have hb : a.val = 2 * i.val := hb
    obtain ⟨b, eb, hc⟩ := succ_eq a (n := 33) (by omega) (by omega)
    rw [← hb] at gx gy
    rw [← hc] at gy
    obtain ⟨lx, rfl⟩ := List.getElem?_eq_some_iff.1 gx
    obtain ⟨ly, rfl⟩ := List.getElem?_eq_some_iff.1 gy
    have mem := List.getElem_mem lt
    have m1 (z) (hz : z ∈ items) : z.1 ∈ flat items ∧ z.2 ∈ flat items := by constructor <;> exact List.mem_flatMap.2 ⟨z, hz, by simp⟩
    have apart (f : Item × Item → Item) (d : (items.map f).Nodup) (hf : ∀ z ∈ items, Found P.stock.val (f z)) :
        ∀ z ∈ items.take i.val, (f z).1 = (f items[i.val]).1 → (f z).2.index.val ≠ (f items[i.val]).2.index.val := fun z hz c c' => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      rw [List.length_take] at hk
      rw [List.getElem_take] at c c'
      have := List.pairwise_iff_getElem.1 d k i.val (by simp; omega) (by simpa using lt) (by omega)
      exact this (by simpa using (hf _ (List.getElem_mem _)).ext (hf _ mem) c c')
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (ha _ mem).1
    obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 (ha _ mem).2
    have e : placed (memory P) items[i.val] = some ⟨.from [v.val[a.val].2, v.val[b.val].2] (by simp), a', k'⟩ := by
      simp only [placed, ha', hk']
      simp only [← ex, ← ey]; rfl
    simp only [Party.start_loop1.body, en, bind_tc_ok, uncurry_apply_pair, ea, eb, index_eq _ _ lx, index_eq _ _ ly]
    refine spec_bind (lend_spec Q _ _ l (a := a') (k := k') ?_ ?_ (by omega)) ?_
    · rw [h2, ex, (lent_at ..).1 (apart _ (flat_nodup nd).1 fun z hz => hf _ (m1 z hz).1)]
      exact (Option.filter_eq_some_iff.1 ha').1
    · rw [h2, ey, (lent_at ..).2.1 (apart _ (flat_nodup nd).2 fun z hz => hf _ (m1 z hz).2)]
      exact hk'
    rintro ⟨R, w⟩ ⟨g1, g2, g3⟩
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [g1, h1], ?_, ?_, by simp [g3, h4], fun z hz => ?_⟩
    · rw [List.take_succ_eq_append_getElem lt, List.foldl_append, ← h2, g2, ex, ey]; rfl
    · rw [List.take_succ_eq_append_getElem lt, List.mapM_append, h3, List.mapM_cons, e, g3]; rfl
    · rcases List.mem_append.1 (g3 ▸ hz) with hz | hz
      · exact h5 z hz
      · exact List.mem_singleton.1 hz ▸ placed_fit hP (hf _ (m1 _ mem).1) e
  · rintro it it' ⟨Q, l⟩ en h
    simp only [Party.start_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le hn.ge] at h
    exact ⟨_, rfl, h⟩

end Refine.FrazilLarge.Holder
