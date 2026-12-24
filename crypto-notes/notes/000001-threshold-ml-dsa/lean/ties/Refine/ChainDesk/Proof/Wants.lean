import Refine.ChainDesk.Proof.Lookups
/-! # The streams that a node needs -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls maxPart)
open Refine.ChainBoard.Proof (deref ret)
open Refine.Seed (dig SetupOk)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P F : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {B : ℕ}
  {i : core.ops.function.Fn F (Usize × Usize) Usize} {f : F} {g : ℕ → ℕ → ℕ}

namespace Wants

/-- The value w' has the name and the bound of w, and the streams of w with those of these needs. -/
def Adds (f : F) (w w' : desk.needs.Needs P F) (needs : List (Need P)) : Prop := w'.me = w.me ∧ w'.fragment = f ∧
  toWanted w'.wanted = Spec.gather w.me (toWanted w.wanted) needs ∧ Rises (toWanted w'.wanted)
def Ready (f : F) (w : desk.needs.Needs P F) : Prop := w.fragment = f ∧ Rises (toWanted w.wanted)
/-- The bound on fragments returns in its range. -/
def Law (i : core.ops.function.Fn F (Usize × Usize) Usize) (f : F) (g : ℕ → ℕ → ℕ) : Prop :=
  ∀ n most : Usize, 4 ≤ n.val → n.val ≤ 128 → most.val < 2 ^ 32 → i.call f (n, most) ⦃ x => x.val = g n.val most.val ⦄

variable {w w' w'' : desk.needs.Needs P F}
theorem Adds.ready {a} (h : Adds f w w' a) : Ready f w' := ⟨h.2.1, h.2.2.2⟩
theorem Ready.nil (h : Ready f w) : Adds f w w [] := ⟨rfl, h.1, rfl, h.2⟩
theorem Adds.trans {a b} (h : Adds f w w' a) (h' : Adds f w' w'' b) : Adds f w w'' (a ++ b) :=
  ⟨h'.1.trans h.1, h'.2.1, by rw [h'.2.2.1, h.2.2.1, h.1]; simp [Spec.gather, List.foldl_append], h'.2.2.2⟩
theorem Adds.idle {a} {x : Need P} (h : Adds f w w' a) (e : x.holders = ∅) : Adds f w w' (a ++ [x]) :=
  ⟨h.1, h.2.1, by rw [h.2.2.1]; simp [Spec.gather, Need.streams, members, e], h.2.2.2⟩

/-- A loop over the entries of a map, each of which adds its needs. -/
theorem adds_iter {K V : Type} (body : Iter K V × desk.needs.Needs P F → Result (ControlFlow _ (desk.needs.Needs P F)))
    (N : K × V → List (Need P)) (l : List (K × V)) (h : Ready f w)
    (hs : ∀ y l' x, y ∈ l → Ready f x → body (⟨y :: l'⟩, x) ⦃ r => ∃ x', r = .cont (⟨l'⟩, x') ∧ Adds f x x' (N y) ⦄)
    (hd : ∀ x, body (⟨[]⟩, x) = ok (.done x)) : loop body (⟨l⟩, w) ⦃ r => Adds f w r (l.flatMap N) ⦄ := by
  refine iter_loop body (fun r x => ∃ d, l = d ++ r ∧ Adds f w x (d.flatMap N)) _ l w ⟨[], rfl, h.nil⟩ ?_ ?_
  · rintro y r x ⟨d, e, a⟩
    refine spec_mono (hs y r x (by simp [e]) a.ready) ?_
    rintro _ ⟨x', rfl, b⟩
    exact ⟨x', rfl, d ++ [y], by simp [e], by simpa using a.trans b⟩
  · rintro x ⟨d, e, a⟩
    rw [hd, e, List.append_nil]
    exact ret ⟨_, rfl, a⟩
/-- A loop over the places of a list, each of which adds its needs. -/
theorem adds_index {T : Type} (body : Rust.Span × desk.needs.Needs P F → Result (ControlFlow _ (desk.needs.Needs P F)))
    (N : T × ℕ → List (Need P)) (l : List T) (b : Usize) (hb : b.val = l.length) (h : Ready f w)
    (hs : ∀ (k : Usize) it it' x (hk : k.val < l.length), Rust.nextOf it = ok (some k, it') → Ready f x →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ Adds f x x' (N (l[k.val], k.val)) ⦄)
    (hd : ∀ it it' x, Rust.nextOf it = ok (none, it') → body (it, x) = ok (.done x)) :
    loop body (⟨0#usize, b⟩, w) ⦃ r => Adds f w r (l.zipIdx.flatMap N) ⦄ := by
  refine Rust.index_loop body (fun k x => Adds f w x ((l.zipIdx.take k).flatMap N)) _ _ _ _ (by simp) h.nil ?_ ?_
  · intro k it it' x hk e a
    have hk : k.val < l.length := hb ▸ hk
    refine spec_mono (hs k it it' x hk e a.ready) ?_
    rintro _ ⟨x', rfl, b⟩
    refine ⟨x', rfl, ?_⟩
    rw [List.take_add_one, List.flatMap_append]
    simpa [hk] using a.trans b
  · intro it it' x e a
    rw [hd it it' x e]
    exact ret ⟨_, rfl, by rwa [hb, List.take_of_length_le (by simp)] at a⟩

theorem flatMap_placed {α : Type} (l : List (Option board.Place)) (h : l.length ≤ 128) (N : ℕ × ChainBoard.Spec.Place → List α) :
    (placed (places l)).flatMap N = l.zipIdx.flatMap fun y => (y.1.map fun a => N (y.2 + 1, ChainBoard.place a)).getD [] := by
  rw [placed_places l h]
  induction l.zipIdx with
  | nil => rfl
  | cons y m ih => obtain ⟨a, k⟩ := y; cases a <;> simp [ih]
theorem flatMap_zipIdx {T α : Type} (l : List T) (N : T → List α) : l.zipIdx.flatMap (fun y => N y.1) = l.flatMap N := by
  rw [← List.flatMap_map (f := Prod.fst) (g := N), List.zipIdx_map_fst]

theorem one_spec (hP : Peers c o) (h : Ready f w) (p : P) (n : RName) (order : U64) (most : Usize) :
    desk.needs.Needs.one c o i w p n order most ⦃ r => r.me = w.me ∧ r.fragment = f ∧
      toWanted r.wanted = add (toWanted w.wanted) (toLex (p, toName n), order.val, most.val) ∧ Rises (toWanted r.wanted) ⦄ := by
  unfold desk.needs.Needs.one
  obtain ⟨⟨a, b⟩, e, hv⟩ := get_or_eq hP.toLawful.byName (g := fun x : U64 × Usize => (x.1.val, x.2.val)) h.2
    (BuiltinCopy _) (p, n) (order, most)
  simp only [hP.clone, bind_tc_ok, e, uncurry_apply_pair]
  refine spec_bind (core.cmp.Ord.min.trait_default_U64.spec _ _) fun lo hlo => ?_
  refine spec_bind (core.cmp.Ord.max.trait_default_Usize.spec _ _) fun hi hhi => ?_
  obtain ⟨old, m, e', hm⟩ := insert_eq core.core.clone.CloneGlobal hP.toLawful.byName
    (g := fun x : U64 × Usize => (x.1.val, x.2.val)) h.2 (p, n) (lo, hi)
  simp only [e', bind_tc_ok, uncurry_apply_pair]
  refine ret ⟨rfl, h.1, ?_, by show Rises (read _ _ m); rw [hm]; exact h.2.put ..⟩
  have hv : (a.val, b.val) = (look (toWanted w.wanted) (toLex (p, toName n))).getD (order.val, most.val) := hv
  rw [toWanted, hm, add, ← hv]
  have : lo.val = min a.val order.val ∧ hi.val = max b.val most.val := by constructor <;> scalar_tac
  simp only [this]
  rfl

theorem streams_eq (me : P) (x : Need P) : x.streams me = (List.range' 1 128).flatMap fun j =>
    if j ∈ x.holders then ((x.names[j - 1]?.filter (· ≠ me)).map fun p => (toLex (p, x.piece), x.order, x.most)).toList else [] := by
  unfold Need.streams members
  induction List.range' 1 128 with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons, ← ih]
    by_cases q : j ∈ x.holders
    · cases e : x.names[j - 1]? with
      | none => simp [q, e]
      | some p => by_cases a : p = me <;> simp [q, e, a, Option.filter]
    · simp [q]

theorem want_spec (hP : Peers c o) (h : Ready f w) (names : Slice P) (S : U128) (n : RName) (order : U64) (most : Usize) :
    desk.needs.Needs.want c o i w names S n order most ⦃ r =>
      Adds f w r [⟨names.val, parties S, toName n, order.val, most.val⟩] ⦄ := by
  have := Rust.usize_big
  let G (j : ℕ) : List ((P ×ₗ Name) × ℕ × ℕ) :=
    if j ∈ parties S then ((names.val[j - 1]?.filter (· ≠ w.me)).map fun p => (toLex (p, toName n), order.val, most.val)).toList else []
  unfold desk.needs.Needs.want desk.needs.Needs.want_loop
  refine spec_bind (core.cmp.Ord.min.trait_default_Usize.spec _ _) fun b hb => ?_
  have hb : b.val = min names.val.length 128 := by
    have : varve.setup.MAX_PARTIES.val = 128 := by simp [varve.setup.MAX_PARTIES]
    scalar_tac
  refine Rust.index_loop _ (fun k (x : desk.needs.Needs P F) => x.me = w.me ∧ Ready f x ∧
    toWanted x.wanted = ((List.range' 1 k).flatMap G).foldl add (toWanted w.wanted)) _ _ _ _ (by simp) ⟨rfl, h, rfl⟩ ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2, h3⟩
    have hk' : k.val < names.val.length := by omega
    simp only [desk.needs.Needs.want_loop.body, e, bind_tc_ok]
    refine ChainBoard.Proof.only_at k (by omega) _ _ fun y hy => ?_
    rw [List.range'_concat, List.flatMap_append, List.foldl_append, ← h3]
    have eG : G (1 + 1 * k.val) = if k.val + 1 ∈ parties S ∧ names.val[k.val] ≠ w.me then
        [(toLex (names.val[k.val], toName n), order.val, most.val)] else [] := by
      simp only [G, Nat.one_mul, Nat.add_comm 1, Nat.add_sub_cancel, List.getElem?_eq_getElem hk']
      by_cases q : k.val + 1 ∈ parties S <;> by_cases a : names.val[k.val] = w.me <;> simp [q, a, Option.filter]
    simp only [lift, bind_tc_ok, meets _ _ hy, List.flatMap_cons, List.flatMap_nil, List.append_nil, eG]
    by_cases q : k.val + 1 ∈ parties S
    · rw [if_pos q]
      step as ⟨t, ht⟩
      rw [hP.ne, bind_tc_ok, h1, ← ht]
      by_cases a : t = w.me
      · rw [if_neg (by simp [a]), if_neg fun z => z.2 a]
        exact ret ⟨_, rfl, h1, h2, rfl⟩
      · rw [if_pos (by simp [a]), if_pos ⟨q, a⟩]
        step as ⟨t', ht'⟩
        refine spec_bind (one_spec hP h2 t' n order most) fun r hr => ret ⟨_, rfl, hr.1.trans h1, ⟨hr.2.1, hr.2.2.2⟩, ?_⟩
        rw [hr.2.2.1, ht', ← ht]; rfl
    · rw [if_neg q, if_neg fun z => q z.1]
      exact ret ⟨_, rfl, h1, h2, rfl⟩
  · rintro it it' x e ⟨h1, h2, h3⟩
    simp only [desk.needs.Needs.want_loop.body, e, bind_tc_ok]
    refine ret ⟨_, rfl, h1, h2.1, ?_, h2.2⟩
    have : (List.range' 1 128).flatMap G = (List.range' 1 b.val).flatMap G := by
      rw [show 128 = b.val + (128 - b.val) by omega, ← List.range'_append_1, List.flatMap_append]
      refine List.append_right_eq_self.2 (List.flatMap_eq_nil_iff.2 fun j hj => ?_)
      have := List.mem_range'_1.1 hj
      simp [G, List.getElem?_eq_none (show names.val.length ≤ j - 1 by omega)]
    rw [h3, Spec.gather, List.flatMap_singleton, streams_eq, ← this]

theorem shards_spec (hP : Peers c o) (hf : Law i f g) (h : Ready f w) (names : Slice P) (S : U128) (n : RName) (order : U64)
    (k most : Usize) (h4 : 4 ≤ k.val) (h128 : k.val ≤ 128) (hm : most.val < 2 ^ 32) :
    desk.needs.Needs.shards c o i w names S n order (k, most) ⦃ r =>
      Adds f w r [⟨names.val, parties S, (toName n).shard, order.val, g k.val most.val⟩] ⦄ := by
  obtain ⟨kind, d⟩ := n
  unfold desk.needs.Needs.shards
  rw [h.1]
  refine spec_bind (hf k most h4 h128 hm) fun x hx => ?_
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  rw [← hx, ← shard_toName]
  exact want_spec hP h names S _ order x

theorem parties_max : parties core.num.U128.MAX = Finset.Icc 1 128 := by
  refine Finset.Subset.antisymm (ChainBoard.Proof.parties_sub _) fun j hj => ?_
  have := Finset.mem_Icc.1 hj
  refine ChainBoard.Proof.mem_parties.2 ⟨this.1, this.2, ?_⟩
  rw [show (core.num.U128.MAX).val = 2 ^ 128 - 1 by simp [U128.rMax], Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

variable {s : desk.shelf.Shelf P}

theorem root_spec (w64 : Words64) (hP : Peers c o) (hf : Law i f g) (h : Ready f w) (gs : Rises (toShelf s).pieces) {U : Type}
    (epoch : U64) (x : service.Coming P) (hs : SetupOk x.setup.val) (hz : x.roots.size.val + 4 + 6753 * 128 < 2 ^ 32)
    (ready : Bool) (tables : BTreeMap Digest U Global) (ht : Rises (read (bytes ·.val) id tables)) :
    desk.needs.Needs.root c o i w s (epoch, x) ready tables ⦃ r => Adds f w r
      (let y := if ready then (4, (roots x.roots).keys, x.setup.val.plan.count.val * 2647)
          else (3, (roots x.roots).table, (roots x.roots).size + 4 + 6753 * x.setup.val.n.val);
        ((y.2.1.filter fun d => ¬ (toShelf s).Holds (named y.1 d) ∧ ¬ ∃ z ∈ tables.items, dig z.1 = d).map fun d =>
          (⟨x.names.val.val, Finset.Icc 1 128, named (y.1 + 8) d, epoch.val, g x.setup.val.n.val y.2.2⟩ : Need P)).toList) ⦄ := by
  have rest : ∀ (kind : U8) (root : Digest) (most : Usize), kind.val = 3 ∨ kind.val = 4 → most.val < 2 ^ 32 →
      (do let b ← desk.shelf.Shelf.holds c o s (kind, root)
          if b then ok w
          else
            let b1 ← BTreeMap.contains_key core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Digest)
              (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) tables root
            if b1 then ok w
            else
              desk.needs.Needs.shards c o i w (alloc.vec.Vec.deref x.names.val) core.num.U128.MAX
                (kind, root) epoch (x.setup.val.n, most)) ⦃ r => Adds f w r
        (((some (dig root)).filter fun d =>
          ¬ (toShelf s).Holds (named kind.val d) ∧ ¬ ∃ z ∈ tables.items, dig z.1 = d).map fun d =>
          (⟨x.names.val.val, Finset.Icc 1 128, named (kind.val + 8) d, epoch.val, g x.setup.val.n.val most.val⟩ :
            Need P)).toList ⦄ := by
    intro kind root most hk hm
    refine spec_bind (holds_spec gs _) fun b hb => ?_
    rw [toName_named] at hb
    cases b
    on_goal 2 => rw [if_pos rfl, Option.filter_some, if_neg fun z => (of_decide_eq_true z).1 (hb.1 rfl)]; exact ret h.nil
    rw [if_neg Bool.false_ne_true, contains_eq _ _ (reads_array _) ht, bind_tc_ok]
    have e : (look (read (bytes ·.val) id tables) (bytes root.val)).isSome ↔ ∃ z ∈ tables.items, dig z.1 = dig root := by
      rw [look_isSome]
      simp only [ChainStreams.read, List.mem_map, exists_exists_and_eq_and, bytes_dig, List.ofFn_inj]
    by_cases q : ∃ z ∈ tables.items, dig z.1 = dig root
    · rw [if_pos (e.2 q), Option.filter_some, if_neg fun z => (of_decide_eq_true z).2 q]; exact ret h.nil
    · rw [if_neg fun z => q (e.1 z), Option.filter_some, if_pos (decide_eq_true ⟨fun z => Bool.false_ne_true (hb.2 z), q⟩)]
      refine spec_mono (shards_spec hP hf h _ _ (kind, root) epoch _ most hs.1 hs.2.1 hm) fun r hr => ?_
      have : (toName (kind, root)).shard = named (kind.val + 8) (dig root) := by
        rw [toName_named]
        rcases hk with e | e <;> simp only [e, named, Name.shard, Name.as, Name.kind, ofLex_toLex] <;> rfl
      rw [parties_max, this] at hr
      simpa using hr
  have count := (ChainBoard.Proof.plan_sizes hs.2.2.2.2).2.2.2
  have n128 := hs.2.1
  unfold desk.needs.Needs.root
  simp only [uncurry_apply_pair, deref, bind_tc_ok]
  cases ready <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, roots]
  · cases x.roots.table with
    | none => exact ret h.nil
    | some root =>
      obtain ⟨m, e, hm⟩ := spec_imp_exists (ChainBoard.Proof.max_stored_spec w64 hs x.roots.size)
      simp only [e, bind_tc_ok, uncurry_apply_pair, ← hm]
      have := rest streams.TABLE root m (.inl kinds.2.2.2.1) (by omega)
      rwa [kinds.2.2.2.1] at this
  · cases x.roots.keys with
    | none => exact ret h.nil
    | some root =>
      obtain ⟨m, e, hm⟩ := spec_imp_exists (ChainBoard.Proof.Keys.max_keys_spec w64 hs)
      simp only [e, bind_tc_ok, uncurry_apply_pair, ← hm]
      have := rest streams.KEYS root m (.inr kinds.2.2.2.2.1) (by omega)
      rwa [kinds.2.2.2.2.1] at this

theorem roots_spec (w64 : Words64) (hP : Peers c o) (hf : Law i f g) (h : Ready f w) (gs : Rises (toShelf s).pieces)
    {T U : Type} (ch : desk.Chain P) (ready : BTreeMap U64 T Global) (tables : BTreeMap Digest U Global) (hc : Known ch)
    (hr : Rises (read (·.val) id ready)) (ht : Rises (read (bytes ·.val) id tables))
    (hz : ∀ x ∈ ch.named.items, x.2.roots.size.val + 4 + 6753 * 128 < 2 ^ 32) :
    desk.needs.Needs.roots c o i w s ch ready tables ⦃ r => Adds f w r (rootNeeds g (toShelf s) (toChain H ch)
      (fun e => ∃ x ∈ ready.items, x.1.val = e) fun d => ∃ x ∈ tables.items, dig x.1 = d) ⦄ := by
  unfold desk.needs.Needs.roots desk.needs.Needs.roots_loop rootNeeds
  simp only [BTreeMap.iter, bind_tc_ok, toChain, ChainStreams.read, List.filterMap_eq_flatMap_toList, List.flatMap_map]
  refine adds_iter _ _ _ h ?_ fun x => by simp [desk.needs.Needs.roots_loop.body]
  rintro ⟨epoch, x⟩ l y hx hy
  simp only [desk.needs.Needs.roots_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, contains_eq _ _ reads_u64 hr]
  refine spec_bind (root_spec w64 hP hf hy gs epoch x (hc.named _ hx).1 (hz _ hx) _ tables ht) fun r a => ret ⟨_, rfl, ?_⟩
  have e : (look (read (·.val) id ready) epoch.val).isSome ↔ ∃ z ∈ ready.items, z.1.val = epoch.val := by
    rw [look_isSome]; simp only [ChainStreams.read, List.mem_map, exists_exists_and_eq_and]
  by_cases q : ∃ z ∈ ready.items, z.1.val = epoch.val
  · simp only [e.2 q, if_true] at a
    simpa only [Function.comp_def, toComing, q, if_true] using a
  · simp only [e, q, if_false] at a
    simpa only [Function.comp_def, toComing, q, if_false] using a

theorem flatMap_filter {α β : Type} (q : α → Bool) (N : α → List β) (l : List α) :
    (l.filter q).flatMap N = l.flatMap fun x => if q x then N x else [] := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases e : q x <;> simp [e, ih]

theorem blocks_spec (w64 : Words64) (hP : Peers c o) (hf : Law i f g) (h : Ready f w) (ch : desk.Chain P)
    (hd : desk.heard.Heard P) (hc : Known ch) (good : (toHeard hd).Good ch.voters.val.length) :
    desk.needs.Needs.blocks c o i w ch hd ⦃ r => Adds f w r (blockNeeds g (toChain H ch) (toHeard hd)) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w64
  unfold desk.needs.Needs.blocks desk.needs.Needs.blocks_loop blockNeeds
  simp only [BTreeMap.iter, bind_tc_ok, deref, flatMap_filter, toHeard, ChainStreams.read, List.flatMap_map]
  refine adds_iter _ _ _ h ?_ fun x => by simp [desk.needs.Needs.blocks_loop.body]
  rintro ⟨⟨view, height, d⟩, seen⟩ l y hx hy
  have mem : (toKey (view, height, d), toSeen seen) ∈ (toHeard hd).seen := List.mem_map.2 ⟨_, hx, rfl⟩
  have four := good.four (List.ne_nil_of_mem mem)
  have n128 := hc.lists.2
  simp only [desk.needs.Needs.blocks_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, desk.heard.Seen.lacked]
  have lacks : (toSeen seen).lacks = seen.lacks := rfl
  rw [lacks]
  rcases seen.lacks with _ | _ | _
  · simpa using hy.nil
  · simpa using hy.nil
  simp only [bind_tc_ok, if_true, decide_true]
  refine spec_bind (Pₘ := fun r => Adds f y r _) ?_ fun r a => ret ⟨_, rfl, a⟩
  unfold desk.needs.Needs.block desk.needs.Needs.block_loop
  simp only [BTreeMap.iter, bind_tc_ok, toSeen, ChainStreams.read, List.map_map]
  rw [List.map_eq_flatMap]
  refine adds_iter _ _ _ hy ?_ fun x => by simp [desk.needs.Needs.block_loop.body]
  rintro ⟨k, size⟩ l z hk hz
  obtain ⟨k1, k2, -⟩ := (good.voters _ mem).2.2 (k.val, size.val) (List.mem_map.2 ⟨_, hk, rfl⟩)
  simp only [desk.needs.Needs.block_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, lift]
  refine spec_bind (ChainBoard.Proof.only_parties k k1 (le_trans k2 n128)) fun one ho => ?_
  have sz : (UScalar.cast .Usize size).val = size.val := by scalar_tac
  have len : (Slice.len (alloc.vec.Vec.deref ch.voters.val)).val = ch.voters.val.val.length := by simp
  refine spec_bind (shards_spec hP hf hz _ one (streams.BLOCK, d) (~~~view) _ _ (len ▸ four) (len ▸ n128)
    (by rw [sz]; scalar_tac)) fun r a => ret ⟨_, rfl, ?_⟩
  have nv : (~~~view).val = 2 ^ 64 - 1 - view.val := BitVec.toNat_not
  have nm : (toName (streams.BLOCK, d)).shard = toLex (13, bytes d.val) := by
    simp only [toName, kinds.2.2.2.2.2.1, Name.shard, Name.as, Name.kind, ofLex_toLex]; rfl
  rw [ho, nv, nm, sz, len] at a
  simpa [toChain, Told.digest, Told.view, toKey] using a

/-! ## The session -/
theorem succ_at {β : Type} (k : Usize) (h : k.val < 128) (b : U16 → Result β) (Q : β → Prop)
    (hb : ∀ j : U16, j.val = k.val + 1 → b j ⦃ Q ⦄) :
    (do let a ← lift (UScalar.cast .U16 k); let j ← a + 1#u16; b j) ⦃ Q ⦄ := by
  have e : (UScalar.cast .U16 k).val = k.val := by simp; omega
  simp only [lift, bind_tc_ok]
  step as ⟨j, hj⟩
  exact hb j (by omega)

section
variable (w64 : Words64) (hH : CallsAre H) (hP : Peers c o) (hf : Law i f g) (gs : Rises (toShelf s).pieces)
  (names : Slice P) {st : varve.setup.Setup} (hs : SetupOk st) (hm : ∀ step, maxPart st step < 2 ^ 32)
  {me : U16} (hme : Party me)
include w64 hH hP hf gs hs hm hme

theorem post_spec (h : Ready f w) (round j : U16) (hj : Party j) (p : board.Post) (heads parts : U128) :
    desk.needs.Needs.post c o i w (s, names, st) (me, round, j) p (heads, parts) ⦃ r => Adds f w r
      (postNeeds g (toShelf s) names.val st (H.part []) me.val round.val j.val (post p) (parties heads) (parties parts)) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w64
  unfold desk.needs.Needs.post postNeeds
  simp only [uncurry_apply_pair]
  refine spec_bind (part_spec w64 hH gs hs p me hme.1) fun r hr => ?_
  rw [hr]
  rcases r with b | _ | ⟨k, d⟩
  · exact ret h.nil
  · exact ret h.nil
  have rest : ∀ (most : Usize) (S : U128), most.val < 2 ^ 32 →
      (do let i1 ← board.only j
          let i2 ← lift (core.convert.num.FromU64U16.from round)
          let self1 ← desk.needs.Needs.want c o i w names i1 (k, d) i2 most
          if S != 0#u128 then
            let i3 ← lift (core.convert.num.FromU64U16.from round)
            desk.needs.Needs.shards c o i self1 names S (k, d) i3 (st.n, most)
          else ok self1) ⦃ r => Adds f w r [⟨names.val, {j.val}, toName (k, d), round.val, most.val⟩,
        ⟨names.val, parties S, (toName (k, d)).shard, round.val, g st.n.val most.val⟩] ⦄ := by
    intro most S hmost
    have wide : (core.convert.num.FromU64U16.from round).val = round.val := by simp
    refine spec_bind (ChainBoard.Proof.only_parties j hj.1 hj.2) fun one ho => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (want_spec hP h names one (k, d) _ most) fun x a => ?_
    rw [ho, wide] at a
    split_ifs with q
    · refine spec_mono (shards_spec hP hf a.ready names S (k, d) _ st.n most hs.1 hs.2.1 hmost) fun y b => ?_
      rw [wide] at b
      exact a.trans b
    · exact ret (a.idle (by_contra fun z => q ((ChainBoard.Proof.bne_zero_iff S).2 z)))
  have e : k = streams.HEAD ↔ k.val = 0 := by rw [UScalar.eq_equiv, kinds.1]
  simp only [uncurry_apply_pair, Option.map_some, kind_toName, e]
  by_cases q : k.val = 0 <;> simp only [q, if_true, if_false]
  · have sz : (UScalar.cast .Usize p.size).val = (post p).size := by simp only [post]; scalar_tac
    have := rest (UScalar.cast .Usize p.size) heads (by rw [sz]; simp only [post]; scalar_tac)
    rw [sz] at this
    simpa only [lift, bind_tc_ok, uncurry_apply_pair] using this
  · obtain ⟨m, e', hm'⟩ := spec_imp_exists (ChainBoard.Proof.max_part_spec w64 hs p.step)
    have := rest m parts (hm' ▸ hm _)
    rw [hm'] at this
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact this

theorem counted_spec (h : Ready f w) (round : U16) (l : Slice (Option board.Place)) (hl : l.val.length ≤ 128) :
    desk.needs.Needs.counted c o i w (s, names, st) (me, round) l ⦃ r => Adds f w r ((placed (places l.val)).flatMap fun y =>
      postNeeds g (toShelf s) names.val st (H.part []) me.val round.val y.1 y.2.post y.2.heads
        (if me.val ∈ y.2.owed then y.2.bundles else ∅)) ⦄ := by
  unfold desk.needs.Needs.counted desk.needs.Needs.counted_loop
  simp only [uncurry_apply_pair, flatMap_placed _ hl]
  refine adds_index _ _ _ _ (by simp) h ?_ fun it it' x e => by simp [desk.needs.Needs.counted_loop.body, e]
  intro k it it' x hk e hx
  simp only [desk.needs.Needs.counted_loop.body, e, bind_tc_ok]
  step as ⟨t, ht⟩
  rw [← ht]
  rcases t with _ | a
  · exact ret ⟨_, rfl, hx.nil⟩
  refine spec_bind (ChainBoard.Proof.only_parties me hme.1 hme.2) fun one ho => ?_
  obtain ⟨S, eS, hS⟩ : ∃ S, (if (a.owed &&& one != 0#u128) = true then ok a.bundles else ok 0#u128 : Result U128) = ok S ∧
      parties S = if me.val ∈ parties a.owed then parties a.bundles else ∅ := by
    simp only [meets _ _ ho]
    split_ifs
    exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, ChainBoard.Proof.parties_zero⟩]
  rw [lift, bind_tc_ok, eS, bind_tc_ok]
  refine succ_at k (by omega) _ _ fun j hj => ?_
  refine spec_bind (post_spec w64 hH hP hf gs names hs hm hme hx round j ⟨by omega, by omega⟩ a.post a.heads S) fun r b => ?_
  rw [hj, hS] at b
  exact ret ⟨_, rfl, b⟩

theorem closed_spec (h : Ready f w) (working : U16) (closed : Closed) (hl : closed.items.length < 2 ^ 60)
    (h128 : ∀ y ∈ closed.items, y.2.val.length ≤ 128) :
    desk.needs.Needs.closed c o i w (s, names, st) (me, working) closed ⦃ r => Adds f w r
      (((closed.items.map fun y => (y.1.val, places y.2.val.val)).filter fun x => ∃ v ∈ some working.val, v ≤ x.1).flatMap
        fun x => (placed x.2).flatMap fun y => postNeeds g (toShelf s) names.val st (H.part []) me.val x.1 y.1 y.2.post
          y.2.heads (if me.val ∈ y.2.owed then y.2.bundles else ∅)) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w64
  unfold desk.needs.Needs.closed desk.needs.Needs.closed_loop
  simp only [uncurry_apply_pair, alloc.collections.vec_deque.VecDeque.len, bind_tc_ok, flatMap_filter, List.flatMap_map]
  rw [← flatMap_zipIdx]
  refine adds_index _ _ _ _ (Rust.usize_mk_val _ (by omega)) h ?_
    fun it it' x e => by simp [desk.needs.Needs.closed_loop.body, e]
  intro k it it' x hk e hx
  have ix := deque_index _ _ hk
  have len := h128 _ (List.getElem_mem hk)
  generalize closed.items[k.val] = y at ix len ⊢
  obtain ⟨round, l⟩ := y
  have q : round ≥ working ↔ ∃ v ∈ some working.val, v ≤ round.val := by rw [ge_iff_le, UScalar.le_equiv]; simp
  simp only [desk.needs.Needs.closed_loop.body, e, ix, bind_tc_ok, uncurry_apply_pair, deref, q, decide_eq_true_eq]
  split_ifs
  · refine spec_bind (counted_spec w64 hH hP hf gs names hs hm hme hx round _ (by simpa using len)) fun r b => ?_
    exact ret ⟨_, rfl, by simpa using b⟩
  · exact ret ⟨_, rfl, hx.nil⟩

theorem running_spec (h : Ready f w) (round : U16) (stand : Bool) (l : Slice (Option board.Place)) (hl : l.val.length ≤ 128) :
    desk.needs.Needs.running c o i w (s, names, st) (me, round, stand) l ⦃ r => Adds f w r ((placed (places l.val)).flatMap
      fun y => postNeeds g (toShelf s) names.val st (H.part []) me.val round.val y.1 y.2.post
        (if stand then y.2.heads else ∅) ∅) ⦄ := by
  unfold desk.needs.Needs.running desk.needs.Needs.running_loop
  simp only [uncurry_apply_pair, flatMap_placed _ hl]
  refine adds_index _ _ _ _ (by simp) h ?_ fun it it' x e => by simp [desk.needs.Needs.running_loop.body, e]
  intro k it it' x hk e hx
  simp only [desk.needs.Needs.running_loop.body, e, bind_tc_ok]
  step as ⟨t, ht⟩
  rw [← ht]
  rcases t with _ | a
  · exact ret ⟨_, rfl, hx.nil⟩
  cases stand <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, uncurry_apply_pair] <;>
    refine succ_at k (by omega) _ _ fun j hj => ?_
  · refine spec_bind (post_spec w64 hH hP hf gs names hs hm hme hx round j ⟨by omega, by omega⟩ a.post 0#u128 0#u128)
      fun r b => ?_
    rw [hj, ChainBoard.Proof.parties_zero] at b
    exact ret ⟨_, rfl, b⟩
  · refine spec_bind (post_spec w64 hH hP hf gs names hs hm hme hx round j ⟨by omega, by omega⟩ a.post a.heads 0#u128)
      fun r b => ?_
    rw [hj, ChainBoard.Proof.parties_zero] at b
    exact ret ⟨_, rfl, b⟩

/-- The needs of a post in the pool. -/
def ofPost (g : ℕ → ℕ → ℕ) (s : Spec.Shelf P) (names : List P) (st : varve.setup.Setup) (void : ChainBoard.Spec.Dig)
    (me : ℕ) : ChainBoard.Spec.Entry → List (Need P)
  | .post r j p _ => postNeeds g s names st void me r j p ∅ ∅
  | _ => []

theorem pooled_spec (h : Ready f w) (pool : Slice board.Entry) (hp : ∀ r j p b, .Post r j p b ∈ pool.val → Party j) :
    desk.needs.Needs.pooled c o i w (s, names, st) me pool ⦃ r => Adds f w r
      ((pool.val.map entry).flatMap (ofPost g (toShelf s) names.val st (H.part []) me.val)) ⦄ := by
  unfold desk.needs.Needs.pooled desk.needs.Needs.pooled_loop
  simp only [uncurry_apply_pair, List.flatMap_map]
  rw [← flatMap_zipIdx]
  refine adds_index _ _ _ _ (by simp) h ?_ fun it it' x e => by simp [desk.needs.Needs.pooled_loop.body, e]
  intro k it it' x hk e hx
  simp only [desk.needs.Needs.pooled_loop.body, e, bind_tc_ok]
  step as ⟨t, ht⟩
  have mem : t ∈ pool.val := ht ▸ List.getElem_mem hk
  rw [← ht]
  cases t with
  | Post r j p b =>
    refine spec_bind (post_spec w64 hH hP hf gs names hs hm hme hx r j (hp r j p b mem) p 0#u128 0#u128) fun y a => ?_
    rw [ChainBoard.Proof.parties_zero] at a
    exact ret ⟨_, rfl, a⟩
  | _ => exact ret ⟨_, rfl, hx.nil⟩
end

section
variable (w64 : Words64) (hP : Peers c o) (gs : Rises (toShelf s).pieces) (names : Slice P)
include w64 hP gs

theorem bundle_spec (h : Ready f w) (round j : U16) (hj : Party j) (size : U32) (d : Digest) :
    desk.needs.Needs.bundle c o i w (s, names) round j size d ⦃ r =>
      Adds f w r (bundleNeeds (toShelf s) names.val round.val j.val size.val (dig d)) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w64
  unfold desk.needs.Needs.bundle bundleNeeds
  simp only [uncurry_apply_pair]
  refine spec_bind (holds_spec gs _) fun b hb => ?_
  rw [toName_named, kinds.2.2.1] at hb
  cases b
  · rw [if_neg Bool.false_ne_true, if_neg fun z => Bool.false_ne_true (hb.2 z)]
    refine spec_bind (ChainBoard.Proof.only_parties j hj.1 hj.2) fun one ho => ?_
    simp only [lift, bind_tc_ok]
    refine spec_mono (want_spec hP h names one _ _ _) fun r a => ?_
    have wide : (core.convert.num.FromU64U16.from round).val = round.val := by simp
    have sz : (UScalar.cast .Usize size).val = size.val := by scalar_tac
    rwa [ho, wide, sz, toName_named, kinds.2.2.1] at a
  · rw [if_pos rfl, if_pos (hb.1 rfl)]
    exact ret h.nil

theorem shown_spec (h : Ready f w) (round : U16) (l : Slice (Option board.Place)) (hl : l.val.length ≤ 128) :
    desk.needs.Needs.shown c o i w (s, names) round l ⦃ r => Adds f w r ((placed (places l.val)).flatMap fun y =>
      y.2.shown.toList.flatMap fun z => bundleNeeds (toShelf s) names.val round.val y.1 z.1 z.2) ⦄ := by
  unfold desk.needs.Needs.shown desk.needs.Needs.shown_loop
  simp only [uncurry_apply_pair, flatMap_placed _ hl]
  refine adds_index _ _ _ _ (by simp) h ?_ fun it it' x e => by simp [desk.needs.Needs.shown_loop.body, e]
  intro k it it' x hk e hx
  simp only [desk.needs.Needs.shown_loop.body, e, bind_tc_ok]
  step as ⟨t, ht⟩
  rw [← ht]
  rcases t with _ | a
  · exact ret ⟨_, rfl, hx.nil⟩
  simp only [Option.map_some, Option.getD_some, ChainBoard.place]
  rcases a.show with _ | ⟨size, d⟩
  · exact ret ⟨_, rfl, hx.nil⟩
  simp only [uncurry_apply_pair]
  refine succ_at k (by omega) _ _ fun j hj => ?_
  refine spec_bind (bundle_spec w64 hP gs names hx round j ⟨by omega, by omega⟩ size d) fun r b => ?_
  rw [hj] at b
  exact ret ⟨_, rfl, by simpa using b⟩

/-- The needs of a show in the pool. -/
def ofShow (s : Spec.Shelf P) (names : List P) (x : ChainBoard.Spec.Session) (e : ChainBoard.Spec.Entry) : List (Need P) :=
  match e with
  | .shows _ j size d _ => if x.Admits e then bundleNeeds s names x.round j size d else []
  | _ => []

theorem offered_spec (h : Ready f w) (x : board.Session) (hx : Formed x) (pool : Slice board.Entry) :
    desk.needs.Needs.offered c o i w (s, names) x pool ⦃ r => Adds f w r
      ((pool.val.map entry).flatMap (ofShow (toShelf s) names.val (session H x))) ⦄ := by
  unfold desk.needs.Needs.offered desk.needs.Needs.offered_loop
  simp only [uncurry_apply_pair, List.flatMap_map]
  rw [← flatMap_zipIdx]
  refine adds_index _ _ _ _ (by simp) h ?_ fun it it' y e => by simp [desk.needs.Needs.offered_loop.body, e]
  intro k it it' y hk e hy
  simp only [desk.needs.Needs.offered_loop.body, e, bind_tc_ok]
  step as ⟨t, ht⟩
  rw [← ht]
  cases t with
  | Show r j size d b =>
    dsimp only
    step as ⟨t', ht'⟩
    rw [ht', ← ht]
    refine spec_bind (ChainBoard.Proof.admits_spec (H := H) w64 hx _) fun a ha => ?_
    rw [show ofShow (toShelf s) names.val (session H x) (entry (.Show r j size d b)) =
      if (session H x).Admits (entry (.Show r j size d b)) then
        bundleNeeds (toShelf s) names.val x.round.val j.val size.val (dig d) else [] from rfl]
    cases a
    · rw [if_neg Bool.false_ne_true, if_neg fun z => Bool.false_ne_true (ha.2 z)]
      exact ret ⟨_, rfl, hy.nil⟩
    · have listed := ((ha.1 rfl).1 _ rfl).2.2
      rw [if_pos rfl, if_pos (ha.1 rfl)]
      refine spec_bind (bundle_spec w64 hP gs names hy x.round j
        ⟨listed.1, le_trans listed.2.1 (ChainBoard.Proof.Formed.n128 hx)⟩ size d) fun z q => ret ⟨_, rfl, q⟩
  | _ => exact ret ⟨_, rfl, hy.nil⟩
end

theorem session_spec (w64 : Words64) (hH : CallsAre H) (hP : Peers c o) (hf : Law i f g) (h : Ready f w)
    (gs : Rises (toShelf s).pieces) (names : Slice P) (x : board.Session) (me : U16) (working : Option U16) (closed : Closed)
    (pool : Slice board.Entry) (hx : Formed x) (hm : ∀ step, maxPart x.setup.val step < 2 ^ 32)
    (hl : closed.items.length < 2 ^ 60) (h128 : ∀ y ∈ closed.items, y.2.val.length ≤ 128)
    (hp : ∀ r j p b, .Post r j p b ∈ pool.val → Party j) :
    desk.needs.Needs.session c o i w (s, names, x) (me, working) closed pool ⦃ r => Adds f w r (sessionNeeds g (toShelf s)
      names.val x.setup.val (H.part []) me.val (session H x) (working.map (·.val))
      (closed.items.map fun y => (y.1.val, places y.2.val.val)) (pool.val.map entry)) ⦄ := by
  unfold desk.needs.Needs.session sessionNeeds
  simp only [uncurry_apply_pair]
  refine spec_bind (ChainBoard.Proof.listed_spec (H := H) hx me) fun b hb => ?_
  cases b
  · rw [if_neg Bool.false_ne_true, if_pos fun z => Bool.false_ne_true (hb.2 z)]
    exact ret h.nil
  have n128 := ChainBoard.Proof.Formed.n128 hx
  have hme : Party me := ⟨(hb.1 rfl).1, le_trans (hb.1 rfl).2.1 n128⟩
  have hs := hx.1.1
  have len : (alloc.vec.Vec.deref x.posts).val.length ≤ 128 := by have := hx.2.2.1; simp at this ⊢; omega
  have eq : (alloc.vec.Vec.deref x.posts).val = x.posts.val := by simp
  rw [if_pos rfl, if_neg (not_not.2 (hb.1 rfl))]
  simp only [deref, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => Adds f w r (((closed.items.map fun y => (y.1.val, places y.2.val.val)).filter fun y =>
    ∃ v ∈ working.map (·.val), v ≤ y.1).flatMap fun y => (placed y.2).flatMap fun z => postNeeds g (toShelf s) names.val
      x.setup.val (H.part []) me.val y.1 z.1 z.2.post z.2.heads (if me.val ∈ z.2.owed then z.2.bundles else ∅))) ?_
    fun w1 a1 => ?_
  · cases working with
    | none => simpa using h.nil
    | some v => exact closed_spec w64 hH hP hf gs names hs hm hme h v closed hl h128
  refine spec_bind (stand_spec x.stage) fun t ht => ?_
  refine spec_bind (running_spec w64 hH hP hf gs names hs hm hme a1.ready x.round t _ len) fun w2 a2 => ?_
  refine spec_bind (pooled_spec w64 hH hP hf gs names hs hm hme a2.ready pool hp) fun w3 a3 => ?_
  refine spec_bind (shown_spec w64 hP gs names a3.ready x.round _ len) fun w4 a4 => ?_
  refine spec_mono (offered_spec (H := H) w64 hP gs names a4.ready x hx pool) fun w5 a5 => ?_
  simp only [eq, ht] at a2 a4
  exact (((a1.trans a2).trans a3).trans a4).trans a5
end Wants

theorem wants (w : Words64) (hH : CallsAre H) (hP : Peers c o) : Wants H c o := fun _ _ _ _ hf =>
  ⟨fun me => by simp [desk.needs.Needs.new, BTreeMapKVGlobal.new, toWanted], fun _ _ _ h1 h2 gs =>
    ⟨fun _ _ ch ready tables hc hr ht hz => Wants.roots_spec w hP hf ⟨h1, h2⟩ gs.maps.1 ch ready tables hc hr ht hz,
      fun ch h hc good => Wants.blocks_spec w hP hf ⟨h1, h2⟩ ch h hc good,
      fun names x me working closed pool hx hm hl h128 hp =>
        Wants.session_spec w hH hP hf ⟨h1, h2⟩ gs.maps.1 names x me working closed pool hx hm hl h128 hp⟩⟩
end Refine.ChainDesk
