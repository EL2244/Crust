import Refine.Seed.Proof.Session.Deal
import Refine.Seed.Proof.Session.Params
import Refine.Seed.Proof.TableModel
import Refine.Seed.Proof.Parse

/-! # The rows of a member's table are read as the machine's table -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising

namespace TableRead

open Refine.Seed.Proof.Model (givesAny_eq combo_eq pt_mem nodup_cast setOf_rises
  small flat_pairOf check_all_at through_at pad_len_val)
open _root_.Seed.Session (Table tag)

variable {H : Calls} {st : setup.Setup} {π : Process}

/-- What holds of the table that the machine makes. -/
structure Made (t : Table (model st) (Dig × Finset F) (List ℕ)) : Prop where
  dealers : t.dealers ⊆ (model st).committee ()
  listed : t.listed ⊆ (model st).committee ()
  enough : st.t.val ≤ #t.dealers
  helpers : #t.listed = if #(others t) = 0 then 0 else 2 * st.f.val + 1
  base : ∀ v k (hk : k < (rising t.dealers).length), k < st.t.val → (t.entry v (rising t.dealers)[k] 0).1 = 0

open _root_.Seed.Session in
theorem kept {m m' : Member (model st) (types st)} {x y} (e : next H st π m x = some (m', y))
    (h : m.last ≠ some .gather) : m'.table = m.table := by
  have s : ∀ {q} {a : Member (model st) (types st)}, settle q (env H st π) a = some (m', y) → m'.table = a.table := fun e => by
    unfold settle plain at e
    dsimp only at e
    split_ifs at e <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e) <;> rfl
  unfold next _root_.Seed.Session.round at e
  rcases hl : m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [hl] at e
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); rfl
  · obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); rfl
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); rfl
  · unfold answer at e
    dsimp only at e
    split_ifs at e
    · have := s e; exact this
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); rfl
  · have := s e; exact this
  · unfold echo at e
    dsimp only at e
    split_ifs at e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); rfl
  · unfold coin at e
    split_ifs at e <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e) <;> rfl
  · obtain ⟨W, -, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj e; rfl
  · obtain ⟨W, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); rfl
  · exact absurd hl h
  · cases e

open _root_.Seed.Session in
theorem made {m : Member (model st) (types st)} (h : Reached H st π m) : ∀ t ∈ m.table, Made t := by
  induction h with
  | start => simp
  | @step m m' y x hm e ih =>
  by_cases hl : m.last = some .gather
  swap
  · rw [kept e hl]; exact ih
  have i := Reached.inv hm
  have a : number m.last = 9 := by rw [hl]; rfl
  unfold next _root_.Seed.Session.round at e
  rw [hl] at e
  obtain ⟨W, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨g, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  rintro t ⟨rfl⟩
  refine ⟨dom_sub _, dom_sub _, i.dealt (by omega), ?_, fun v k hk c => ?_⟩
  · have o : ∀ t : Table (model st) (Dig × Finset F) (List ℕ), t.dealers = dealers (env H st π) m →
        others t = missing (env H st π) m := fun t e => by ext j; simp only [others, missing, e, mem_sdiff, env]
    rw [o _ rfl]
    show #(dom (p := model st) () m.files) = _
    split_ifs with c
    · rw [i.unfiled (.inr (card_eq_zero.1 c))]; simp [dom]
    · exact i.listed (by omega) (mt card_eq_zero.2 c)
  · have nd := (rising_rises (dealers (env H st π) m)).nodup
    have hk' : k < (rising (dealers (env H st π) m)).length := hk
    refine (congrArg Prod.fst (if_pos rfl)).trans ?_
    show (entriesOf st (dealers (env H st π) m) _ v (rising (dealers (env H st π) m))[k]).1 = 0
    rw [entriesOf]
    dsimp only
    rw [if_pos (mem_rising.1 (List.getElem_mem hk')), nd.idxOf_getElem k hk', if_pos c]

/-- The head names the table's run, parties and coin. -/
structure Names (t : Table (model st) (Dig × Finset F) (List ℕ)) (hd : table.Head) : Prop where
  run : dig hd.run = t.run.1
  dealers : nats hd.dealers.val = numbers t.dealers
  missing : nats hd.missing.val = numbers (others t)
  helpers : nats hd.helpers.val = numbers t.listed
  coin : Is hd.coin.val (List.ofFn (n := 246) t.coin)

variable {t : Table (model st) (Dig × Finset F) (List ℕ)} {hd : table.Head}

theorem names_of {x : table.Table} (h : TableIs H t x) : Names t x.head := by
  have e := h.1
  simp only [headOf, Prod.mk.injEq] at e
  exact ⟨e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1⟩

theorem count_of {l : List U16} {M : Finset F} (h : nats l = numbers M) : l.length = #M := by
  rw [← numbers_length, ← h, Rust.nats_length]

theorem at_of {l : List U16} {M : Finset F} (h : nats l = numbers M) (k : ℕ) (hk : k < l.length)
    (hk' : k < (rising M).length) : pt l[k] = (rising M)[k] := by
  have := (Is.of_numbers h).eq
  simp only [← this, fvs, List.getElem_map]; rfl

theorem pts_of {l : List U16} {M : Finset F} (h : nats l = numbers M) : pts l = M := by
  rw [← rising_toFinset M, ← (Is.of_numbers h).eq]; rfl

theorem head_ok (hs : SetupOk st) (hm : Made t) (hn : Names t hd) : HeadOk st hd := by
  have n := hs.2.1
  have rise : ∀ {l : List U16} {M : Finset F}, nats l = numbers M → l.Pairwise (·.val < ·.val) := fun {l M} h =>
    List.pairwise_map.1 (show (nats l).Pairwise (· < ·) from h ▸ numbers_rise M)
  have range : ∀ {l : List U16} {M : Finset F}, nats l = numbers M → M ⊆ (model st).committee () →
      ∀ j ∈ l, 1 ≤ j.val ∧ j.val ≤ st.n.val := fun {l M} h c j hj =>
    numbers_range n c j.val (h ▸ List.mem_map_of_mem hj)
  refine ⟨rise hn.dealers, range hn.dealers hm.dealers, ?_, rise hn.helpers, range hn.helpers hm.listed, ?_, ?_, ?_,
    hn.coin.red⟩
  · rw [hn.missing, hn.dealers]; exact numbers_others n _
  · show _ ≤ hd.dealers.val.length
    rw [count_of hn.dealers]; exact hm.enough
  · show hd.helpers.val.length = if hd.missing.val.length = 0 then _ else _
    rw [count_of hn.helpers, count_of hn.missing]; exact hm.helpers
  · exact hn.coin.len.trans (coin_length _)

/-! ## The places of entries in a leaf -/

theorem leaf_eq (v : Rows st) : leafList t v =
    (rising t.dealers).flatMap (fun j => List.ofFn (n := 21) (t.entry v j 0).2) ++
      (((rising t.dealers).drop st.t.val).flatMap (fun j => padList (t.entry v j 0).1) ++
        (rising (others t)).flatMap fun j => (rising t.listed).flatMap fun h =>
          padList (t.entry v j h).1 ++ List.ofFn (n := 21) (t.entry v j h).2) := by
  simp only [leafList, vals_append, vals_pad, vals_mask, List.append_assoc]

theorem pair_length (v : Rows st) (y : (model st).Pair v) :
    (padList y.1 ++ List.ofFn (n := 21) y.2).length = padLen st.plan (v.val + 1) + 21 := by
  rw [List.length_append, pad_length, tag_length]

theorem leaf_length (v : Rows st) : (leafList t v).length = 21 * #t.dealers +
    padLen st.plan (v.val + 1) * (#t.dealers - st.t.val) + (padLen st.plan (v.val + 1) + 21) * #(others t) * #t.listed := by
  rw [leaf_eq, List.length_append, List.length_append, Params.flat_len fun _ _ => tag_length _,
    Params.flat_len fun _ _ => pad_length v _,
    Params.flat_len fun _ _ => Params.flat_len fun _ _ => pair_length v _, List.length_drop, rising_length, rising_length,
    rising_length]
  ring

theorem leaf_tag (v : Rows st) (k : ℕ) (hk : k < (rising t.dealers).length) :
    ((leafList t v).drop (21 * k)).take 21 = List.ofFn (n := 21) (t.entry v (rising t.dealers)[k] 0).2 := by
  rw [leaf_eq, Params.chunk_drop (fun _ _ => tag_length _) _ hk]
  exact List.take_left' (tag_length _)

theorem leaf_offset (v : Rows st) (k : ℕ) (hk : k < (rising t.dealers).length) (c : st.t.val ≤ k) :
    ((leafList t v).drop (21 * #t.dealers + padLen st.plan (v.val + 1) * (k - st.t.val))).take (padLen st.plan (v.val + 1)) =
      padList (t.entry v (rising t.dealers)[k] 0).1 := by
  rw [leaf_eq, ← List.drop_drop, List.drop_left' (by rw [Params.flat_len fun _ _ => tag_length _, rising_length]),
    Params.chunk_drop (fun _ _ => pad_length v _) _ (by rw [List.length_drop]; omega), List.getElem_drop]
  simp only [Nat.add_sub_cancel' c]
  exact List.take_left' (pad_length v _)

theorem leaf_helped (v : Rows st) (k : ℕ) (hk : k < (rising (others t)).length) (i : ℕ) (hi : i < (rising t.listed).length) :
    ∃ R, (leafList t v).drop (21 * #t.dealers + padLen st.plan (v.val + 1) * (#t.dealers - st.t.val) +
        (padLen st.plan (v.val + 1) + 21) * (k * #t.listed + i)) =
      padList (t.entry v (rising (others t))[k] (rising t.listed)[i]).1 ++
        (List.ofFn (n := 21) (t.entry v (rising (others t))[k] (rising t.listed)[i]).2 ++ R) := by
  rw [leaf_eq, Nat.add_assoc, ← List.drop_drop, List.drop_left' (by rw [Params.flat_len fun _ _ => tag_length _, rising_length]),
    ← List.drop_drop, List.drop_left' (by rw [Params.flat_len fun _ _ => pad_length v _, List.length_drop, rising_length]),
    show (padLen st.plan (v.val + 1) + 21) * (k * #t.listed + i) =
      (padLen st.plan (v.val + 1) + 21) * (rising t.listed).length * k + (padLen st.plan (v.val + 1) + 21) * i by
        rw [rising_length]; ring, ← List.drop_drop, ← List.append_nil (List.flatMap _ (rising (others t))),
    Params.chunk_drop (fun _ _ => Params.flat_len fun _ _ => pair_length v _) _ hk,
    Params.chunk_drop (fun _ _ => pair_length v _) _ hi]
  exact ⟨_, List.append_assoc ..⟩

/-! ## The test of a field -/

/-- The pads that H(pad; ·) gives under a run, as lists. -/
def pdOf (H : Calls) (st : setup.Setup) (run : Dig) (u j h : ℕ) (k : Key) : List F :=
  Model.flat (tl := padLen st.plan u - 21) (pairOf _ (H.pad run u (j : F).val (h : F).val k (padLen st.plan u + 21)))

theorem pad_is [varve.Ext] (hH : CallsAre H) (r : Std.Array U8 48#usize) : PadIs st.plan r (pdOf H st (dig r)) := by
  intro u j h κ n hn
  refine spec_mono (CallsAre.pad_is hH r u j h κ n (by have := pad_le st.plan u.val; omega)) fun e ⟨h1, h2⟩ => ?_
  have i : Is e.val _ := h2
  have := pad_ge st.plan u.val
  refine ⟨h1, i.red, ?_⟩
  rw [pdOf, val_cast (by scalar_tac), val_cast (by scalar_tac), ← hn, ← i.eq, flat_pairOf]
  rw [fvs, List.length_map]
  have : e.val.length = n.val := h1
  omega

/-- The key fits the entry at the address (j, h) of row v, and the point that it then gives. -/
def Fit (H : Calls) (π : Process) (t : Table (model st) (Dig × Finset F) (List ℕ)) (v : Rows st) (j h : F) (k : Key) : Prop :=
  tag t.coin ((env H st π).pad t.run v j h k) = (t.entry v j h).2
def gives (H : Calls) (π : Process) (t : Table (model st) (Dig × Finset F) (List ℕ)) (v : Rows st) (j h : F) (k : Key) :
    (model st).Pad v := ((env H st π).pad t.run v j h k).1 + (t.entry v j h).1

theorem gives_eq (hn : Names t hd) (v : Rows st) (j h : ℕ) (k : Key) (off e : List F)
    (hoff : (off ++ List.replicate (padLen st.plan (v.val + 1)) 0).take (padLen st.plan (v.val + 1)) =
      padList (t.entry v j h).1) (he : e = List.ofFn (n := 21) (t.entry v j h).2) :
    givesAny (pdOf H st t.run.1) (fvs hd.coin.val) (padLen st.plan (v.val + 1)) (v.val + 1) j h k off e =
      if Fit H π t v j h k then some (padList (gives H π t v j h k)) else none := by
  subst he
  have c := hn.coin.eq
  exact Eq.trans (givesAny_eq (tl := padLen st.plan (v.val + 1) - 21) (by have := pad_ge st.plan (v.val + 1); omega)
    (fvs hd.coin.val) t.coin (by rw [c, coin_length]) (fun i => by rw [c]; exact Model.getD_ofFn (n := 246) _ i)
    (pdOf H st t.run.1) (v.val + 1) j h k ((env H st π).pad t.run v j h k) (t.entry v j h) rfl off hoff)
    (if_congr Iff.rfl rfl rfl)

theorem dealer_eq (hm : Made t) (hn : Names t hd) (v : Rows st) {j : U16} {k : ℕ}
    (hk0 : hd.dealers.val.idxOf? j = some k) (κ : Key) :
    givesAny (pdOf H st t.run.1) (fvs hd.coin.val) (padLen st.plan (v.val + 1)) (v.val + 1) j.val 0 κ
      (if k < st.t.val then [] else ((leafList t v).drop
        (21 * #t.dealers + padLen st.plan (v.val + 1) * (k - st.t.val))).take (padLen st.plan (v.val + 1)))
      (((leafList t v).drop (21 * k)).take 21) =
    if Table.Passes (τ := types st) t (env H st π).pad v (pt j) {0} (fun _ => κ) then
      some (padList (Table.read (τ := types st) t (env H st π).pad v (pt j) {0} fun _ => κ)) else none := by
  obtain ⟨hk, rfl, -⟩ := List.idxOf?_eq_some_iff.1 hk0
  have hk' : k < (rising t.dealers).length := by rw [rising_length, ← count_of hn.dealers]; exact hk
  have e : ((hd.dealers.val[k].val : ℕ) : F) = (rising t.dealers)[k] := at_of hn.dealers k hk hk'
  have hj : pt hd.dealers.val[k] ∈ t.dealers := by rw [at_of hn.dealers k hk hk']; exact mem_rising.1 (List.getElem_mem _)
  rw [gives_eq (π := π) hn]
  · rw [show ((hd.dealers.val[k].val : ℕ) : F) = pt hd.dealers.val[k] from rfl, Nat.cast_zero]
    refine if_congr ?_ ?_ rfl
    · simp [Table.Passes, Table.places, hj, Fit]
    · simp [Table.read, _root_.Seed.through, gives]
  · rw [Nat.cast_zero, e]
    split_ifs with c
    · rw [List.nil_append, List.take_replicate, min_self, hm.base v k hk' c, ← pad_length v 0]
      refine (List.eq_replicate_iff.2 ⟨rfl, fun y hy => ?_⟩).symm
      rcases List.mem_append.1 hy with h | h <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h <;> rfl
    · rw [leaf_offset v k hk' (by omega)]
      exact List.take_left' (pad_length v _)
  · rw [Nat.cast_zero, e]; exact leaf_tag v k hk'

theorem helper_eq (hn : Names t hd) (v : Rows st) {j : U16} {k : ℕ}
    (hk0 : hd.missing.val.idxOf? j = some k) {x : ℕ} (hx : x ∈ nats hd.helpers.val) (κ : Key) :
    (((nats hd.helpers.val).idxOf? x).bind fun i =>
      givesAny (pdOf H st t.run.1) (fvs hd.coin.val) (padLen st.plan (v.val + 1)) (v.val + 1) j.val x κ
        (((leafList t v).drop (21 * #t.dealers + padLen st.plan (v.val + 1) * (#t.dealers - st.t.val) +
          (padLen st.plan (v.val + 1) + 21) * (k * #t.listed + i))).take (padLen st.plan (v.val + 1)))
        (((leafList t v).drop (21 * #t.dealers + padLen st.plan (v.val + 1) * (#t.dealers - st.t.val) +
          (padLen st.plan (v.val + 1) + 21) * (k * #t.listed + i) + padLen st.plan (v.val + 1))).take 21)) =
    if Fit H π t v (pt j) x κ then some (padList (gives H π t v (pt j) x κ)) else none := by
  obtain ⟨hk, rfl, -⟩ := List.idxOf?_eq_some_iff.1 hk0
  rcases hi0 : (nats hd.helpers.val).idxOf? x with _ | i
  · exact absurd hx (List.idxOf?_eq_none_iff.1 hi0)
  obtain ⟨hi, rfl, -⟩ := List.idxOf?_eq_some_iff.1 hi0
  have hi1 : i < hd.helpers.val.length := by rwa [Rust.nats_length] at hi
  have hk' : k < (rising (others t)).length := by rw [rising_length, ← count_of hn.missing]; exact hk
  have hi' : i < (rising t.listed).length := by rw [rising_length, ← count_of hn.helpers]; exact hi1
  have e1 : ((hd.missing.val[k].val : ℕ) : F) = (rising (others t))[k] := at_of hn.missing k hk hk'
  have e2 : (((nats hd.helpers.val)[i] : ℕ) : F) = (rising t.listed)[i] := by
    rw [← at_of hn.helpers i hi1 hi']; simp only [nats, List.getElem_map]; rfl
  obtain ⟨R, e⟩ := leaf_helped v k hk' i hi'
  rw [Option.bind_some]
  refine gives_eq hn v _ _ κ _ _ ?_ ?_
  · rw [e, e1, e2, List.take_left' (pad_length v _)]
    exact List.take_left' (pad_length v _)
  · rw [← List.drop_drop, e, e1, e2, List.drop_left' (pad_length v _)]
    exact List.take_left' (tag_length _)

/-- On the machine's table, what the code reads is what the machine reads. -/
theorem readAny_eq (hs : SetupOk st) (hm : Made t) (hn : Names t hd) (v : Rows st) (j : U16) (b : List U8) :
    readAny st hd (pdOf H st t.run.1) (v.val + 1) (leafList t v) j b = shows H π t hd v j b := by
  obtain ⟨sd, sm, sh⟩ := small hs (head_ok hs hm hn)
  have c1 : hd.dealers.length = #t.dealers := count_of hn.dealers
  have c2 : hd.helpers.length = #t.listed := count_of hn.helpers
  unfold readAny shows decodeField
  rw [c1, c2]
  dsimp only
  rcases hk : hd.dealers.val.idxOf? j with _ | k
  swap
  · obtain ⟨hk', e, -⟩ := List.idxOf?_eq_some_iff.1 hk
    rw [if_pos (e ▸ List.getElem_mem hk')]
    dsimp only
    by_cases c : b.length = 32
    · rw [if_pos c, if_pos c, Option.bind_some]
      exact dealer_eq hm hn v hk _
    · rw [if_neg c, if_neg c]; rfl
  have hj := List.idxOf?_eq_none_iff.1 hk
  rw [if_neg hj]
  rcases hk : hd.missing.val.idxOf? j with _ | k
  · rw [if_neg (List.idxOf?_eq_none_iff.1 hk)]; rfl
  obtain ⟨hk', e, -⟩ := List.idxOf?_eq_some_iff.1 hk
  have hjm : j ∈ hd.missing.val := e ▸ List.getElem_mem hk'
  rw [if_pos hjm]
  dsimp only
  simp only [Model.coe_map]
  have hrise := setOf_rises b 0
  generalize Refine.Seed.setOf b 0 = named at hrise ⊢
  by_cases c : b.length = 16 + 32 * (st.f.val + 1) ∧ (∀ x ∈ named, x ≤ st.n.val) ∧ named.length = st.f.val + 1
  swap
  · rw [if_neg c, if_neg fun h => c ⟨h.1, h.2.1, h.2.2.1⟩]; rfl
  rw [if_pos c]
  by_cases c' : ∀ x ∈ named, x ∈ nats hd.helpers.val
  swap
  · rw [if_neg fun h => c' h.2.2.2, Model.allSome_none]
    · rfl
    push Not at c'
    obtain ⟨x, hx, hx'⟩ := c'
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    refine List.mem_iff_getElem.2 ⟨n, by rw [List.length_mapIdx]; exact hn, ?_⟩
    rw [List.getElem_mapIdx, List.idxOf?_eq_none_iff.2 hx']; rfl
  rw [if_pos ⟨c.1, c.2.1, c.2.2, c'⟩, Option.bind_some]
  dsimp only
  have n128 := hs.2.1
  have nd := nodup_cast hrise fun x hx => by have := c.2.1 x hx; omega
  set xs := named.map (Nat.cast : ℕ → F) with hxs
  set ks : F → Key := fun h => keyAt b (16 + 32 * xs.idxOf h) with hks
  have hlist : (named.mapIdx fun c x => ((nats hd.helpers.val).idxOf? x).bind fun i =>
      givesAny (pdOf H st t.run.1) (fvs hd.coin.val) (padLen st.plan (v.val + 1)) (v.val + 1) j.val x (keyAt b (16 + 32 * c))
        (((leafList t v).drop (21 * #t.dealers + padLen st.plan (v.val + 1) * (#t.dealers - st.t.val) +
          (padLen st.plan (v.val + 1) + 21) * (k * #t.listed + i))).take (padLen st.plan (v.val + 1)))
        (((leafList t v).drop (21 * #t.dealers + padLen st.plan (v.val + 1) * (#t.dealers - st.t.val) +
          (padLen st.plan (v.val + 1) + 21) * (k * #t.listed + i) + padLen st.plan (v.val + 1))).take 21)) =
      xs.map fun x => if Fit H π t v (pt j) x (ks x) then some (padList (gives H π t v (pt j) x (ks x))) else none := by
    apply List.ext_getElem
    · rw [List.length_mapIdx, List.length_map, hxs, List.length_map]
    intro n h1 h2
    rw [List.length_map] at h2
    have h3 : n < named.length := by rwa [List.length_mapIdx] at h1
    have e1 : xs[n] = (named[n] : F) := List.getElem_map _
    have e2 : ks xs[n] = keyAt b (16 + 32 * n) := by simp only [hks, nd.idxOf_getElem n h2]
    rw [List.getElem_mapIdx, List.getElem_map, e2, e1]
    exact helper_eq hn v hk (c' _ (List.getElem_mem h3)) _
  rw [hlist]
  have hP : Table.Passes (τ := types st) t (env H st π).pad v (pt j) xs.toFinset ks ↔
      ∀ x ∈ xs, Fit H π t v (pt j) x (ks x) := by
    have hd' : pt j ∉ t.dealers := by rw [← pts_of hn.dealers, pt_mem sd (sm j hjm)]; exact hj
    simp only [Table.Passes, Table.places, if_neg hd', List.mem_toFinset]
    refine ⟨fun h => h.2.2, fun h => ⟨fun x hx => ?_, ?_, h⟩⟩
    · rw [← pts_of hn.helpers]
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (c' y hy)
      exact List.mem_toFinset.2 (List.mem_map_of_mem (f := pt) hz)
    · rw [List.toFinset_card_of_nodup nd, hxs, List.length_map, c.2.2]; rfl
  by_cases p : ∀ x ∈ xs, Fit H π t v (pt j) x (ks x)
  · have e : (xs.map fun x => if Fit H π t v (pt j) x (ks x) then some (padList (gives H π t v (pt j) x (ks x))) else none) =
        (xs.map fun x => padList (gives H π t v (pt j) x (ks x))).map some :=
      (List.map_congr_left fun x hx => if_pos (p x hx)).trans (List.map_map ..).symm
    rw [if_pos (hP.2 p), e, Model.allSome_map, Option.map_some]
    exact congrArg some (combo_eq (tl := padLen st.plan (v.val + 1) - 21)
      (by have := pad_ge st.plan (v.val + 1); omega) xs nd _ _ rfl)
  · rw [if_neg fun h => p (hP.1 h), Model.allSome_none]
    · rfl
    push Not at p
    obtain ⟨x, hx, hx'⟩ := p
    exact List.mem_map.2 ⟨x, hx, if_neg hx'⟩

theorem shows_some {v : Rows st} {j : U16} {b : List U8} {y : List F} (h : shows H π t hd v j b = some y) :
    (j ∈ hd.dealers.val ∨ j ∈ hd.missing.val) ∧ ∃ J, decodeField st hd j b = some J ∧
      y = padList (Table.read (τ := types st) t (env H st π).pad v (pt j) J.1 J.2) := by
  unfold shows at h
  obtain ⟨J, hJ, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨?_, J, hJ, ?_⟩
  · by_contra c
    push Not at c
    rw [decodeField, if_neg c.1, if_neg c.2] at hJ
    cases hJ
  · split_ifs at h
    exact (Option.some.inj h).symm

/-! ## The calls on a row -/

section Calls
variable [varve.Ext] (hH : CallsAre H) (hs : SetupOk st) (hm : Made t) (hn : Names t hd) {v : Rows st} {rw : table.Row}
  (hu : rw.u.val = v.val + 1) (hv : Is rw.values.val (leafList t v))
include hs hn hu hv

omit [varve.Ext] in
theorem row_ok : RowOk st hd rw := by
  have := row_lt hs.2.2.2.2 v
  refine ⟨by omega, by omega, hv.red, ?_⟩
  show rw.values.val.length = 21 * hd.dealers.val.length + _ * (hd.dealers.val.length - _) +
    _ * hd.missing.val.length * hd.helpers.val.length
  rw [hv.len, leaf_length, hu, count_of hn.dealers, count_of hn.missing, count_of hn.helpers]

include hH hm

theorem point_at (j : U16) (b : Slice U8) : table.Row.point rw st hd j b ⦃ r => (∀ y ∈ r, Reduced y.val) ∧
    r.map (fun y => fvs y.val) = shows H π t hd v j b.val ⦄ :=
  spec_mono (point_spec (fine hs (head_ok hs hm hn) (row_ok hs hn hu hv) (pad_is hH hd.run)) hs.2.1
      (by have := hs.2.1; have := hs.2.2.1; omega) j b)
    fun _ h => ⟨fun y hy => (h.1 y hy).1, by rw [h.2, hn.run, hu, hv.eq]; exact readAny_eq hs hm hn v j b.val⟩

omit hH hm hn hu hv in
theorem bound {x : table.Table} (hD : DigestsAre H.toDigests) (hh : HeadOk st x.head) (hx : TableIs H t x) (h : rw ∈ x.rows.val) :
    OfHead st x.head rw := by
  obtain ⟨d, e, hd⟩ := Refine.Seed.Proof.Parse.head_id_of hD hs hh
  exact ⟨dig_inj (congrArg (·.1) hx.1), e.trans (congrArg ok (dig_inj (hd.trans (hx.2.1.2 rw h).symm)))⟩

theorem check_at (hb : OfHead st hd rw) (view : U64) (j : U16) (b : Slice U8) : table.Row.check rw st hd view j b ⦃ o =>
    (∀ y ∈ o, Reduced y.val) ∧ o.map (fun y => fvs y.val) =
      if rowOfView st.plan view.val = some rw.u.val then shows H π t hd v j b.val else none ⦄ := by
  unfold table.Row.check
  apply spec_bind (serves_spec rw st view hs.2.2.2.2 hb)
  rintro sv hsv
  split
  · rename_i c
    rw [if_pos (hsv.1 c)]
    exact point_at hH hs hm hn hu hv j b
  · rename_i c
    exact ret ⟨by simp, by rw [if_neg fun d => c (hsv.2 d)]; rfl⟩

theorem open_at (hb : OfHead st hd rw) (view : U64) (voters : Slice U16) (fields : Slice (alloc.vec.Vec U8)) :
    table.Row.open rw st hd view voters fields ⦃ o => (∀ y ∈ o, Reduced y.val) ∧ o.map (fun y => fvs y.val) =
      if rowOfView st.plan view.val = some rw.u.val ∧ voters.length = st.t.val ∧ fields.length = st.t.val ∧
          voters.val.Pairwise (·.val < ·.val) ∧
          ∀ k < voters.length, (shows H π t hd v voters.val[k]! fields.val[k]!.val).isSome then
        let dec (j : F) := (decodeField st hd voters.val[voters.val.findIdx (pt · = j)]!
          fields.val[voters.val.findIdx (pt · = j)]!.val).getD (∅, 0)
        some (padList (Table.opened (τ := types st) t (env H st π).pad v (pts voters.val) (fun j => (dec j).1)
          fun j => (dec j).2))
      else none ⦄ := by
  unfold table.Row.open
  apply spec_bind (serves_spec rw st view hs.2.2.2.2 hb)
  rintro sv hsv
  split
  swap
  · rename_i c
    exact ret ⟨by simp, by rw [if_neg fun d => c (hsv.2 d.1)]; rfl⟩
  rename_i c0
  dsimp only
  split
  · rename_i c
    rw [if_neg fun h => by have := h.2.1; scalar_tac]; simp
  split
  · rename_i c
    rw [if_neg fun h => by have := h.2.2.1; scalar_tac]; simp
  have lv : voters.val.length = st.t.val := by scalar_tac
  have lf : fields.val.length = st.t.val := by scalar_tac
  have fk : ∀ k < voters.val.length, (fields.val.map (·.val))[k]! = fields.val[k]!.val := fun k hk => by
    rw [getElem!_pos _ k (by rw [List.length_map]; omega), getElem!_pos fields.val k (by omega), List.getElem_map]
  apply spec_bind (check_all_at rw st hd voters fields (lf.trans lv.symm) _ (point_at (π := π) hH hs hm hn hu hv))
  intro o ho'
  cases o with
  | none =>
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    rw [if_neg fun h => ho' ⟨h.2.2.2.1, fun k hk => by rw [fk k hk]; exact h.2.2.2.2 k hk⟩]; simp
  | some rows =>
    obtain ⟨h1, h2, h3⟩ := ho'
    simp only [Rust.branch_some, bind_tc_ok]
    apply spec_bind (pad_len_val st.plan hs.2.2.2.2 rw.u)
    intro m hm'
    rw [hu] at hm'
    have ge := pad_ge st.plan (v.val + 1)
    obtain ⟨sd, sm, -⟩ := small hs (head_ok hs hm hn)
    have hr : Reduced voters.val := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have := (shows_some (h3 k (by omega)).2).1
      rw [getElem!_pos voters.val k hk] at this
      exact this.elim (sd _) (sm _)
    have nd : (fvs voters.val).Nodup := List.Nodup.map_on
      (fun x hx y hy e => UScalar.eq_of_val_eq (Model.cast_inj (hr x hx) (hr y hy) e))
      (h2.imp fun h e => by rw [e] at h; exact lt_irrefl _ h)
    have dr : (alloc.vec.Vec.deref rows).val = rows.val := by simp [alloc.vec.Vec.deref]
    have tn : st.t.val ≤ 128 := by have := hs.2.1; have := hs.2.2.2.1; omega
    apply spec_bind (through_at voters (alloc.vec.Vec.deref rows) m 0#u16 hr (by show voters.val.length ≤ _; omega)
      (by show (alloc.vec.Vec.deref rows).val.length = voters.val.length; rw [dr, h1]) ?_ _ rfl)
    · rintro r ⟨hr1, hr2⟩
      simp only [spec_ok]
      refine ⟨fun y hy => by cases hy; exact hr1, ?_⟩
      rw [if_pos ⟨hsv.1 c0, lv, lf, h2, fun k hk => by rw [← fk k hk, (h3 k (h1 ▸ hk)).2]; rfl⟩, Option.map_some, hr2]
      refine congrArg some (combo_eq (tl := padLen st.plan (v.val + 1) - 21) (by omega) _ nd _ _ ?_)
      rw [dr]
      apply List.ext_getElem
      · rw [List.length_map, List.length_map, fvs, List.length_map, h1]
      intro k k1 k2
      rw [List.length_map] at k1
      have kv : k < voters.val.length := by omega
      obtain ⟨-, J, hJ, hy⟩ := shows_some (h3 k k1).2
      rw [fk k kv] at hJ
      have ex : (fvs voters.val)[k]'(by rw [fvs, List.length_map]; exact kv) = pt voters.val[k] := List.getElem_map _
      have fi : voters.val.findIdx (fun x => decide (pt x = pt voters.val[k])) = k := by
        refine (List.findIdx_eq kv).2 ⟨decide_eq_true rfl, fun i hi => decide_eq_false fun e => ?_⟩
        have := List.pairwise_iff_getElem.1 h2 i k (by omega) kv hi
        have := Model.cast_inj (hr _ (List.getElem_mem _)) (hr _ (List.getElem_mem _)) e
        omega
      rw [List.getElem_map, List.getElem_map, ex, hy, getElem!_pos voters.val k kv]
      simp only [fi, hJ, Option.getD_some]
      rfl
    · intro y hy
      rw [dr] at hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨-, J, -, e⟩ := shows_some (h3 k hk).2
      have := (congrArg List.length e).trans (pad_length v _)
      rw [fvs, List.length_map] at this
      refine ⟨?_, (h3 k hk).1⟩
      show _ ≤ rows.val[k].val.length
      omega

end Calls

end TableRead

open TableRead in
theorem table_reads [varve.Ext] : TableReads := by
  intro H st π m t x hH hs hr ht hx
  have hm := made hr t ht
  have hn := names_of hx
  refine ⟨head_ok hs hm hn, fun v => ?_⟩
  obtain ⟨lt, e⟩ := Params.rows_at v
  have a := congrArg (·[v.val]?) hx.2.2.1
  simp only [List.getElem?_map, List.getElem?_eq_getElem lt, e, Option.map_some] at a
  obtain ⟨rw, h1, h2⟩ := Option.map_eq_some_iff.1 a
  obtain ⟨hu, hv⟩ := Prod.mk.inj h2
  have hb := bound hs (CallsAre.digests_is hH) (head_ok hs hm hn) hx (List.mem_of_getElem? h1)
  exact ⟨rw, h1, row_ok hs hn hu hv, check_at hH hs hm hn hu hv hb, open_at hH hs hm hn hu hv hb⟩

end Refine.Seed.Session.Proof
