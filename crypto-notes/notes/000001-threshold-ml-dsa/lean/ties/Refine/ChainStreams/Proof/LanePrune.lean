import Refine.ChainStreams.Proof.LaneFill
/-! # A lane drops and opens streams -/
namespace Refine.ChainStreams
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Spec
open alloc.collections.btree.map
variable {B : ℕ}

theorem withMark_rises {stale : List (Name × ℕ × ℕ × ℕ)} (h : Rises stale) (x) : Rises (Lane.addMark stale x) := by
  unfold Lane.addMark; dsimp only; split
  exacts [h.put _ _, h]
theorem withMark_length {stale : List (Name × ℕ × ℕ × ℕ)} (h : Rises stale) (x) :
    (Lane.addMark stale x).length ≤ stale.length + 1 := by
  unfold Lane.addMark; dsimp only; split
  exacts [length_put_le h _ _, Nat.le_succ _]

theorem stale_size (w : Words64) (m : BTreeMap RName (Usize × U32 × U64) Global) (h : m.items.length < 2 ^ 63) :
    (⟨BitVec.ofNat _ m.items.length⟩ : Usize).val = m.items.length := Rust.usize_mk_val _ (by have := big w; omega)

theorem lane_mark (w : Words64) (l : streams.Lane) (n : RName) (f : Usize) (first : U64) (s : Stream) (hf : f.val = s.flying)
    (hs : first.val = s.sent.1) (h' : Rises (toLane l).stale) (hz : (toLane l).stale.length < 2 ^ 63) :
    streams.Lane.mark l n f first ⦃ r => toLane r = { toLane l with stale := Lane.addMark (toLane l).stale (toName n, s) } ⦄ := by
  unfold streams.Lane.mark
  obtain ⟨⟨a, b, g⟩, e1, h1⟩ := get_or_eq (g := toMark) (m := l.stale) reads_name h' (BuiltinCopy (Usize × U32 × U64)) n
    (0#usize, 0#u32, first)
  obtain ⟨old, m', e3, h3⟩ := insert_eq (g := toMark) (m := l.stale) core.core.clone.CloneGlobal reads_name h' n
    (core.num.Usize.saturating_add a f, core.num.U32.saturating_add b 1#u32, g)
  have hc := contains_eq (g := toMark) (m := l.stale) core.core.clone.CloneGlobal nameOrd reads_name h' n
  have h1' : (look (toLane l).stale (toName n)).getD (0, 0, s.sent.1) = (a.val, b.val, g.val) := by rw [← hs]; exact h1.symm
  have size : (⟨BitVec.ofNat _ l.stale.items.length⟩ : Usize).val = (toLane l).stale.length := by
    rw [toLane_stale, length_read] at hz ⊢
    exact stale_size w _ hz
  have marks : streams.MARKS.val = 1024 := by simp [streams.MARKS]
  have yes (c : (toLane l).stale.length < 1024 ∨ (look (toLane l).stale (toName n)).isSome) :
      toLane { l with stale := m' } = { toLane l with stale := Lane.addMark (toLane l).stale (toName n, s) } := by
    simp only [Lane.addMark, h1', if_pos c]
    simp only [toLane, h3]
    simp only [toMark, usize_sat_add w, u32_sat_add, hf]
    rfl
  simp only [e1, e3, bind_tc_ok, uncurry_apply_pair, lift, BTreeMap.len, hc, ← toLane_stale]
  split
  · rename_i c
    exact (spec_ok _).2 (yes (.inl (by rw [← size, ← marks]; exact c)))
  rename_i c
  have c : ¬ (toLane l).stale.length < 1024 := by rw [← size, ← marks]; exact c
  split
  · rename_i d
    exact (spec_ok _).2 (yes (.inr d))
  · rename_i d
    simp only [spec_ok, Lane.addMark, if_neg (not_or.2 ⟨c, d⟩)]

theorem lane_drop_one (w : Words64) (l : streams.Lane) (n : RName) (s : Stream) (h : Rises (toLane l).streams)
    (h' : Rises (toLane l).stale) (hz : (toLane l).stale.length < 2 ^ 63) (hs : look (toLane l).streams (toName n) = some s) :
    streams.Lane.drop_one l n ⦃ r => r.1 = s.upTo.isSome ∧ toLane r.2 = { toLane l with
      streams := erase (toLane l).streams (toName n)
      stale := if s.upTo.isSome then Lane.addMark (toLane l).stale (toName n, s) else (toLane l).stale } ⦄ := by
  unfold streams.Lane.drop_one
  obtain ⟨m, e, hm⟩ := remove_eq core.core.clone.CloneGlobal nameOrd reads_name h n
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  have look_eq : look (toLane l).streams (toName n) = (found toName l.streams n).map toStream := look_read n
  rw [hs] at look_eq
  cases hf : found toName l.streams n with
  | none => simp [hf] at look_eq
  | some t =>
    obtain rfl : s = toStream t := by simpa [hf] using look_eq
    cases ho : t.open with
    | none => simp [ho, core.option.Option.is_none, toStream, toLane, hm]
    | some v =>
      obtain ⟨s1, s2, es⟩ : ∃ a b, t.sent = (a, b) := ⟨_, _, rfl⟩
      obtain ⟨f, e2, h2⟩ := spec_imp_exists (stream_flying t)
      obtain ⟨y, e3, h3⟩ := spec_imp_exists (lane_mark w { l with streams := m } n f s1 (toStream t) h2
        (by simp [toStream, es]) h' hz)
      have up : (toStream t).upTo.isSome = true := by simp [toStream, ho]
      simp only [ho, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, es, e2, e3, bind_tc_ok,
        uncurry_apply_pair, up, if_true, spec_ok, true_and, h3]
      simp only [toLane, hm]

def Few (i : ℕ) (stale : List (Name × ℕ × ℕ × ℕ)) : Prop := Rises stale ∧ stale.length ≤ 2 ^ 60 + i

theorem cut_at {α : Type} (S : List α) {i : ℕ} (hi : i < S.length) : ∃ A y C, S.take i = A ∧ S.take (i + 1) = A ++ [y] ∧
    S.drop i = y :: C ∧ S.drop (i + 1) = C ∧ S[i] = y ∧ A.length = i ∧ S = A ++ y :: C :=
  ⟨_, _, _, rfl, List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons hi, rfl, rfl, by simp; omega,
    by rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]⟩

theorem lane_prune {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} (hP : Lawful c o) (w : Words64)
    (l : streams.Lane) (now : U64) (h : (toLane l).Good B now.val) (hn : l.streams.items.length < 2 ^ 62)
    (hz : (toLane l).stale.length ≤ 2 ^ 60) (p : P)
    (wanted : BTreeMap (P × RName) (U64 × Usize) Global) (hw : Rises (toWanted wanted)) :
    streams.Lane.prune c o l now p wanted ⦃ r =>
      toLane r.2 = ((toLane l).prune now.val fun n => (look (toWanted wanted) (toLex (p, n))).isSome).1 ∧
      Says r.1 ((toLane l).prune now.val fun n => (look (toWanted wanted) (toLex (p, n))).isSome).2 ⦄ := by
  have hbig := big w
  unfold streams.Lane.prune
  obtain ⟨names, e, hnames⟩ := spec_imp_exists (keys_spec (BuiltinClone RName) (fun _ => rfl) l.streams (by omega))
  simp only [e, bind_tc_ok]
  set want : Name → Bool := fun n => (look (toWanted wanted) (toLex (p, n))).isSome with hwant
  set S := (toLane l).streams with hS
  have hlen : names.val.length = S.length := by rw [hnames, hS, toLane_streams, length_read, List.length_map]
  have hname (i : ℕ) (hi : i < names.val.length) : toName names.val[i] = (S[i]'(by omega)).1 := by
    simp only [hnames, hS, toLane_streams, read, List.getElem_map]
  let gone : Name × Stream → Bool := fun x => !want x.1 && x.2.upTo.isSome
  unfold streams.Lane.prune_loop
  refine Rust.index_loop _ (fun i (x : streams.Lane × alloc.vec.Vec streams.Message) =>
    toLane x.1 = { toLane l with
      streams := (S.take i).filter (want ·.1) ++ S.drop i, stale := ((S.take i).filter gone).foldl Lane.addMark (toLane l).stale
      came := if (S.take i).filter gone = [] then (toLane l).came else now.val } ∧
    Few i (toLane x.1).stale ∧ Says x.2 (((S.take i).filter gone).map (withdrawal ·.1))) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨by simp [hS], ⟨h.stale.1, hz⟩, Says.nil⟩
  · rintro i it it' ⟨x, out⟩ hi e ⟨h1, ⟨h2, hz'⟩, h3⟩
    dsimp only at h1 h2 h3 hz'
    have hi : i.val < names.val.length := by simpa using hi
    have hi' : i.val < S.length := by omega
    obtain ⟨A, y, C, c1, c2, c3, c4, c5, c6, c7⟩ := cut_at S hi'
    have hk0 := hname _ hi
    rw [c5] at hk0
    simp only [c2, c4]
    rw [c1] at h3
    rw [c1, c3] at h1
    have hout : out.val.length ≤ i.val := by
      rw [h3.length, List.length_map, ← c6]
      exact List.length_filter_le ..
    simp only [streams.Lane.prune_loop.body, e, bind_tc_ok, uncurry_apply_pair, hP.clone]
    step as ⟨n, hn'⟩
    have hk : toName n = y.1 := by rw [hn']; exact hk0
    have hc := contains_eq core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd o nameOrd) hP.byName hw (p, n)
    have hc' : (look (read byName (fun x : U64 × Usize => (x.1.val, x.2.val)) wanted) (byName (p, n))).isSome = want y.1 := by
      rw [← hk]; rfl
    simp only [hc, hc', bind_tc_ok]
    cases hq : want y.1 with
    | true =>
      simp only [if_true, spec_ok]
      refine ⟨_, rfl, ?_, ⟨h2, Nat.le_succ_of_le hz'⟩, ?_⟩
      · have skip : (A ++ [y]).filter gone = A.filter gone := by simp [gone, hq, List.filter_append]
        simp only [skip]
        rw [h1]; simp [hq, List.filter_append]
      · simpa [gone, hq, List.filter_append] using h3
    | false =>
      simp only [Bool.false_eq_true, if_false]
      step as ⟨n1, hn1⟩
      obtain rfl : n1 = n := by rw [hn1, hn']
      have hx : (toLane x).streams = A.filter (want ·.1) ++ (toName n1, y.2) :: C := by rw [h1, hk]
      have hr : Rises (toLane x).streams := by
        rw [h1]
        refine List.Pairwise.sublist ?_ h.streams.1
        rw [← hS, c7]
        exact List.filter_sublist.append (List.Sublist.refl _)
      have hl : look (toLane x).streams (toName n1) = some y.2 := by rw [hx]; exact look_mid (hx ▸ hr)
      obtain ⟨⟨b, x'⟩, e1, h4, h5⟩ := spec_imp_exists (lane_drop_one w x n1 _ hr h2 (by rw [hnames, List.length_map] at hi; omega) hl)
      dsimp only at h4 h5
      have he : erase (toLane x).streams (toName n1) = A.filter (want ·.1) ++ C := by
        rw [hx]; exact erase_mid (hx ▸ hr)
      simp only [e1, bind_tc_ok, uncurry_apply_pair]
      have st : (toLane x).stale = (A.filter gone).foldl Lane.addMark (toLane l).stale := by rw [h1]
      cases hu : y.2.upTo.isSome with
      | true =>
        rw [hu] at h4 h5
        simp only [h4, if_true]
        step as ⟨n2, hn2⟩
        obtain rfl : n2 = n1 := by rw [hn2, hn']
        step as ⟨out', ho⟩
        refine ⟨_, rfl, ?_, ?_, ?_⟩
        · have : toLane { x' with came := now } = { toLane x' with came := now.val } := rfl
          rw [this, h5, he, st, h1, hk]; simp [gone, hq, hu, List.filter_append]
        · show Few _ (toLane x').stale
          rw [h5]; exact ⟨withMark_rises h2 _, (withMark_length h2 _).trans (Nat.succ_le_succ hz')⟩
        · unfold Says at h3 ⊢
          simp [ho, h3, gone, hq, hu, List.filter_append, toMessage, withdrawal, hk, toAsked]
      | false =>
        rw [hu] at h4 h5
        simp only [h4, Bool.false_eq_true, if_false, spec_ok]
        refine ⟨_, rfl, ?_, ?_, ?_⟩
        · have skip : (A ++ [y]).filter gone = A.filter gone := by simp [gone, hu, List.filter_append]
          simp only [skip]
          rw [h5, he, st, h1]; simp [hq, List.filter_append]
        · rw [h5]; exact ⟨h2, Nat.le_succ_of_le hz'⟩
        · simpa [gone, hq, hu, List.filter_append] using h3
  · rintro it it' ⟨x, out⟩ e ⟨h1, h2, h3⟩
    simp only [streams.Lane.prune_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have : (alloc.vec.Vec.len names).val = S.length := by simpa using hlen
    rw [this, List.take_length] at h1 h3
    rw [List.drop_length, List.append_nil] at h1
    exact ⟨_, rfl, h1, h3⟩

theorem lane_want (l : streams.Lane) (h : Rises (toLane l).streams) (n : RName) (order : U64) (most : Usize) :
    streams.Lane.want l n order most ⦃ r => toLane r = (toLane l).want (toName n) order.val most.val ⦄ := by
  unfold streams.Lane.want
  obtain ⟨m, e, hm⟩ := remove_eq core.core.clone.CloneGlobal nameOrd reads_name h n
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  have look_eq : look (toLane l).streams (toName n) = (found toName l.streams n).map toStream := look_read n
  have hr : Rises (read toName toStream m) := hm ▸ h.erase _
  have fin (s : streams.Stream) (hs : toStream s = (look (toLane l).streams (toName n)).getD {}) :
      (do let (_, bm1) ← BTreeMap.insert core.core.clone.CloneGlobal nameOrd m n { s with order, most }
          ok ({ l with streams := bm1 } : streams.Lane)) ⦃ r => toLane r = (toLane l).want (toName n) order.val most.val ⦄ := by
    obtain ⟨old, m', e', h'⟩ := insert_eq core.core.clone.CloneGlobal reads_name hr n { s with order, most }
    simp only [e', bind_tc_ok, uncurry_apply_pair, spec_ok, Lane.want, ← hs]
    simp only [toLane, h', hm, put_erase]
    rfl
  cases hf : found toName l.streams n with
  | none =>
    obtain ⟨s, e', hs⟩ := spec_imp_exists stream_new
    simp only [e', bind_tc_ok]
    exact fin s (by simp [look_eq, hf, hs])
  | some s =>
    simp only [bind_tc_ok]
    exact fin s (by simp [look_eq, hf])

end Refine.ChainStreams
