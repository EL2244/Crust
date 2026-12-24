import Refine.FrazilRobust.Proof.List.Base
/-! # Pads, padded terms and elements in the clear -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

theorem read_part (t : Tape) {a n m : ℕ} (h : a + n ≤ m) : ((read t 0 m).drop a).take n = read t a n :=
  List.ext_getElem (by simp [Mldsa.read]; omega) fun i _ _ => by simp [Mldsa.read]
theorem elementsIn_read (t : Tape) (c : ℕ) : elementsIn (read t 0 (32 * c)) = (List.range c).map fun i => kOf (read t (32 * i) 32) := by
  rw [elementsIn, show (read t 0 (32 * c)).length / 32 = c by simp [Mldsa.read]]
  exact List.map_congr_left fun i hi => by rw [read_part t (by have := List.mem_range.1 hi; omega)]
theorem foldlM_drop {α β : Type} {f : β → α → Option β} {l : List α} {k : ℕ} (hk : k < l.length) {x y}
    (e : (l.drop k).foldlM f x = some y) : ∃ z, f x l[k] = some z ∧ (l.drop (k + 1)).foldlM f z = some y := by
  rw [List.drop_eq_getElem_cons hk, List.foldlM_cons] at e
  exact Option.bind_eq_some_iff.1 e
theorem nats_get {l : List Usize} {m : List ℕ} (e : nats l = m) {k : ℕ} (h : k < l.length) : m[k]'(by simpa [← e] using h) = l[k].val := by
  subst e; simp [nats]

variable [X : Ext]
theorem pad_k_spec (st : mldsa.keccak.Stream) (t : Tape) (terms : Slice seed_engine.k.K) (h : Gives st t 0) :
    list.pad_k st terms ⦃ _ r => r.val.length = terms.val.length ∧
      elsK r.val = .zipWith (· + ·) (elsK terms.val) (elementsIn (read t 0 (32 * terms.val.length))) ⦄ := by
  refine spec_mono (Frazil.Proof.Lists.pad_k_spec st t terms h) fun ⟨_, r⟩ ⟨h1, h2⟩ => ⟨h1, ?_⟩
  rw [elementsIn_read]
  refine List.ext_getElem (by simp [elsK, h1]) fun n a _ => ?_
  have a : n < r.val.length := by simpa [elsK] using a
  have := h2 n (h1 ▸ a)
  rw [getElem!_pos r.val n a, getElem!_pos terms.val n (h1 ▸ a)] at this
  simpa [elsK] using this

/-- The stream of pads with other signer number k. -/
theorem stream_spec (W : Words64) {h : Holder} (hh : FitHolder h) {o : Opened} (hS : Signing h.share.group.profile h.keys.me.val o.tale.signers)
    {others : alloc.vec.Vec Usize} (ho : nats others.val = o.others h) {d : Digest} (hd : bytes d.val = o.tale.d) (kind : U8) (i k : Usize)
    (hk : k.val < others.val.length) {β : Type} {f : mldsa.keccak.Stream → Result β} {Q : β → Prop}
    (hf : ∀ s, Gives s (o.pads h kind.val i.val others.val[k.val].val) 0 → f s ⦃ Q ⦄) : (do
      let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 32#usize)) h.layer.val others.val[k.val]
      let s ← story.pads a h.share.group.kid (d, kind, i) h.keys.me others.val[k.val]
      f s) ⦃ Q ⦄ := by
  have m : others.val[k.val].val ∈ o.others h := ho ▸ List.mem_map_of_mem (List.getElem_mem hk)
  obtain ⟨q, e⟩ := layer_at hh (hS.lt (List.mem_of_mem_erase m))
  rw [index_eq _ _ q, bind_tc_ok]
  refine spec_bind ((tags_holds W d _ i _ _ 0#usize kind).2.1 _) fun s hs => hf s ?_
  rwa [e, hd] at hs

theorem pad_spec (W : Words64) {h : Holder} (hh : FitHolder h) (l : list.List) (hS : Signing h.share.group.profile h.keys.me.val l.story.signers.val)
    (kind : U8) (i : Usize) (terms : Slice seed_engine.k.K) (hk : ¬ OverP kind.val) : list.List.pad l h (kind, i) terms ⦃ r =>
      r.val.length = terms.val.length ∧ (raw l).padded h kind.val i.val ⟨elsK terms.val, []⟩ = some ⟨elsK r.val, []⟩ ⦄ := by
  unfold list.List.pad
  simp only [uncurry_apply_pair, me_eq, bind_tc_ok]
  refine others_spec _ _ hh.terms.2.2.2.1 (k := fun _ => _) fun _ others _ ho => spec_bind (d_spec W _) fun d hd => ?_
  change nats others.val = (raw l).others h at ho
  unfold list.List.pad_loop Opened.padded
  rw [← ho]
  generalize hf : (fun (x : Both) l_1 => _) = f
  refine index_loop _ (fun k (r : Slice seed_engine.k.K) => r.val.length = terms.val.length ∧
    ((nats others.val).take k).foldlM f ⟨elsK terms.val, []⟩ = some ⟨elsK r.val, []⟩) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' r hk' e ⟨h1, h2⟩
    have hk' : k.val < others.val.length := by simpa using hk'
    simp only [list.List.pad_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, index_eq _ k hk',
      me_eq, group_eq]
    refine stream_spec W hh (o := raw l) hS ho hd kind i k hk' fun s hs => spec_bind (pad_k_spec s _ r hs) fun ⟨_, y⟩ ⟨l1, l2⟩ =>
      (spec_ok _).2 ⟨_, rfl, l1.trans h1, ?_⟩
    rw [Frazil.Proof.Lists.nats_take_succ hk', List.foldlM_append, h2, ← hf]
    simp only [OverP, not_or] at hk
    rw [l2]; simp [drawnAs, hk.1, hk.2, elsK]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [list.List.pad_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, by rwa [List.take_of_length_le (by simp)] at h2⟩

/-- The stream gives these pads next. -/
def Yields (kind : U8) (t : Tape) : ℕ → List Six → Prop
  | _, [] => True
  | j, y :: l => ∃ j', (∀ st, Gives st t j → list.next_p st kind ⦃ r st' => IsSix r y ∧ Gives st' t j' ⦄) ∧ Yields kind t j' l
theorem yields_six {kind : U8} (hk : kind.val = 2) (t : Tape) (c : ℕ) {j y} (e : manySix t c j = some y) : Yields kind t j y ∧ y.length = c := by
  induction c generalizing j y with
  | zero => obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨trivial, rfl⟩
  | succ c ih =>
    obtain ⟨⟨l, j'⟩, e, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨n, m1, m2⟩ := Frazil.Proof.Lists.many_split (n := 6 * c) (m := 6) (by rwa [← Nat.mul_succ])
    refine ⟨?_, by simp⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨n, fun st g => ?_, ?_⟩
    · unfold list.next_p
      rw [if_neg (by simp [story.MASK, hk])]
      simpa [Frazil.Proof.Lists.sixFrom_take] using Large.drawSix st g m1
    · refine (ih (j := n) ?_).1
      rw [manySix, m2]
      simp [Function.comp_def, Nat.mul_succ, Nat.add_comm]
theorem yields_one {kind : U8} (hk : kind.val = 4) (t : Tape) (c : ℕ) {j y} (e : manyBelowP t c j = some y) :
    Yields kind t j (y.1.map fun v => inSix v) ∧ y.1.length = c := by
  induction c generalizing j y with
  | zero => cases e; exact ⟨trivial, rfl⟩
  | succ c ih =>
    obtain ⟨x, n, l', e1, m1, m2⟩ := Large.manyWide_cons (l := y.1) (j := y.2) e
    rw [e1]
    refine ⟨⟨n, fun st g => ?_, (ih m2).1⟩, by simpa using (ih m2).2⟩
    unfold list.next_p
    rw [if_pos (by simp [story.MASK, UScalar.eq_equiv, hk])]
    refine spec_bind (Large.drawP_spec st g m1) fun ⟨r, st'⟩ ⟨a, b⟩ => spec_bind (Large.embedSix_spec r (a ▸ (Large.belowP_far m1).1)) fun s hs =>
      (spec_ok _).2 ⟨?_, b⟩
    rwa [resP, a] at hs
theorem yields_of {kind : U8} (hk : OverP kind.val) {t c y} (e : drawnAs t kind.val c = some y) : Yields kind t 0 y.p ∧ y.p.length = c ∧ y.k = [] := by
  unfold drawnAs at e
  rcases hk with hk | hk
  · rw [if_pos hk] at e
    obtain ⟨z, u, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨(yields_six hk t c u).1, (yields_six hk t c u).2, rfl⟩
  · rw [if_neg (by omega), if_pos hk] at e
    obtain ⟨z, u, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨(yields_one hk t c u).1, by simpa using (yields_one hk t c u).2, rfl⟩

theorem pad_six_spec (st : mldsa.keccak.Stream) (kind : U8) (add : Bool) (terms : Slice seed_engine.large.Six) {t y} (h : Gives st t 0)
    (hy : Yields kind t 0 y) (hl : y.length = terms.val.length) (hr : RedSix terms.val) : list.pad_six st kind add terms ⦃ _ r =>
      r.val.length = terms.val.length ∧ RedSix r.val ∧ elsSix r.val = .zipWith (fun a b => if add then a + b else a - b) (elsSix terms.val) y ⦄ := by
  unfold list.pad_six list.pad_six_loop
  refine index_loop _ (fun k (x : mldsa.keccak.Stream × Slice seed_engine.large.Six) => (∃ j, Gives x.1 t j ∧ Yields kind t j (y.drop k)) ∧
    x.2.val.length = terms.val.length ∧ RedSix x.2.val ∧ ∀ n (a : n < x.2.val.length) (b : n < terms.val.length) (c : n < y.length), elSix x.2.val[n] =
      if n < k then (if add then elSix terms.val[n] + y[n] else elSix terms.val[n] - y[n]) else elSix terms.val[n]) _ _ _ _ (by simp)
    ⟨⟨0, h, hy⟩, rfl, hr, by simp⟩ ?_ ?_
  · rintro k it it' ⟨s, v⟩ hk e ⟨⟨j, g, ys⟩, h2, h3, h4⟩
    have hk : k.val < terms.val.length := by simpa using hk
    dsimp only at g h2 h3 h4
    rw [List.drop_eq_getElem_cons (hl ▸ hk)] at ys
    obtain ⟨j', next, ys⟩ := ys
    have own : IsSix (v.val[k.val]'(h2 ▸ hk)) (elSix terms.val[k.val]) :=
      ⟨h3 _ (List.getElem_mem _), by rw [h4 _ _ hk (hl ▸ hk), if_neg (lt_irrefl _)]⟩
    simp only [list.pad_six_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq v k (h2 ▸ hk)]
    refine spec_bind (next s g) fun ⟨pad, s'⟩ ⟨hp, g'⟩ => ?_
    refine spec_bind (Pₘ := fun r => IsSix r (if add then elSix terms.val[k.val] + y[k.val] else elSix terms.val[k.val] - y[k.val])) ?_ fun r hr => ?_
    · split
      exacts [Large.plusSix _ _ own hp, Large.minusSix _ _ own hp]
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ⟨j', g', ys⟩, by simp [hw, h2], fun a ha => ?_, fun n a b c => ?_⟩
    · rcases List.mem_or_eq_of_mem_set (by simpa [hw] using ha) with m | rfl
      exacts [h3 a m, hr.1]
    · simp only [hw, Slice.set_val_eq, List.getElem_set]
      split
      · subst ‹k.val = n›; rw [if_pos (by omega), hr.2]
      · rw [h4 n (h2 ▸ b) b c]
        by_cases q : n < k.val
        · rw [if_pos q, if_pos (show n < k.val + 1 by omega)]
        · rw [if_neg q, if_neg (show ¬ n < k.val + 1 by omega)]
  · rintro it it' ⟨s, v⟩ e ⟨-, h2, h3, h4⟩
    simp only [list.pad_six_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, h2, h3, List.ext_getElem (by simp [elsSix, h2, hl]) fun n a b => ?_⟩
    have b : n < terms.val.length := by simpa [elsSix, h2] using a
    simpa [elsSix, b] using h4 n (h2 ▸ b) b (hl ▸ b)

theorem pad_p_spec (W : Words64) {h : Holder} (hh : FitHolder h) (l : list.List) (hS : Signing h.share.group.profile h.keys.me.val l.story.signers.val)
    (kind : U8) (i : Usize) (terms : Slice seed_engine.large.Six) (hk : OverP kind.val) (hr : RedSix terms.val) {y}
    (e : (raw l).padded h kind.val i.val ⟨[], elsSix terms.val⟩ = some y) : list.List.pad_p l h (kind, i) terms ⦃ r =>
      r.val.length = terms.val.length ∧ RedSix r.val ∧ y = ⟨[], elsSix r.val⟩ ⦄ := by
  unfold list.List.pad_p
  simp only [uncurry_apply_pair, me_eq, bind_tc_ok]
  refine others_spec _ _ hh.terms.2.2.2.1 (k := fun _ => _) fun _ others _ ho => spec_bind (d_spec W _) fun d hd => ?_
  change nats others.val = (raw l).others h at ho
  unfold list.List.pad_p_loop
  unfold Opened.padded at e
  rw [← ho] at e
  generalize hf : (fun (x : Both) l_1 => _) = f at e
  refine index_loop _ (fun k (r : Slice seed_engine.large.Six) => r.val.length = terms.val.length ∧ RedSix r.val ∧
    ((nats others.val).drop k).foldlM f ⟨[], elsSix r.val⟩ = some y) _ _ _ _ (by simp) ⟨rfl, hr, e⟩ ?_ ?_
  · rintro k it it' r hk' e ⟨h1, h2, h3⟩
    have hk' : k.val < others.val.length := by simpa using hk'
    obtain ⟨z, e1, e2⟩ := foldlM_drop (by simpa using hk') h3
    rw [← hf, nats_get rfl hk'] at e1
    obtain ⟨w, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨y1, y2, y3⟩ := yields_of hk e3
    simp only [list.List.pad_p_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, index_eq _ k hk',
      me_eq, group_eq]
    refine stream_spec W hh (o := raw l) hS ho hd kind i k hk' fun s hs => spec_bind (pad_six_spec s kind _ r hs y1 (by simpa [elsSix] using y2) h2)
      fun ⟨_, v⟩ ⟨l1, l2, l3⟩ => (spec_ok _).2 ⟨_, rfl, l1.trans h1, l2, ?_⟩
    rw [← e2, l3]
    simp [nums]
  · rintro it it' r e ⟨h1, h2, h3⟩
    simp only [list.List.pad_p_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.drop_of_length_le (by simp)] at h3
    exact ⟨_, rfl, h1, h2, (Option.some.inj h3).symm⟩

theorem put_k_spec (W : Words64) (terms : Slice seed_engine.k.K) (out : alloc.vec.Vec U8) (ht : terms.val.length ≤ 32) (ho : out.val.length < 2 ^ 50) :
    list.put_k terms out ⦃ r => bytes r.val = bytes out.val ++ (elsK terms.val).flatMap kBytes ⦄ :=
  Frazil.Proof.Lists.encode_all_spec W terms out ht ho
omit X in
theorem flatK_length (l : List K) : (l.flatMap kBytes).length = 32 * l.length :=
  Frazil.Proof.Lists.flat_length _ 32 Frazil.Proof.kBytes_len l
omit X in
theorem flatSix_length (l : List Six) : (l.flatMap sixBytes).length = 37 * l.length :=
  Frazil.Proof.Lists.flat_length _ 37 Large.sixBytes_length l

theorem sent_set (a : Array story.Open 5#usize) (i : Usize) (hi : i.val < 5) (o : story.Open) (x : Both) (e : both o = both (a.val[i.val]'(by simpa using hi)) ++ x) :
    (a.set i o).val.map both = (a.val.map both).modify i.val (· ++ x) := by
  rw [Array.set_val_eq, List.map_set, e, List.modify_eq_set_get _ (by simpa using hi)]; simp
theorem red_set {a : Array story.Open 5#usize} (h : ∀ x ∈ a.val, RedSix x.p.val) (i : Usize) {o : story.Open} (r : RedSix o.p.val) :
    ∀ x ∈ (a.set i o).val, RedSix x.p.val := fun x hx =>
  (List.mem_or_eq_of_mem_set (by simpa using hx)).elim (h x) fun e => e ▸ r
theorem array_mut {T : Type} {n : Usize} (a : Array T n) (i : Usize) (h : i.val < n.val) :
    Array.index_mut_usize a i = ok (a.val[i.val]'(by simpa using h), a.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (Array.index_mut_usize_spec a i (by simpa using h))
  exact e

theorem show_spec (W : Words64) (l : list.List) (kind : U8) (terms : alloc.vec.Vec seed_engine.k.K) (out : alloc.vec.Vec U8) (hk : kind.val < 5)
    (ht : terms.val.length ≤ 32) (ho : out.val.length < 2 ^ 50) (he : ∀ x ∈ (raw l).sent[kind.val]?, x.k = []) (hr : Reduced l) :
    list.List.show l kind terms out ⦃ l' r => l' = { l with sent := l'.sent } ∧ Reduced l' ∧
      raw l' = ((raw l).show' kind.val ⟨elsK terms.val, []⟩).1 ∧ bytes r.val = bytes out.val ++ (elsK terms.val).flatMap kBytes ⦄ := by
  unfold list.List.show
  have hi : (UScalar.cast .Usize kind).val = kind.val := by scalar_tac
  generalize UScalar.cast .Usize kind = i at hi
  simp only [ct.open_slice, bind_tc_ok, lift]
  refine spec_bind (put_k_spec W _ out (by simpa using ht) ho) fun r hb => ?_
  have lt : i.val < 5 := hi ▸ hk
  simp only [massert, nums, lt, UScalar.ofNatCore_val_eq, if_true, bind_tc_ok, array_mut (n := 5#usize) _ i lt, uncurry_apply_pair]
  have same : l.sent.set i (l.sent.val[i.val]'(by simpa using lt)) = l.sent := Aeneas.Std.Array.ext _ _ (by simp)
  simp only [same]
  refine (spec_ok _).2 ⟨rfl, ⟨red_set hr.1 i (hr.1 (l.sent.val[i.val]'(by simpa using lt)) (List.getElem_mem _)), hr.2⟩, ?_, by simpa using hb⟩
  have := he (both (l.sent.val[i.val]'(by simpa using lt))) (by simp [raw, ← hi, List.getElem?_eq_getElem (show i.val < l.sent.val.length by simpa using lt)])
  simp only [raw, Opened.show', ← hi]
  rw [sent_set l.sent i lt _ ⟨elsK terms.val, []⟩]
  show Both.mk _ _ = Both.mk _ _
  rw [this]; simp [both]

end Refine.FrazilRobust.Proof.Lists
