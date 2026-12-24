import Refine.OutsideTables.Proof.Shares.Expands
import Refine.OutsideTables.Proof.Calls.Values
import Refine.OutsideTables.Proof.Keys.Write
/-! # Rows, pads, tokens and MACs of a helper -/
noncomputable section
namespace Refine.OutsideTables.Proof.Hand
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.key (Share)
open outside_tables.forms (Both)
open outside_tables.batch (Made)
open Refine.SeedEngine.Large (P Fp IsP mulP addP)
open Refine.Frazil (signed residues deg ringBits places Sized)
set_option linter.unusedSimpArgs false

theorem contains_eq (s : Slice Usize) (x : Usize) : core.slice.Slice.contains core.cmp.PartialEqUsize s x = ok (decide (x.val ∈ nats s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons y l ih =>
    by_cases c : x = y
    · simp [List.anyM, c, nats, pure]
    · have : x.val ≠ y.val := fun e => c (UScalar.eq_of_val_eq e)
      simp only [List.anyM, core.cmp.impls.PartialEqUsize.eq, c, decide_false, bind_tc_ok, ih]
      simp [nats, this]
/-- A loop over a list of numbers. -/
theorem list_loop {σ β : Type} (O : Slice Usize) (I : List ℕ → σ → Prop) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (post : β → Prop) (s : σ)
    (h0 : I [] s) (hs : ∀ (i : Usize) it it' z l (hi : i.val < O.val.length), nextOf it = ok (some i, it') → l.length = i.val → I l z →
      body (it, z) ⦃ r => ∃ z', r = .cont (it', z') ∧ I (l ++ [O.val[i.val].val]) z' ⦄)
    (hd : ∀ it it' z, nextOf it = ok (none, it') → I (nats O.val) z → body (it, z) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨0#usize, O.len⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k => I ((nats O.val).take k)) post _ _ _ (by simp) h0 (fun i it it' z hi e h => ?_)
    fun it it' z e h => hd it it' z e (by rwa [List.take_of_length_le (by simp)] at h)
  have hi : i.val < O.val.length := by simpa using hi
  rw [List.take_succ_eq_append_getElem (by simpa using hi), nats_at _ hi]
  exact hs i it it' z _ hi e (by simp; omega) h
theorem sum_concat {R : Type} [AddCommMonoid R] (g : ℕ → R) (l : List ℕ) (a : ℕ) : ((l ++ [a]).map g).sum = (l.map g).sum + g a := by simp
theorem minus {R : Type} [CommRing R] (g : ℕ → R) (v : R) (l : List ℕ) (a : ℕ) :
    v - (l.map g).sum + signed false (g a) = v - ((l ++ [a]).map g).sum := by rw [sum_concat, signed]; simp; ring
/-- The helper, its layer keys and the signers. -/
structure Toward (sh : Share) (layer : Layer) (O : Slice Usize) : Prop where
  words : Words64
  fit : FitShare sh
  keys : layer.val.length = parties sh.record.profile
  signers : ∀ j ∈ nats O.val, j < parties sh.record.profile
variable {sh : Share} {layer : Layer} {O : Slice Usize}

theorem row_spec (H : Toward sh layer O) (z) (v : Array U8 2#usize) {w l x u b} (out : alloc.vec.Vec U8) (hv : nats v.val = [w.1, w.2]) (hx : Has l x u)
    (h₁ : l.1 < 2 ^ 32) (h₂ : l.2 < 2 ^ 32) (ho : out.val.length < 2 ^ 50) (e : row sh (keysOf layer) (nats O.val) (home z) w l u = some b) :
    hand.row (layer, sh.me) O (z, v) x out ⦃ r => bytes r.val = bytes out.val ++ b ⦄ := by
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨g, hg, rfl⟩ := total_terms e'
  unfold hand.row hand.row_loop
  refine spec_bind (list_loop O (fun t (y : Both) => Has l y (u - (t.map g).sum)) _ (fun y => Has l y (u - ((nats O.val).map g).sum)) _ (by simpa using hx) ?_ ?_)
    fun y hy => put_at H.words h₁ h₂ out hy ho
  · intro i it it' y t hi e _ hy
    have := H.signers _ (mem_nats _ hi); have := H.keys
    simp only [hand.row_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    step as ⟨j', ej'⟩
    subst ej ej'
    refine spec_bind (mix_spec k z v _ _ false hv hy (by rw [ek, ← key_at]; exact hg _ (mem_nats _ hi))) fun y' hy' => ?_
    exact (spec_ok _).2 ⟨_, rfl, minus g u t _ ▸ hy'⟩
  · intro it it' y e hy
    simp only [hand.row_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
theorem row_length {sh layer O z w l u b} (e : row sh layer O z w l u = some b) : b.length = valLen l := by
  obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact valBytes_len ..
theorem mix_q {st t i n} (W : Words64) (g : Gives st t i) (x : Slice U32) (add : Bool) {v y} (hx : Holds n x.val v) (e : drawQ t n i = some y) :
    streams.mix_q st x add ⦃ _ r => Holds n r.val (v + signed add y.1) ⦄ := by
  obtain rfl := Holds.length hx
  exact spec_mono (mix_q_spec W g x add hx e) fun _ h => h.1
theorem hide_spec (H : Toward sh layer O) (z) (x : Slice U32) {v y} (hx : Holds 1280 x.val v) (e : hidden sh (keysOf layer) (nats O.val) (home z) = some y) :
    hand.hide (layer, sh.me) O z x ⦃ r => Holds 1280 r.val (v - y) ⦄ := by
  obtain ⟨g, hg, rfl⟩ := total_terms e
  unfold hand.hide hand.hide_loop
  refine list_loop O (fun t (y : Slice U32) => Holds 1280 y.val (v - (t.map g).sum)) _ _ _ (by simpa using hx) ?_ ?_
  · intro i it it' y t hi e _ hy
    have := H.signers _ (mem_nats _ hi); have := H.keys
    obtain ⟨d, ed, eg⟩ := Option.map_eq_some_iff.1 (hg _ (mem_nats _ hi))
    simp only [hand.hide_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    step as ⟨j', ej'⟩
    subst ej ej'
    refine spec_bind (stream_spec H.words k z _ _ _) fun s hs => ?_
    rw [long_val, ek, ← key_at] at hs
    refine spec_bind (mix_q H.words hs y false hy ed) ?_
    rintro ⟨_, y'⟩ hy'
    exact (spec_ok _).2 ⟨_, rfl, minus g v t _ ▸ eg ▸ hy'⟩
  · intro it it' y e hy
    simp only [hand.hide_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
theorem pad_spec (H : Toward sh layer O) (nm : view.Name) (c : U8) (without) (x : Slice U32) {n v y} (hx : Holds n x.val v)
    (e : makerPad sh (keysOf layer) (item nm) c.val n (nats O.val) = some y) :
    hand.pad (layer, sh.me) (nm, c) O without x ⦃ r => Holds n r.val (v + y) ⦄ := by
  obtain ⟨g, hg, rfl⟩ := total_terms e
  unfold hand.pad rule.MAKER_PADS
  simp only [uncurry_apply_pair]
  step as ⟨b, _⟩
  rw [holds_eq, bind_tc_ok, if_pos rfl, bind_tc_ok]
  unfold hand.pad_loop
  refine list_loop O (fun t (y : Slice U32) => Holds n y.val (v + ((t.filter (· ≠ sh.me.val)).map g).sum)) _ _ _ (by simpa using hx) ?_ ?_
  · intro i it it' y t hi e _ hy
    have := H.signers _ (mem_nats _ hi); have := H.keys
    simp only [hand.pad_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨l, el⟩
    step as ⟨l', el'⟩
    obtain rfl : l = l' := el.trans el'.symm
    have mem : l.val ∈ nats O.val := el ▸ mem_nats _ hi
    have lt := H.signers _ mem
    rw [← el]
    by_cases c' : (l != sh.me) = true <;> [rw [if_pos c']; rw [if_neg c']]
    · have ne : l.val ≠ sh.me.val := fun e => by simp [UScalar.eq_of_val_eq e] at c'
      obtain ⟨d, ed, eg⟩ := Option.map_eq_some_iff.1 (hg l.val (List.mem_filter.2 ⟨mem, by simpa using ne⟩))
      refine spec_bind (Pₘ := fun (q : Bool × Array U8 3#usize) => q.1 = decide (sh.me.val < l.val) ∧ bytes q.2.val = le 1 c.val ++ ends sh.me.val l.val) ?_ ?_
      · unfold ends
        by_cases d : sh.me < l
        · rw [if_pos d, spec_ok, min_eq_left (a := sh.me.val) (le_of_lt d), max_eq_right (a := sh.me.val) (le_of_lt d), ← List.append_assoc, ← tail_bytes]
          exact ⟨(decide_eq_true d).symm, rfl⟩
        · rw [if_neg d, spec_ok, min_eq_right (a := sh.me.val) (not_lt.1 d), max_eq_left (a := sh.me.val) (not_lt.1 d), ← List.append_assoc, ← tail_bytes]
          exact ⟨(decide_eq_false d).symm, rfl⟩
      rintro ⟨low, tail⟩ ⟨rfl, et⟩
      simp only [uncurry_apply_pair]
      step as ⟨k, ek⟩
      step with name_bytes_spec H.words as ⟨a, ha⟩
      step with prf_spec k "frazil-outside/makers" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨s, hs⟩
      have : joined (Array.make 2#usize [a.to_slice, tail.to_slice]).to_slice = (item nm).title ++ le 1 c.val ++ ends sh.me.val l.val := by
        rw [List.append_assoc, ← et, ← ha]; simp [joined, parts, Array.make]
      rw [this, ek, ← key_at] at hs
      refine spec_bind (mix_q H.words hs y _ hy ed) ?_
      rintro ⟨_, y'⟩ hy'
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.filter_append, List.filter_cons_of_pos (by simpa using ne), List.filter_nil, sum_concat, ← add_assoc, ← eg]
      exact hy'
    · have c' : l.val = sh.me.val := by simpa using c'
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.filter_append, List.filter_cons_of_neg (by simpa using c'), List.filter_nil, List.append_nil]⟩
  · intro it it' y e hy
    simp only [hand.pad_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
theorem tokens_spec (H : Toward sh layer O) (nm : view.Name) (without) {κ}
    (e : total (nats O.val) (fun j => tokenOf (keysOf layer)[j]! (item nm) sh.me.val j) = some κ) :
    hand.tokens (layer, sh.me) O nm without ⦃ r => Has (6, 2) r κ ⦄ := by
  obtain ⟨g, hg, rfl⟩ := total_terms e
  unfold hand.tokens hand.tokens_loop
  refine spec_bind (zeros_has (l := (6, 2)) _ rfl) fun o ho => ?_
  refine list_loop O (fun t (y : Both) => Has (6, 2) y (t.map g).sum) _ _ _ ho ?_ ?_
  · intro i it it' y t hi e _ hy
    have := H.signers _ (mem_nats _ hi); have := H.keys
    simp only [hand.tokens_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, deref_mut_eq]
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    step as ⟨j', ej'⟩
    subst ej ej'
    refine spec_bind (Proof.tokens_spec H.words k nm _ _ without _ _ hy.1 hy.2 (by rw [ek, ← key_at]; exact hg _ (mem_nats _ hi))) ?_
    rintro ⟨u, k⟩ h
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [sum_concat]; exact h
  · intro it it' y e hy
    simp only [hand.tokens_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
theorem verdict_spec (W : Words64) (key : Array U8 32#usize) (rid : Digest) (shown : Slice U8) (a j : Usize) (without) :
    hand.verdict key rid shown (a, j) without ⦃ r => bytes r.val = verdictMac (bytes key.val) (bytes rid.val) (bytes shown.val) a.val j.val ⦄ := by
  unfold hand.verdict rule.VERDICT
  simp only [uncurry_apply_pair]
  step as ⟨b, _⟩
  rw [holds_eq]
  simp only [bind_tc_ok, if_true, lift]
  step with digest_spec "frazil-outside/shown" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨d, hd⟩
  refine spec_mono (mac_spec W key _ _ d a j ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  rw [hr, hd, verdictMac]; simp [joined, parts, Array.make]
theorem sealed_spec (H : Toward sh layer O) (nm : view.Name) : hand.sealed (sh, layer) O nm ⦃ r => bytes r.val = commitTo (kidOf sh) (item nm) sh.me.val
    (kBytes ((nats O.val).map fun j => drawK (stream (keysOf layer)[j]! (.hand (item nm)) 10 sh.me.val j) 0 0).sum) ⦄ := by
  have := usize_big
  unfold hand.sealed hand.sealed_loop
  refine spec_bind (zeros_has (l := (0, 1)) _ rfl) fun o ho => ?_
  let g (j : ℕ) := drawK (stream (keysOf layer)[j]! (.hand (item nm)) 10 sh.me.val j) 0 0
  refine spec_bind (list_loop O (fun t (y : Both) => elsK y.k.val = [(t.map g).sum]) _ (fun y => elsK y.k.val = [((nats O.val).map g).sum]) _ ho.2 ?_ ?_)
    fun y hy => ?_
  · intro i it it' y t hi e _ hy
    have := H.signers _ (mem_nats _ hi); have := H.keys
    simp only [hand.sealed_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, deref_mut_eq]
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    step as ⟨j', ej'⟩
    subst ej ej'
    refine spec_bind (stream_spec H.words k _ _ _ _) fun s hs => spec_bind (mix_k_spec H.words hs _) ?_
    rintro ⟨_, y'⟩ ⟨hy', -⟩
    refine (spec_ok _).2 ⟨_, rfl, hy'.trans ?_⟩
    rw [slice_val y.k, hy, sum_concat, ek, ← key_at, show streams.SEED.val = 10 by simp [streams.SEED]]
    rfl
  · intro it it' y e hy
    simp only [hand.sealed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
  obtain ⟨k, ek, hk⟩ : ∃ k, y.k.val = [k] ∧ elK k = ((nats O.val).map g).sum := by simpa [elsK] using hy
  have : y.k.val.length = 1 := by rw [ek]; rfl
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step as ⟨k', ek'⟩
  step with encodeK_spec k' (alloc.vec.Vec.with_capacity U8 32#usize) (by simp; omega) as ⟨v, hv⟩
  refine spec_mono (commit_spec H.words _ _ _ _) fun r hr => ?_
  rw [hr, deref_val, hv, ek', ← hk]; simp [ek, kidOf]
theorem lock_has {p s1 γ ring locks} (h : Keys.Vecs p s1 γ ring locks) {s : ℕ} (hs : s < locks.length) : Has (4, 1) locks[s] ((locks.map vals).getD s 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map]; exact h.locks.2 _ (List.getElem_mem hs)
theorem sized_holds {ty : UScalarTy} {n m : ℕ} [NeZero m] {l : List (UScalar ty)} (h : Sized n m l) : Holds n l (cast (m := m) (nats l)) := h.1 ▸ holds_self h.2

end Refine.OutsideTables.Proof.Hand
