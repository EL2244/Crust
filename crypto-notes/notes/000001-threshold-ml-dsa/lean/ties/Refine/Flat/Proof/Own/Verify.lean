import Refine.Flat.Proof.Own.Accept
import Refine.Flat.Proof.Own.Check
import Refine.Flat.Proof.Same.Object
import Refine.Flat.Proof.Keyed
/-! # The call verify at 142 bits -/
noncomputable section
namespace Refine.Flat.Code
open Classical Aeneas Aeneas.Std Result Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Refine.Aggregate Refine.Flat
open aggregate_flat_verify
open Aggregate.Flat (Addr addr Digested digestWords)
open Aggregate.Flat.Ring (Stream)
open Common (Bytes)

theorem opening_words_spec {st : statement.held.Statement} {x : Aggregate.Flat.Shown} {id : Val} {o : Bytes} (hd : fn st.held.digest = cv id)
    (hk : st.held.keys.length = x.keys.length) (hn : x.keys.length ≤ 1024) (hl : Laid x.keys.length o)
    (hb : bytes st.bitmap.val = o.take (8 * mapWords x.keys.length)) (hs : x.signers = signersOf x.keys.length o)
    (hi : st.indices.length = #x.signers)
    (hm : st.mu.val.map (fun a => bytes a.val) = (List.range #x.signers).map fun j => repOf x.keys x.message (indexOf x.signers j))
    (hw : st.w1.length = 0 ∧ st.challenges.length = 0) (hc : wordsOf (bytes st.ct.val) = x.ct)
    (h8 : 8 ∣ st.ct.length ∧ st.ct.length ≤ 8 * 5248) : st.words ⦃ v => wds v.val = x.known id ∧ v.length ≤ 2 ^ 16 ⦄ := by
  have big := Rust.usize_big
  have hc' : #x.signers ≤ 1024 := by
    rw [hs]; exact ((card_filter_le _ _).trans_eq (card_range _)).trans hn
  have lb : st.bitmap.length = 8 * mapWords x.keys.length := by
    have := congrArg List.length hb
    have := hl.2.1
    simp only [bytes_length, List.length_take] at *; scalar_tac
  have mw : mapWords x.keys.length ≤ 16 := by unfold mapWords; omega
  have lm : st.mu.length = #x.signers := by simpa using congrArg List.length hm
  have len : ∀ {v : alloc.vec.Vec U64} {l}, wds v.val = l → v.length = l.length := fun h => by rw [← h, wds_length]
  unfold statement.held.Statement.words keys.Held.impl.digest keys.Held.impl.keys statement.held.Statement.count
  simp only [bind_tc_ok, lift]
  step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) (alloc.vec.Vec.new U64) st.held.digest.to_slice (by simp; omega) as ⟨v0, h0⟩
  have l0 : v0.length = 8 := by simp [h0]
  step as ⟨v1, h1⟩
  have l1 : v1.length = 9 := by simp [h1, h0]
  step with put_words_spec v1 st.bitmap (by omega) (by omega) as ⟨v2, h2⟩
  have l2 : v2.length = 9 + mapWords x.keys.length := by rw [len h2]; simp [length_words, l1]; scalar_tac
  step as ⟨v3, h3⟩
  have l3 : v3.length = v2.length + 1 := by simp [h3]
  step with put_representatives_spec v3 st.mu (by omega) as ⟨v4, h4⟩
  have l4 : v4.length = v3.length + 8 * #x.signers := by
    rw [len h4, List.length_append, wds_length, ← lm]
    simp [List.length_flatMap, Function.comp_def, length_words, Nat.mul_comm]
  step with put_clear_spec v4 st.challenges st.w1 (by omega) (by omega) as ⟨v5, h5⟩
  rw [hw.1, List.range_zero, List.flatMap_nil, List.append_nil] at h5
  have l5 : v5.length = v4.length := by rw [len h5, wds_length]
  refine WP.spec_mono (put_words_spec v5 st.ct h8.1 (by omega)) fun v h6 => ⟨?_, by rw [len h6]; simp [length_words]; scalar_tac⟩
  have w1 : ∀ (u : Usize) (n : ℕ), u.val = n → n ≤ 1024 → wd (UScalar.cast .U64 u) = .ofNat _ n := fun u n e h =>
    Fin.ext (by rw [wd_val, Rust.usize_cast_u64, e]; exact (Nat.mod_eq_of_lt (by omega)).symm)
  rw [h6, h5, h4, h3, Oracle.wds_append, h2, h1, Oracle.wds_append, h0, hb, bitmap_words hl, hm, hc, Aggregate.Flat.Shown.known,
    Aggregate.Flat.Claim.known, ← hd, ← hs, List.flatMap_map]
  simp only [wds, List.map_singleton, w1 (Slice.len st.held.keys.deref) _ (by simpa using hk) hn, w1 (Slice.len st.indices) _ hi hc']
  rw [show List.ofFn (fn (k := 8) st.held.digest) = wds st.held.digest.val from Oracle.ofFn_fn _ rfl]
  simp [wds]
  rfl

theorem Fits.pinIs {p : pins.Pin} {dig : Bool} {x : Aggregate.Flat.Shown} {y} (M) (h : Fits p dig x.small #x.signers y)
    (h1 : x.signers.Nonempty) : PinIs p dig (dataFor dig M x y) :=
  ⟨h.n, h.r, (system_sizes h.system).1, h.digest, fun c => by simp [dataFor, Aggregate.Flat.digestedOf, roundedOf, c],
    card_pos.2 h1, h.slots⟩

/-- The words of the digest. -/
def ctWords (dig : Bool) (s : ℕ) : ℕ := if dig then digestWords (roundedOf dig s) else 0
theorem fits_ct {p : pins.Pin} {dig sm : Bool} {s : ℕ} {y} (h : Fits p dig sm s y) (h1 : 1 ≤ s) :
    primes.ct_bytes p ⦃ c => c.val = 8 * ctWords dig s ⦄ := by
  have := Fits.pinIs (x := ⟨⟨[], range s, fun _ => [], sm⟩, []⟩) 0 (by simpa using h) (by simpa using by omega)
  refine WP.spec_mono this.ct_bytes fun c hc => ?_
  rw [hc, ctWords]
  cases dig <;> simp [dataFor, Aggregate.Flat.digestedOf]

/-- What the parser leaves. -/
theorem parse_spec (kind : pins.level1.Kind) (o : Slice U8) (nk : Usize) (hk : nk.val ≤ 1024) :
    object.Object.parse kind o nk ⦃ r => let s := signersOf nk.val (bytes o.val); match r with
      | .Ok x => Laid nk.val (bytes o.val) ∧ s.Nonempty ∧ x.indices.val.map (·.val) = s.sort (· ≤ ·) ∧
          x.bitmap.val = o.val.take (8 * mapWords nk.val) ∧ ∃ y, Fits x.pin (digested kind) (small kind) #s y ∧
            Parted x (o.val.drop (8 * mapWords nk.val)) 0 (8 * ctWords (digested kind) #s) (mostWords y)
      | .Err e => (e = .Length ∧ ¬ Laid nk.val (bytes o.val)) ∨ (e = .Unsupported ∧ Laid nk.val (bytes o.val) ∧ s = ∅) ⦄ := by
  unfold object.Object.parse
  step with bitmap_spec o nk (by omega) as ⟨r, hr⟩
  rcases r with b | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact .inl hr
  obtain ⟨hl, hb⟩ := hr
  simp only [branch_ok, bind_tc_ok]
  step with indices_spec o b nk (by omega) hl hb as ⟨v, hv⟩
  have hc : v.len.val = #(signersOf nk.val (bytes o.val)) := by simpa using congrArg List.length hv
  have hn : #(signersOf nk.val (bytes o.val)) ≤ nk.val := (card_filter_le _ _).trans_eq (card_range _)
  step with pin_spec kind v.len (by omega) as ⟨p, hp⟩
  rcases p with _ | p
  · exact (WP.spec_ok _).2 (.inr ⟨rfl, hl, card_eq_zero.1 (hc ▸ hp)⟩)
  obtain ⟨h1, y, hy⟩ := hp
  rw [hc] at h1 hy
  have hz := system_sizes hy.system
  have h7 : y.2.1 ≤ 7 := by have := hz.1; simp at this; omega
  have big := Rust.usize_big
  dsimp only
  step with most_front_spec p (by rw [hy.r]; omega) as ⟨a, ha⟩
  refine WP.spec_bind hy.most fun a' ha' => ?_
  rw [hy.r] at ha
  step as ⟨most, hm⟩
  have lb : b.length = 8 * mapWords nk.val := by
    have := hl.2.1
    simp only [Slice.length, hb, List.length_take, bytes_length] at *; omega
  obtain ⟨k, e, hk⟩ := WP.spec_imp_exists (fits_ct hy h1)
  have : 8 ∣ k.val := hk ▸ dvd_mul_right _ _
  have := hl.1
  have := hl.2.1
  step with object_split_spec p o b v most (cb := k.val) (by rw [e]; simp) (by simp only [bytes_length] at *; scalar_tac)
    (by simp only [bytes_length] at *; scalar_tac) (by scalar_tac) as ⟨x, h2, h3, h4, h5⟩
  refine ⟨hl, card_pos.1 h1, h3 ▸ hv, h4 ▸ hb, y, h2 ▸ hy, ?_⟩
  rw [hy.form, lb, hk, show most.val = mostWords y by omega] at h5
  exact h5

/-- The statement of the model, with the words of its digest. -/
def shownFor (pks : List Bytes) (text : ℕ → Bytes) (o : Bytes) (s : Finset ℕ) (dig sm : Bool) : Aggregate.Flat.Shown :=
  ⟨⟨pks, s, text, sm⟩, (bodyOf pks.length o).take (ctWords dig #s)⟩
theorem passed_eq (pks text o G T kind) : Keyed.Passed pks text o G T kind =
    let s := signersOf pks.length o; let dig := digested kind; let z := shownFor pks text o s dig (small kind)
    if dig then Accepts G ((Aggregate.Flat.digestCore.keyed cv).verify
      (Aggregate.Streams.matrices Aggregate.Flat.Ring.source T, z) ((bodyOf pks.length o).drop (ctWords dig #s))) else
      Accepts G ((Aggregate.Flat.core.keyed cv).verify z.toClaim ((bodyOf pks.length o).drop (ctWords dig #s))) := by
  unfold Keyed.Passed
  dsimp only
  cases digested kind
  · rw [if_neg nofun, if_neg nofun]
    exact congrArg₂ (fun x π => Accepts G ((Aggregate.Flat.core.keyed cv).verify x π)) rfl rfl
  · have : ctWords true #(signersOf pks.length o) =
        digestWords (Aggregate.Flat.Shown.rounded ⟨(plainOf pks text o (small kind)).1, []⟩) := by
      rw [ctWords, if_pos rfl, roundedOf, Bool.true_and]
      exact congrArg digestWords (decide_eq_decide.2 Iff.rfl)
    have e : shownOf pks text o (small kind) = (shownFor pks text o (signersOf pks.length o) true (small kind),
        (bodyOf pks.length o).drop (ctWords true #(signersOf pks.length o))) := by
      rw [shownFor, this, shownOf]; rfl
    rw [if_pos rfl, if_pos rfl, e]
theorem data_is {T : Addr → Stream} {x : Aggregate.Flat.Shown} {dig : Bool} {ct : Bytes} (y)
    (h : dig → ct.length = 8 * ctWords dig #x.signers) (hc : wordsOf ct = x.ct) :
    DataIs T x.keys x.signers (fun j => repOf x.keys x.message (indexOf x.signers j)) ct dig
      (dataFor dig (Aggregate.Streams.matrices Aggregate.Flat.Ring.source T) x y) := by
  have e : ∀ j, x.key (x.index j) = x.keys.getD (indexOf x.signers j) [] := fun _ => rfl
  have e' : ∀ j, x.toClaim.mu (x.index j) = wordsOf (repOf x.keys x.message (indexOf x.signers j)) := fun _ => rfl
  refine ⟨rfl, fun j hj => ?_, fun j hj k i => ?_, fun _ _ j hj _ => ?_, fun j hj i => ?_, fun d => ?_⟩
  · exact (if_pos hj).trans (by beta_reduce; rw [e]; try rfl)
  · exact (if_pos hj).trans (by beta_reduce; rw [e]; try rfl)
  · exact (if_pos hj).trans (by beta_reduce; rw [e]; try rfl)
  · exact (congrFun (if_pos hj) i).trans (by rw [e'])
  · subst d
    exact ⟨h rfl, by rw [hc]; rfl⟩

theorem keyed_verifies : Keyed.Verifies := by
  intro X G T hU pks kept hH M R tx runner r m count text kind object o hR
  obtain ⟨hH, hk, hd⟩ := hH
  have hn : (Slice.len kept.keys.deref).val = pks.length := by simp [hk.length_eq]
  unfold held.level1.verify keys.Held.impl.keys verdict
  simp only [bind_tc_ok]
  step with parse_spec kind object _ (hn ▸ hH.2.1) as ⟨p, hp⟩
  rw [hn] at hp
  rcases p with x | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    rcases hp with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩
    · exact if_pos h
    · rw [if_neg (not_not.2 h), if_pos (.inl h')]; rfl
  obtain ⟨hl, h1, hi, hb, y, hy, hparts⟩ := hp
  rw [if_neg (not_not.2 hl)]
  generalize hs : signersOf pks.length o = s at *
  generalize hdig : digested kind = dig at *
  have hsub : s ⊆ range pks.length := hs ▸ filter_subset _ _
  let z := shownFor pks text o s dig (small kind)
  let Mx := Aggregate.Streams.matrices Aggregate.Flat.Ring.source T
  have hp : PinIs x.pin dig (dataFor dig Mx z y) := Fits.pinIs (x := z) Mx hy h1
  simp only [branch_ok, bind_tc_ok]
  step with hashed_new_spec (s := s) (run.Checked.Insts.Aggregate_flat_verifyRunRunner runner) r hp rfl hk hH.2.1 hR
    (indices := x.indices.deref) (by simpa using hi) hsub x.w1 x.ct (fits_ct hy (card_pos.2 h1)) as ⟨q, hq⟩
  have ne : ¬ s = ∅ := h1.ne_empty
  obtain ⟨c, cb, cn, cg⟩ := ctx_of hU.2.2 (keyFor dig z G) (bitsOf (suiteOf dig) y)
  have hpass := accepts_iff_passes (x := z) Mx G ((bodyOf pks.length o).drop (ctWords dig #s)) cg hy.system hy.slots
    ⟨hH.2.1, h1, hsub, fun pk h => ⟨(hH.2.2 pk h).1, _, (hH.2.2 pk h).2⟩⟩
  have hP : Keyed.Passed pks text o G T kind = if dig then Accepts G ((Aggregate.Flat.digestCore.keyed cv).verify (Mx, z)
      ((bodyOf pks.length o).drop (ctWords dig #s))) else
      Accepts G ((Aggregate.Flat.core.keyed cv).verify z.toClaim ((bodyOf pks.length o).drop (ctWords dig #s))) := by
    rw [passed_eq, hdig, hs]
  have body : wordsOf (bytes (object.val.drop (8 * mapWords pks.length))) = bodyOf pks.length o := by
    rw [bodyOf, ← words_drop]; exact congrArg _ List.map_drop
  have lb : (bodyOf pks.length o).length = (object.val.drop (8 * mapWords pks.length)).length / 8 := by
    have := hl.1
    have := hl.2.1
    rw [← body, length_words]; simp only [o, bytes_length, List.length_drop] at *; omega
  rw [hy.form] at hq
  unfold Parted at hparts
  rw [← hP] at hpass
  rcases q with h | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    cases e <;> try exact hq.elim
    · exact if_pos (.inr hq)
    · rw [if_neg (not_or.2 ⟨ne, hq.1⟩), if_pos hq.2]; rfl
    · rw [if_neg (not_or.2 ⟨ne, hq.1⟩), if_neg (not_not.2 hq.2.1), if_neg]; · rfl
      rw [hpass (fun d => (hq.2.1 d).1) fun d => by simp [z, shownFor, ctWords, d]]
      rintro ⟨a, -⟩
      split at hparts
      · exact hq.2.2 ⟨hparts.1, by simp [Slice.length, hparts.2.2.1]; simp at *; omega⟩
      · cases dig
        · simp [ctWords] at *
        · have : (List.take (ctWords true #s) (bodyOf pks.length o)).length = ctWords true #s := a rfl
          rw [List.length_take] at this; omega
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hq
  rw [if_neg (not_or.2 ⟨ne, h2⟩), if_neg (not_not.2 h3), hpass (fun d => (h3 d).1) fun d => by simp [z, shownFor, ctWords, d]]
  rw [if_pos (by_contra fun a => by rw [if_neg a] at hparts; exact hparts.2 ⟨h4, h5⟩)] at hparts
  have hfit : 768 * 0 + 8 * ctWords dig #s ≤ (object.val.drop (8 * mapWords pks.length)).length := by
    have := congrArg List.length hparts.2.2.1
    simp only [Slice.length, List.length_take, List.length_drop] at *; omega
  obtain ⟨-, -, p1, p2, p3⟩ := hparts
  have hct : wordsOf (bytes x.ct.val) = z.ct := by
    rw [p1, Nat.mul_zero, List.drop_zero, bytes, List.map_take, words_take]; exact congrArg _ body
  have lp : ((bodyOf pks.length o).drop (ctWords dig #s)).length =
      ((object.val.drop (8 * mapWords pks.length)).length - (768 * 0 + 8 * ctWords dig #s)) / 8 := by
    rw [List.length_drop, lb]; omega
  simp only [branch_ok, need_eq, bind_tc_ok]
  rcases hlong : x.long with _ | _
  swap
  · simp only [not_true, decide_false, Bool.false_eq_true, if_false, branch_err, refused_err, bind_tc_ok, WP.spec_ok]
    rw [if_neg fun a => by have := p2.1 hlong; omega]; rfl
  have hpf : wds x.proof.val = (bodyOf pks.length o).drop (ctWords dig #s) := by
    rw [p3 hlong, Nat.mul_zero, Nat.zero_add, bytes, List.map_drop, words_drop]; exact congrArg _ body
  have hle : ((bodyOf pks.length o).drop (ctWords dig #s)).length ≤ mostWords y := by
    rw [lp]; exact not_lt.1 fun a => by simp [p2.2 a] at hlong
  have cw : ctWords dig #s ≤ 5248 := by unfold ctWords digestWords; split_ifs <;> omega
  simp only [Bool.false_eq_true, not_false_eq_true, decide_true, if_true, branch_ok, statement_new_eq, bind_tc_ok]
  have hi' : x.indices.deref.val.map (·.val) = s.sort (· ≤ ·) := by simpa using hi
  have h6' : h.mu.deref.val.map (fun a => bytes a.val) = (List.range #s).map fun j => repOf pks text (indexOf s j) := by simpa using h6
  have hst : StIs ⟨x.pin, kept, x.bitmap, x.indices.deref, h.mu.deref, x.w1, h.challenges.deref, x.ct⟩ dig (dataFor dig Mx z y) :=
    stIs_of hp (data_is (x := z) y (fun _ => by rw [bytes_length]; exact h5) hct) hk hi' hsub h3 h6'
  have hz := system_sizes hy.system
  step with check_spec (c := c) (run.Checked.Insts.Aggregate_flat_verifyRunRunner runner) r ⟨hU.1, hU.2.1⟩ hst
    (lvs := y.2.2) ⟨hy.low, WP.spec_mono hy.shapes fun v hv => (List.forall₂_map_left_iff.1 (List.forall₂_map_right_iff.1
      (hv ▸ List.forall₂_refl _))), rfl, system_range hy.system ((card_pos.2 h1).trans_le (Nat.le_add_right _ _)) hy.slots⟩
    ⟨hy.form, h4⟩ ⟨hy.first, hy.roots⟩
    (opening_words_spec (x := z) (o := o) hd (by simp [z, shownFor, hk.length_eq]) hH.2.1 hl (by rw [hb]; exact List.map_take) hs.symm
      (count_eq hi') h6'
      ⟨h4, by simpa [h4] using congrArg List.length h7⟩ hct ⟨h5 ▸ dvd_mul_right _ _, h5.trans_le (by omega)⟩)
    (cb ▸ hy.bits) ((cn _ _).2 (by rw [show byte x.pin.byte = clsFor dig z from Fin.ext (hy.byte.trans (clsFor_val dig z).symm)]; rfl))
    x.proof.deref (by rw [← hpf, wds_length] at hle; rw [cb]; simp only [Slice.length, Rust.deref_val]; omega) as ⟨w, hw⟩
  rw [show byte x.pin.byte = clsFor dig z from Fin.ext (hy.byte.trans (clsFor_val dig z).symm), Rust.deref_val, hpf, cb] at hw
  have hlen : dig = true → z.ct.length = digestWords z.rounded := fun d => by
    subst d
    show (List.take (ctWords true #s) _).length = ctWords true #s
    rw [List.length_take, lb]; omega
  rcases w with u | e
  · simp only [branch_ok, bind_tc_ok, WP.spec_ok]
    exact ⟨if_pos ⟨hlen, hle, hw.1 ⟨_, rfl⟩⟩, hi⟩
  · simp only [branch_err, refused_err, bind_tc_ok, WP.spec_ok]
    exact if_neg fun a => nomatch hw.2 a.2.2
theorem verifies : Verifies := Keyed.verifies_of keyed_verifies

end Refine.Flat.Code
