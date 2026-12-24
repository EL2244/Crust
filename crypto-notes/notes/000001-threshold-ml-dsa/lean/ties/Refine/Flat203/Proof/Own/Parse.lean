import Refine.Flat203.Proof.Own.Classes
import Refine.Flat203.Proof.Same.Most
import Refine.Flat203.Proof.Same.Hashed
import Refine.Flat203.Proof.Same.Object
import Refine.Flat203.Proof.Same.Words
import Refine.Aggregate.Proof.Check.MathOpen
/-! # The parts of an object and the known words -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Classical Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_203
open Aggregate.Flat3 (Sys)
open Aggregate.Flat (Digested)
open Aggregate.Reader (wordsOf)
open Common (Bytes)
variable {form : pins.Form} {b : ℕ} {y : Sys} {pin : pins.Pin}

/-- The rounds before the slices, and the code's bound on the words of a proof. -/
def aligning (y : Sys) : pins.Form → ℕ
  | .Whole => 0
  | .Half => y.n + 16
@[inherit_doc aligning]
def mostOf (y : Sys) (form : pins.Form) : ℕ := mostWords y (layoutOf y form) (aligning y form)
theorem hwords_eq : hwords = 6 := by simp [hwords, transcript.whole.DIGEST]
theorem systems_fit : ∀ form : pins.Form, ∀ x ∈ systemsOf form, let l := layoutOf x.2 form
    (l.rowSlotBits ≤ l.slotBits ∧ l.slotBits ≤ 20 ∧ l.columnWordBits ≤ l.wordBits ∧ l.wordBits ≤ 13 ∧ 1 ≤ l.blocks ∧
      l.blocks ≤ 2 ^ l.columnWordBits ∧ l.columns ≤ 12) ∧ CodeOk l.rows x.2.rate x.2.queries ∧ LevelsOk l.rows x.2.levels := by
  intro form
  cases form <;> simp [systemsOf, Aggregate.Flat3.systems, Aggregate.Half.systems, layoutOf, CodeOk, LevelsOk,
    Refine.Flat203.Layout.rows, Refine.Flat203.Layout.columns]
theorem systems_counted : ∀ form : pins.Form, ∀ x ∈ systemsOf form, let l := layoutOf x.2 form
    AllCounted 0 x.2.levels l.rows x.2.rate x.2.queries (l.blocks * 2 ^ (l.slotBits - l.rowSlotBits)) ∧ mostOf x.2 form ≤ 60000 ∧
      (x.2.n, x.2.r) ∈ [(6, 5), (8, 6), (10, 7)] ∧ x.2.lo ≤ x.2.n ∧ (x.2.spare = 0 ∨ x.2.spare = 10) ∧
      (x.2.spare = 0 ↔ x.1 = 170 ∨ x.1 = 186) := by
  intro form x hx
  cases form <;> simp only [systemsOf, Aggregate.Flat3.systems, Aggregate.Half.systems, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, by decide +kernel, by decide, by decide, by decide, by decide⟩ <;>
    simp only [AllCounted, Counted, CodeOk, layoutOf, Refine.Flat203.Layout.rows] <;> decide +kernel
theorem SysIs.layout (hp : SysIs pin form b y) (hm : (b, y) ∈ systemsOf form) :
    pin.layout ⦃ x => LayoutIs x (layoutOf y form) ⦄ := by
  have := (systems_fit form _ hm).1
  unfold pins.Pin.layout
  rw [hp.kind]
  cases form <;> simp only [pins.Form.log_words, bind_tc_ok, WP.spec_ok] <;> exact ⟨hp.n, rfl, hp.lo, hp.column, hp.blocks, this⟩
theorem SysIs.pinIs (hp : SysIs pin form b y) (hm : (b, y) ∈ systemsOf form) {S : Digested} (hn : S.n = y.n) (hr : S.r = y.r)
    (hd : S.rounded = decide (y.spare ≠ 0)) (h1 : 1 ≤ S.s) (h2 : S.s + y.spare ≤ 2 ^ y.n) :
    PinIs pin true S ∧ Aggregate.Flat3.Fits S y := by
  obtain ⟨-, -, k1, k2, k3, -⟩ := systems_counted form _ hm
  have hs : S.slots = S.s + y.spare := by rcases k3 with e | e <;> simp [Digested.slots, hd, show y.spare = _ from e]
  refine ⟨⟨hp.n.trans hn.symm, hp.r.trans hr.symm, ?_, ?_, by simp, h1, by rw [hs, hn]; exact h2⟩,
    ⟨by rw [hn, hr]; exact k1, h1, by rw [hs, hn]; exact h2⟩, hn, k2, hs⟩
  · rw [hn, hr]; exact List.mem_append_left [(10, 6)] k1
  · rw [hp.digest, hd]; by_cases e : y.spare = 0 <;> simp [e]

/-- The class of an object with s signers. -/
def Chosen (pin : pins.Pin) (form : pins.Form) (s : ℕ) (y : Sys) : Prop :=
  1 ≤ s ∧ (systemsOf form).lookup (byteOf form s) = some y ∧ (byteOf form s, y) ∈ systemsOf form ∧
    SysIs pin form (byteOf form s) y ∧ s + y.spare ≤ 2 ^ y.n
/-- The count of values w1 in an object. -/
def clearOf (form : pins.Form) (s : ℕ) : ℕ := match form with | .Half => s | .Whole => 0

variable [X : Ext]
theorem SysIs.ct_bytes (hp : SysIs pin form b y) (hm : (b, y) ∈ systemsOf form) {s : ℕ} (h1 : 1 ≤ s) (h2 : s + y.spare ≤ 2 ^ y.n) :
    primes.ct_bytes pin ⦃ r => r.val = 8 * y.digestWords ⦄ := by
  refine WP.spec_mono (hp.pinIs hm (S := Aggregate.Flat3.digestOf y 0 s (fun _ => []) 0 []) rfl rfl rfl h1 h2).1.ct_bytes fun r hr => ?_
  rw [hr]
  by_cases e : y.spare = 0 <;> simp [Aggregate.Flat3.digestOf, Aggregate.Flat.digestWords, Sys.digestWords, e]

theorem parse_spec (form : pins.Form) (o : Slice U8) (nk : Usize) (hk : nk.val ≤ 1024) :
    object.Object.parse form o nk ⦃ r => let s := signersOf nk.val (bytes o.val)
      match r with
      | .Ok x => Laid nk.val (bytes o.val) ∧ ∃ y, Chosen x.pin form #s y ∧ x.indices.val.map (·.val) = s.sort (· ≤ ·) ∧
        x.bitmap.val = o.val.take (8 * mapWords nk.val) ∧
        Parted x (o.val.drop (8 * mapWords nk.val)) (clearOf form #s) (8 * y.digestWords) (mostOf y form)
      | .Err .Length => ¬ Laid nk.val (bytes o.val)
      | .Err .Unsupported => Laid nk.val (bytes o.val) ∧ s = ∅
      | .Err _ => False ⦄ := by
  unfold object.Object.parse
  refine WP.spec_bind (bitmap_spec o nk (by omega)) fun r hr => ?_
  cases r with
  | Err e => obtain ⟨rfl, h⟩ := hr; simpa [branch_err, residual_err] using h
  | Ok bm =>
    obtain ⟨hl, hb⟩ := hr
    simp only [branch_ok, bind_tc_ok]
    refine WP.spec_bind (indices_spec o bm nk (by omega) hl hb) fun v hv => ?_
    have hc : v.val.length = #(signersOf nk.val (bytes o.val)) := by simpa using congrArg List.length hv
    have hs : #(signersOf nk.val (bytes o.val)) ≤ nk.val := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have hi : v.len.val = #(signersOf nk.val (bytes o.val)) := by simpa using hc
    refine WP.spec_bind (pin_spec form v.len (by omega)) fun p hp => ?_
    rw [hi] at hp
    cases p with
    | none => exact (WP.spec_ok _).2 ⟨hl, card_eq_zero.1 hp⟩
    | some p =>
      obtain ⟨h1, y, y1, y2, y3, y4⟩ := hp
      obtain ⟨k0, k1, k2, -⟩ := systems_counted form _ y2
      have hr : y.r ≤ 7 := by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at k2; omega
      dsimp only
      refine WP.spec_bind (most_front_spec p (by rw [y3.r]; omega)) fun i1 h1' => ?_
      unfold pins.level3.Pin.most_opening_words
      refine WP.spec_bind (most_opening_spec p 0#usize (al := aligning y form) (y3.layout y2) y3.schedule (by simp)
        (by rw [y3.kind]; cases form <;> simp [aligning, layoutOf]) (by rw [y3.rate, y3.queries]; exact k0)) fun i2 ⟨h2, h2'⟩ => ?_
      have e : i1.val + i2.val = mostOf y form := by
        rw [h1', h2', y3.r, y3.rate, y3.queries, hwords_eq]; rfl
      step as ⟨most, hm⟩
      have hbl : bm.length = 8 * mapWords nk.val := by
        have := hl.2.1
        simp only [Slice.length, hb, List.length_take, bytes_length] at this ⊢; omega
      refine WP.spec_bind (object_split_spec p o bm v most (y3.ct_bytes y2 h1 y4) ⟨by simpa using hl.1, hbl ▸ Dvd.intro _ rfl, Dvd.intro _ rfl⟩
        (by simpa [hbl] using hl.2.1) (by simp only [alloc.vec.Vec.length, hc]; omega)) fun x ⟨x1, x2, x3, x4⟩ => ?_
      rw [hbl, hm, e, y3.kind, show v.length = _ from hc] at x4
      exact (WP.spec_ok _).2 ⟨hl, y, x1 ▸ ⟨h1, y1, y2, y3, y4⟩, x2 ▸ hv, x3 ▸ hb, x4⟩

theorem statement_known_spec {st : statement.held.Statement} {S : Digested} (hst : StIs st true S) (hk : st.held.keys.length ≤ 1024)
    (hb : 8 ∣ st.bitmap.length ∧ st.bitmap.length ≤ 128) (hw : st.challenges.length = st.w1.length ∧ st.w1.length ≤ 1024) :
    st.words ⦃ v => wds v.val = .ofNat _ st.held.keys.length :: wordsOf (bytes st.bitmap.val) ++ .ofNat _ S.s ::
      (List.ofFn (fn st.held.digest : Fin 8 → Word) ++ ((st.mu.val.map fun a => bytes a.val).flatMap wordsOf ++
        ((List.range st.w1.length).flatMap (fun j => wordsOf (bytes st.challenges.val[j]!.val) ++ wordsOf (bytes st.w1.val[j]!.val)) ++
          wordsOf (bytes st.ct.val)))) ⦄ := by
  have hs : S.s ≤ 1024 := by
    have h1 := hst.pin.slots.2
    have h2 : 2 ^ S.n ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hst.pin.small
    unfold Digested.slots at h1; omega
  obtain ⟨c1, -⟩ := hst.ct rfl
  have c2 : st.ct.length ≤ 8 * 5248 := by rw [c1]; unfold Aggregate.Flat.digestWords; split <;> omega
  have hm := hst.mu.1
  have mx := Usize.cMax_bound.1
  have cm : UScalar.cMax .Usize = 2 ^ 32 - 1 := rfl
  have cast (x : Usize) (h : x.val ≤ 1024) : wd (UScalar.cast .U64 x) = .ofNat _ x.val :=
    Fin.ext (by rw [wd_val, UScalar.cast_val_eq]; rfl)
  have len {v : alloc.vec.Vec U64} {l : List Word} (h : wds v.val = l) : v.length = l.length := by rw [← h, wds_length]
  have lw (b : List U8) : (wordsOf (bytes b)).length = (b.length + 7) / 8 := by rw [Math.Check.length_wordsOf, bytes_length]
  have flat {α : Type} (l : List α) (f : α → List Word) (k : ℕ) (h : ∀ a, (f a).length = k) : (l.flatMap f).length = k * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring
  unfold statement.held.Statement.words keys.Held.impl.keys keys.Held.impl.digest
  simp only [lift, bind_tc_ok]
  step as ⟨o, ho⟩
  have lo : o.length = 1 := by simp [ho]
  refine WP.spec_bind (put_words_spec o st.bitmap hb.1 (by omega)) fun o1 h1 => ?_
  refine WP.spec_bind hst.count_spec fun i hi => ?_
  have l1 : o1.val.length ≤ 129 := by
    have := len h1; have := hb.2
    simp only [List.length_append, wds_length, lw, alloc.vec.Vec.length, Slice.length] at *; omega
  step as ⟨o2, h2⟩
  have l2 : o2.val.length ≤ 130 := by simp [h2]; omega
  refine WP.spec_bind (Rust.extend_spec' _ (fun _ => rfl) o2 _ (by simp; omega)) fun o3 h3 => ?_
  have l3 : o3.val.length ≤ 138 := by simp [h3]; omega
  refine WP.spec_bind (put_representatives_spec o3 st.mu (by simp only [alloc.vec.Vec.length]; omega)) fun o4 h4 => ?_
  have l4 : o4.val.length ≤ 138 + 8 * 1024 := by
    have := len h4
    rw [List.length_append, wds_length, List.flatMap_map, flat _ _ 8 fun a => by rw [lw]; simp] at this
    simp only [alloc.vec.Vec.length, Slice.length] at *; omega
  refine WP.spec_bind (put_clear_spec o4 _ _ hw.1 (by simp only [alloc.vec.Vec.length]; omega)) fun o5 h5 => ?_
  have l5 : o5.val.length ≤ 2 ^ 21 := by
    have := len h5
    rw [List.length_append, wds_length, flat _ _ 102 fun a => by rw [List.length_append, lw, lw]; simp, List.length_range] at this
    simp only [alloc.vec.Vec.length] at *; omega
  refine WP.spec_mono (put_words_spec o5 st.ct (c1 ▸ Dvd.intro _ rfl) (by simp only [alloc.vec.Vec.length]; omega)) fun v hv => ?_
  have hd : wds st.held.digest.val = List.ofFn (fn st.held.digest : Fin 8 → Word) :=
    List.ext_getElem (by simp) fun j a _ => by
      rw [List.getElem_ofFn, fn, getElem!_pos st.held.digest.val j (by simpa using a)]; simp only [wds, List.getElem_map]
  rw [hv, h5, h4, h3, h2, ← hd, ← hi, ← cast i (by omega)]
  have ek := cast st.held.keys.deref.len (by simpa using hk)
  simp only [wds, List.map_append, List.map_cons, List.map_nil] at h1 ⊢
  rw [h1, ho]
  simp [ek]

end Refine.Flat203.Code
