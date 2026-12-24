import Refine.Flat203.Proof.Own.Rest
import Refine.Flat203.Proof.Own.Context
import Refine.Flat203.Proof.Model.Parts
/-! # verify returns the verdict of the model -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Classical Finset Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Flat3 (Sys Srt Val cv)
open Aggregate.Flat (Addr addr Digested digestWords)
open Aggregate.Flat.Ring (Stream)
open Aggregate.Reader (wordsOf cut Nw)
open Common (Bytes)
variable {pks : List Bytes} {text : ℕ → Bytes} {o : Bytes} {form : pins.Form} {pin : pins.Pin} {y : Sys}

/-- The statement and the proof that an object gives in the form. -/
abbrev partsOf (pks : List Bytes) (text : ℕ → Bytes) (o : Bytes) (form : pins.Form) :=
  shownAt pks text o (96 * clearOf form #(signersOf pks.length o))
/-- The pairs of the streams. -/
abbrev pairsOf (T : Addr → Stream) := Aggregate.Streams.matrices Aggregate.Flat.Ring.source T

theorem Chosen.words {s : ℕ} (h : Chosen pin form s y) : y.digestWords = digestWords (decide (s + 10 ≤ 1024)) ∧
    decide (y.spare ≠ 0) = decide (s + 10 ≤ 1024) := by
  obtain ⟨-, -, -, -, -, k⟩ := systems_counted form _ h.2.2.1
  have : y.spare = 0 ↔ ¬ s + 10 ≤ 1024 := k.trans (by cases form <;> simp only [byteOf] <;> split_ifs <;> omega)
  by_cases e : s + 10 ≤ 1024 <;> simp [Sys.digestWords, digestWords, this, e]
theorem byte_whole (x : Aggregate.Flat.Shown) : (Aggregate.Flat3.byte x).val = byteOf .Whole #x.signers := by
  unfold Aggregate.Flat3.byte byteOf; split_ifs <;> rfl
theorem byte_half (x : Aggregate.Half.Shown) : x.byte.val = byteOf .Half #x.signers := by
  unfold Aggregate.Half.Shown.byte Aggregate.Flat3.byte byteOf; split_ifs <;> rfl

theorem words_le (y : Sys) : y.digestWords ≤ 5248 := by unfold Sys.digestWords; split <;> omega
theorem flat_length {α β : Type} (f : α → List β) {k : ℕ} : ∀ l : List α, (∀ a ∈ l, (f a).length ≤ k) → (l.flatMap f).length ≤ k * l.length
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have := flat_length f l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := h a List.mem_cons_self
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem known_le {a b : Word} {f : ℕ → Word} {d : Fin 8 → Word} {mu : ℕ → List Word} {ix : ℕ → ℕ} {nk s : ℕ} {clear ct : List Word}
    (hm : ∀ i, (mu i).length = 8) (hk : nk ≤ 1024) (hs : s ≤ 1024) (hc : clear.length ≤ 102 * 1024) (ht : ct.length ≤ 5248) :
    (a :: (List.range ((nk + 63) / 64)).map f ++ b :: (List.ofFn d ++ ((List.range s).flatMap (fun j => mu (ix j)) ++ (clear ++ ct)))).length
      ≤ 150000 := by
  have := flat_length (fun j => mu (ix j)) (List.range s) fun j _ => (hm _).le
  simp only [List.length_append, List.length_cons, List.length_map, List.length_range, List.length_ofFn] at this ⊢
  omega

variable {G : Keyed.In → Val} {T : Addr → Stream}
/-- The model accepts only a digest and a proof of the lengths that the code takes. -/
theorem passed_lengths (hc : Chosen pin form #(signersOf pks.length o) y) (h : Keyed.Passed pks text o G T form) :
    (partsOf pks text o form).1.ct.length = y.digestWords ∧ (partsOf pks text o form).2.length ≤ mostOf y form := by
  obtain ⟨h1, y1, y2, y3, y4⟩ := hc
  cases form with
  | Whole =>
    have k := accepts_whole G (pairsOf T) (partsOf pks text o .Whole).2 (partsOf pks text o .Whole).1 (byte_whole _ ▸ y1)
      (byte_whole _ ▸ y2) (y3.pinIs y2 rfl rfl rfl h1 y4).2
    exact ⟨(k.1.1 h).1.2.2, k.2 h⟩
  | Half =>
    have k := accepts_half G (pairsOf T) (halfOf pks text o).2 (halfOf pks text o).1 (byte_half _ ▸ y1)
      (byte_half _ ▸ y2) (y3.pinIs y2 rfl rfl rfl h1 y4).2
    exact ⟨(k.1.1 h).1.2.2.1, k.2 h⟩

variable {R : Type} (rn : run.Runner R) (u : R) {st : statement.held.Statement} {proof : Slice U64}

/-- What the earlier steps of verify give on the statement and the proof. -/
structure Given (G : Keyed.In → Val) (T : Addr → Stream) (pks : List Bytes) (text : ℕ → Bytes) (o : Bytes) (form : pins.Form) (y : Sys)
    (st : statement.held.Statement) (proof : Slice U64) : Prop where
  held : Keyed.IsHeld G T pks st.held
  laid : Laid pks.length o
  chosen : Chosen st.pin form #(signersOf pks.length o) y
  placed : Placed T pks (signersOf pks.length o)
  indices : st.indices.val.map (·.val) = (signersOf pks.length o).sort (· ≤ ·)
  bitmap : bytes st.bitmap.val = o.take (8 * mapWords pks.length)
  mu : st.mu.val.map (fun a => bytes a.val) =
    (List.range #(signersOf pks.length o)).map fun j => repOf pks text (indexOf (signersOf pks.length o) j)
  challenges : st.challenges.val.map (fun a => bytes a.val) = (List.range st.w1.length).map fun j =>
    Fips204.real.h (repOf pks text (indexOf (signersOf pks.length o) j) ++ bytes st.w1.val[j]!.val) 48
  w1 : st.w1.length = clearOf form #(signersOf pks.length o) ∧ ∀ j < st.w1.length,
    bytes st.w1.val[j]!.val = (o.drop (8 * mapWords pks.length + 768 * j)).take 768
  ct : st.ct.length = 8 * y.digestWords ∧ wordsOf (bytes st.ct.val) = (partsOf pks text o form).1.ct
  proof : wds proof.val = (partsOf pks text o form).2 ∧ proof.length ≤ 60000

variable (h : Given G T pks text o form y st proof)
include h
theorem Given.count : #(signersOf pks.length o) ≤ 1024 :=
  ((card_le_card (filter_subset _ _)).trans_eq (card_range _)).trans h.held.1.2.1
theorem Given.stIs : StIs st true (wholeData (pairsOf T) y (partsOf pks text o form).1) := by
  obtain ⟨h1, y1, y2, y3, y4⟩ := h.chosen
  obtain ⟨w1, w2⟩ := h.chosen.words
  refine stIs_of (y3.pinIs y2 rfl rfl rfl h1 y4).1 ⟨rfl, fun j hj => if_pos hj, fun j hj k i => if_pos hj, fun _ a j hj t => if_pos hj,
    fun j hj i => congrFun (if_pos hj) i, fun _ => ⟨?_, ?_⟩⟩ h.held.2.1 h.indices (filter_subset _ _) (fun _ => h.placed) h.mu
  · rw [bytes_length]
    exact h.ct.1.trans (congrArg (8 * ·) (w1.trans (congrArg digestWords w2.symm)))
  · rw [h.ct.2]; rfl
theorem Given.sized : let x := (partsOf pks text o form).1
    x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧ x.ct.length = y.digestWords :=
  ⟨shown_sized h.held.1 (card_pos.1 h.chosen.1).ne_empty, h.placed.1, by
    rw [← h.ct.2, words_length, bytes_length, show st.ct.val.length = _ from h.ct.1]; omega⟩
/-- The known words, with the words clear of the half form. -/
theorem Given.known [X : Ext] {clear : List Word} (hc : (List.range st.w1.length).flatMap (fun j =>
      wordsOf (bytes st.challenges.val[j]!.val) ++ wordsOf (bytes st.w1.val[j]!.val)) = clear) :
    let x := (partsOf pks text o form).1
    st.words ⦃ v => wds v.val = .ofNat _ x.keys.length :: (List.range ((x.keys.length + 63) / 64)).map (fun a =>
      (.ofNat _ (∑ b ∈ range 64, if 64 * a + b ∈ x.signers then 2 ^ b else 0) : Word)) ++ .ofNat _ #x.signers ::
      (List.ofFn (cv (G (none, .keys x.words))) ++ ((List.range #x.signers).flatMap (fun j => x.mu (x.index j)) ++ (clear ++ x.ct))) ⦄ := by
  have lk : st.held.keys.length = pks.length := h.held.2.1.length_eq.symm
  have hn := h.held.1.2.1
  have lb : st.bitmap.length = 8 * mapWords pks.length := by
    have := congrArg List.length h.bitmap
    rw [bytes_length, List.length_take, min_eq_left h.laid.2.1] at this
    exact this
  have lc : st.challenges.length = st.w1.length := by simpa using congrArg List.length h.challenges
  have := h.count
  refine WP.spec_mono (statement_known_spec h.stIs (by omega) ⟨lb ▸ Dvd.intro _ rfl, by rw [lb, mapWords]; omega⟩
    ⟨lc, by rw [h.w1.1]; cases form <;> simp only [clearOf] <;> omega⟩) fun v hv => ?_
  rw [hv, lk, h.bitmap, bitmap_words h.laid, h.held.2.2, h.mu, hc, h.ct.2, List.flatMap_map]
  rfl
theorem Given.room {known : List Word} (hk : known.length ≤ 150000) : known.length + proof.length + 1000 ≤ Nw := by
  have := h.proof.2
  show _ ≤ 2 ^ 18
  omega

omit h in
theorem check_whole [X : Ext] (hU : Keyed.Under X G T) (h : Given G T pks text o .Whole y st proof) : held.level3.check rn st proof u ⦃ r =>
    match r with | .Ok _ => Keyed.Passed pks text o G T .Whole | .Err _ => ¬ Keyed.Passed pks text o G T .Whole ⦄ := by
  obtain ⟨h1, y1, y2, y3, y4⟩ := h.chosen
  have hst := h.stIs
  have w0 : st.w1.length = 0 := h.w1.1
  have hs := h.sized
  have hw := h.known (clear := []) (by rw [w0]; rfl)
  have hp := h.proof.1
  have hF := (y3.pinIs y2 (S := wholeData (pairsOf T) y (partsOf pks text o .Whole).1) rfl rfl rfl h1 y4).2
  have k := (accepts_whole G (pairsOf T) (partsOf pks text o .Whole).2 _ (byte_whole _ ▸ y1) (byte_whole _ ▸ y2) hF).1
  have eb : byte st.pin.byte = Aggregate.Flat3.byte (partsOf pks text o .Whole).1 := 
    Fin.ext (y3.byte.trans (byte_whole (partsOf pks text o .Whole).1).symm)
  have lk : (Aggregate.Flat3.known (partsOf pks text o .Whole).1 (G (none, .keys (partsOf pks text o .Whole).1.words))).length ≤ 150000 :=
    known_le (clear := []) Aggregate.Flat.mu_length h.held.1.2.1 h.count (by simp) (hs.2.2 ▸ words_le y)
  refine WP.spec_mono (whole_check (g := G ∘ Aggregate.Outer.keyCell _) (heldCtx hU.2.2 _).rounds (heldCtx hU.2.2 _).trees rn u hw
    (held_key hU.2.2 _ (lk.trans (by decide))) (h.room lk) ⟨hU.1, hU.2.1⟩ hst y3 y2 rfl w0) fun r hr => ?_
  rw [eb, hp] at hr
  cases r with
  | Ok _ => exact k.2 ⟨hs, hr⟩
  | Err _ => exact fun p => hr (k.1 p).2

omit h in
theorem check_half [X : Ext] (hU : Keyed.Under X G T) (h : Given G T pks text o .Half y st proof) (hlen : 8 * mapWords pks.length +
    768 * #(signersOf pks.length o) ≤ o.length) : held.level3.check rn st proof u ⦃ r =>
    match r with | .Ok _ => Keyed.Passed pks text o G T .Half | .Err _ => ¬ Keyed.Passed pks text o G T .Half ⦄ := by
  obtain ⟨h1, y1, y2, y3, y4⟩ := h.chosen
  have hst := h.stIs
  set x := (halfOf pks text o).1
  have w0 : st.w1.length = #x.signers := h.w1.1
  have lc : st.challenges.length = st.w1.length := by simpa using congrArg List.length h.challenges
  have ew (j : ℕ) (hj : j < #x.signers) : bytes st.w1.val[j]!.val = x.w₁ (x.index j) := by
    rw [h.w1.2 j (w0 ▸ hj)]
    exact congrArg (fun r => (o.drop (8 * mapWords pks.length + 768 * r)).take 768) (Aggregate.Flat.rank_index hj).symm
  have ec (j : ℕ) (hj : j < #x.signers) : bytes st.challenges.val[j]!.val = x.tilde (x.index j) := by
    have hl : j < st.challenges.val.length := by rw [show st.challenges.val.length = _ from lc, w0]; exact hj
    have := congrArg (·[j]?) h.challenges
    simp only [List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem?_range (w0 ▸ hj), Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos _ j hl, this, ew j hj]
    rfl
  have eb : byte st.pin.byte = x.byte := Fin.ext (y3.byte.trans (byte_half x).symm)
  have k := (accepts_half G (pairsOf T) (halfOf pks text o).2 x (byte_half _ ▸ y1) (byte_half _ ▸ y2)
    (y3.pinIs y2 rfl rfl rfl h1 y4).2).1
  set known := x.known (G (none, .keys x.words))
  have lw (i : ℕ) (hi : i ∈ x.signers) : (x.w₁ i).length = 768 := by
    have : x.rank i < #(signersOf pks.length o) := (Aggregate.Flat.index_rank hi).1
    show ((o.drop (8 * mapWords pks.length + 768 * x.rank i)).take 768).length = 768
    rw [List.length_take, List.length_drop]; omega
  have hcl : (List.range st.w1.length).flatMap (fun j => wordsOf (bytes st.challenges.val[j]!.val) ++ wordsOf (bytes st.w1.val[j]!.val)) =
      (List.range #x.signers).flatMap fun j => wordsOf (x.tilde (x.index j)) ++ wordsOf (x.w₁ (x.index j)) := by
    rw [w0]
    exact List.flatMap_congr fun j hj => by rw [ec j (List.mem_range.1 hj), ew j (List.mem_range.1 hj)]
  have lk : known.length ≤ 150000 := known_le Aggregate.Flat.mu_length h.held.1.2.1 h.count (by
    have := flat_length (k := 102) (fun j => wordsOf (bytes st.challenges.val[j]!.val) ++ wordsOf (bytes st.w1.val[j]!.val))
      (List.range st.w1.length) fun j _ => by rw [List.length_append, words_length, words_length]; simp
    rw [hcl, List.length_range, w0] at this
    exact this.trans (Nat.mul_le_mul_left _ h.count)) (h.sized.2.2 ▸ words_le y)
  let H : Aggregate.Half.Data := { halfData (pairsOf T) y x with mu := (wholeData (pairsOf T) y x.toShown).mu }
  have hc : ClearIs st H := ⟨lc.trans w0, w0, fun j hj => ⟨fun u => by rw [ec j hj]; exact if_pos hj,
    fun a u => by rw [ew j hj]; exact congrFun (congrFun (if_pos hj) a) u⟩⟩
  have hb : Balls st H.s ↔ ∀ i ∈ x.signers, (x.w₁ i).length = 768 ∧ (Aggregate.Half.challenge (x.tilde i)).isSome := by
    refine ⟨fun b i hi => ⟨lw i hi, ?_⟩, fun b j hj => ?_⟩
    · obtain ⟨r1, r2⟩ := Aggregate.Flat.index_rank (x := x.toClaim) hi
      have := b _ r1
      rwa [ec _ r1, r2] at this
    · rw [ec j hj]
      exact (b _ (Aggregate.Flat.index_nth hj).2).2
  refine WP.spec_mono (half_check (g := G ∘ Aggregate.Outer.keyCell _) (heldCtx hU.2.2 _).rounds (heldCtx hU.2.2 _).trees rn u
    (known := known) (h.known hcl) (held_key hU.2.2 _ (lk.trans (by decide))) (h.room lk) (H := H) hst y3 y2 rfl hc) fun r hr => ?_
  rw [eb, h.proof.1, checkHalf_mu] at hr
  cases r with
  | Ok _ => exact k.2 ⟨⟨h.sized.1, h.sized.2.1, h.sized.2.2, hb.1 hr.1⟩, hr.2⟩
  | Err _ => exact fun p => hr ⟨hb.2 (k.1 p).1.2.2.2, (k.1 p).2⟩

omit h in
theorem keyed_verifies : Keyed.Verifies := by
  intro X G T hU pks kept hK M R tx rn u m count text kind object _ hR
  have lk : kept.keys.deref.len.val = pks.length := by simpa using hK.2.1.length_eq.symm
  have hn := hK.1.2.1
  unfold held.level3.verify keys.Held.impl.keys
  simp only [bind_tc_ok]
  refine WP.spec_bind (parse_spec kind object _ (by omega)) fun r hr => ?_
  rw [lk] at hr
  cases r with
  | Err e =>
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    cases e <;> first | exact hr.elim | exact if_pos hr | exact (if_neg (not_not.2 hr.1)).trans (if_pos (.inl hr.2))
  | Ok x =>
    obtain ⟨hl, y, hc, hi, hb, hp⟩ := hr
    obtain ⟨h1, y1, y2, y3, y4⟩ := hc
    have hne : signersOf pks.length (bytes object.val) ≠ ∅ := (card_pos.1 h1).ne_empty
    have hi' : x.indices.deref.val.map (·.val) = (signersOf pks.length (bytes object.val)).sort (· ≤ ·) := by rwa [Rust.deref_val]
    simp only [branch_ok, bind_tc_ok]
    refine WP.spec_bind (hashed_new_spec _ u (y3.pinIs y2 (S := Aggregate.Flat3.digestOf y 0 _ (fun _ => []) 0 []) rfl rfl rfl h1 y4).1
      rfl hK.2.1 hn hR hi' (filter_subset _ _) x.w1 x.ct (y3.ct_bytes y2 h1 y4)) fun r hr => ?_
    rw [y3.kind] at hr
    have tail (a : ¬ ∃ c ∈ count, c ≠ pks.length) {pl ac : Prop} : verdict pks.length (bytes object.val) count pl ac =
        if ¬ pl then .address else if ac then .accepted else .proof :=
      (if_neg (not_not.2 hl)).trans (if_neg (not_or.2 ⟨hne, a⟩))
    have lr : (object.val.drop (8 * mapWords pks.length)).length + 8 * mapWords pks.length = object.val.length ∧
        8 ∣ object.val.length := by
      have := hl.2.1
      have := hl.1
      simp only [bytes_length, List.length_drop] at *
      omega
    obtain ⟨p1, p2⟩ := shown_parts (pks := pks) (text := text) (o := bytes object.val) (a := 96 * clearOf kind #(signersOf pks.length (bytes object.val)))
    have ed : digestWords (partsOf pks text (bytes object.val) kind).1.rounded = y.digestWords := (Chosen.words ⟨h1, y1, y2, y3, y4⟩).1.symm
    rw [ed, ← Nat.mul_assoc, show 8 * 96 = 768 from rfl] at p1 p2
    have eo : (bytes object.val).drop (8 * mapWords pks.length) = bytes (object.val.drop (8 * mapWords pks.length)) := List.map_drop.symm
    have refused (a : ¬ ∃ c ∈ count, c ≠ pks.length) (b : Placed T pks (signersOf pks.length (bytes object.val))) (c : ¬ Keyed.Passed pks text (bytes object.val) G T kind) :
        verdict pks.length (bytes object.val) count (Placed T pks (signersOf pks.length (bytes object.val))) (Keyed.Passed pks text (bytes object.val) G T kind) = .proof := by
      rw [tail a, if_neg (not_not.2 b), if_neg c]
    cases r with
    | Err e =>
      simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      cases e with
      | Unsupported => exact (if_neg (not_not.2 hl)).trans (if_pos (.inr hr))
      | Address => exact (tail hr.1).trans (if_pos fun p => hr.2 fun _ => p)
      | Proof _ =>
        refine refused hr.1 (hr.2.1 rfl) fun p => hr.2.2 ?_
        have := (passed_lengths ⟨h1, y1, y2, y3, y4⟩ p).1
        rw [p1, words_length, List.length_take, List.length_drop, eo, bytes_length] at this
        have pos : 0 < y.digestWords := by unfold Sys.digestWords; split <;> omega
        rw [Parted, if_pos (by omega)] at hp
        exact ⟨hp.1, by rw [Slice.length, hp.2.2.1, List.length_take, List.length_drop]; omega⟩
      | _ => exact hr.elim
    | Ok hs =>
      obtain ⟨a1, a2, a3, a4⟩ := hr
      have fits : 768 * clearOf kind #(signersOf pks.length (bytes object.val)) + 8 * y.digestWords ≤
          (object.val.drop (8 * mapWords pks.length)).length := by
        by_contra e
        rw [Parted, if_neg e] at hp
        exact hp.2 a3
      rw [Parted, if_pos fits] at hp
      obtain ⟨q1, q2, q3, q4, q5⟩ := hp
      have lp : (partsOf pks text (bytes object.val) kind).2.length = ((object.val.drop (8 * mapWords pks.length)).length -
          (768 * clearOf kind #(signersOf pks.length (bytes object.val)) + 8 * y.digestWords)) / 8 := by
        rw [p2, words_length, List.length_drop, eo, bytes_length]; omega
      simp only [branch_ok, bind_tc_ok, need_eq]
      cases hlong : x.long with
      | true =>
        simp only [not_true, decide_false, Bool.false_eq_true, if_false, branch_err, bind_tc_ok, refused_err, WP.spec_ok]
        exact refused a1 (a2 rfl) fun p => by have := (passed_lengths ⟨h1, y1, y2, y3, y4⟩ p).2; have := q4.1 hlong; omega
      | false =>
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, if_true, branch_ok, bind_tc_ok, statement_new_eq]
        have ew : wds x.proof.deref.val = (partsOf pks text (bytes object.val) kind).2 := by
          rw [Rust.deref_val, q5 hlong, p2, eo]; exact congrArg wordsOf List.map_drop
        have h : Given G T pks text (bytes object.val) kind y ⟨x.pin, kept, x.bitmap, x.indices.deref, hs.mu.deref, x.w1, hs.challenges.deref, x.ct⟩
            x.proof.deref := ⟨hK, hl, ⟨h1, y1, y2, y3, y4⟩, a2 rfl, hi', hb ▸ List.map_take, by rw [Rust.deref_val]; exact a4.1,
          by rw [Rust.deref_val]; exact a4.2, ⟨q1, fun j hj => by
            rw [q2 j (q1 ▸ hj), ← List.drop_drop, eo]; simp only [bytes, List.map_take, List.map_drop]⟩,
          ⟨a3.2, by rw [q3, p1, eo]; simp only [bytes, List.map_take, List.map_drop]⟩, ew, by
            have : mostOf y kind ≤ 60000 := (systems_counted kind _ y2).2.1
            have := mt q4.2 (by simp [hlong])
            have := congrArg List.length ew
            simp only [wds_length, Slice.length] at *; omega⟩
        have : held.level3.check (run.Checked.Insts.Aggregate_flat_verify_203RunRunner rn)
            ⟨x.pin, kept, x.bitmap, x.indices.deref, hs.mu.deref, x.w1, hs.challenges.deref, x.ct⟩ x.proof.deref u ⦃ r =>
            match r with | .Ok _ => Keyed.Passed pks text (bytes object.val) G T kind | .Err _ => ¬ Keyed.Passed pks text (bytes object.val) G T kind ⦄ := by
          cases kind
          · exact check_whole _ u hU h
          · exact check_half _ u hU h (by simp only [clearOf, bytes_length] at *; omega)
        refine WP.spec_bind this fun r hr => ?_
        cases r with
        | Ok _ =>
          simp only [branch_ok, bind_tc_ok, WP.spec_ok]
          exact ⟨by rw [tail a1, if_neg (not_not.2 (a2 rfl)), if_pos hr], hi⟩
        | Err _ =>
          simp only [branch_err, bind_tc_ok, refused_err, WP.spec_ok]
          exact refused a1 (a2 rfl) hr
omit h in
theorem verifies : Verifies := Keyed.verifies_of keyed_verifies

end Refine.Flat203.Code
