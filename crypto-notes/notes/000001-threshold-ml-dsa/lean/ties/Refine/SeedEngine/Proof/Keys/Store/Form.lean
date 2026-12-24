import Refine.SeedEngine.Proof.Keys.Terms
/-! # The stored form as a list: its length, and that it fixes the keys -/
noncomputable section
namespace Refine.SeedEngine.Proof.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

abbrev Key := Array U8 32#usize
abbrev Id := Array U8 64#usize
/-- Keys end to end. -/
def flat (l : List Key) : List U8 := l.flatMap (·.val)
theorem flat_append (a b : List Key) : flat (a ++ b) = flat a ++ flat b := List.flatMap_append
theorem flat_one (a : Key) : flat [a] = a.val := by simp [flat]
theorem flat_cons (a : Key) (l : List Key) : flat (a :: l) = a.val ++ flat l := rfl
theorem flat_length (l : List Key) : (flat l).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [flat_cons, List.length_append, ih, List.length_cons, show a.val.length = 32 from a.property]; omega
theorem flat_bytes (l : List Key) : (l.map fun a => bytes a.val).flatten = bytes (flat l) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [flat_cons, List.map_cons, List.flatten_cons, ih, bytes_append]
theorem flat_inj {a b : List Key} (h : flat a = flat b) : a = b := by
  induction a generalizing b with
  | nil =>
    have := congrArg List.length h
    rw [flat_length, flat_length] at this
    exact (List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at this; omega)).symm
  | cons x a ih =>
    cases b with
    | nil =>
      have := congrArg List.length h
      rw [flat_length, flat_length] at this
      simp at this
    | cons y b =>
      obtain ⟨e, e'⟩ := List.append_inj h (x.property.trans y.property.symm)
      rw [Aeneas.Std.Array.ext _ _ e, ih e']
theorem flat_chunks (l : List Key) (y : List U8) (hy : y.length = 32 * l.length)
    (h : ∀ i (hi : i < l.length), (l[i]'hi).val = (y.drop (32 * i)).take 32) : flat l = y := by
  induction l generalizing y with
  | nil => exact (List.eq_nil_of_length_eq_zero hy).symm
  | cons a l ih =>
    rw [flat_cons, ih (y.drop 32) (by rw [List.length_drop, hy, List.length_cons]; omega) fun i hi => by
      rw [List.drop_drop, show 32 + 32 * i = 32 * (i + 1) by omega]
      exact h (i + 1) (by simpa using hi)]
    have := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, List.drop_zero] at this
    rw [this, List.take_append_drop]
theorem erase_next {α : Type} (l : List α) (k me : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).eraseIdx me = (l.take k).eraseIdx me ++ if k = me then [] else [l[k]'hk] := by
  have len : (l.take k).length = k := by rw [List.length_take]; omega
  rw [List.take_succ_eq_append_getElem hk]
  rcases lt_trichotomy me k with c | rfl | c
  · rw [List.eraseIdx_append_of_lt_length (by omega), if_neg (by omega)]
  · rw [List.eraseIdx_append_of_length_le (by omega), List.eraseIdx_of_length_le (l := l.take me) (by omega), len]; simp
  · rw [List.eraseIdx_of_length_le (by simp; omega), List.eraseIdx_of_length_le (by omega), if_neg (by omega)]

/-- The first 132 bytes. -/
def head (t : keys.Terms) (me : ℕ) (id : List U8) : Common.Bytes := termBytes t ++ le 1 me ++ bytes id
/-- The byte with the number. -/
def mark (k : keys.Keys) : ℕ := k.me.val + if k.tag.digest.val = [] then 0 else 128
theorem laid_eq (k : keys.Keys) (id : List U8) : laidOut k (bytes id) = head k.terms (mark k) id ++
    bytes (flat (k.pairs.val.eraseIdx k.me.val) ++ flat k.seeds.val ++ flat k.covers.val) := by
  simp only [laidOut, head, mark, keyList, List.eraseIdx_map, flat_bytes, bytes_append, List.append_assoc]
theorem head_length (t : keys.Terms) (me : ℕ) (id : Array U8 64#usize) : (head t me id.val).length = 132 := by
  simp [head, termBytes_length]
theorem originBytes_length (o : keys.Origin) : (originBytes o).length = 65 := by cases o <;> simp [originBytes]
theorem originBytes_inj : Function.Injective originBytes := by
  rintro (_ | a) (_ | b) e
  · rfl
  · exact absurd (congrArg List.head? e) (by simp [originBytes])
  · exact absurd (congrArg List.head? e) (by simp [originBytes])
  · rw [Aeneas.Std.Array.ext _ _ (bytes_injective (List.cons.inj e).2)]

theorem run_named {k : keys.Keys} (h1 : k.origin = .Run) (h2 : k.salt = Array.repeat 64#usize 0#u8) : NameFits k := by
  rw [NameFits, h1, h2]
  simp [bytes]
  rfl
theorem sets_without (n f j : ℕ) : sets n f (2 ^ j) = (sets n f 0).filter (!·.testBit j) := by
  unfold sets
  rw [List.filter_filter]
  refine List.filter_congr fun U _ => ?_
  rw [Nat.and_two_pow]
  cases U.testBit j <;> simp
theorem fit_iff (k : keys.Keys) : Fit k ↔ FitBy none k := by
  constructor
  · intro h
    obtain ⟨a, b, c, d⟩ := h.tag
    exact ⟨by simp, h.valid, h.me, h.pairs, h.own, h.sets.trans (sets_without ..), h.seeds, h.crews, h.covers,
      ⟨by rw [a]; rfl, b, c, by rw [d]; rfl⟩, h.named, h.plain⟩
  · intro h
    obtain ⟨a, b, c, d⟩ := h.tag
    exact ⟨h.serves, h.me, h.pairs, h.own, h.sets.trans (sets_without ..).symm, h.seeds, h.crews, h.covers,
      ⟨bytes_injective a, b, c, List.map_eq_nil_iff.1 d⟩, h.named, h.plain⟩
theorem _root_.Refine.SeedEngine.marked_of_plain {k : keys.Keys} (h : k.«seal» = none) : Marked k := by simp [Marked, h]
theorem _root_.Refine.SeedEngine.markOf_plain {k : keys.Keys} (h : k.«seal» = none) (l) : markOf k l = [] := by simp [markOf, h]
theorem _root_.Refine.SeedEngine.tape_plain {k : keys.Keys} (h : k.«seal» = none) (l s x) : tape k l s x = padTape k l s x := by
  rw [tape, markOf_plain h, List.nil_append]
theorem _root_.Refine.SeedEngine.printOf_plain {k : keys.Keys} (h : k.«seal» = none) : printOf k = none := by simp [printOf, h]
theorem _root_.Refine.SeedEngine.Fit.marked {k : keys.Keys} (h : Fit k) : Marked k := marked_of_plain h.plain
theorem _root_.Refine.SeedEngine.FitBy.marked {on} {k : keys.Keys} (h : FitBy on k) : Marked k := marked_of_plain h.plain
theorem _root_.Refine.SeedEngine.Fit.either {k : keys.Keys} (h : Fit k) : Either k :=
  ⟨{ h with plain := rfl }, h.marked, by simp [h.plain]⟩
instance {k : keys.Keys} : Coe (Fit k) (Either k) := ⟨Fit.either⟩
theorem _root_.Refine.SeedEngine.Fit.by {k : keys.Keys} (h : Fit k) : FitBy none k := (fit_iff k).1 h
theorem _root_.Refine.SeedEngine.Kin.Serves.valid {t on} (h : Kin.Serves t on) : Valid t := by
  cases on
  exacts [h, h.1]
theorem _root_.Refine.SeedEngine.FitBy.valid {on k} (h : FitBy on k) : Valid k.terms := h.serves.valid
theorem rising_length {l : List ℕ} {m : ℕ} (h : l.Pairwise (· < ·)) (hm : ∀ x ∈ l, x < m) : l.length ≤ m := by
  have := (List.subperm_of_subset (h.imp ne_of_lt) fun x hx => List.mem_range.2 (hm x hx)).length_le
  rwa [List.length_range] at this
theorem setsOn_length {t on} (kin : ∀ F ∈ on, Kin.Ok F) (h : Kin.Serves t on) : (Kin.setsOn t on).length ≤ 2 ^ 31 := by
  have n := h.valid.2.2.1
  cases on with
  | none => exact (sets_le ..).trans (Nat.pow_le_pow_right (by norm_num) n)
  | some F =>
    have K := kin F rfl
    exact (rising_length K.rising.1 fun x hx => (K.rising.2 x hx).1).trans (Nat.pow_le_pow_right (by norm_num) (by have := K.sizes; omega))
theorem covers_le (t : keys.Terms) : (covers t).length ≤ 2 ^ t.n.val := (List.length_filter_le ..).trans (by simp)
theorem crewsOn_length {t on} (h : Kin.Serves t on) : (Kin.crewsOn t on).length ≤ 2 ^ 31 := by
  have p : 2 ^ t.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) h.valid.2.2.1
  cases on with
  | none => exact (covers_le t).trans p
  | some F =>
    unfold Kin.crewsOn
    dsimp only
    split
    exacts [(covers_le _).trans p, by simp]
theorem sizes' {on k} (h : FitBy on k) : k.terms.n.val ≤ 31 ∧ k.seeds.val.length ≤ 2 ^ 31 ∧ k.covers.val.length ≤ 2 ^ 31 := by
  refine ⟨h.valid.2.2.1, ?_, ?_⟩
  · rw [h.seeds, ← nats_length, h.sets]; exact (List.length_filter_le ..).trans (setsOn_length h.kin h.serves)
  · rw [h.covers, ← nats_length, h.crews]; exact (List.length_filter_le ..).trans (crewsOn_length h.serves)
theorem tag_length {on k} (h : FitBy on k) : k.tag.digest.val.length = if on.isSome then 64 else 0 := by
  have := congrArg List.length h.tag.1
  cases on <;> simpa [Kin.familyOf] using this
theorem mark_eq {on k} (h : FitBy on k) : mark k = k.me.val + if on.isSome then 128 else 0 := by
  have := tag_length h
  unfold mark
  cases on
  · rw [if_pos (List.eq_nil_of_length_eq_zero this)]; rfl
  · rw [if_neg fun c => by rw [c] at this; simp at this]; rfl
theorem laid_length {on k} (h : FitBy on k) (id : Id) :
    (laidOut k (bytes id.val)).length = 132 + 32 * (k.terms.n.val - 1 + k.seeds.val.length + k.covers.val.length) := by
  have := h.me
  rw [laid_eq, List.length_append, head_length, bytes_length, List.length_append, List.length_append, flat_length, flat_length,
    flat_length, List.length_eraseIdx_of_lt (by rw [h.pairs]; exact h.me), h.pairs]
  omega
theorem sealOf_length (k : keys.Keys) : (sealOf k).length = 64 := by simp [sealOf, digest, Refine.Mldsa.read]
theorem body_length {on k} (h : FitBy on k) :
    (storedBody k).length = 132 + 32 * (k.terms.n.val - 1 + k.seeds.val.length + k.covers.val.length) + 129 := by
  rw [storedBody, List.length_append, List.length_append, laid_length h, originBytes_length]
  simp
theorem stored_length' {on k} (h : FitBy on k) :
    (stored k).length = 132 + 32 * (k.terms.n.val - 1 + k.seeds.val.length + k.covers.val.length) + 193 := by
  rw [stored, List.length_append, body_length h, sealOf_length]
theorem stored_length {k : keys.Keys} (h : Fit k) :
    (stored k).length = 132 + 32 * (k.terms.n.val - 1 + k.seeds.val.length + k.covers.val.length) + 193 := stored_length' h.by
theorem counts {k : keys.Keys} (h : Fit k) : k.seeds.val.length = (k.terms.n.val - 1).choose k.terms.f.val ∧
    k.covers.val.length = (coversOf k.terms k.me.val).length := by
  rw [h.seeds, h.covers, ← h.crews, ← sets_length _ _ _ h.valid.2.2.1 h.me, ← h.sets, nats_length, nats_length]
  exact ⟨rfl, rfl⟩

/-- The numbers fit their bytes. -/
def Narrow (t : keys.Terms) : Prop := t.n.val < 256 ∧ t.f.val < 256 ∧ 1 ≤ t.slots.val ∧ t.slots.val ≤ 128
theorem narrow {t : keys.Terms} (h : Valid t) : Narrow t := by
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  unfold Narrow
  omega
theorem le_one_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : le 1 a = le 1 b) : a = b := by
  have := congrArg number h
  rwa [number_le, number_le, pow_one, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem termBytes_inj {t t' : keys.Terms} (h : Narrow t) (h' : Narrow t') (e : termBytes t = termBytes t') : t = t' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := h'
  rw [termBytes_eq, termBytes_eq] at e
  obtain ⟨e, e4⟩ := List.append_inj e (by simp)
  obtain ⟨e, e3⟩ := List.append_inj e (by simp)
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  have e3 := le_one_inj (by split <;> omega) (by split <;> omega) e3
  obtain ⟨n, f, a, l, s⟩ := t
  obtain ⟨n', f', a', l', s'⟩ := t'
  dsimp only at *
  obtain rfl : n = n' := UScalar.eq_of_val_eq (le_one_inj h1 g1 e1)
  obtain rfl : f = f' := UScalar.eq_of_val_eq (le_one_inj h2 g2 e2)
  obtain rfl : a = a' := Aeneas.Std.Array.ext _ _ (bytes_injective e4)
  obtain rfl : s = s' := UScalar.eq_of_val_eq (by split_ifs at e3 <;> omega)
  cases l <;> cases l' <;> simp at e3 ⊢
theorem head_inj {t t' : keys.Terms} {me me' : ℕ} {a a' : Id} {r r' : Common.Bytes} (h : Narrow t) (h' : Narrow t')
    (hm : me < 256) (hm' : me' < 256) (e : head t me a.val ++ r = head t' me' a'.val ++ r') : t = t' ∧ me = me' ∧ a = a' ∧ r = r' := by
  obtain ⟨e, e4⟩ := List.append_inj e (by rw [head_length, head_length])
  obtain ⟨e, e3⟩ := List.append_inj e (by simp [termBytes_length])
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [termBytes_length])
  exact ⟨termBytes_inj h h' e1, le_one_inj hm hm' e2, Aeneas.Std.Array.ext _ _ (bytes_injective e3), e4⟩
theorem nats_inj {a b : alloc.vec.Vec U32} (h : nats a.val = nats b.val) : a = b :=
  alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) h)

theorem tag_ext {a b : keys.Tag} (h1 : a.digest.val = b.digest.val) (h2 : a.cheaters = b.cheaters) (h3 : a.signers.val = b.signers.val)
    (h4 : a.signed.val = b.signed.val) : a = b := by
  obtain ⟨_, _, _, _⟩ := a
  obtain ⟨_, _, _, _⟩ := b
  dsimp only at *
  rw [alloc.vec.Vec.ext _ _ h1, h2, UScalar.eq_of_val_eq h3, alloc.vec.Vec.ext _ _ h4]

theorem laid_inj {on k k'} {a a' : Id} (h : FitBy on k) (h' : FitBy on k') (e : laidOut k (bytes a.val) = laidOut k' (bytes a'.val)) :
    a = a' ∧ k' = { k with «name» := k'.«name», origin := k'.origin, salt := k'.salt } := by
  have m := h.me
  have m' := h'.me
  have n := h.valid.2.2.1
  have n' := h'.valid.2.2.1
  rw [laid_eq, laid_eq, mark_eq h, mark_eq h'] at e
  obtain ⟨e1, e2, e3, e4⟩ := head_inj (narrow h.valid) (narrow h'.valid) (by split <;> omega) (by split <;> omega) e
  have e2 : k.me.val = k'.me.val := by omega
  have p := h.pairs
  have p' := h'.pairs
  have own := h.own.trans h'.own.symm
  have s := nats_inj (h.sets.trans (by rw [e1, e2, h'.sets]))
  have w := nats_inj (h.crews.trans (by rw [e1, e2, h'.crews]))
  rw [← e1] at p'
  rw [← e2] at e4 own
  obtain ⟨e4, e6⟩ := List.append_inj' (bytes_injective e4) (by rw [flat_length, flat_length, h.covers, h'.covers, w])
  obtain ⟨e4, e5⟩ := List.append_inj' e4 (by rw [flat_length, flat_length, h.seeds, h'.seeds, s])
  have lp : k.me.val < k.pairs.val.length := by omega
  have lp' : k.me.val < k'.pairs.val.length := by omega
  have pairs : k.pairs.val = k'.pairs.val := by
    have a : k.pairs.val[k.me.val] = k'.pairs.val[k.me.val] := Aeneas.Std.Array.ext _ _ (by simpa [keyList, lp, lp'] using own)
    rw [← List.insertIdx_eraseIdx_getElem lp, ← List.insertIdx_eraseIdx_getElem lp', flat_inj e4, a]
  have tag : k.tag = k'.tag := by
    obtain ⟨a1, a2, a3, a4⟩ := h.tag
    obtain ⟨b1, b2, b3, b4⟩ := h'.tag
    exact tag_ext (bytes_injective (a1.trans b1.symm)) (by rw [a2, b2, e1]) (a3.trans b3.symm)
      (congrArg (·.val) (nats_inj (by rw [a4, b4, e2])))
  refine ⟨e3, ?_⟩
  have plain := h.plain.trans h'.plain.symm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := k'
  dsimp only at *
  rw [plain, e1, UScalar.eq_of_val_eq e2, alloc.vec.Vec.ext _ _ pairs, s, alloc.vec.Vec.ext _ _ (flat_inj e5), w,
    alloc.vec.Vec.ext _ _ (flat_inj e6), tag]
theorem stored_inj' {on k k'} (h : FitBy on k) (h' : FitBy on k') (e : stored k = stored k') : k = k' := by
  obtain ⟨e, -⟩ := List.append_inj' e (by rw [sealOf_length, sealOf_length])
  obtain ⟨e, e3⟩ := List.append_inj' e (by simp)
  obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [originBytes_length, originBytes_length])
  obtain ⟨a, b⟩ := laid_inj h h' e1
  rw [b, ← a, ← originBytes_inj e2, ← Aeneas.Std.Array.ext _ _ (bytes_injective e3)]
theorem stored_inj {k k' : keys.Keys} (h : Fit k) (h' : Fit k') (e : stored k = stored k') : k = k' := stored_inj' h.by h'.by e

end Refine.SeedEngine.Proof.Store
