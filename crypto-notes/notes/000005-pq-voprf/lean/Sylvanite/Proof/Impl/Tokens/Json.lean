import Sylvanite.Proof.Impl.Tokens.JsonLex
import Sylvanite.Proof.Math.Tokens.JsonRound
/-! The parser and the writer of json.rs compute their models. -/
open Aeneas Aeneas.Std sylvanite_tokens

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok
namespace Text
open Sylvanite.Tok.Json

attribute [-simp] bytesV_cons

def fieldV : json.Field → Field
  | .Absent => .absent
  | .Text s => .text (bytesV s.val)
  | .Num n => .num n.val
  | .Other => .other

def stackV (a : Array U8 128#usize) (d : Usize) : List ℕ := (a.val.take d.val).map (·.val)

def parV (p : json.Parser) : Parser :=
  ⟨p.next.val, stackV p.stack p.depth, p.outer.val, p.inner.val, fieldV p.uri, p.listed, fieldV p.kind, fieldV p.key,
    fieldV p.not_before, fieldV p.not_after, entriesV p.keys.val⟩

theorem length_stackV (a : Array U8 128#usize) (d : Usize) (h : d.val ≤ 128) : (stackV a d).length = d.val := by
  have : a.val.length = 128 := by simp
  simp [stackV, h]

@[step] theorem name_spec (s : Slice U8) : json.name s ⦃ r => r.val = nameOf (bytesV s.val) ⦄ := by
  have a : bytesV [105#u8, 115#u8, 115#u8, 117#u8, 101#u8, 114#u8, 45#u8, 114#u8, 101#u8, 113#u8, 117#u8, 101#u8,
    115#u8, 116#u8, 45#u8, 117#u8, 114#u8, 105#u8] = ascii "issuer-request-uri" := by decide
  have b : bytesV [116#u8, 111#u8, 107#u8, 101#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 115#u8] =
    ascii "token-keys" := by decide
  have c : bytesV [116#u8, 111#u8, 107#u8, 101#u8, 110#u8, 45#u8, 116#u8, 121#u8, 112#u8, 101#u8] =
    ascii "token-type" := by decide
  have d : bytesV [116#u8, 111#u8, 107#u8, 101#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8] = ascii "token-key" := by
    decide
  have e : bytesV [110#u8, 111#u8, 116#u8, 45#u8, 98#u8, 101#u8, 102#u8, 111#u8, 114#u8, 101#u8] =
    ascii "not-before" := by decide
  have f : bytesV [110#u8, 111#u8, 116#u8, 45#u8, 97#u8, 102#u8, 116#u8, 101#u8, 114#u8] = ascii "not-after" := by
    decide
  unfold json.name nameOf
  generalize ascii "issuer-request-uri" = A, ascii "token-keys" = B, ascii "token-type" = C, ascii "token-key" = D,
    ascii "not-before" = E, ascii "not-after" = F at *
  step* <;> simp_all [global_simps]

@[step] theorem in_entry_spec (p : json.Parser) (h : p.depth.val ≤ 128) : json.in_entry p ⦃ r => r = inEntry (parV p) ⦄ := by
  unfold json.in_entry inEntry
  have l := length_stackV p.stack p.depth h
  simp only [parV, l, global_simps]
  step*
  have : p.depth.val = 3 := by scalar_tac
  simp_all [stackV, u8_eq]

@[step] theorem absent_spec (f) : json.absent f ⦃ r => r = (fieldV f).isAbsent ⦄ := by
  unfold json.absent; cases f <;> simp [fieldV, Field.isAbsent]

/-- The call leaves the stack alone. -/
def Same (p q : json.Parser) : Prop := q.stack = p.stack ∧ q.depth = p.depth

@[step] theorem entry_value_spec (p f) :
    json.entry_value p f ⦃ b q => (b, parV q) = entryValue (parV p) (fieldV f) ∧ Same p q ⦄ := by
  unfold json.entry_value entryValue
  simp only [global_simps]
  step* <;> simp_all [parV, Same, u8_eq]

@[step] theorem outer_value_spec (p f m) :
    json.outer_value p f m ⦃ b q => (b, parV q) = outerValue (parV p) (fieldV f) m.val ∧ Same p q ⦄ := by
  unfold json.outer_value outerValue
  simp only [global_simps]
  step* <;> simp_all [parV, Same, u8_eq]

@[step] theorem value_spec (p : json.Parser) (f m) (h : p.depth.val ≤ 128) :
    json.value p f m ⦃ b q => (b, parV q) = value (parV p) (fieldV f) m.val ∧ Same p q ⦄ := by
  unfold json.value value
  have l : (parV p).stack.length = p.depth.val := length_stackV p.stack p.depth h
  rw [l]
  simp only [global_simps]
  step* <;> split_ifs <;> first | (exfalso; scalar_tac) | simp_all [parV, Same, u8_eq, fieldV]

@[step] theorem known_spec (f) : json.known f ⦃ r => known (fieldV f) = r.map (·.val) ⦄ := by
  unfold json.known
  cases f <;> simp only [fieldV, known]
  case Num n =>
    split
    · have e : (UScalar.cast .U16 n).val = n.val := by scalar_tac
      step as ⟨i, hi⟩
      step with key_len_spec as ⟨o, ho⟩
      have : (kind n.val).isSome = o.isSome := by simpa [hi, e] using (congrArg Option.isSome ho).symm
      step* <;> simp_all
    · have : kind n.val = none := by
        by_contra h
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h
        have := kind_lt hk
        scalar_tac
      simp [this]
  all_goals simp

@[step] theorem typed_spec (f) : json.typed f ⦃ r => r = typed (fieldV f) ⦄ := by
  unfold json.typed; cases f <;> simp [fieldV, typed]

@[step] theorem entry_spec (k a b c) :
    json.entry k a b c ⦃ r => entry k.val (fieldV a) (fieldV b) (fieldV c) = r.map entryV ⦄ := by
  unfold json.entry
  cases a <;> cases b <;> cases c <;> simp only [fieldV, entry, WP.spec_ok, Option.map_none]
  step* <;> simp_all [entryV]

@[step] theorem end_entry_spec (p) : json.end_entry p ⦃ b q => (b, parV q) = endEntry (parV p) ∧ Same p q ⦄ := by
  unfold json.end_entry endEntry
  simp only [global_simps]
  step* <;> simp_all [parV, Same, entriesV]

@[step] theorem inside_spec (p : json.Parser) (m) (h : p.depth.val ≤ 128) :
    json.inside p m ⦃ r => r = true ↔ (parV p).stack.getLast? = some m.val ⦄ := by
  unfold json.inside
  have l := length_stackV p.stack p.depth h
  simp only [parV, List.getLast?_eq_getElem?, l]
  step*
  · have : p.stack.val.length = 128 := by simp
    rw [← i_post, stackV, List.getElem?_map, List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by omega), ← i1_post]
    simp [u8_eq]
  · simp [stackV, show p.depth.val = 0 by scalar_tac]

@[step] theorem leave_spec (p : json.Parser) (h : p.depth.val ≤ 128) (h0 : 0 < p.depth.val) :
    json.leave p ⦃ q => parV q = leave (parV p) ∧ q.depth.val ≤ 128 ⦄ := by
  unfold json.leave leave
  have l : (parV p).stack.length = p.depth.val := length_stackV p.stack p.depth h
  step as ⟨b, hb⟩
  apply WP.spec_bind (Pₘ := fun r => (r.2, parV r.1) = (if inEntry (parV p) then endEntry (parV p) else (true, parV p)) ∧
    Same p r.1)
  · step*; simp_all [Same]
  · rintro ⟨q, ok⟩ ⟨h1, h2, h3⟩
    simp only [← h1, l, global_simps] at *
    have d : ∀ i : Usize, i.val = p.depth.val - 1 → stackV p.stack i = (stackV p.stack p.depth).dropLast := by
      intro i hi
      have : p.stack.val.length = 128 := by simp
      simp only [stackV, hi, List.dropLast_eq_take, ← List.map_take, List.take_take, List.length_map, List.length_take]
      congr 2; omega
    step* <;> (refine ⟨?_, by scalar_tac⟩; simp_all [parV]) <;> omega

@[step] theorem may_end_spec (n) : json.may_end n ⦃ r => r = true ↔ n.val = 1 ∨ n.val = 3 ∨ n.val = 5 ⦄ := by
  unfold json.may_end
  simp only [global_simps]
  step*

@[step] theorem close_spec (p : json.Parser) (m) (h : p.depth.val ≤ 128) :
    json.close p m ⦃ q => parV q = close (parV p) m.val ∧ q.depth.val ≤ 128 ⦄ := by
  unfold json.close close
  have l : (parV p).stack.length = p.depth.val := length_stackV p.stack p.depth h
  have n : (parV p).next = p.next.val := rfl
  simp only [global_simps, n]
  step*
  · rw [← l]; exact List.length_pos_iff.2 fun e => by simp_all
  all_goals (rw [if_neg (by tauto)]; exact ⟨rfl, h⟩)

@[step] theorem enter_spec (p : json.Parser) (m) (h : p.depth.val ≤ 128) :
    json.enter p m ⦃ q => parV q = enter (parV p) m.val ∧ q.depth.val ≤ 128 ⦄ := by
  unfold json.enter enter
  have l : (parV p).stack.length = p.depth.val := length_stackV p.stack p.depth h
  have n : (parV p).next = p.next.val := rfl
  have d : ∀ i : Usize, i.val = p.depth.val + 1 → p.depth.val < 128 →
      stackV (p.stack.set p.depth m) i = stackV p.stack p.depth ++ [m.val] := by
    intro i hi hd
    have : p.stack.val.length = 128 := by simp
    simp only [stackV, hi, Array.set_val_eq]
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl]
    simp
  simp only [global_simps, n, l]
  split
  · split
    · rw [if_pos ⟨by scalar_tac, by scalar_tac⟩]
      step as ⟨b, q, h1, h2⟩
      obtain ⟨h2, h3⟩ := h2
      rw [show Field.other = fieldV .Other from rfl, ← h1]
      step*
      · have := d i (by scalar_tac) (by scalar_tac)
        exact ⟨by simp_all [parV], by scalar_tac⟩
      · have := d i (by scalar_tac) (by scalar_tac)
        exact ⟨by simp_all [parV, u8_eq], by scalar_tac⟩
      · exact ⟨by simp_all [parV], by scalar_tac⟩
    · rw [if_neg (by scalar_tac)]; exact (WP.spec_ok _).2 ⟨rfl, h⟩
  · rw [if_neg (by scalar_tac)]; exact (WP.spec_ok _).2 ⟨rfl, h⟩

@[step] theorem scalar_spec (p : json.Parser) (f) (h : p.depth.val ≤ 128) :
    json.scalar p f ⦃ q => parV q = scalar (parV p) (fieldV f) ∧ q.depth.val ≤ 128 ⦄ := by
  unfold json.scalar scalar
  simp only [global_simps]
  step as ⟨b, q, h1, h2⟩
  obtain ⟨h2, h3⟩ := h2
  rw [← h1]
  step* <;> simp_all [parV]

@[step] theorem on_mark_spec (p : json.Parser) (c) (h : p.depth.val ≤ 128) :
    json.on_mark p c ⦃ q => parV q = onMark (parV p) c.val ∧ q.depth.val ≤ 128 ⦄ := by
  unfold json.on_mark onMark
  have n : (parV p).next = p.next.val := rfl
  simp only [global_simps, n]
  step* <;> simp_all [u8_eq] <;> simp_all [parV]

@[step] theorem on_text_spec (p : json.Parser) (s) (h : p.depth.val ≤ 128) :
    json.on_text p s ⦃ q => parV q = onText (parV p) (bytesV s.val) ∧ q.depth.val ≤ 128 ⦄ := by
  unfold json.on_text onText
  have l : (parV p).stack.length = p.depth.val := length_stackV p.stack p.depth h
  have n : (parV p).next = p.next.val := rfl
  simp only [global_simps, n, l]
  step* <;> split_ifs <;> first | (exfalso; scalar_tac) | (simp_all [parV]; done) | (rw [s_post]; exact ⟨q_post, q_post1⟩)

@[step] theorem on_scalar_spec (p : json.Parser) (f) (h : p.depth.val ≤ 128) :
    json.on_scalar p f ⦃ q => parV q = onScalar (parV p) (fieldV f) ∧ q.depth.val ≤ 128 ⦄ := by
  unfold json.on_scalar onScalar
  have n : (parV p).next = p.next.val := rfl
  simp only [global_simps, n]
  step*
  split_ifs <;> first | (exfalso; scalar_tac) | simp_all [parV]

@[step] theorem parse_step_spec (p : json.Parser) (t) (h : p.depth.val ≤ 128) :
    json.parse_step p t ⦃ q => parV q = parseStep (parV p) (pieceV t) ∧ q.depth.val ≤ 128 ⦄ := by
  unfold json.parse_step
  cases t <;> simp only [pieceV, parseStep] <;> step* <;> simp_all [fieldV]

@[step] theorem printable_spec (s : Slice U8) :
    json.printable s ⦃ r => r = true ↔ ∀ c ∈ bytesV s.val, 32 < c.toNat ∧ c.toNat < 127 ⦄ := by
  unfold json.printable json.printable_loop
  apply loop.spec_decr_nat (fun p => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ (p.1 = true ↔ ∀ c ∈ bytesV (s.val.take p.2.val), 32 < c.toNat ∧ c.toNat < 127))
  · rintro ⟨g, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold json.printable_loop.body
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post, bytesV_take_succ _ _ (by scalar_tac), List.forall_mem_append, ← h2, ← i2_post, ok2_post]
      simp_all; omega
    · rw [show i.val = s.val.length by scalar_tac, List.take_length] at h2
      simp_all
    · rw [← List.take_append_drop i.val s.val, bytesV_app, List.forall_mem_append, ← h2]
      simp_all
  · exact ⟨by simp, by simp [bytesV]⟩

@[step] theorem parse_spec (t : Slice json.Piece) : json.parse t ⦃ r => parse (t.val.map pieceV) = r.map dirV ⦄ := by
  have l (p : json.Parser) (hp : p.depth.val ≤ 128) : json.parse_loop t p 0#usize ⦃ r =>
      parV r = (t.val.map pieceV).foldl parseStep (parV p) ⦄ := by
    unfold json.parse_loop
    apply loop.spec_decr_nat (fun q => t.length - q.2.val)
      (fun q => q.2.val ≤ t.length ∧ parV q.1 = ((t.val.take q.2.val).map pieceV).foldl parseStep (parV p) ∧
        q.1.depth.val ≤ 128)
    · rintro ⟨g, i⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold json.parse_loop.body
      step*
      · refine ⟨by scalar_tac, ?_, by scalar_tac, by scalar_tac⟩
        rw [i2_post, List.take_succ_eq_append_getElem (by scalar_tac), List.map_append, List.foldl_append, ← h2,
          p2_post, p1_post]; rfl
      · rwa [show i.val = t.val.length by scalar_tac, List.take_length] at h2
    · exact ⟨by simp, rfl, hp⟩
  unfold json.parse parse
  simp only [global_simps]
  step with l as ⟨p, hp⟩
  replace hp : parV p = (t.val.map pieceV).foldl parseStep start := hp
  rw [← hp]
  clear hp l
  unfold finish
  step* <;> simp_all [parV, fieldV, dirV, u8_eq]

@[step] theorem is_ascii_spec (s : Slice U8) :
    json.is_ascii s ⦃ r => r = true ↔ ∀ c ∈ bytesV s.val, 31 < c.toNat ∧ c.toNat < 127 ⦄ := by
  unfold json.is_ascii json.is_ascii_loop
  apply loop.spec_decr_nat (fun p => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ (p.1 = true ↔ ∀ c ∈ bytesV (s.val.take p.2.val), 31 < c.toNat ∧ c.toNat < 127))
  · rintro ⟨g, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold json.is_ascii_loop.body
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post, bytesV_take_succ _ _ (by scalar_tac), List.forall_mem_append, ← h2, ← i2_post, ok2_post]
      simp_all; omega
    · rw [show i.val = s.val.length by scalar_tac, List.take_length] at h2
      simp_all
    · rw [← List.take_append_drop i.val s.val, bytesV_app, List.forall_mem_append, ← h2]
      simp_all
  · exact ⟨by simp, by simp [bytesV]⟩

def frameV (v : alloc.vec.Vec (alloc.vec.Vec U8)) : List Bytes := v.val.map fun y => bytesV y.val

/-- `x` holds the names `y`. -/
def Holds (x : json.Names) (y : List Bytes × List (List Bytes)) : Prop :=
  (x.seen.val.take (x.depth.val + 1)).map frameV = y.2.reverse ++ [y.1] ∧ x.depth.val = y.2.length

theorem Holds.lt {x y} (h : Holds x y) : x.depth.val < x.seen.val.length := by
  have := congrArg List.length h.1
  have := h.2
  simp at *; omega

theorem Holds.top {x y} (h : Holds x y) : frameV (x.seen.val[x.depth.val]'h.lt) = y.1 ∧
    (x.seen.val.take x.depth.val).map frameV = y.2.reverse := by
  have e := h.1
  rw [List.take_succ_eq_append_getElem h.lt, List.map_append] at e
  have := List.append_inj' e rfl
  exact ⟨by simpa using this.2, this.1⟩

theorem holds_set {x y} (h : Holds x y) (s : alloc.vec.Vec _) (v) (e : s.val = x.seen.val.set x.depth.val v) :
    Holds ⟨x.depth, s⟩ (frameV v, y.2) := by
  refine ⟨?_, h.2⟩
  dsimp only
  rw [e, List.take_succ_eq_append_getElem (by simpa using h.lt), List.take_set_of_le le_rfl, List.map_append, h.top.2]
  simp

@[step] theorem deeper_spec (x : json.Names) (y) (h : Holds x y) (l : x.seen.val.length < Usize.max) :
    json.deeper x ⦃ z => Holds z ([], y.1 :: y.2) ∧ z.seen.val.length ≤ x.seen.val.length + 1 ⦄ := by
  unfold json.deeper
  have := h.lt
  step*
  · refine ⟨⟨?_, by simp [i_post, h.2]⟩, by simp_all⟩
    have : i.val < x.seen.val.length := by scalar_tac
    simp only [index_mut_back_post, alloc.vec.Vec.set_val_eq]
    rw [List.take_succ_eq_append_getElem (by simpa), List.take_set_of_le le_rfl, List.map_append, List.getElem_set_self,
      i_post, h.1]
    simp [frameV]
  · refine ⟨⟨?_, by simp [i_post, h.2]⟩, by simp_all⟩
    have e : x.seen.val.length = x.depth.val + 1 := by scalar_tac
    have := h.1
    rw [← e, List.take_length] at this
    rw [v_post, List.take_of_length_le (by simp; scalar_tac), List.map_append, this]
    simp [frameV]

@[step] theorem add_name_spec (x : json.Names) (y) (s : Slice U8) (h : Holds x y) :
    json.add_name x s ⦃ b z => z.seen.val.length = x.seen.val.length ∧
      (namesStep y (.text (bytesV s.val), .mark 58)).elim (b = false) fun w => b = true ∧ Holds z w ⦄ := by
  unfold json.add_name
  have := h.lt
  have t := h.top.1
  simp only [global_simps, namesStep]
  step as ⟨n, hn⟩
  step as ⟨b, hb⟩
  apply WP.spec_bind (Pₘ := fun r : json.Names × Bool => r.1 = x ∧
    (r.2 = true ↔ (∀ c ∈ bytesV s.val, 31 < c.toNat ∧ c.toNat < 127) ∧ y.1.length < 64 ∧ lower (bytesV s.val) ∉ y.1))
  · split
    · step as ⟨v, hv⟩
      have : v.val.length = y.1.length := by rw [← t, ← hv]; simp [frameV]
      apply WP.spec_bind (Pₘ := fun r : Bool => r = true ↔ y.1.length < 64 ∧ lower (bytesV s.val) ∉ y.1)
      · split
        · step as ⟨b2, h2⟩
          rw [← t, ← hv, ← hn]
          simp_all [frameV]
        · simp; scalar_tac
      · intro r hr; simp_all
    · simp_all
  · rintro ⟨x1, ok⟩ ⟨rfl, k⟩
    dsimp only at k h t this
    show (if ok = true then _ else _) ⦃ _ ⦄
    by_cases g : ok = true
    · have k := k.1 g
      rw [if_pos g, if_pos k]
      step as ⟨v, back, hv, hback⟩
      have : v.val.length = y.1.length := by rw [← t, ← hv]; simp [frameV]
      step as ⟨v1, h1⟩
      refine ⟨by simp [hback], ?_⟩
      have := holds_set h (back v1) v1 (by simp [hback])
      rwa [show frameV v1 = y.1 ++ [lower (bytesV s.val)] by rw [← t, ← hv, ← hn]; simp [frameV, h1]] at this
    · rw [if_neg g, if_neg fun a => g (k.2 a)]; simp

theorem names_step_spec (x : json.Names) (y) (t u) (h : Holds x y) (l : x.seen.val.length < Usize.max) :
    json.names_step x t u ⦃ b z => z.seen.val.length ≤ x.seen.val.length + 1 ∧
      (namesStep y (pieceV t, pieceV u)).elim (b = false) fun w => b = true ∧ Holds z w ⦄ := by
  have up : ∀ i : Usize, 0 < x.depth.val → i.val = x.depth.val - 1 →
      Holds ⟨i, x.seen⟩ (match y.2 with | a :: r => (a, r) | [] => y) := fun i h0 hi => by
    have a := h.top.2
    have b := h.2
    obtain ⟨y1, _ | ⟨c, r⟩⟩ := y
    · simp at b; omega
    · exact ⟨by dsimp only; rw [hi, Nat.sub_add_cancel h0, a]; simp, by simp at b ⊢; omega⟩
  have same : x.depth.val = 0 → Holds x (match y.2 with | a :: r => (a, r) | [] => y) := fun h0 => by
    have b := h.2
    obtain ⟨y1, _ | ⟨c, r⟩⟩ := y
    · exact h
    · simp at b; omega
  unfold json.names_step
  cases t
  case Mark c =>
    simp only [pieceV, namesStep, Option.elim_some]
    step* <;> split_ifs <;> first | (exfalso; scalar_tac) | assumption | exact ⟨by assumption, by assumption⟩ |
      exact ⟨by simp, up _ (by scalar_tac) (by scalar_tac)⟩ | exact ⟨by simp, same (by scalar_tac)⟩ | exact ⟨by simp, h⟩
  case Text s =>
    unfold json.is_colon
    cases u
    case Mark c =>
      by_cases e : c = 58#u8
      · subst e
        simp only [bind_tc_ok, decide_true, if_true]
        exact WP.spec_mono (add_name_spec x y _ h) fun ⟨_, _⟩ w => ⟨w.1.trans_le (Nat.le_succ _), by
          have := w.2; rw [deref_list] at this; exact this⟩
      · have : namesStep y (.text (bytesV s.val), .mark c.val) = some y := by
          unfold namesStep; split <;> simp_all [u8_eq]
        simp [e, pieceV, this, h]
    all_goals simp [pieceV, namesStep, h]
  all_goals simp [pieceV, namesStep, h]

@[step] theorem distinct_spec (t : Slice json.Piece) : json.distinct t ⦃ r => r = distinct (t.val.map pieceV) ⦄ := by
  unfold json.distinct json.distinct_loop distinct
  step as ⟨v, hv⟩
  generalize hz : (t.val.map pieceV).zip (t.val.map pieceV).tail = z
  have lz : z.length = t.val.length - 1 := by simp [← hz]
  apply loop.spec_decr_nat (fun p => t.length + 1 - p.2.2.val)
    (fun p => 1 ≤ p.2.2.val ∧ p.2.2.val - 1 ≤ z.length ∧ p.1.seen.val.length ≤ p.2.2.val ∧
      ((z.take (p.2.2.val - 1)).foldlM namesStep ([], [])).elim (p.2.1 = false) fun w => p.2.1 = true ∧ Holds p.1 w)
  · rintro ⟨x, g, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold json.distinct_loop.body
    cases e : (z.take (i.val - 1)).foldlM namesStep ([], []) with
    | none =>
      rw [e] at h4
      rw [← List.take_append_drop (i.val - 1) z, List.foldlM_append, e]
      simp [show g = false from h4]
    | some w =>
      rw [e] at h4
      obtain ⟨rfl, h4⟩ := h4
      simp only [if_true]
      split
      · step as ⟨j, hj⟩
        step as ⟨p, hp⟩
        step as ⟨q, hq⟩
        step with names_step_spec x w p q h4 (by scalar_tac) as ⟨b, x1, a1, a2⟩
        step as ⟨k, hk⟩
        have hi : i.val < t.val.length := by scalar_tac
        refine ⟨by omega, by omega, by omega, ?_, by scalar_tac⟩
        have : z[i.val - 1]'(by omega) = (pieceV p, pieceV q) := by
          subst hz
          simp [hp, hq, hj, Nat.sub_add_cancel h1]
        rw [show k.val - 1 = i.val - 1 + 1 by omega, List.take_succ_eq_append_getElem (by omega), List.foldlM_append, e,
          this]
        simpa using a2
      · rw [List.take_of_length_le (by scalar_tac)] at e
        simp [e]
  · exact ⟨by simp, by simp, by simp [hv], rfl, by simp [hv, frameV], rfl⟩

@[step] theorem _root_.Sylvanite.Impl.Tok.read_directory_spec (t : Slice U8) :
    json.read_directory t ⦃ r => okV dirV r = readDirectory (bytesV t.val) ∧ ∀ e, r = .Err e → e = .Malformed ⦄ := by
  unfold json.read_directory readDirectory
  simp only [global_simps, bytesV_len]
  step*
  · exact ⟨by rw [if_neg (by scalar_tac)]; rfl, fun _ h => by cases h; rfl⟩
  · exact ⟨by rw [if_pos ⟨by scalar_tac, by simp_all⟩, ← o_post]; clear o_post; simp_all [okV], fun _ h => by cases h; rfl⟩
  · exact ⟨by rw [if_pos ⟨by scalar_tac, by simp_all⟩, ← o_post]; clear o_post; simp_all [okV], fun _ h => by cases h; rfl⟩
  · exact ⟨by rw [if_pos ⟨by scalar_tac, by simp_all⟩, ← o_post]; clear o_post; simp_all [okV, Option.filter], nofun⟩
  · exact ⟨by rw [if_pos ⟨by scalar_tac, by simp_all⟩, ← o_post]; clear o_post; simp_all [okV], fun _ h => by cases h; rfl⟩
  · exact ⟨by rw [if_neg (by simp_all)]; rfl, fun _ h => by cases h; rfl⟩

@[step] theorem put_escaped_spec (out : alloc.vec.Vec U8) (s : Slice U8)
    (h : out.length + (escape (bytesV s.val)).length ≤ Usize.max) :
    json.put_escaped out s ⦃ r => bytesV r.val = bytesV out.val ++ escape (bytesV s.val) ⦄ := by
  unfold json.put_escaped json.put_escaped_loop
  apply loop.spec_decr_nat (fun p => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ bytesV p.1.val ++ escape (bytesV (s.val.drop p.2.val)) =
      bytesV out.val ++ escape (bytesV s.val))
  · rintro ⟨g, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold json.put_escaped_loop.body
    dsimp only
    split
    · step as ⟨c, hc⟩
      have hi : i.val < s.val.length := by scalar_tac
      have e : escape (bytesV (s.val.drop i.val)) = (if c = 34#u8 ∨ c = 92#u8 then [92#8] else []) ++ c.bv ::
          escape (bytesV (s.val.drop (i.val + 1))) := by
        rw [List.drop_eq_getElem_cons hi, ← hc]
        simp only [escape, bytesV, List.map_cons, List.flatMap_cons]
        have : (c.bv = 34 ∨ c.bv = 92) ↔ (c = 34#u8 ∨ c = 92#u8) := by
          rw [U8.eq_equiv_bv_eq, U8.eq_equiv_bv_eq]; rfl
        simp only [this]; split_ifs <;> rfl
      rw [e] at h2
      have l := congrArg List.length h2
      simp only [List.length_append, bytesV_len, List.length_cons] at l
      apply WP.spec_bind (Pₘ := fun o : alloc.vec.Vec U8 =>
        bytesV o.val = bytesV g.val ++ if c = 34#u8 ∨ c = 92#u8 then [92#8] else [])
      · step* <;> simp [bytesV, o_post]
      · intro o ho
        have := congrArg List.length ho
        simp only [List.length_append, bytesV_len] at this
        step as ⟨o2, ho2⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← h2, hj, ho2, bytesV_app, ho]; simp [bytesV]
    · rw [show i.val = s.val.length by scalar_tac, List.drop_length] at h2
      simpa [escape, bytesV] using h2
  · exact ⟨by simp, rfl⟩

@[step] theorem put_entry_spec (out : alloc.vec.Vec U8) (e : directory.Entry)
    (h : out.length + (entryV e).json.length ≤ Usize.max) :
    json.put_entry out e ⦃ r => bytesV r.val = bytesV out.val ++ (entryV e).json ⦄ := by
  have a : ascii "{\"not-after\":" = bytesV [123#u8, 34#u8, 110#u8, 111#u8, 116#u8, 45#u8, 97#u8, 102#u8, 116#u8,
    101#u8, 114#u8, 34#u8, 58#u8] := by decide
  have b : ascii ",\"not-before\":" = bytesV [44#u8, 34#u8, 110#u8, 111#u8, 116#u8, 45#u8, 98#u8, 101#u8, 102#u8,
    111#u8, 114#u8, 101#u8, 34#u8, 58#u8] := by decide
  have c : ascii ",\"token-key\":\"" = bytesV [44#u8, 34#u8, 116#u8, 111#u8, 107#u8, 101#u8, 110#u8, 45#u8, 107#u8,
    101#u8, 121#u8, 34#u8, 58#u8, 34#u8] := by decide
  have d : ascii "\",\"token-type\":" = bytesV [34#u8, 44#u8, 34#u8, 116#u8, 111#u8, 107#u8, 101#u8, 110#u8, 45#u8,
    116#u8, 121#u8, 112#u8, 101#u8, 34#u8, 58#u8] := by decide
  have f : ascii "}" = bytesV [125#u8] := by decide
  unfold json.put_entry
  simp only [Entry.json, a, b, c, d, f, entryV] at h ⊢
  simp only [List.length_append, bytesV_len, List.length_cons, List.length_nil, length_b64] at h
  clear a b c d f
  step*
  all_goals (simp_all [bytesV_app]; try omega)

theorem intercalate_cons (e : Bytes) (l : List Bytes) :
    (ascii ",").intercalate (e :: l) = e ++ l.flatMap (44#8 :: ·) := by
  induction l generalizing e with
  | nil => simp
  | cons a l ih => rw [List.intercalate_cons_cons, ih]; simp [show ascii "," = [44#8] from rfl]

@[step] theorem _root_.Sylvanite.Impl.Tok.write_directory_spec (d : directory.Directory) (h : (dirV d).json.length ≤ Usize.max) :
    json.write_directory d ⦃ r => bytesV r.val = (dirV d).json ⦄ := by
  have l (out : alloc.vec.Vec U8) (T : Bytes) (hT : T = (ascii ",").intercalate ((entriesV d.keys.val).map Entry.json))
      (h : out.length + T.length ≤ Usize.max) :
      json.write_directory_loop d.keys out 0#usize ⦃ r => bytesV r.val = bytesV out.val ++ T ⦄ := by
    unfold json.write_directory_loop
    apply loop.spec_decr_nat (fun p => d.keys.length - p.2.val)
      (fun p => p.2.val ≤ d.keys.length ∧ bytesV p.1.val ++ (if p.2.val = 0 then T else
        ((d.keys.val.drop p.2.val).map fun e => (entryV e).json).flatMap (44#8 :: ·)) = bytesV out.val ++ T)
    · rintro ⟨g, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold json.write_directory_loop.body
      dsimp only
      split
      · have hi : i.val < d.keys.val.length := by scalar_tac
        have e : (if i.val = 0 then T else ((d.keys.val.drop i.val).map fun e => (entryV e).json).flatMap (44#8 :: ·)) =
            (if i.val = 0 then [] else [44#8]) ++ ((entryV d.keys.val[i.val]).json ++
              ((d.keys.val.drop (i.val + 1)).map fun e => (entryV e).json).flatMap (44#8 :: ·)) := by
          split_ifs with z
          · have e0 : d.keys.val = d.keys.val[i.val] :: d.keys.val.drop (i.val + 1) := by
              rw [← List.drop_eq_getElem_cons hi, z, List.drop_zero]
            rw [hT, entriesV, List.map_map, congrArg (List.map _) e0, List.map_cons, intercalate_cons]
            rfl
          · rw [List.drop_eq_getElem_cons hi, List.map_cons, List.flatMap_cons]; rfl
        rw [e] at h2
        have l := congrArg List.length h2
        simp only [List.length_append, bytesV_len] at l
        apply WP.spec_bind (Pₘ := fun o : alloc.vec.Vec U8 =>
          bytesV o.val = bytesV g.val ++ if i.val = 0 then [] else [44#8])
        · step* <;> split_ifs at * <;> first | (exfalso; scalar_tac) | (simp_all [bytesV]; try omega)
        · intro o ho
          have := congrArg List.length ho
          simp only [List.length_append, bytesV_len] at this
          step as ⟨x, hx⟩
          subst hx
          step as ⟨o2, ho2⟩
          step as ⟨j, hj⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [← h2, hj, ho2, ho, if_neg (show ¬ i.val + 1 = 0 by omega)]; simp
      · have e : i.val = d.keys.val.length := by scalar_tac
        rw [WP.spec_ok, ← h2]
        split_ifs with z
        · rw [hT, List.length_eq_zero_iff.1 (e.symm.trans z)]; simp [entriesV]
        · simp [e]
    · exact ⟨by simp, rfl⟩
  have a : ascii "{\"issuer-request-uri\":\"" = bytesV [123#u8, 34#u8, 105#u8, 115#u8, 115#u8, 117#u8, 101#u8, 114#u8,
    45#u8, 114#u8, 101#u8, 113#u8, 117#u8, 101#u8, 115#u8, 116#u8, 45#u8, 117#u8, 114#u8, 105#u8, 34#u8, 58#u8, 34#u8] := by
    decide
  have b : ascii "\",\"token-keys\":[" = bytesV [34#u8, 44#u8, 34#u8, 116#u8, 111#u8, 107#u8, 101#u8, 110#u8, 45#u8,
    107#u8, 101#u8, 121#u8, 115#u8, 34#u8, 58#u8, 91#u8] := by decide
  have c : ascii "]}" = bytesV [93#u8, 125#u8] := by decide
  unfold json.write_directory
  simp only [Directory.json, a, b, c, dirV] at h ⊢
  generalize hT : (ascii ",").intercalate ((entriesV d.keys.val).map Entry.json) = T at *
  replace l := fun out => l out T rfl
  simp only [List.length_append, bytesV_len, List.length_cons, List.length_nil] at h
  clear a b c hT
  step as ⟨s, hs⟩
  step as ⟨o, ho, ho'⟩
  step as ⟨o1, ho1⟩
  · simp_all; omega
  have := congrArg List.length ho1
  simp only [List.length_append, bytesV_len, deref_list] at this
  step as ⟨s2, hs2⟩
  step as ⟨o2, ho2, ho2'⟩
  have : o2.val.length + T.length + 2 ≤ Usize.max := by clear l; simp_all
  step with l o2 as ⟨o3, ho3⟩
  have := congrArg List.length ho3
  simp only [List.length_append, bytesV_len] at this
  clear l
  step*
  simp_all

end Text
open Text

theorem read_directory_wf (t : Slice U8) : json.read_directory t ⦃ r => ∀ d, r = .Ok d → (dirV d).WF ⦄ :=
  WP.spec_mono (read_directory_spec t) fun _ h _ e => (readDirectory_wf (by subst e; exact h.1.symm)).1

end Sylvanite.Impl.Tok
