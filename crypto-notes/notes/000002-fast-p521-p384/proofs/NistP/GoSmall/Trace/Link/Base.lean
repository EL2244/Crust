import NistP.GoSmall.Trace.Veil
import NistP.GoSmall.Trace.Link.Plan
/-! # Tools for the link -/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words
set_option exponentiation.threshold 600

theorem val_range (n : ℕ) : ∀ k, val 64 ((List.range k).map fun i => BitVec.ofNat 64 (n / 2 ^ (64 * i))) = n % 2 ^ (64 * k) := by
  intro k
  induction k generalizing n with
  | zero => simp [val, Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, val]
    have := ih (n / 2 ^ 64)
    simp only [Nat.div_div_eq_div_mul] at this
    simp only [Function.comp_def, Nat.succ_eq_add_one, mul_add, mul_one, add_comm (64 * _) 64, this, mul_zero, pow_zero, Nat.div_one, BitVec.toNat_ofNat, pow_add, Nat.mod_mul]

theorem val_nine {n : ℕ} (h : n < 2 ^ 576) : val 64 (nine n) = n := (val_range n 9).trans (Nat.mod_eq_of_lt h)
@[simp] theorem length_nine (n : ℕ) : (nine n).length = 9 := by simp [nine]

theorem val_lt : ∀ x : List W, val 64 x < 2 ^ (64 * x.length)
  | [] => by simp [val]
  | w :: r => by
    have := val_lt r; have := w.isLt
    rw [val, List.length_cons, mul_add, pow_add, mul_one]; nlinarith

variable {F : Forms} {p : ℕ} {lanes : Bool}

theorem is_num {d n} (h : is F p lanes d [n]) : d = .num n ∧ n < 2 ^ 576 := by
  cases d <;> simp_all [is, bytes]
theorem num_is {n} (h : n < 2 ^ 576) : is F p lanes (.num n) [n] := ⟨rfl, h⟩
theorem is_junk (d) : is F p lanes d [] := by cases d <;> trivial
theorem is_bytes {d b} (h : is F p lanes d b) (t : b.head? = some 2) : unbytes b = d.asBytes ∧ d.asBytes.length < 2 ^ 63 := by
  match d, b with
  | .num _, _ :: _ => obtain ⟨e, -⟩ := h; rw [e]; exact ⟨rfl, by simp [Data.asBytes]⟩
  | .bytes b, _ :: _ => obtain ⟨e, l⟩ := h; rw [e]; exact ⟨by simp [unbytes, bytes, Function.comp_def, Data.asBytes], l⟩
  | .table _, [_] => exact h.elim
  | .table _, a :: _ :: _ => cases t; exact absurd h.1 (by decide)
  | .other _, [_] => exact h.elim
  | .other _, a :: _ :: _ => cases t; exact absurd h.2 (by decide)

/-- An entry of a table. -/
theorem is_table {d t s j len} (h : is F p lanes d t) (hs : t.head? = some s) (s1 : s ≤ 1) (hj : 2 + j < t.length) (hl : t[1]? = some len) :
    d.asTable.length = len ∧ (∀ k ∈ F.place lanes s len (j / 2) (j % 2), k < len) ∧
      rep F p (if lanes then F.vec.stored else 34) (if lanes then F.vec.entry d.asTable s (j / 2) (j % 2) else (F.place lanes s len (j / 2) (j % 2)).map (d.asTable.getD · 0)) (t.getD (2 + j) 0 : ℕ) := by
  match d, t with
  | .num _, _ :: _ => obtain ⟨e, -⟩ := h; rw [e] at hj; simp at hj
  | .bytes b, _ :: _ => obtain ⟨e, -⟩ := h; rw [e] at hs; cases hs; omega
  | .table _, [_] => exact h.elim
  | .other _, [_] => exact h.elim
  | .other _, a :: _ :: _ => cases hs; have := h.2; omega
  | .table w, a :: b :: l =>
    cases hs; cases hl
    have lt : j < l.length := by simp at hj; omega
    have := h.2.2 j lt
    exact ⟨h.2.1, this.1, by rw [add_comm]; simpa [List.getD_eq_getElem?_getD, lt, Data.asTable] using this.2⟩

theorem splits : ∀ c ∈ ["384", "521"], (∀ m ∈ ["mul", "sqr", "add", "sub", "setWords", "words", "put", "scan", "pick", "negate"],
      parts ("element" ++ c ++ "." ++ m) = ["element" ++ c, m]) ∧
      parts ("field" ++ c ++ ".table done") = ["field" ++ c, "table done"] := by decide +kernel
theorem splits' : ∀ x ∈ ["words.setBytes", "words.fillBytes", "words.add", "words.isZero", "modulus.inRange", "modulus.reduce", "modulus.mul", "curve.leftmost",
      "shape.digits", "words.sub", "words.halve", "words.setLimbs", "limbs.setWords", "scanThree", "^", "word", "touch", "==", "!=", "&", "|", ">>", "<<", "+", "uint64",
      "-uint64", "uint8", "len", "cut", "byte", "bytes", "readDER", "writeDER", "length", "copy", "clear", "make", "pooled", "modulus.inverseGeneric", "modulus.inverseByUnits"], parts x = [x] := by
  decide +kernel

abbrev dataNames : List String := ["words.setBytes", "words.fillBytes", "words.add", "words.isZero", "modulus.inRange",
      "modulus.reduce", "modulus.mul", "curve.leftmost", "shape.digits", "words.sub", "words.halve", "words.setLimbs", "limbs.setWords", "^", "word", "touch", "==", "!=", "&", "|", ">>", "<<", "+",
      "uint64", "-uint64", "uint8", "len", "cut", "byte", "bytes", "readDER", "writeDER", "length", "copy", "clear", "make", "pooled"]

theorem meant_data : ∀ x ∈ dataNames, meant x = x := by decide +kernel

theorem act_other {C : Curve} (h : Pair C F) {known} {k : Call} (n : k.name ∈ reserved) : F.units known k = none :=
  (if_neg fun c => (show ∀ x ∈ wordUnits, x ∉ reserved by decide +kernel) _ c.1 n).trans (if_pos fun c => (h.fine.names _ c).1 n)

/-- The act of a call on data only. -/
theorem act_data {C : Curve} (h : Pair C F) {name : String} (hn : name ∈ "modulus.inverseGeneric" :: "modulus.inverseByUnits" :: dataNames) {known args f n a} (e : F.act known ⟨name, args, f, n⟩ = some a) :
    args.any (· matches .cell _ | .cells ..) = false ∧ a.lanes = [] ∧ a.junk = [] ∧ a.outs = (List.range n).map (.fn (meant name) · args) ∧
      (name ≠ "length" → ∀ h o len, .tab h o len ∈ args → ("length", [.tab h 0 0, .int len]) ∈ a.needs) := by
  have a2 := splits'
  have a3 := act_other h (known := known) (k := ⟨name, args, f, n⟩) ((show _ ⊆ reserved by decide +kernel) hn)
  simp only [List.forall_mem_cons, String.reduceAppend] at a2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;>
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [forms384, forms521] at a3 <;> simp only [Forms.act, a3, a2, forms384, forms521, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, String.reduceAppend, String.reduceEq, if_false, or_self,
      Option.ite_none_left_eq_some, Option.some.injEq, Bool.not_eq_true] at e <;>
    obtain ⟨e1, rfl⟩ := e <;> refine ⟨e1, rfl, rfl, rfl, fun ne h o len m => ?_⟩ <;>
    first | exact absurd rfl ne | exact List.mem_filterMap.2 ⟨_, m, rfl⟩

variable {C : Curve} {h : Pair C F} {R : C.S} {Q : C.Point} {sh : Sums} {Φ : Call → St (impl h lanes) → Option (St (impl h lanes))}

/-- The data of the arguments are as described. -/
def Known (F : Forms) (p : ℕ) (lanes : Bool) (args : List Arg) (ι : ℕ → List ℕ) (env : ℕ → Data) : Prop :=
  ∀ h, .dat h ∈ args ∨ (∃ o k, .tab h o k ∈ args) → is F p lanes (env h) (ι h)

theorem meets_as {name args f n rel ins w} (g) (hn : name ∈ "modulus.inverseGeneric" :: "modulus.inverseByUnits" :: dataNames) (hg : meant name = g) (n0 : 0 < n) (B : Behaves Φ ⟨name, args, f, n⟩ ⟨rel, ins, [], w, []⟩)
    (k : ∀ ι mem env, Known F C.p lanes args ι env → asks C Q sh g (args.map (·.ideal ι)) →
      (name ≠ "length" → ∀ h o len, .tab h o len ∈ args → (ι h)[1]? = some len) → Rel.pre F rel (ins.map (·.read mem env)) ∧
      ∀ res : List (List W), Rel.holds C.toParams F rel (ins.map (·.read mem env)) res → res.length = n → (∀ j (h : j < res.length), res[j].length = if j = 0 then w else 1) →
        ∀ j (h : j < res.length), is F C.p lanes (.num (val 64 res[j])) ((gives C R Q g (args.map (·.ideal ι))).getD j []))
    (hr : ∀ y, rel.data y = .num (val 64 y) := by intro; rfl) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨name, args, f, n⟩ := by
  intro known a ι ν s e b
  obtain ⟨-, l, j, o, nd⟩ := act_data h hn e
  rw [hg] at o
  obtain ⟨p, q⟩ := k ι s.mem s.env b.data (b.outs g 0 args (o ▸ List.mem_map_of_mem (List.mem_range.2 n0)))
    fun ne h o len m => b.needs _ (nd ne h o len m)
  obtain ⟨t, res, e, r, fr, len, out, old⟩ := B s p
  refine ⟨t, e, by simp [l], fun a _ _ => fr a (by simp) (by simp), fun i x hx => ?_, old⟩
  rw [o, List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨i', hi, rfl⟩ := hx
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  simp only [List.length_range] at lt
  have lt' : i < res.length := len ▸ lt
  rw [(out i lt').2, hr, List.getElem_range]
  exact q res r len (fun i hi => (out i hi).1) i lt'

theorem meets_data {name args f n rel ins w} (hn : name ∈ dataNames) (n0 : 0 < n) (B : Behaves Φ ⟨name, args, f, n⟩ ⟨rel, ins, [], w, []⟩)
    (k : ∀ ι mem env, Known F C.p lanes args ι env → asks C Q sh name (args.map (·.ideal ι)) →
      (name ≠ "length" → ∀ h o len, .tab h o len ∈ args → (ι h)[1]? = some len) → Rel.pre F rel (ins.map (·.read mem env)) ∧
      ∀ res : List (List W), Rel.holds C.toParams F rel (ins.map (·.read mem env)) res → res.length = n → (∀ j (h : j < res.length), res[j].length = if j = 0 then w else 1) →
        ∀ j (h : j < res.length), is F C.p lanes (.num (val 64 res[j])) ((gives C R Q name (args.map (·.ideal ι))).getD j []))
    (hr : ∀ y, rel.data y = .num (val 64 y) := by intro; rfl) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨name, args, f, n⟩ :=
  meets_as name (.tail _ (.tail _ hn)) (meant_data _ hn) n0 B k hr

theorem meets_plain {name args f} (hn : name ∈ dataNames)
    (B : ∀ s d, plain s.mem ⟨name, args, f, 1⟩ (args.map (value s.env)) = some d → Φ ⟨name, args, f, 1⟩ s = some ⟨s.mem, fun i => if i = f then d else s.env i⟩)
    (k : ∀ ι mem env, Known F C.p lanes args ι env → asks C Q sh name (args.map (·.ideal ι)) →
      ∃ d, plain mem ⟨name, args, f, 1⟩ (args.map (value env)) = some d ∧ is F C.p lanes d ((gives C R Q name (args.map (·.ideal ι))).getD 0 [])) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨name, args, f, 1⟩ := by
  intro known a ι ν s e b
  obtain ⟨-, l, j, o, nd⟩ := act_data h (.tail _ (.tail _ hn)) e
  rw [meant_data _ hn] at o
  obtain ⟨d, p, q⟩ := k ι s.mem s.env b.data (b.outs name 0 args (o ▸ by simp))
  refine ⟨_, B s d p, by simp [l], fun _ _ _ => rfl, fun i x hx => ?_, fun i hi => ?_⟩
  · rw [o] at hx
    match i, hx with
    | 0, hx => cases hx; show is _ _ _ (if f = f then d else _) _; rw [if_pos rfl]; exact q
  · exact if_neg (by simp at hi; omega)

theorem meets_builtIn {k : Call} (b : isBuiltIn k) : Meets (impl h lanes) (ideal C R Q sh) Φ k := by
  intro known a ι ν s e _
  simp only [isBuiltIn, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true] at b
  have := (act_data h (name := k.name) (by have := b.1; simp only [List.mem_cons] at this ⊢; tauto) e).1
  obtain ⟨x, hx, c⟩ := b.2
  have := List.any_eq_false.1 this x hx
  cases x <;> first | exact absurd rfl this | cases c

/-- An argument of nine words or less. -/
abbrev Small (a : Arg) : Prop := small a = true

theorem number {args ι env a n} (K : Known F C.p lanes args ι env) (m : a ∈ args) (s : Small a) (e : a.ideal ι = [n]) : (value env a).number = n ∧ n < 2 ^ 576 := by
  cases a with
  | dat k => obtain ⟨x, y⟩ := is_num ((show ι k = [n] from e) ▸ K k (.inl m)); exact ⟨congrArg Data.number x, y⟩
  | const k => cases e; exact ⟨rfl, of_decide_eq_true s⟩
  | int i => cases e; exact ⟨rfl, by have := of_decide_eq_true s; omega⟩
  | _ => cases s

theorem ideal_dat (ι a) : Arg.ideal ι (.dat a) = ι a := rfl
theorem ideal_const (ι a) : Arg.ideal ι (.const a) = [a] := rfl
theorem num_is' {n d} (e : d = [n]) (h : n < 2 ^ 576) : is F C.p lanes (.num n) d := e ▸ num_is h
theorem one_res {res : List (List W)} (l : res.length = 1) : ∃ y, res = [y] := List.length_eq_one_iff.1 l
theorem nine_is {y : List W} (l : y.length = 9) {n} (e : val 64 y = n) : is F C.p lanes (.num (val 64 y)) [n] := e ▸ num_is (by simpa [l] using val_lt y)

macro "junk" : tactic => `(tactic| (rw [gives] <;> first | exact is_junk _ | simp_all))

end NistP.GoSmall.Trace.Link
