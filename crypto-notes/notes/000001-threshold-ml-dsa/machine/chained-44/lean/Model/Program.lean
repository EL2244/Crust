import Model.Model
import Model.Kits
set_option linter.unusedSectionVars false
namespace MM.Pg
open Lean.Grind

/-- The three supplies of masks: working masks, output masks, and the masks x̂ of round 5 of a batch. -/
inductive Kind | W | O | X
  deriving DecidableEq

/-- A dealt value by its use: source number n (working deal), input number n (output deal: ŝ, or the sources of trits),
or mask number n of a supply. The places in the deals are given apart (batchPlace, keygenPlace). -/
inductive Pl
  | src (n : Nat)
  | inp (n : Nat)
  | msk (k : Kind) (n : Nat)
  deriving DecidableEq

abbrev A (F : Type) := Aff Pl F
abbrev Cnt := Kind → Nat

section Wires
variable {F : Type} [Field F]

def cst (c : F) : A F := ⟨c, []⟩
def var (p : Pl) : A F := ⟨0, [(1, p)]⟩
def add (a b : A F) : A F := ⟨a.c + b.c, a.ts ++ b.ts⟩
def smul (r : F) (a : A F) : A F := ⟨r * a.c, a.ts.map fun t => (r * t.1, t.2)⟩
def sum : Nat → (Nat → A F) → A F
  | 0, _ => cst 0
  | n + 1, f => add (sum n f) (f n)

variable (s : Pl → F)
theorem eval_cst (c : F) : (cst c).eval s = c := by simp only [cst, Aff.eval, lsum_nil]; grind
theorem eval_var (p : Pl) : (var p : A F).eval s = s p := by simp only [var, Aff.eval, lsum_cons, lsum_nil]; grind
theorem eval_add (a b : A F) : (add a b).eval s = a.eval s + b.eval s := by
  simp only [add, Aff.eval, lsum_append]; grind
theorem eval_smul (r : F) (a : A F) : (smul r a).eval s = r * a.eval s := by
  simp only [smul, Aff.eval, lsum_map]
  rw [lsum_congr (g := fun t => r * (t.1 * s t.2)) fun t _ => by grind, lsum_mul_left]; grind
theorem eval_sum (n : Nat) (f : Nat → A F) : (sum n f).eval s = lsum (List.range n) fun i => (f i).eval s := by
  induction n with
  | zero => exact eval_cst s 0
  | succ n ih => rw [sum, eval_add, ih, lsum_range_succ]

def Av (S : Pl → Prop) (a : A F) : Prop := ∀ p, a.Reads p → S p
def AvG (S : Pl → Prop) (g : Rel Pl F) : Prop := ∀ p, g.Reads p → S p

variable {S S' : Pl → Prop}
theorem Av.mono {a : A F} (h : Av S a) (hs : ∀ p, S p → S' p) : Av S' a := fun p hp => hs p (h p hp)
theorem AvG.mono {g : Rel Pl F} (h : AvG S g) (hs : ∀ p, S p → S' p) : AvG S' g := fun p hp => hs p (h p hp)
theorem av_cst (c : F) : Av S (cst c) := fun _ ⟨_, h, _⟩ => by cases h
theorem av_var {p : Pl} (h : S p) : Av S (var p : A F) := fun _ ⟨t, ht, e⟩ => by
  simp only [var, List.mem_singleton] at ht; subst ht; exact e ▸ h
theorem av_add {a b : A F} (ha : Av S a) (hb : Av S b) : Av S (add a b) := fun p ⟨t, ht, e⟩ => by
  rcases List.mem_append.1 ht with h | h
  · exact ha p ⟨t, h, e⟩
  · exact hb p ⟨t, h, e⟩
theorem av_smul (r : F) {a : A F} (ha : Av S a) : Av S (smul r a) := fun p ⟨_, ht, e⟩ => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact ha p ⟨u, hu, e⟩
theorem av_sum {n : Nat} {f : Nat → A F} (h : ∀ i, i < n → Av S (f i)) : Av S (sum n f) := by
  induction n with
  | zero => exact av_cst 0
  | succ n ih => exact av_add (ih fun i hi => h i (by omega)) (h n (by omega))
theorem av_ite {c : Prop} [Decidable c] {a b : A F} (ha : Av S a) (hb : Av S b) : Av S (if c then a else b) := by
  split <;> assumption
theorem avG_mk {ps : List (A F × A F)} {l : A F} (hp : ∀ x ∈ ps, Av S x.1 ∧ Av S x.2) (hl : Av S l) :
    AvG S ⟨ps, l⟩ := by
  rintro p (⟨x, hx, h | h⟩ | h)
  · exact (hp x hx).1 p h
  · exact (hp x hx).2 p h
  · exact hl p h

end Wires

/-- specs/moulin-majority-bytes.md, section 4.2: A relation is a list of products, each with a left factor x_j and a right factor y_j, a linear part and a mask.
Reveal has the mask 0. Mul takes the next unused working mask, or the next unused output mask where the program says so. -/
structure Req (F : Type) where
  gate : Rel Pl F
  kind : Option Kind

/-- A relation in the log, with the mask that it took. -/
structure Ent (F : Type) where
  gate : Rel Pl F
  mask : Option (Kind × Nat)

def bump (c : Cnt) (k : Kind) : Cnt := fun k' => if k' = k then c k' + 1 else c k'

/-- The kind of mask and the number of products of a relation: one row of a byte table. -/
abbrev Sh := Option Kind × Nat
def Req.sh {F : Type} (r : Req F) : Sh := (r.kind, r.gate.prods.length)
def Ent.sh {F : Type} (e : Ent F) : Sh := (e.mask.map (·.1), e.gate.prods.length)
/-- The counters after relations of these shapes. -/
def after (c : Cnt) (l : List Sh) : Cnt := fun k => c k + l.countP (·.1 = some k)

section Build
variable {F : Type} [Field F]

def alloc : Cnt → List (Req F) → List (Ent F)
  | _, [] => []
  | c, r :: l => match r.kind with
    | none => ⟨r.gate, none⟩ :: alloc c l
    | some k => ⟨r.gate, some (k, c k)⟩ :: alloc (bump c k) l

/-- specs/moulin-majority-bytes.md, section 4.2: x_0 is the linear part less the mask. The relation as it is revealed and logged. -/
def Ent.rel (e : Ent F) : Rel Pl F := match e.mask with
  | none => e.gate
  | some m => ⟨e.gate.prods, add e.gate.lin (smul (-1) (var (.msk m.1 m.2)))⟩

/-- specs/moulin-majority.md, section 3: set [z] = [ẑ] + z_pub; specs/moulin-majority-bytes.md, section 6.3: Each output is its mask plus the value that opened under it. -/
def Ent.wire (e : Ent F) (z : F) : A F := match e.mask with
  | none => cst z
  | some m => add (var (.msk m.1 m.2)) (cst z)

/-- A program: rounds of relations. What a round asks for is fixed before the round, and its results serve later rounds. -/
inductive Circ (F : Type) (α : Type) where
  | done (a : α)
  | round (reqs : List (Req F)) (k : (Nat → A F) → Circ F α)

def wires (es : List (Ent F)) (zp : Nat → F) (t : Nat) (j : Nat) : A F :=
  match es[j]? with | some e => e.wire (zp (t + j)) | none => cst 0

/-- The relations by round and the result, when relation number t (from 0, across rounds) opens as zp t. -/
def Circ.run {α : Type} : Circ F α → (Nat → F) → Nat → Cnt → List (List (Ent F)) × α
  | .done a, _, _, _ => ([], a)
  | .round reqs k, zp, t, c =>
    let x := (k (wires (alloc c reqs) zp t)).run zp (t + reqs.length) (after c (reqs.map Req.sh))
    (alloc c reqs :: x.1, x.2)

theorem Ent.rel_eval (e : Ent F) (s : Pl → F) :
    e.rel.eval s = e.gate.eval s - match e.mask with | none => 0 | some m => s (.msk m.1 m.2) := by
  unfold Ent.rel
  cases e.mask with
  | none => grind
  | some m => simp only [Rel.eval, eval_add, eval_smul, eval_var]; grind

theorem Ent.rel_prods (e : Ent F) : e.rel.prods = e.gate.prods := by unfold Ent.rel; cases e.mask <;> rfl

theorem length_alloc (c : Cnt) (l : List (Req F)) : (alloc c l).length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons r l ih => unfold alloc; split <;> simp [ih]

theorem sh_alloc (c : Cnt) (l : List (Req F)) : (alloc c l).map Ent.sh = l.map Req.sh := by
  induction l generalizing c with
  | nil => rfl
  | cons r l ih => unfold alloc; split <;> simp [Ent.sh, Req.sh, *]

theorem alloc_get (c : Cnt) (l : List (Req F)) (j : Nat) {r : Req F} (h : l[j]? = some r) :
    ∃ e, (alloc c l)[j]? = some e ∧ e.gate = r.gate ∧ (r.kind = none → e.mask = none) := by
  induction l generalizing c j with
  | nil => cases h
  | cons x l ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      unfold alloc; split
      · exact ⟨_, rfl, rfl, fun _ => rfl⟩
      · next k hk => exact ⟨_, rfl, rfl, fun e => by rw [hk] at e; cases e⟩
    | succ j => unfold alloc; split <;> exact ih _ j h

theorem after_nil (c : Cnt) : after c [] = c := by funext k; simp [after]
theorem after_append (c : Cnt) (l m : List Sh) : after c (l ++ m) = after (after c l) m := by
  funext k; simp [after, Nat.add_assoc]
theorem after_none (c : Cnt) (n : Nat) (l : List Sh) : after c ((none, n) :: l) = after c l := by
  funext k; simp [after]
theorem after_some (c : Cnt) (k : Kind) (n : Nat) (l : List Sh) : after c ((some k, n) :: l) = after (bump c k) l := by
  funext k'
  by_cases e : k' = k
  · subst e; simp [after, bump]; omega
  · have : ¬ k = k' := fun h => e h.symm
    simp [after, bump, e, this]
theorem le_bump (c : Cnt) (k k' : Kind) : c k' ≤ bump c k k' := by unfold bump; split <;> omega

/-- What exists when the counters stand at c: ns sources, ni inputs, and the masks already taken. -/
def Avail (ns ni : Nat) (c : Cnt) : Pl → Prop
  | .src n => n < ns
  | .inp n => n < ni
  | .msk k n => n < c k

theorem Avail.mono {ns ni : Nat} {c c' : Cnt} (h : ∀ k, c k ≤ c' k) : ∀ p, Avail ns ni c p → Avail ns ni c' p
  | .src _, hp => hp
  | .inp _, hp => hp
  | .msk k _, hp => Nat.lt_of_lt_of_le hp (h k)

def Chain (ns ni : Nat) : Cnt → List (Ent F) → Prop
  | _, [] => True
  | c, e :: L => AvG (Avail ns ni c) e.gate ∧ match e.mask with
    | none => Chain ns ni c L
    | some m => m.2 = c m.1 ∧ Chain ns ni (bump c m.1) L

variable {ns ni : Nat}

theorem chain_alloc {c : Cnt} {l : List (Req F)} (h : ∀ r ∈ l, AvG (Avail ns ni c) r.gate) : Chain ns ni c (alloc c l) := by
  induction l generalizing c with
  | nil => trivial
  | cons r l ih =>
    unfold alloc; split
    · exact ⟨h r List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    · exact ⟨h r List.mem_cons_self, rfl, ih fun x hx => (h x (List.mem_cons_of_mem _ hx)).mono (Avail.mono (le_bump _ _))⟩

theorem chain_append {c : Cnt} {L M : List (Ent F)} (h : Chain ns ni c L) (h' : Chain ns ni (after c (L.map Ent.sh)) M) :
    Chain ns ni c (L ++ M) := by
  induction L generalizing c with
  | nil => simpa [after_nil] using h'
  | cons e L ih =>
    obtain ⟨g, m⟩ := e
    cases m with
    | none => exact ⟨h.1, ih h.2 (by simpa [Ent.sh, after_none] using h')⟩
    | some m => exact ⟨h.1, h.2.1, ih h.2.2 (by simpa [Ent.sh, after_some] using h')⟩

theorem Chain.drop {c : Cnt} {L : List (Ent F)} (h : Chain ns ni c L) (t : Nat) :
    Chain ns ni (after c ((L.take t).map Ent.sh)) (L.drop t) := by
  induction t generalizing c L with
  | zero => simpa [after_nil] using h
  | succ t ih =>
    cases L with
    | nil => trivial
    | cons e L =>
      obtain ⟨g, m⟩ := e
      cases m with
      | none => simpa [Ent.sh, after_none] using ih h.2
      | some m => simpa [Ent.sh, after_some] using ih h.2.2

theorem Chain.get {c : Cnt} {L : List (Ent F)} (h : Chain ns ni c L) {t : Nat} {e : Ent F} (he : L[t]? = some e) :
    AvG (Avail ns ni (after c ((L.take t).map Ent.sh))) e.gate ∧
    ∀ m, e.mask = some m → m.2 = after c ((L.take t).map Ent.sh) m.1 ∧ m.2 < after c ((L.take (t + 1)).map Ent.sh) m.1 := by
  have hd := h.drop t
  obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.1 he
  rw [List.drop_eq_getElem_cons ht] at hd
  refine ⟨hd.1, fun m hm => ?_⟩
  have h2 := hd.2
  rw [hm] at h2
  refine ⟨h2.1, ?_⟩
  rw [List.take_succ_eq_append_getElem ht, List.map_append, after_append, h2.1]
  simp [after, Ent.sh, hm]

theorem after_take_le (c : Cnt) (L : List Sh) (t : Nat) (k : Kind) : after c (L.take t) k ≤ after c L k :=
  Nat.add_le_add_left ((List.take_sublist t L).countP_le) _

theorem Chain.reads {c : Cnt} {L : List (Ent F)} (h : Chain ns ni c L) {t : Nat} {e : Ent F} (he : L[t]? = some e) :
    AvG (Avail ns ni (after c (L.map Ent.sh))) e.rel := by
  have a := h.get he
  simp only [List.map_take] at a
  have g := a.1.mono (Avail.mono (after_take_le c (L.map Ent.sh) t))
  unfold Ent.rel
  split
  · exact g
  · next m hm =>
    refine avG_mk (fun x hx => ⟨fun p hp => g p (Or.inl ⟨x, hx, Or.inl hp⟩), fun p hp => g p (Or.inl ⟨x, hx, Or.inr hp⟩)⟩)
      (av_add (fun p hp => g p (Or.inr hp)) (av_smul _ (av_var ?_)))
    exact Nat.lt_of_lt_of_le (a.2 m hm).2 (after_take_le c _ _ _)

end Build

section Spec
variable {F : Type} [Field F] {α β : Type} {ns ni : Nat}

def Good (ns ni : Nat) : Circ F α → Cnt → List (List Sh) → (α → Prop) → Prop
  | .done a, _, shs, Q => shs = [] ∧ Q a
  | .round reqs k, c, shs, Q => ∃ tl, shs = reqs.map Req.sh :: tl ∧ (∀ r ∈ reqs, AvG (Avail ns ni c) r.gate) ∧
      ∀ w, (∀ j, Av (Avail ns ni (after c (reqs.map Req.sh))) (w j)) → Good ns ni (k w) (after c (reqs.map Req.sh)) tl Q

theorem av_wires {c : Cnt} {L : List (Ent F)} (h : Chain ns ni c L) (zp : Nat → F) (t j : Nat) :
    Av (Avail ns ni (after c (L.map Ent.sh))) (wires L zp t j) := by
  unfold wires
  split
  · next e he =>
    unfold Ent.wire
    split
    · exact av_cst _
    · next m hm =>
      have := ((h.get he).2 m hm).2
      rw [List.map_take] at this
      exact av_add (av_var (Nat.lt_of_lt_of_le this (after_take_le c _ _ _))) (av_cst _)
  · exact av_cst _

theorem Good.run {P : Circ F α} {c : Cnt} {shs : List (List Sh)} {Q : α → Prop} (h : Good ns ni P c shs Q)
    (zp : Nat → F) (t : Nat) :
    (P.run zp t c).1.map (List.map Ent.sh) = shs ∧ Chain ns ni c (P.run zp t c).1.flatten ∧ Q (P.run zp t c).2 := by
  induction P generalizing c shs t with
  | done a => exact ⟨h.1.symm, trivial, h.2⟩
  | round reqs k ih =>
    obtain ⟨tl, rfl, h1, h2⟩ := h
    have hc := chain_alloc h1
    obtain ⟨a1, a2, a3⟩ := ih _ (h2 _ fun j => sh_alloc c reqs ▸ av_wires hc zp t j) (t + reqs.length)
    refine ⟨?_, ?_, a3⟩
    · simp only [Circ.run, List.map_cons, sh_alloc, a1]
    · simp only [Circ.run, List.flatten_cons]
      exact chain_append hc (sh_alloc c reqs ▸ a2)

theorem Circ.causal (P : Circ F α) (zp zp' : Nat → F) (t : Nat) (c : Cnt) (r : Nat)
    (h : ∀ u, u < t + ((P.run zp t c).1.take r).flatten.length → zp u = zp' u) :
    (P.run zp t c).1.take (r + 1) = (P.run zp' t c).1.take (r + 1) := by
  induction P generalizing t c r with
  | done a => rfl
  | round reqs k ih =>
    cases r with
    | zero => rfl
    | succ r =>
      simp only [Circ.run, List.take_succ_cons, List.flatten_cons, List.length_append, length_alloc] at h ⊢
      have e : wires (alloc c reqs) zp t = wires (alloc c reqs) zp' t := by
        funext j
        unfold wires
        split
        · next e he =>
          have := (List.getElem?_eq_some_iff.1 he).1
          rw [length_alloc] at this
          rw [h _ (by omega)]
        · rfl
      rw [← e, ih _ _ _ r fun u hu => h u (by omega)]

def Res (s : Pl → F) (r : Req F) (w : A F) : Prop :=
  w.eval s = r.gate.eval s ∧ (r.kind = none → w.c = r.gate.eval s)

def Sem (s : Pl → F) : Circ F α → (α → Prop) → Prop
  | .done a, Q => Q a
  | .round reqs k, Q => ∀ w, (∀ j r, reqs[j]? = some r → Res s r (w j)) → Sem s (k w) Q

/-- All logged relations are true on the secrets s. -/
def AllTrue (s : Pl → F) (L : List (Ent F)) (zp : Nat → F) (t : Nat) : Prop :=
  ∀ j e, L[j]? = some e → e.rel.eval s = zp (t + j)

theorem Sem.run {s : Pl → F} {P : Circ F α} {Q : α → Prop} (h : Sem s P Q) (zp : Nat → F) (t : Nat) (c : Cnt)
    (ht : AllTrue s (P.run zp t c).1.flatten zp t) : Q (P.run zp t c).2 := by
  induction P generalizing t c with
  | done a => exact h
  | round reqs k ih =>
    simp only [Circ.run, List.flatten_cons] at ht
    refine ih _ (h _ fun j r hr => ?_) _ _ fun j e he => ?_
    · obtain ⟨e, he, hg, hk⟩ := alloc_get c reqs j hr
      have h1 := ht j e (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]; exact he)
      rw [Ent.rel_eval] at h1
      simp only [Res, wires, he, Ent.wire, ← hg]
      cases hm : e.mask with
      | none =>
        rw [hm] at h1
        exact ⟨by rw [eval_cst]; grind, fun _ => by show zp (t + j) = _; grind⟩
      | some m =>
        rw [hm] at h1
        exact ⟨by rw [eval_add, eval_var, eval_cst]; grind, fun e => by rw [hk e] at hm; cases hm⟩
    · have := ht (reqs.length + j) e (by
        rw [List.getElem?_append_right (by rw [length_alloc]; omega), length_alloc, Nat.add_sub_cancel_left]; exact he)
      rwa [← Nat.add_assoc] at this

/-- A part of a round: its relations in order, and what is formed from their results. -/
structure Rnd (F α : Type) where
  reqs : List (Req F)
  k : (Nat → A F) → α

instance : Inhabited (A F) := ⟨cst 0⟩

def Rnd.pure (a : α) : Rnd F α := ⟨[], fun _ => a⟩
def Rnd.map (f : α → β) (b : Rnd F α) : Rnd F β := ⟨b.reqs, fun w => f (b.k w)⟩
/-- First the relations of a, then those of b. -/
def Rnd.both (a : Rnd F α) (b : Rnd F β) : Rnd F (α × β) :=
  ⟨a.reqs ++ b.reqs, fun w => (a.k w, b.k fun j => w (a.reqs.length + j))⟩
/-- One relation under a mask. -/
def mul (k : Kind) (ps : List (A F × A F)) (l : A F) : Rnd F (A F) := ⟨[⟨⟨ps, l⟩, some k⟩], fun w => w 0⟩
/-- specs/moulin-majority-bytes.md, section 6.3: A times is one product under the next working mask. -/
def times (x y : A F) : Rnd F (A F) := mul .W [(x, y)] (cst 0)
/-- One relation with the mask 0. The result is the opened value. -/
def reveal (ps : List (A F × A F)) (l : A F) : Rnd F F := ⟨[⟨⟨ps, l⟩, none⟩], fun w => (w 0).c⟩
/-- For i = 0, …, n − 1 in turn. -/
def forN [Inhabited α] : Nat → (Nat → Rnd F α) → Rnd F (Nat → α)
  | 0, _ => .pure fun _ => default
  | n + 1, f => ((forN n f).both (f n)).map fun x i => if i = n then x.2 else x.1 i
def forL : List β → (β → Rnd F α) → Rnd F (List (β × α))
  | [], _ => .pure []
  | b :: l, f => ((f b).both (forL l f)).map fun x => (b, x.1) :: x.2
def Rnd.then (b : Rnd F β) (f : β → Circ F α) : Circ F α := .round b.reqs fun w => f (b.k w)

def RGood (S S' : Pl → Prop) (b : Rnd F α) (sh : List Sh) (Q : α → Prop) : Prop :=
  b.reqs.map Req.sh = sh ∧ (∀ r ∈ b.reqs, AvG S r.gate) ∧ ∀ w, (∀ j, Av S' (w j)) → Q (b.k w)
def RSem (s : Pl → F) (b : Rnd F α) (Q : α → Prop) : Prop :=
  ∀ w, (∀ j r, b.reqs[j]? = some r → Res s r (w j)) → Q (b.k w)

variable {S S' : Pl → Prop} {s : Pl → F}

theorem Good.then {b : Rnd F β} {f : β → Circ F α} {c c' : Cnt} {sh : List Sh} {tl : List (List Sh)} {R : β → Prop}
    {Q : α → Prop} (hc : after c sh = c') (h : RGood (Avail ns ni c) (Avail ns ni c') b sh R)
    (h' : ∀ x, R x → Good ns ni (f x) c' tl Q) : Good ns ni (b.then f) c (sh :: tl) Q := by
  obtain ⟨rfl, h1, h2⟩ := h
  subst hc
  exact ⟨tl, rfl, h1, fun w hw => h' _ (h2 w hw)⟩

theorem Sem.then {b : Rnd F β} {f : β → Circ F α} {R : β → Prop} {Q : α → Prop} (h : RSem s b R)
    (h' : ∀ x, R x → Sem s (f x) Q) : Sem s (b.then f) Q := fun w hw => h' _ (h w hw)

theorem RGood.imp {b : Rnd F α} {sh sh' : List Sh} {Q Q' : α → Prop} (h : RGood S S' b sh Q) (e : sh = sh')
    (hq : ∀ x, Q x → Q' x) : RGood S S' b sh' Q' := ⟨e ▸ h.1, h.2.1, fun w hw => hq _ (h.2.2 w hw)⟩
theorem RSem.imp {b : Rnd F α} {Q Q' : α → Prop} (h : RSem s b Q) (hq : ∀ x, Q x → Q' x) : RSem s b Q' :=
  fun w hw => hq _ (h w hw)

theorem rgood_pure {a : α} {Q : α → Prop} (h : Q a) : RGood S S' (Rnd.pure a : Rnd F α) [] Q :=
  ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => h⟩
theorem rsem_pure {a : α} {Q : α → Prop} (h : Q a) : RSem s (Rnd.pure a : Rnd F α) Q := fun _ _ => h
theorem RGood.map {b : Rnd F α} {sh : List Sh} {Q : α → Prop} {R : β → Prop} {f : α → β} (h : RGood S S' b sh Q)
    (hf : ∀ x, Q x → R (f x)) : RGood S S' (b.map f) sh R := ⟨h.1, h.2.1, fun w hw => hf _ (h.2.2 w hw)⟩
theorem RSem.map {b : Rnd F α} {Q : α → Prop} {R : β → Prop} {f : α → β} (h : RSem s b Q)
    (hf : ∀ x, Q x → R (f x)) : RSem s (b.map f) R := fun w hw => hf _ (h w hw)

theorem RGood.both {a : Rnd F α} {b : Rnd F β} {sh sh' : List Sh} {Q : α → Prop} {R : β → Prop}
    (h : RGood S S' a sh Q) (h' : RGood S S' b sh' R) : RGood S S' (a.both b) (sh ++ sh') fun x => Q x.1 ∧ R x.2 :=
  ⟨by rw [← h.1, ← h'.1]; exact List.map_append, fun r hr => (List.mem_append.1 hr).elim (h.2.1 r) (h'.2.1 r),
   fun w hw => ⟨h.2.2 w hw, h'.2.2 _ fun _ => hw _⟩⟩
theorem RSem.both {a : Rnd F α} {b : Rnd F β} {Q : α → Prop} {R : β → Prop} (h : RSem s a Q) (h' : RSem s b R) :
    RSem s (a.both b) fun x => Q x.1 ∧ R x.2 := fun w hw =>
  ⟨h w fun j r hr => hw j r (by
      show (a.reqs ++ b.reqs)[j]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr).1]; exact hr),
   h' _ fun j r hr => hw _ r (by
      show (a.reqs ++ b.reqs)[a.reqs.length + j]? = _
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hr)⟩

theorem rgood_mul (k : Kind) {ps : List (A F × A F)} {l : A F} (hp : ∀ x ∈ ps, Av S x.1 ∧ Av S x.2) (hl : Av S l) :
    RGood S S' (mul k ps l) [(some k, ps.length)] (Av S') :=
  ⟨rfl, fun r hr => by simp only [mul, List.mem_singleton] at hr; subst hr; exact avG_mk hp hl, fun _ hw => hw 0⟩
theorem rgood_times {x y : A F} (hx : Av S x) (hy : Av S y) : RGood S S' (times x y) [(some .W, 1)] (Av S') :=
  rgood_mul .W (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨hx, hy⟩) (av_cst 0)
theorem rgood_reveal {ps : List (A F × A F)} {l : A F} (hp : ∀ x ∈ ps, Av S x.1 ∧ Av S x.2) (hl : Av S l) :
    RGood S S' (reveal ps l) [(none, ps.length)] fun _ => True :=
  ⟨rfl, fun r hr => by simp only [reveal, List.mem_singleton] at hr; subst hr; exact avG_mk hp hl, fun _ _ => trivial⟩

theorem rsem_mul (k : Kind) (ps : List (A F × A F)) (l : A F) :
    RSem s (mul k ps l) fun w => w.eval s = lsum ps (fun p => p.1.eval s * p.2.eval s) + l.eval s :=
  fun _ hw => (hw 0 _ rfl).1
theorem rsem_times (x y : A F) : RSem s (times x y) fun w => w.eval s = x.eval s * y.eval s :=
  (rsem_mul .W _ _).imp fun w h => by rw [h, eval_cst, lsum_cons, lsum_nil]; grind
theorem rsem_reveal (ps : List (A F × A F)) (l : A F) :
    RSem s (reveal ps l) fun z => z = lsum ps (fun p => p.1.eval s * p.2.eval s) + l.eval s :=
  fun _ hw => (hw 0 _ rfl).2 rfl

theorem rgood_forN [Inhabited α] {n : Nat} {f : Nat → Rnd F α} {sh : Nat → List Sh} {Q : Nat → α → Prop}
    (h : ∀ i, i < n → RGood S S' (f i) (sh i) (Q i)) :
    RGood S S' (forN n f) ((List.range n).flatMap sh) fun g => ∀ i, i < n → Q i (g i) := by
  induction n with
  | zero => exact rgood_pure fun i hi => absurd hi (by omega)
  | succ n ih =>
    refine (((ih fun i hi => h i (by omega)).both (h n (by omega))).map fun x hx i hi => ?_).imp
      (by rw [List.range_succ, List.flatMap_append]; simp) fun _ h => h
    dsimp only
    split
    · next e => exact e ▸ hx.2
    · exact hx.1 i (by omega)

theorem rsem_forN [Inhabited α] {n : Nat} {f : Nat → Rnd F α} {Q : Nat → α → Prop}
    (h : ∀ i, i < n → RSem s (f i) (Q i)) : RSem s (forN n f) fun g => ∀ i, i < n → Q i (g i) := by
  induction n with
  | zero => exact rsem_pure fun i hi => absurd hi (by omega)
  | succ n ih =>
    refine ((ih fun i hi => h i (by omega)).both (h n (by omega))).map fun x hx i hi => ?_
    split
    · next e => exact e ▸ hx.2
    · exact hx.1 i (by omega)

theorem flatMap_replicate (n m : Nat) (x : Sh) :
    (List.range n).flatMap (fun _ => List.replicate m x) = List.replicate (n * m) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, ← List.replicate_append_replicate]; simp

theorem rgood_forN_rep [Inhabited α] {n m : Nat} {x : Sh} {f : Nat → Rnd F α} {Q : Nat → α → Prop}
    (h : ∀ i, i < n → RGood S S' (f i) (List.replicate m x) (Q i)) :
    RGood S S' (forN n f) (List.replicate (n * m) x) fun g => ∀ i, i < n → Q i (g i) :=
  (rgood_forN h).imp (flatMap_replicate n m x) fun _ h => h

theorem rgood_forN_one [Inhabited α] {n : Nat} {x : Sh} {f : Nat → Rnd F α} {Q : Nat → α → Prop}
    (h : ∀ i, i < n → RGood S S' (f i) [x] (Q i)) :
    RGood S S' (forN n f) (List.replicate n x) fun g => ∀ i, i < n → Q i (g i) :=
  (rgood_forN_rep (m := 1) h).imp (by rw [Nat.mul_one]) fun _ h => h

theorem rgood_forL {l : List β} {x : Sh} {f : β → Rnd F α} {Q : α → Prop} (h : ∀ b ∈ l, RGood S S' (f b) [x] Q) :
    RGood S S' (forL l f) (List.replicate l.length x) fun r => ∀ q ∈ r, Q q.2 := by
  induction l with
  | nil => exact rgood_pure fun _ h => by cases h
  | cons b l ih =>
    refine (((h b List.mem_cons_self).both (ih fun c hc => h c (List.mem_cons_of_mem _ hc))).map fun x hx q hq => ?_).imp
      rfl fun _ h => h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hx.1
    · exact hx.2 q hq

theorem rsem_forL {l : List β} {f : β → Rnd F α} {Q : β → α → Prop} (h : ∀ b ∈ l, RSem s (f b) (Q b)) :
    RSem s (forL l f) fun r => r.map (·.1) = l ∧ ∀ q ∈ r, Q q.1 q.2 := by
  induction l with
  | nil => exact rsem_pure ⟨rfl, fun _ h => by cases h⟩
  | cons b l ih =>
    refine ((h b List.mem_cons_self).both (ih fun c hc => h c (List.mem_cons_of_mem _ hc))).map fun x hx => ⟨?_, ?_⟩
    · simp [hx.2.1]
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hx.1
      · exact hx.2.2 q hq

theorem after_rep_none (c : Cnt) (n m : Nat) : after c (List.replicate n (none, m)) = c := by
  funext k; simp [after, List.countP_replicate]
theorem after_rep_some (c : Cnt) (n m : Nat) (k : Kind) :
    after c (List.replicate n (some k, m)) = fun k' => if k' = k then c k' + n else c k' := by
  funext k'
  by_cases e : k' = k
  · subst e; simp [after, List.countP_replicate]
  · have : ¬ k = k' := fun h => e h.symm
    simp [after, List.countP_replicate, e, this]

end Spec

/-- What the programs read from the field 𝔽_P: the point ω of the slots, the root ϱ < P/2 of an opened square, and the
representative in [0, P) of an opened value. -/
structure Consts (F : Type) where
  ω : F
  root : F → F
  val : F → Nat

def primeP : Nat := 16291530649
/-- The number of ones among the low n bits. -/
def ones (n x : Nat) : Nat := ((List.range n).filter x.testBit).length
/-- The number of segments of a comparison on n digits after t steps. -/
def segs (n : Nat) : Nat → Nat
  | 0 => n
  | t + 1 => (segs n t + 1) / 2

section Pieces
variable {F : Type} [Field F]
attribute [local instance] Semiring.natCast Ring.intCast

instance (priority := low) : Inhabited F := ⟨0⟩

def ind (p : Prop) [Decidable p] : F := if p then 1 else 0
/-- specs/moulin-majority-bytes.md, section 4.2: A sign is [a]/ϱ for the root ϱ < P/2, and its bit is (1 + sign)/2. sq n is the opened square of source n. -/
def sign (C : Consts F) (sq : Nat → F) (n : Nat) : A F := smul (C.root (sq n))⁻¹ (var (.src n))
def bitW (C : Consts F) (sq : Nat → F) (n : Nat) : A F := smul 2⁻¹ (add (cst 1) (sign C sq n))
/-- specs/moulin-majority-bytes.md, section 4.2: A number is ∑_j 2^j b_j over its bits, low bit first. -/
def num (β : Nat → A F) (n : Nat) : A F := sum n fun j => smul (2 ^ j) (β j)
/-- specs/moulin-majority-bytes.md, section 4.2: Round 3 starts with the Sum of the relations a ⋅ a for all sources in order. -/
def squares (n : Nat) : Rnd F (Nat → F) :=
  forN n fun i => reveal [(var (.src i), var (.src i))] (cst 0)
/-- specs/moulin-majority-bytes.md, section 4.2: the pair product of digit i is the Mul π_i = b_{2i+1} ⋅ b_{2i}. -/
def pairProds (β : Nat → A F) (n : Nat) : Rnd F (Nat → A F) := forN n fun d => times (β (2 * d + 1)) (β (2 * d))
/-- specs/moulin-majority-bytes.md, section 4.2: g_0 + (g_1 − g_0) b_{2i} + (g_2 − g_0) b_{2i+1} + (g_0 − g_1 − g_2 + g_3) π_i. -/
def digitFn (g : Nat → F) (β π : Nat → A F) (i : Nat) : A F :=
  add (add (add (cst (g 0)) (smul (g 1 - g 0) (β (2 * i)))) (smul (g 2 - g 0) (β (2 * i + 1))))
    (smul (g 0 - g 1 - g 2 + g 3) (π i))

structure Sg (F : Type) where
  lt : Nat → A F
  eq : Nat → A F
instance : Inhabited (Sg F) := ⟨⟨fun _ => cst 0, fun _ => cst 0⟩⟩

/-- specs/moulin-majority-bytes.md, section 4.2: a list of n segments (lt_0, eq_0), …, the top digit first, where a digit x facing the digit d of the bound has
lt = [x < d] and eq = [x = d]. -/
def segInit (β π : Nat → A F) (bd n : Nat) : Sg F where
  lt k := digitFn (fun x => ind (x < bd / 4 ^ (n - 1 - k) % 4)) β π (n - 1 - k)
  eq k := digitFn (fun x => ind (x = bd / 4 ^ (n - 1 - k) % 4)) β π (n - 1 - k)

/-- specs/moulin-majority-bytes.md, section 4.2: in each j = 0, … , ⌊n/2⌋ − 1. It makes the Mul eq_{2j} ⋅ lt_{2j+1}, and then eq_{2j} ⋅ eq_{2j+1} unless 2j + 2 = n.
Segment j becomes lt_{2j} plus the first product, with the second product as eq. For odd n the last segment moves up unchanged. -/
def lessStep (n : Nat) (s : Sg F) : Rnd F (Sg F) :=
  (forN (n / 2) fun j => (times (s.eq (2 * j)) (s.lt (2 * j + 1))).both
    (if 2 * j + 2 = n then .pure (cst 0) else times (s.eq (2 * j)) (s.eq (2 * j + 1)))).map fun r =>
    ⟨fun j => if j < n / 2 then add (s.lt (2 * j)) (r j).1 else s.lt (n - 1),
     fun j => if j < n / 2 then (r j).2 else s.eq (n - 1)⟩

/-- Slot k of a polynomial is its value at ω^k. -/
def slot (ω : F) (k : Nat) (a : Nat → A F) : A F := sum 256 fun i => smul (ω ^ (k * i)) (a i)

variable {S S' : Pl → Prop}

theorem av_sign (C : Consts F) (sq : Nat → F) {n : Nat} (h : S (.src n)) : Av S (sign C sq n) := av_smul _ (av_var h)
theorem av_bitW (C : Consts F) (sq : Nat → F) {n : Nat} (h : S (.src n)) : Av S (bitW C sq n) :=
  av_smul _ (av_add (av_cst _) (av_sign C sq h))
theorem av_num {β : Nat → A F} {n : Nat} (h : ∀ j, j < n → Av S (β j)) : Av S (num β n) :=
  av_sum fun j hj => av_smul _ (h j hj)
theorem av_slot (ψ : F) (k : Nat) {a : Nat → A F} (h : ∀ i, i < 256 → Av S (a i)) : Av S (slot ψ k a) :=
  av_sum fun i hi => av_smul _ (h i hi)

theorem good_squares {n : Nat} (h : ∀ i, i < n → S (.src i)) :
    RGood S S' (squares n : Rnd F _) (List.replicate n (none, 1)) fun _ => True := by
  unfold squares
  refine (rgood_forN_one (x := (none, 1)) (Q := fun _ _ => True) fun i hi => ?_).imp rfl fun _ _ => trivial
  exact rgood_reveal (fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact ⟨av_var (h i hi), av_var (h i hi)⟩) (av_cst 0)

abbrev W1 : Sh := (some .W, 1)

theorem good_pairProds {β : Nat → A F} {n : Nat} (h : ∀ j, j < 2 * n → Av S (β j)) :
    RGood S S' (pairProds β n) (List.replicate n W1) fun π => ∀ d, d < n → Av S' (π d) :=
  rgood_forN_one fun d hd => rgood_times (h _ (by omega)) (h _ (by omega))

def SgAv (S : Pl → Prop) (s : Sg F) : Prop := ∀ j, Av S (s.lt j) ∧ Av S (s.eq j)
theorem av_segInit {β π : Nat → A F} (bd : Nat) {n : Nat} (hn : 0 < n) (hβ : ∀ j, j < 2 * n → Av S (β j))
    (hπ : ∀ d, d < n → Av S (π d)) : SgAv S (segInit β π bd n) := fun k => by
  have : ∀ g, Av S (digitFn g β π (n - 1 - k)) := fun g =>
    av_add (av_add (av_add (av_cst _) (av_smul _ (hβ _ (by omega)))) (av_smul _ (hβ _ (by omega))))
      (av_smul _ (hπ _ (by omega)))
  exact ⟨this _, this _⟩

theorem less_shape (n : Nat) :
    (List.range (n / 2)).flatMap (fun j => [W1] ++ if 2 * j + 2 = n then [] else [W1]) = List.replicate (n - 1) W1 := by
  have key : ∀ m, 2 * m + 1 ≤ n → (List.range m).flatMap (fun j => [W1] ++ if 2 * j + 2 = n then [] else [W1])
      = List.replicate (2 * m) W1 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton, if_neg (by omega),
        show 2 * (m + 1) = 2 * m + 2 by omega, ← List.replicate_append_replicate]; rfl
  by_cases h : n % 2 = 1
  · rw [key _ (by omega)]; congr 1; omega
  · cases hm : n / 2 with
    | zero => have : n = 0 := by omega
              subst this; rfl
    | succ m =>
      rw [List.range_succ, List.flatMap_append, key m (by omega), List.flatMap_singleton, if_pos (by omega),
        show n - 1 = 2 * m + 1 by omega, ← List.replicate_append_replicate]; rfl

theorem good_lessStep (n : Nat) {s : Sg F} (h : SgAv S s) (hs : ∀ p, S p → S' p) :
    RGood S S' (lessStep n s) (List.replicate (n - 1) W1) (SgAv S') := by
  refine ((rgood_forN (sh := fun j => [W1] ++ if 2 * j + 2 = n then [] else [W1])
    (Q := fun _ x => Av S' x.1 ∧ Av S' x.2) fun j _ => (rgood_times (h _).2 (h _).1).both ?_).map ?_).imp
    (less_shape n) fun _ h => h
  · split
    · exact rgood_pure (av_cst 0)
    · exact rgood_times (h _).2 (h _).2
  · intro r hr j
    dsimp only
    split
    · next hj => exact ⟨av_add ((h _).1.mono hs) (hr j hj).1, (hr j hj).2⟩
    · exact ⟨(h _).1.mono hs, (h _).2.mono hs⟩

theorem flatMap_replicate_sum (n : Nat) (f : Nat → Nat) (x : Sh) :
    (List.range n).flatMap (fun i => List.replicate (f i) x) = List.replicate ((List.range n).map f).sum x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.map_append, List.sum_append]; simp

/-- specs/moulin-majority-bytes.md, section 4.2: One step takes the comparisons in the order in which they were set up. Step t + 1 on m comparisons, the i-th on
dg i digits. -/
def lessAll (m : Nat) (dg : Nat → Nat) (t : Nat) (s : Nat → Sg F) : Rnd F (Nat → Sg F) :=
  forN m fun i => lessStep (segs (dg i) t) (s i)

theorem good_lessAll {m : Nat} (dg : Nat → Nat) (t : Nat) {s : Nat → Sg F} (h : ∀ i, i < m → SgAv S (s i))
    (hs : ∀ p, S p → S' p) {n : Nat} (hn : ((List.range m).map fun i => segs (dg i) t - 1).sum = n) :
    RGood S S' (lessAll m dg t s) (List.replicate n W1) fun s' => ∀ i, i < m → SgAv S' (s' i) :=
  (rgood_forN fun i hi => good_lessStep _ (h i hi) hs).imp (by rw [flatMap_replicate_sum, hn]) fun _ h => h

end Pieces

def cnt3 (w o x : Nat) : Cnt | .W => w | .O => o | .X => x

theorem rep_app (a b : Nat) (x : Sh) : List.replicate a x ++ List.replicate b x = List.replicate (a + b) x :=
  List.replicate_append_replicate

theorem after_two (w o x n m n' m' : Nat) (k k' : Option Kind) :
    after (cnt3 w o x) (List.replicate n (k, m) ++ List.replicate n' (k', m')) =
      cnt3 (w + (if k = some .W then n else 0) + if k' = some .W then n' else 0)
        (o + (if k = some .O then n else 0) + if k' = some .O then n' else 0)
        (x + (if k = some .X then n else 0) + if k' = some .X then n' else 0) := by
  funext j
  cases j <;> simp [after, cnt3, List.countP_replicate, Nat.add_assoc]

theorem after_one (w o x n m : Nat) (k : Option Kind) :
    after (cnt3 w o x) (List.replicate n (k, m)) = cnt3 (w + if k = some .W then n else 0)
      (o + if k = some .O then n else 0) (x + if k = some .X then n else 0) := by
  funext j
  cases j <;> simp [after, cnt3, List.countP_replicate]

theorem cnt3_congr {w o x w' o' x' : Nat} (h1 : w = w') (h2 : o = o') (h3 : x = x') : cnt3 w o x = cnt3 w' o' x' := by
  rw [h1, h2, h3]

theorem avail3 {ns ni w o x w' o' x' : Nat} (h1 : w ≤ w') (h2 : o ≤ o') (h3 : x ≤ x') :
    ∀ p, Avail ns ni (cnt3 w o x) p → Avail ns ni (cnt3 w' o' x') p := Avail.mono fun k => by cases k <;> assumption

section Keygen
variable {F : Type} [Field F] [DecidableEq F] (C : Consts F)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] forN forL sum List.replicate List.range

/-- Bit t of candidate c, and its digit products. -/
def cand (sq : Nat → F) (c t : Nat) : A F := bitW C sq (10650 + 34 * c + t)
def piC (π : Nat → A F) (c d : Nat) : A F := π (17 * c + d)
/-- The n-th triple whose opened product is 0, and the n-th candidate whose bit is 1. With too few the run ends; 0 stands in. -/
def pairNo (z : Nat → F) (n : Nat) : Nat := ((List.range 3550).filter fun j => decide (z j = 0)).getD n 0
def pick (g : Nat → F) (n : Nat) : Nat := ((List.range 92).filter fun c => decide (g c = 1)).getD n 0
/-- The value b0 + 2 b1 + 4 b2 - 2 of triple j, and s_i. -/
def trit (sq : Nat → F) (j : Nat) : A F :=
  add (add (add (bitW C sq (3 * j)) (smul 2 (bitW C sq (3 * j + 1)))) (smul 4 (bitW C sq (3 * j + 2)))) (cst (-2))
def sW (sq z : Nat → F) (i : Nat) : A F := trit C sq (pairNo z i)
/-- Half the weight of polynomial b. -/
def gHalf (b : Nat) : F := if b < 4 then 9 else 18
/-- Coefficient m of the Laurent product with the values γ at the slots 0 to 324 (slot 648 - k has the value of slot k), and of
its fold modulo X^256 + 1. -/
def lau (γ : Nat → A F) (m : Nat) : A F :=
  smul 648⁻¹ (sum 648 fun k => smul (C.ω ^ (k * (648 - m))) (γ (min k (648 - k))))
def gam (γ : Nat → A F) (m : Nat) : A F := add (lau C γ m) (smul (-1) (lau C γ (m + 392)))
/-- The 73 tested values and their caps. -/
def tested (γ γ' x : Nat → A F) (y : A F) (n : Nat) : A F :=
  if n = 0 then gam C γ 0 else if n < 65 then x (n - 1)
  else if n < 70 then sum (if n < 69 then 15 else 4) fun j => x (15 * (n - 65) + j)
  else if n = 70 then sum 64 x else if n = 71 then gam C γ' 0 else y
def cap (n : Nat) : Nat := if n = 0 then 58086 else if n < 71 then 301269196 else if n = 71 then 2224 else 848000
/-- Round 12: [r < o_n + 1] and [r < (o_n - cap_n) mod P] for the candidate r of test n. -/
def cmpT (sq : Nat → F) (π : Nat → A F) (g o : Nat → F) (i : Nat) : Sg F :=
  segInit (cand C sq (pick g (i / 2))) (piC π (pick g (i / 2)))
    (if i % 2 = 0 then C.val (o (i / 2)) + 1 else (((C.val (o (i / 2)) : Int) - cap (i / 2)) % primeP).toNat) 17

def kg4 (sq : Nat → F) : Rnd F ((Nat → F) × (Nat → A F)) :=
  (forN 3550 fun j => reveal [(bitW C sq (3 * j + 2), add (bitW C sq (3 * j)) (bitW C sq (3 * j + 1)))] (cst 0)).both
    (pairProds (fun t => bitW C sq (10650 + t)) 1564)
/-- The products for slot k, over the first n polynomials with the weights w. -/
def slotP (sq z : Nat → F) (n : Nat) (w : Nat → F) (k : Nat) : List (A F × A F) := (List.range n).map fun b =>
  (smul (w b) (slot C.ω k fun j => sW C sq z (256 * b + j)), slot C.ω ((648 - k) % 648) fun j => sW C sq z (256 * b + j))
def kg5 (sq z : Nat → F) (π : Nat → A F) : Rnd F ((Nat → A F) × (Nat → A F) × (Nat → A F) × (Nat → Sg F)) :=
  (forN 2048 fun i => mul .O [] (sW C sq z i)).both
    ((forN 325 fun k => mul .O (slotP C sq z 8 gHalf k) (cst 0)).both
      ((forN 325 fun k => mul .W (slotP C sq z 4 (fun _ => 1) k) (cst 0)).both
        (lessAll 92 (fun _ => 17) 0 fun c => segInit (cand C sq c) (piC π c) primeP 17)))
/-- The second factor of x_{j+1}. -/
def gam2 (γ : Nat → A F) (j : Nat) : A F := if j < 63 then gam C γ (127 - j) else cst 0
def kg6 (γ γ' : Nat → A F) (s : Nat → Sg F) : Rnd F ((Nat → A F) × A F × (Nat → Sg F)) :=
  (forN 64 fun j => mul .W [(gam C γ (j + 1), gam C γ (j + 1)), (gam2 C γ j, gam2 C γ j)] (cst 0)).both
    ((mul .W ((List.range 127).map fun j => (gam C γ' (j + 1), gam C γ' (j + 1))) (cst 0)).both (lessAll 92 (fun _ => 17) 1 s))
def kg10 (s : Nat → Sg F) : Rnd F (Nat → F) := forN 92 fun c => reveal [] ((s c).lt 0)
def kg11 (sq : Nat → F) (v : Nat → A F) (g : Nat → F) : Rnd F (Nat → F) :=
  forN 73 fun n => reveal [] (add (v n) (num (cand C sq (pick g n)) 34))
/-- Round 16: for h = 0 the tests 0 to 36, for h = 1 the tests 37 to 72. The value is 1 if all of them hold. -/
def bitP (s : Nat → Sg F) (h : Nat) : List (A F × A F) := (List.range (37 - h)).flatMap fun j =>
  [((s (2 * (37 * h + j))).eq 0, (s (2 * (37 * h + j))).lt 1),
   (smul (-1) ((s (2 * (37 * h + j) + 1)).eq 0), (s (2 * (37 * h + j) + 1)).lt 1)]
def bitL (s : Nat → Sg F) (o : Nat → F) (h : Nat) : A F :=
  add (sum (37 - h) fun j => add (add ((s (2 * (37 * h + j))).lt 0) (smul (-1) ((s (2 * (37 * h + j) + 1)).lt 0)))
    (cst (ind (C.val (o (37 * h + j)) < cap (37 * h + j))))) (cst (-((36 - h : Nat) : F)))
def kg16 (s : Nat → Sg F) (o : Nat → F) : Rnd F (Nat → A F) :=
  ((mul .O (bitP s 0) (bitL C s o 0)).both (mul .O (bitP s 1) (bitL C s o 1))).map fun r n => if n = 0 then r.1 else r.2

/-- What key generation holds at the check: opened values, and the wires of s, of the slots of Γ and of the two bits. -/
structure KeyOut (F : Type) where
  sq : Nat → F
  z : Nat → F
  s : Nat → A F
  γ : Nat → A F
  good : Nat → F
  o : Nat → F
  bit : Nat → A F

/-- Rounds 3 to 16. -/
def keygen : Circ F (KeyOut F) :=
  (squares 13778).then fun sq => (kg4 C sq).then fun r4 => (kg5 C sq r4.1 r4.2).then fun r5 =>
  (kg6 C r5.2.1 r5.2.2.1 r5.2.2.2).then fun r6 => (lessAll 92 (fun _ => 17) 2 r6.2.2).then fun s7 =>
  (lessAll 92 (fun _ => 17) 3 s7).then fun s8 => (lessAll 92 (fun _ => 17) 4 s8).then fun s9 =>
  (kg10 s9).then fun g => (kg11 C sq (tested C r5.2.1 r5.2.2.1 r6.1 r6.2.1) g).then fun o =>
  (lessAll 146 (fun _ => 17) 0 (cmpT C sq r4.2 g o)).then fun t12 => (lessAll 146 (fun _ => 17) 1 t12).then fun t13 =>
  (lessAll 146 (fun _ => 17) 2 t13).then fun t14 => (lessAll 146 (fun _ => 17) 3 t14).then fun t15 =>
  (kg16 C t15 o).then fun b => .done ⟨sq, r4.1, r5.1, r5.2.1, g, o, b⟩

def keygenShape : List (List Sh) :=
  [List.replicate 13778 (none, 1),
   List.replicate 3550 (none, 1) ++ List.replicate 1564 W1,
   List.replicate 2048 (some .O, 0) ++ (List.replicate 325 (some .O, 8) ++
     (List.replicate 325 (some .W, 4) ++ List.replicate 1472 W1)),
   List.replicate 64 (some .W, 2) ++ (List.replicate 1 (some .W, 127) ++ List.replicate 736 W1),
   List.replicate 368 W1, List.replicate 184 W1, List.replicate 92 W1, List.replicate 92 (none, 0), List.replicate 73 (none, 0),
   List.replicate 2336 W1, List.replicate 1168 W1, List.replicate 584 W1, List.replicate 292 W1,
   List.replicate 1 (some .O, 74) ++ List.replicate 1 (some .O, 72)]

theorem getD_filter_lt {N : Nat} (hN : 0 < N) (p : Nat → Bool) (n : Nat) : ((List.range N).filter p).getD n 0 < N := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ((List.range N).filter p)[n]? with
  | none => exact hN
  | some c => exact List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? h)).1
theorem pick_lt (g : Nat → F) (n : Nat) : pick g n < 92 := getD_filter_lt (by omega) _ n
theorem pairNo_lt (z : Nat → F) (n : Nat) : pairNo z n < 3550 := getD_filter_lt (by omega) _ n

theorem less17 : ∀ t, t < 5 → ((List.range 92).map fun _ => segs 17 t - 1).sum = [1472, 736, 368, 184, 92].getD t 0 ∧
    ((List.range 146).map fun _ => segs 17 t - 1).sum = [2336, 1168, 584, 292, 146].getD t 0 := by decide +kernel

variable {S S' : Pl → Prop} (hs : ∀ n, n < 13778 → S (.src n)) (hm : ∀ p, S p → S' p)

include hs in
theorem av_sW (sq z : Nat → F) (i : Nat) : Av S (sW C sq z i) := by
  have := pairNo_lt z i
  exact av_add (av_add (av_add (av_bitW C sq (hs _ (by omega))) (av_smul _ (av_bitW C sq (hs _ (by omega)))))
    (av_smul _ (av_bitW C sq (hs _ (by omega))))) (av_cst _)

theorem av_gam {γ : Nat → A F} (h : ∀ k, k < 325 → Av S (γ k)) (j : Nat) : Av S (gam C γ j) := by
  have : ∀ m, Av S (lau C γ m) := fun m => av_smul _ (av_sum fun k hk => av_smul _ (h _ (by omega)))
  exact av_add (this _) (av_smul _ (this _))

include hs in
theorem av_cand (sq : Nat → F) {π : Nat → A F} (h : ∀ d, d < 1564 → Av S (π d)) {c : Nat} (hc : c < 92) (bd : Nat) :
    SgAv S (segInit (cand C sq c) (piC π c) bd 17) :=
  av_segInit _ (by omega) (fun t ht => av_bitW C sq (hs _ (by omega))) fun d hd => h _ (by omega)

include hs in
theorem good_slotP (sq z : Nat → F) (n : Nat) (w : Nat → F) (kd : Kind) (k : Nat) :
    RGood S S' (mul kd (slotP C sq z n w k) (cst 0)) [(some kd, n)] (Av S') :=
  (rgood_mul kd (ps := slotP C sq z n w k) (fun x hx => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨av_smul _ (av_slot _ _ fun j _ => av_sW C hs sq z _), av_slot _ _ fun j _ => av_sW C hs sq z _⟩) (av_cst 0)).imp
    (by rw [slotP, List.length_map, List.length_range]) fun _ h => h

include hs hm in
theorem good_kg5 (sq z : Nat → F) {π : Nat → A F} (h : ∀ d, d < 1564 → Av S (π d)) : RGood S S' (kg5 C sq z π)
    (List.replicate 2048 (some .O, 0) ++ (List.replicate 325 (some .O, 8) ++
     (List.replicate 325 (some .W, 4) ++ List.replicate 1472 W1))) fun r =>
      (∀ i, i < 2048 → Av S' (r.1 i)) ∧ (∀ k, k < 325 → Av S' (r.2.1 k)) ∧ (∀ k, k < 325 → Av S' (r.2.2.1 k)) ∧
      ∀ c, c < 92 → SgAv S' (r.2.2.2 c) := by
  have a1 := rgood_forN_one (S' := S') fun i (_ : i < 2048) =>
    rgood_mul .O (ps := []) (fun _ h => absurd h List.not_mem_nil) (av_sW C hs sq z i)
  have a2 := rgood_forN_one (S' := S') fun k (_ : k < 325) => good_slotP C hs sq z 8 gHalf .O k
  have a3 := rgood_forN_one (S' := S') fun k (_ : k < 325) => good_slotP C hs sq z 4 (fun _ => 1) .W k
  exact a1.both (a2.both (a3.both (good_lessAll _ 0 (fun c hc => av_cand C hs sq h hc _) hm (less17 0 (by omega)).1)))

theorem rep_one (x : Sh) : [x] = List.replicate 1 x := by simp

include hm in
theorem good_kg6 {γ γ' : Nat → A F} (h : ∀ k, k < 325 → Av S (γ k)) (h' : ∀ k, k < 325 → Av S (γ' k)) {s : Nat → Sg F}
    (hs : ∀ c, c < 92 → SgAv S (s c)) : RGood S S' (kg6 C γ γ' s)
    (List.replicate 64 (some .W, 2) ++ (List.replicate 1 (some .W, 127) ++ List.replicate 736 W1)) fun r =>
      (∀ j, j < 64 → Av S' (r.1 j)) ∧ Av S' r.2.1 ∧ ∀ c, c < 92 → SgAv S' (r.2.2 c) := by
  have g2 : ∀ j, Av S (gam2 C γ j) := fun j => av_ite (av_gam C h _) (av_cst _)
  have a1 := rgood_forN_one (S' := S') (x := (some .W, 2)) fun j (_ : j < 64) =>
    rgood_mul .W (ps := [(gam C γ (j + 1), gam C γ (j + 1)), (gam2 C γ j, gam2 C γ j)]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨av_gam C h _, av_gam C h _⟩
      · exact ⟨g2 _, g2 _⟩) (av_cst 0)
  have a2 := (rgood_mul (S' := S') .W (ps := (List.range 127).map fun j => (gam C γ' (j + 1), gam C γ' (j + 1))) (fun x hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨av_gam C h' _, av_gam C h' _⟩) (av_cst 0)).imp (sh' := List.replicate 1 (some .W, 127))
      (by rw [List.length_map, List.length_range, rep_one]) fun _ h => h
  exact a1.both (a2.both (good_lessAll _ 1 hs hm (less17 1 (by omega)).1))

theorem av_tested {γ γ' x : Nat → A F} {y : A F} (h : ∀ k, k < 325 → Av S (γ k)) (h' : ∀ k, k < 325 → Av S (γ' k))
    (hx : ∀ j, j < 64 → Av S (x j)) (hy : Av S y) (n : Nat) : Av S (tested C γ γ' x y n) := by
  unfold tested
  split
  · exact av_gam C h _
  split
  · exact hx _ (by omega)
  split
  · exact av_sum fun j hj => hx _ (by split at hj <;> omega)
  split
  · exact av_sum hx
  split
  · exact av_gam C h' _
  · exact hy

theorem length_bitP (s : Nat → Sg F) (h : Nat) : (bitP s h).length = 2 * (37 - h) := by
  unfold bitP
  generalize 37 - h = n
  induction n with
  | zero => rw [List.range_zero]; rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega

theorem good_bit {s : Nat → Sg F} (hs : ∀ c, c < 146 → SgAv S (s c)) (o : Nat → F) {h n : Nat} (hh : h < 2) (hn : 2 * (37 - h) = n) :
    RGood S S' (mul .O (bitP s h) (bitL C s o h)) (List.replicate 1 (some .O, n)) (Av S') :=
  (rgood_mul .O (ps := bitP s h) (fun x hx => by
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    have := List.mem_range.1 hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨(hs _ (by omega) 0).2, (hs _ (by omega) 1).1⟩
    · exact ⟨av_smul _ (hs _ (by omega) 0).2, (hs _ (by omega) 1).1⟩)
    (av_add (av_sum fun j hj => av_add (av_add (hs _ (by omega) 0).1 (av_smul _ (hs _ (by omega) 0).1)) (av_cst _)) (av_cst _))).imp
    (by rw [length_bitP, hn, rep_one]) fun _ h => h

theorem good_keygen : Good 13778 0 (keygen C) (cnt3 0 0 0) keygenShape fun o =>
    let S := Avail 13778 0 (cnt3 9186 2375 0)
    (∀ i, i < 2048 → Av S (o.s i)) ∧ (∀ k, k < 325 → Av S (o.γ k)) ∧ ∀ n, Av S (o.bit n) := by
  have L6 : ∀ {t w w' o : Nat} {s : Nat → Sg F}, t < 5 → (∀ c, c < 92 → SgAv (Avail 13778 0 (cnt3 w o 0)) (s c)) → w ≤ w' →
      RGood (Avail 13778 0 (cnt3 w o 0)) (Avail 13778 0 (cnt3 w' o 0)) (lessAll 92 (fun _ => 17) t s)
        (List.replicate ([1472, 736, 368, 184, 92].getD t 0) W1) fun s' => ∀ c, c < 92 → SgAv (Avail 13778 0 (cnt3 w' o 0)) (s' c) :=
    fun ht h hw => good_lessAll _ _ h (avail3 hw (Nat.le_refl _) (Nat.le_refl _)) (less17 _ ht).1
  have L4 : ∀ {t w w' o : Nat} {s : Nat → Sg F}, t < 5 → (∀ c, c < 146 → SgAv (Avail 13778 0 (cnt3 w o 0)) (s c)) → w ≤ w' →
      RGood (Avail 13778 0 (cnt3 w o 0)) (Avail 13778 0 (cnt3 w' o 0)) (lessAll 146 (fun _ => 17) t s)
        (List.replicate ([2336, 1168, 584, 292, 146].getD t 0) W1) fun s' =>
          ∀ c, c < 146 → SgAv (Avail 13778 0 (cnt3 w' o 0)) (s' c) :=
    fun ht h hw => good_lessAll _ _ h (avail3 hw (Nat.le_refl _) (Nat.le_refl _)) (less17 _ ht).2
  unfold keygen keygenShape
  refine Good.then (after_rep_none _ _ _) (good_squares fun i hi => hi) fun sq _ => ?_
  refine Good.then (c' := cnt3 1564 0 0) (after_two ..)
    ((rgood_forN_one (x := (none, 1)) fun j (hj : j < 3550) =>
      rgood_reveal (ps := [(bitW C sq (3 * j + 2), add (bitW C sq (3 * j)) (bitW C sq (3 * j + 1)))]) (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact ⟨av_bitW C sq (show _ < 13778 by omega),
          av_add (av_bitW C sq (show _ < 13778 by omega)) (av_bitW C sq (show _ < 13778 by omega))⟩) (av_cst 0)).both
      (good_pairProds (β := fun t => bitW C sq (10650 + t)) fun t ht => av_bitW C sq (show _ < 13778 by omega))) fun r4 q4 => ?_
  refine Good.then (c' := cnt3 3361 2373 0)
    (by rw [after_append, after_one, after_append, after_one, after_two]; rfl)
    (good_kg5 C (fun _ h => h) (avail3 (by omega) (by omega) (by omega)) sq r4.1 q4.2) fun r5 q5 => ?_
  refine Good.then (c' := cnt3 4162 2373 0) (by rw [after_append, after_one, after_two]; rfl)
    (good_kg6 C (avail3 (by omega) (by omega) (by omega)) q5.2.1 q5.2.2.1 q5.2.2.2) fun r6 q6 => ?_
  refine Good.then (c' := cnt3 4530 2373 0) (after_one ..) (L6 (t := 2) (by omega) q6.2.2 (by omega)) fun s7 q7 => ?_
  refine Good.then (c' := cnt3 4714 2373 0) (after_one ..) (L6 (t := 3) (by omega) q7 (by omega)) fun s8 q8 => ?_
  refine Good.then (c' := cnt3 4806 2373 0) (after_one ..) (L6 (t := 4) (by omega) q8 (by omega)) fun s9 q9 => ?_
  refine Good.then (after_rep_none _ _ _) (rgood_forN_one fun c (hc : c < 92) =>
    rgood_reveal (ps := []) (fun _ h => absurd h List.not_mem_nil) (q9 c hc 0).1) fun g _ => ?_
  refine Good.then (after_rep_none _ _ _) (rgood_forN_one fun n (_ : n < 73) =>
    rgood_reveal (ps := []) (l := add (tested C r5.2.1 r5.2.2.1 r6.1 r6.2.1 n) (num (cand C sq (pick g n)) 34))
      (fun _ h => absurd h List.not_mem_nil) (av_add
        (av_tested C (fun k hk => (q5.2.1 k hk).mono (avail3 (by omega) (by omega) (by omega)))
          (fun k hk => (q5.2.2.1 k hk).mono (avail3 (by omega) (by omega) (by omega)))
          (fun k hk => (q6.1 k hk).mono (avail3 (by omega) (by omega) (by omega)))
          (q6.2.1.mono (avail3 (by omega) (by omega) (by omega))) n)
        (av_num fun t ht => av_bitW C sq (show _ < 13778 by have := pick_lt g n; omega)))) fun o _ => ?_
  refine Good.then (c' := cnt3 7142 2373 0) (after_one ..) (L4 (t := 0) (by omega) (fun i _ => av_cand C (fun _ h => h) sq
    (fun d hd => (q4.2 d hd).mono (avail3 (by omega) (by omega) (by omega))) (pick_lt g _) _) (by omega)) fun t12 q12 => ?_
  refine Good.then (c' := cnt3 8310 2373 0) (after_one ..) (L4 (t := 1) (by omega) q12 (by omega)) fun t13 q13 => ?_
  refine Good.then (c' := cnt3 8894 2373 0) (after_one ..) (L4 (t := 2) (by omega) q13 (by omega)) fun t14 q14 => ?_
  refine Good.then (c' := cnt3 9186 2373 0) (after_one ..) (L4 (t := 3) (by omega) q14 (by omega)) fun t15 q15 => ?_
  refine Good.then (c' := cnt3 9186 2375 0) (after_two ..) (RGood.map (R := fun b => ∀ n, Av (Avail 13778 0 (cnt3 9186 2375 0)) (b n))
    ((good_bit C q15 o (h := 0) (n := 74) (by omega) rfl).both (good_bit C q15 o (h := 1) (n := 72) (by omega) rfl))
    fun x hx n => av_ite hx.1 hx.2) fun b qb => ?_
  exact ⟨rfl, fun i hi => (q5.1 i hi).mono (avail3 (by omega) (by omega) (by omega)),
    fun k hk => (q5.2.1 k hk).mono (avail3 (by omega) (by omega) (by omega)), qb⟩

end Keygen

section Logs
variable {F Val : Type} [Field F]

def mapA (φ : Pl → Val) (a : A F) : Aff Val F := ⟨a.c, a.ts.map fun t => (t.1, φ t.2)⟩
def mapR (φ : Pl → Val) (r : Rel Pl F) : Rel Val F := ⟨r.prods.map fun p => (mapA φ p.1, mapA φ p.2), mapA φ r.lin⟩

theorem mapA_eval (φ : Pl → Val) (a : A F) (s : Val → F) : (mapA φ a).eval s = a.eval fun p => s (φ p) := by
  simp only [mapA, Aff.eval, lsum_map]
theorem mapR_eval (φ : Pl → Val) (r : Rel Pl F) (s : Val → F) : (mapR φ r).eval s = r.eval fun p => s (φ p) := by
  simp only [mapR, Rel.eval, lsum_map, mapA_eval]
theorem mapA_reads {φ : Pl → Val} {a : A F} {n : Val} (h : (mapA φ a).Reads n) : ∃ p, a.Reads p ∧ φ p = n := by
  obtain ⟨_, ht, e⟩ := h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact ⟨u.2, ⟨u, hu, rfl⟩, e⟩
theorem mapR_reads {φ : Pl → Val} {r : Rel Pl F} {n : Val} (h : (mapR φ r).Reads n) : ∃ p, r.Reads p ∧ φ p = n := by
  rcases h with ⟨_, hx, h⟩ | h
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    rcases h with h | h <;> obtain ⟨p, h1, h2⟩ := mapA_reads h
    · exact ⟨p, Or.inl ⟨x, hx', Or.inl h1⟩, h2⟩
    · exact ⟨p, Or.inl ⟨x, hx', Or.inr h1⟩, h2⟩
  · obtain ⟨p, h1, h2⟩ := mapA_reads h
    exact ⟨p, Or.inr h1, h2⟩

/-- All relations of a program in one row: relations are numbered across all rounds, those with no product included
(specs/moulin-majority-bytes.md, section 4.2). -/
def Circ.log {α : Type} (P : Circ F α) (zp : Nat → F) : List (Ent F) := (P.run zp 0 (cnt3 0 0 0)).1.flatten
def Circ.out {α : Type} (P : Circ F α) (zp : Nat → F) : α := (P.run zp 0 (cnt3 0 0 0)).2

/-- The log that the check reads, with the dealt values at their places φ. -/
def toLog (φ : Pl → Val) (L : List (Ent F)) (zp : Nat → F) : Log Val F :=
  ⟨L.length, fun t => match L[t]? with | some e => mapR φ e.rel | none => ⟨[], ⟨0, []⟩⟩, zp⟩

theorem toLog_rel (φ : Pl → Val) {L : List (Ent F)} (zp : Nat → F) {t : Nat} {e : Ent F} (h : L[t]? = some e) :
    (toLog φ L zp).rel t = mapR φ e.rel := by simp only [toLog, h]

theorem toLog_rows (φ : Pl → Val) (L : List (Ent F)) (zp : Nat → F) :
    (Layout.rows (toLog φ L zp)).length = ((L.map Ent.sh).map (·.2)).sum := by
  unfold Layout.rows
  rw [List.length_flatMap]
  congr 1
  apply List.ext_getElem
  · simp [toLog]
  · intro i h1 h2
    have hi : i < L.length := by simpa [toLog] using h1
    simp only [List.getElem_map, List.getElem_range, List.length_map,
      toLog_rel φ zp (List.getElem?_eq_getElem hi), mapR, Ent.rel_prods, Ent.sh]

theorem Good.log {α : Type} {ns ni : Nat} {P : Circ F α} {shs : List (List Sh)} {Q : α → Prop}
    (h : Good ns ni P (cnt3 0 0 0) shs Q) (zp : Nat → F) :
    (P.log zp).map Ent.sh = shs.flatten ∧ Chain ns ni (cnt3 0 0 0) (P.log zp) ∧ Q (P.out zp) := by
  obtain ⟨h1, h2, h3⟩ := h.run zp 0
  exact ⟨by rw [← h1, Circ.log, List.map_flatten], h2, h3⟩

end Logs

theorem after_cons_rep (w o x n m : Nat) (k : Option Kind) (l : List Sh) :
    after (cnt3 w o x) (List.replicate n (k, m) ++ l) = after (cnt3 (w + if k = some .W then n else 0)
      (o + if k = some .O then n else 0) (x + if k = some .X then n else 0)) l := by rw [after_append, after_one]

theorem keygen_counts :
    keygenShape.map List.length = [13778, 3550 + 1564, 2048 + (325 + (325 + 1472)), 64 + (1 + 736), 368, 184, 92, 92, 73, 2336, 1168,
      584, 292, 1 + 1] ∧
    keygenShape.flatten.length = 29054 ∧ (keygenShape.flatten.map (·.2)).sum = 30425 ∧
    after (cnt3 0 0 0) keygenShape.flatten = cnt3 9186 2375 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [keygenShape, List.map_cons, List.map_nil, List.length_append, List.length_replicate]
  · simp only [keygenShape, List.flatten_cons, List.flatten_nil, List.length_append, List.length_replicate, List.length_nil]
  · simp only [keygenShape, List.flatten_cons, List.flatten_nil, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate_nat, List.map_nil, List.sum_nil]
    rfl
  · simp only [keygenShape, List.flatten_cons, List.flatten_nil, List.append_assoc, after_cons_rep, after_nil]
    rfl

/-- Working values: 13,778 sources and 9,186 masks. Output values: 49 blinds, 12 values of the seed, 2,375 masks. -/
def keygenPlace : Pl → Nat ⊕ Nat
  | .src n => .inl n
  | .msk .W n => .inl (13778 + n)
  | .inp _ => .inr 0
  | .msk .O n => .inr (61 + n)
  | .msk .X _ => .inr 0

structure Placed (U : Pl → Prop) (φ : Pl → Nat ⊕ Nat) (nw no : Nat) : Prop where
  inj : ∀ p p', U p → U p' → φ p = φ p' → p = p'
  range : ∀ p, U p → match φ p with | .inl n => n < nw | .inr n => n < no

theorem keygen_placed :
    let U := Avail 13778 0 (cnt3 9186 2375 0)
    Placed U keygenPlace (13778 + 9186) 2436 ∧ (∀ n, n < 13778 + 9186 → ∃ p, U p ∧ keygenPlace p = .inl n) ∧
    (∀ n, 61 ≤ n → n < 2436 → ∃ p, U p ∧ keygenPlace p = .inr n) ∧ ∀ p n, U p → keygenPlace p = .inr n → 61 ≤ n := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p p' hp hp' e
    rcases p with n | n | ⟨_ | _ | _, n⟩ <;> rcases p' with n' | n' | ⟨_ | _ | _, n'⟩ <;>
      simp only [keygenPlace, Avail, cnt3, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hp hp' e <;>
      first | (congr 1 <;> omega) | omega
  · intro p hp
    rcases p with n | n | ⟨_ | _ | _, n⟩ <;> simp only [keygenPlace, Avail, cnt3] at hp ⊢ <;> omega
  · intro n hn
    by_cases e : n < 13778
    · exact ⟨.src n, e, rfl⟩
    · exact ⟨.msk .W (n - 13778), show _ < 9186 by omega, congrArg Sum.inl (by omega)⟩
  · intro n h1 hn
    exact ⟨.msk .O (n - 61), show _ < 2375 by omega, congrArg Sum.inr (by omega)⟩
  · intro p n hp e
    rcases p with n | n | ⟨_ | _ | _, n⟩ <;>
      simp only [keygenPlace, Avail, cnt3, Sum.inr.injEq, reduceCtorEq] at hp e <;> omega

section Once
variable {F : Type} [Field F]

theorem get_rep (n : Nat) (x : Sh) (l : List Sh) (t : Nat) :
    (List.replicate n x ++ l)[t]? = if t < n then some x else l[t - n]? := by
  split
  · next h => rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate, if_pos h]
  · next h => rw [List.getElem?_append_right (by simpa using h), List.length_replicate]

theorem skip_some {n m x t : Nat} {k : Kind} {l : List Sh} (h : (List.replicate n (some k, m) ++ l)[t]? = some (none, x)) :
    n ≤ t ∧ l[t - n]? = some (none, x) := by
  rw [get_rep] at h
  split at h
  · cases h
  · exact ⟨by omega, h⟩

theorem skip_none {n m x t : Nat} {l : List Sh} (h : (List.replicate n (none, m) ++ l)[t]? = some (none, x)) :
    t < n ∨ (n ≤ t ∧ l[t - n]? = some (none, x)) := by
  rw [get_rep] at h
  split at h
  · exact Or.inl ‹_›
  · exact Or.inr ⟨by omega, h⟩

theorem unmasked_sh {L : List (Ent F)} {sh : List Sh} (h : L.map Ent.sh = sh) {t : Nat} {e : Ent F} (he : L[t]? = some e)
    (hm : e.mask = none) : ∃ n, sh[t]? = some (none, n) := by
  subst h; exact ⟨_, by rw [List.getElem?_map, he, Option.map_some, Ent.sh, hm]; rfl⟩

attribute [local irreducible] keygen List.replicate in
theorem keygen_unmasked [DecidableEq F] (C : Consts F) (zp : Nat → F) {t : Nat} {e : Ent F}
    (he : ((keygen C).log zp)[t]? = some e) (hm : e.mask = none) :
    t < 13778 + 3550 ∨ (24507 ≤ t ∧ t < 24507 + 92 + 73) := by
  obtain ⟨n, h⟩ := unmasked_sh ((good_keygen C).log zp).1 he hm
  simp only [keygenShape, List.flatten_cons, List.flatten_nil, List.append_assoc] at h
  rcases skip_none h with h | ⟨_, h⟩
  · omega
  rcases skip_none h with h | ⟨_, h⟩
  · omega
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  rcases skip_none h with h | ⟨_, h⟩
  · omega
  rcases skip_none h with h | ⟨_, h⟩
  · omega
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  obtain ⟨_, h⟩ := skip_some h
  cases h

end Once

section Where
variable {F : Type} [Field F] {α β : Type}

theorem len_forN [Inhabited α] {n m : Nat} {f : Nat → Rnd F α} (h : ∀ i, (f i).reqs.length = m) :
    (forN n f).reqs.length = n * m := by
  induction n with
  | zero => simp [forN, Rnd.pure]
  | succ n ih => simp only [forN, Rnd.map, Rnd.both, List.length_append, ih, h, Nat.succ_mul]

theorem forN_k [Inhabited α] {n m : Nat} {f : Nat → Rnd F α} (h : ∀ i, (f i).reqs.length = m) (w : Nat → A F) {i : Nat}
    (hi : i < n) : (forN n f).k w i = (f i).k fun j => w (i * m + j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    show (if i = n then (f n).k fun j => w ((forN n f).reqs.length + j) else (forN n f).k w i) = _
    split
    · next e => rw [e, len_forN h]
    · exact ih (by omega)

theorem wires_shape (c : Cnt) (l : List (Req F)) (zp : Nat → F) (t : Nat) {j m : Nat} {k : Kind}
    (hj : (l.map Req.sh)[j]? = some (some k, m)) :
    wires (alloc c l) zp t j = add (var (.msk k (after c ((l.map Req.sh).take j) k))) (cst (zp (t + j))) := by
  induction l generalizing c j t with
  | nil => cases hj
  | cons r l ih =>
    obtain ⟨g, kd⟩ := r
    cases j with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Req.sh, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, -⟩ := hj
      simp only [List.take_zero, after_nil]; rfl
    | succ j =>
      have := fun c => ih c (t + 1) (j := j) hj
      rw [show t + (j + 1) = t + 1 + j by omega]
      cases kd with
      | none =>
        simp only [List.map_cons, List.take_succ_cons, Req.sh, after_none, ← this]
        simp only [wires, alloc, List.getElem?_cons_succ, show t + (j + 1) = t + 1 + j by omega]
      | some x =>
        simp only [List.map_cons, List.take_succ_cons, Req.sh, after_some, ← this]
        simp only [wires, alloc, List.getElem?_cons_succ, show t + (j + 1) = t + 1 + j by omega]

theorem wires_first {c : Cnt} {l : List (Req F)} (zp : Nat → F) (t : Nat) {n m j : Nat} {k : Kind} {rest : List Sh}
    (h : l.map Req.sh = List.replicate n (some k, m) ++ rest) (hj : j < n) :
    wires (alloc c l) zp t j = add (var (.msk k (c k + j))) (cst (zp (t + j))) := by
  rw [wires_shape c l zp t (k := k) (m := m) (by rw [h, get_rep, if_pos hj]), h,
    List.take_append_of_le_length (by simpa using Nat.le_of_lt hj), List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hj),
    after_rep_some]
  simp

theorem av_true (a : A F) : Av (fun _ => True) a := fun _ _ => trivial

end Where

section Tags
variable {F : Type} [Field F] {α β : Type}
attribute [local irreducible] forN forL sum List.range

def Only (k : Kind) (w : A F) : Prop := Av (fun p => ∃ n, p = .msk k n) w
def Tag : Circ F α → (α → Prop) → Prop
  | .done a, Q => Q a
  | .round reqs k, Q => ∀ w, (∀ j r, reqs[j]? = some r → ∀ x, r.kind = some x → Only x (w j)) → Tag (k w) Q
def RTag (b : Rnd F α) (Q : α → Prop) : Prop :=
  ∀ w, (∀ j r, b.reqs[j]? = some r → ∀ x, r.kind = some x → Only x (w j)) → Q (b.k w)

theorem alloc_kind (c : Cnt) (l : List (Req F)) (j : Nat) {r : Req F} (h : l[j]? = some r) {x : Kind} (hx : r.kind = some x) :
    ∃ e n, (alloc c l)[j]? = some e ∧ e.mask = some (x, n) := by
  have e := congrArg (·[j]?) (sh_alloc c l)
  simp only [List.getElem?_map, h, Option.map_some, Option.map_eq_some_iff, Ent.sh, Req.sh, hx, Prod.mk.injEq] at e
  obtain ⟨e, h1, ⟨m, h2, rfl⟩, _⟩ := e
  exact ⟨e, m.2, h1, h2⟩

theorem Tag.run {P : Circ F α} {Q : α → Prop} (h : Tag P Q) (zp : Nat → F) (t : Nat) (c : Cnt) : Q (P.run zp t c).2 := by
  induction P generalizing t c with
  | done a => exact h
  | round reqs k ih =>
    refine ih _ (h _ fun j r hr x hx => ?_) _ _
    obtain ⟨e, n, h1, h2⟩ := alloc_kind c reqs j hr hx
    simp only [wires, h1, Ent.wire, h2]
    exact av_add (av_var ⟨n, rfl⟩) (av_cst _)

theorem Tag.then {b : Rnd F β} {f : β → Circ F α} {R : β → Prop} {Q : α → Prop} (h : RTag b R)
    (h' : ∀ x, R x → Tag (f x) Q) : Tag (b.then f) Q := fun w hw => h' _ (h w hw)
theorem rtag_true (b : Rnd F α) : RTag b fun _ => True := fun _ _ => trivial
theorem rtag_mul (k : Kind) (ps : List (A F × A F)) (l : A F) : RTag (mul k ps l) (Only k) := fun _ hw => hw 0 _ rfl k rfl
theorem RTag.both {a : Rnd F α} {b : Rnd F β} {Q : α → Prop} {R : β → Prop} (h : RTag a Q) (h' : RTag b R) :
    RTag (a.both b) fun x => Q x.1 ∧ R x.2 := fun w hw =>
  ⟨h w fun j r hr => hw j r (by
      show (a.reqs ++ b.reqs)[j]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr).1]; exact hr),
   h' _ fun j r hr => hw _ r (by
      show (a.reqs ++ b.reqs)[a.reqs.length + j]? = _
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hr)⟩
theorem rtag_forN [Inhabited α] {n : Nat} {f : Nat → Rnd F α} {Q : α → Prop} (h : ∀ i, RTag (f i) Q) :
    RTag (forN n f) fun g => ∀ i, i < n → Q (g i) := by
  induction n with
  | zero => exact fun _ _ i hi => absurd hi (by omega)
  | succ n ih =>
    intro w hw i hi
    rw [forN] at hw ⊢
    have := ih.both (h n) w hw
    show Q (if i = n then _ else _)
    split
    · exact this.2
    · exact this.1 i (by omega)

theorem keygen_tag [DecidableEq F] (C : Consts F) : Tag (keygen C) fun o : KeyOut F => (∀ i, i < 2048 → Only .O (o.s i)) ∧
    (∀ j, Only .O (gam C o.γ j)) ∧ ∀ n, Only .O (o.bit n) := by
  have r5 : ∀ sq z π, RTag (kg5 C sq z π) fun x => (∀ i, i < 2048 → Only .O (x.1 i)) ∧
      (∀ i, i < 325 → Only .O (x.2.1 i)) ∧ True := fun sq z π => by
    unfold kg5
    exact (rtag_forN fun _ => rtag_mul _ _ _).both
      (RTag.both (R := fun _ => True) (rtag_forN fun _ => rtag_mul _ _ _) (rtag_true _))
  have r16 : ∀ s o, RTag (kg16 C s o) fun x => ∀ n, Only .O (x n) := fun s o w hw n => by
    have := (rtag_mul .O (bitP s 0) (bitL C s o 0)).both (rtag_mul .O (bitP s 1) (bitL C s o 1)) w hw
    show Only .O (if n = 0 then _ else _)
    split
    · exact this.1
    · exact this.2
  unfold keygen
  refine Tag.then (rtag_true _) fun _ _ => Tag.then (rtag_true _) fun _ _ => Tag.then (r5 _ _ _) fun _ q5 =>
    Tag.then (rtag_true _) fun _ _ =>
    Tag.then (rtag_true _) fun _ _ => Tag.then (rtag_true _) fun _ _ => Tag.then (rtag_true _) fun _ _ =>
    Tag.then (rtag_true _) fun _ _ => Tag.then (rtag_true _) fun _ _ => Tag.then (rtag_true _) fun _ _ =>
    Tag.then (rtag_true _) fun _ _ => Tag.then (rtag_true _) fun _ _ => Tag.then (rtag_true _) fun _ _ =>
    Tag.then (r16 _ _) fun _ q => ⟨q5.1, fun j => av_gam C q5.2.1 j, q⟩
theorem keygen_tags [DecidableEq F] (C : Consts F) (zp : Nat → F) :
    let o := (keygen C).out zp
    (∀ i, i < 2048 → Only .O (o.s i)) ∧ (∀ j, Only .O (gam C o.γ j)) ∧ ∀ n, Only .O (o.bit n) :=
  (keygen_tag C).run zp 0 _
theorem out_with_tag {ns ni : Nat} {P : Circ F α} {shs : List (List Sh)} {Q Q' G : α → Prop} (g : Good ns ni P (cnt3 0 0 0) shs Q)
    (t : Tag P Q') (zp : Nat → F) (k : ∀ o, Q o → Q' o → G o) : G (P.out zp) := k _ (g.log zp).2.2 (t.run zp 0 _)

end Tags

end MM.Pg
