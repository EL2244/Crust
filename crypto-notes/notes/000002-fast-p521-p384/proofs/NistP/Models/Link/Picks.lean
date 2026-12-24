import NistP.Models.Link.Rules
import Mathlib.Data.List.GetD
/-!
# Rules for choices by raw bits

A *ghost* is a value that the statements name and the code does not compute; *raw* bits are bits of the scalar as they
stand.  A stage that picks one of its arguments by a small number, and what such picks mean: look-ups, signs, constants.
-/
namespace NistP.Link
open NistP.Sched

variable {C : Curve} {I : Interp C.Point C.F} {x : Nat}

theorem binary_lt : ∀ l : List Bool, binary l < 2 ^ l.length
  | [] => by simp [binary]
  | b :: l => by
    have := binary_lt l
    cases b <;> simp only [binary, List.length_cons, pow_succ, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem binary_snoc (s : Bool) : ∀ l : List Bool, binary (l ++ [s]) = binary l + 2 ^ l.length * s.toNat
  | [] => by simp [binary]
  | b :: l => by simp only [List.cons_append, binary, binary_snoc s l, List.length_cons]; ring

theorem place_true : ∀ l : List Bool, place true l = binary l
  | [] => rfl
  | b :: l => by cases b <;> simp [place, binary, place_true l]

theorem place_false : ∀ l : List Bool, place false l + binary l + 1 = 2 ^ l.length
  | [] => rfl
  | b :: l => by
    have := place_false l
    cases b <;> simp [place, binary, pow_succ] <;> omega

/-- The first argument is a number `i`, the result is alternative `i` of the others; nothing is said if there is no such
alternative or `i ≥ 2 ^ 64`. -/
def PickRel (a b : List C.F) : Prop :=
  ∀ i < a.tail.length, i < 2 ^ 64 → a.headD 0 = (i : C.F) → b.headD 0 = a.tail.getD i 0

/-- The rule of a stage that picks among `2 ^ t` alternatives. -/
def pickStage (t : Nat) : Spec where
  nArg := 1 + 2 ^ t
  nOut := 1
  nBit := t
  pre := [{ rep := 3, bits := bitVars 0 t, args := [.var 0, .const 1] }]
  post := [{ rep := 9, bits := bitVars 0 t, args := .var (1 + 2 ^ t) :: vars 1 (2 ^ t) }]

theorem pickStage_sound {t : Nat} (ht : t ≤ 64 := by omega) (hn : Has I (E.num C) := by rfl) (hp : Has I (E.pickAt C) := by rfl) :
    (pickStage t).Sound I x PickRel := by
  intro a g b P y ha hg hb _ _ hR hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨o, rfl⟩ := List.length_eq_one_iff.1 hb
  change a.length = 1 + 2 ^ t at ha
  rw [Nat.add_comm] at ha
  obtain ⟨d, a, rfl, ha'⟩ := cons_of_len ha
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain rfl := List.mem_singleton.1 hf
  have hi := binary_lt ((bitVars 0 t).map (Sel.eval y))
  have hl : ((bitVars 0 t).map (Sel.eval y)).length = t := by simp [bitVars]
  rw [hl] at hi
  have q : d = ((1 : ℤ) : C.F) * (binary ((bitVars 0 t).map (Sel.eval y)) : C.F) :=
    hn.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  have r : o = a.getD _ 0 := hR _ (ha' ▸ hi) (hi.trans_le (Nat.pow_le_pow_right (by omega) ht)) (by simpa using q)
  refine hp.intro rfl rfl ?_
  show Expr.eval _ (.var _) = ((vars 1 _).map _).getD (binary ((bitVars 0 t).map (Sel.eval y))) 0
  rw [getD_vars _ _ _ _ hi, eval_var, Nat.add_comm 1, Nat.add_comm 1]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, ha', hi] at r ⊢
  simp [r, ha', hi]

def rawPlace (t j : Nat) : Nat := if 2 ^ t ≤ j then j - 2 ^ t else 2 ^ t - 1 - j

theorem rawPlace_eq (s : Bool) (l : List Bool) :
    rawPlace l.length (binary (l ++ [s])) = place s l ∧ binary (l ++ [s]) < 2 ^ (l.length + 1) ∧
      (2 ^ l.length ≤ binary (l ++ [s]) ↔ s = true) := by
  have h2 := binary_lt l
  have h3 := place_false l
  have h4 := place_true l
  rw [binary_snoc, rawPlace, pow_succ]
  cases s <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> refine ⟨by split <;> omega, by omega, by simp <;> omega⟩

/-- A pick by the raw bits `low ++ [top]` among entries that are negated where the top bit differs from `s`: a look-up
(the new ghost) and a conditional negation. -/
def rawSigned (t : Nat) (s : Bool) : Spec where
  nArg := 1 + 2 ^ t
  nH := 1
  nBit := 1 + t
  pre := [{ rep := 9, bits := bitVars 1 t ++ [.bit 0],
            args := .var 0 :: (List.range (2 ^ (t + 1))).map fun j =>
              if decide (2 ^ t ≤ j) = s then .var (1 + rawPlace t j) else .neg (.var (1 + rawPlace t j)) }]
  post := [{ rep := 4, bits := .bit 0 :: bitVars 1 t, args := .var (1 + 2 ^ t) :: vars 1 (2 ^ t) },
    { rep := 5, bits := if s then [.bit 0] else [.bit 0, .one], args := [.var 0, .var (1 + 2 ^ t)] }]

theorem rawSigned_sound {t : Nat} {s : Bool} (ha : Has I (E.pickAt C) := by rfl) (hp : Has I (E.pick C) := by rfl)
    (hc : Has I (E.csign C) := by rfl) : Lemma I x (rawSigned t s) := by
  intro a g b P y h1 hg hb _ _ _ hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain rfl := List.length_eq_zero_iff.1 hb
  change a.length = 1 + 2 ^ t at h1
  simp only [List.append_nil] at hpre ⊢
  have hl : ((bitVars 1 t).map (Sel.eval y)).length = t := by simp [bitVars]
  obtain ⟨e1, e2, e3⟩ := rawPlace_eq (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))
  have hi := place_lt (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))
  rw [hl] at e1 e2 e3 hi
  have q : Expr.eval a (.var 0) = (((List.range (2 ^ (t + 1))).map fun j =>
      if decide (2 ^ t ≤ j) = s then Expr.var (1 + rawPlace t j) else .neg (.var (1 + rawPlace t j))).map
      (Expr.eval a)).getD (binary ((bitVars 1 t ++ [Sel.bit 0]).map (Sel.eval y))) 0 :=
    ha.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  rw [List.map_append, List.map_singleton, show Sel.eval y (.bit 0) = y.testBit 0 from rfl] at q
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range e2, Option.map_some, Option.getD_some,
    e1, e3, Bool.decide_eq_true] at q
  generalize hu : a.getD (1 + place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0 = u
  have v0 : Expr.eval (a ++ [u]) (.var 0) = Expr.eval a (.var 0) := by
    rw [eval_var, eval_var, List.getD_append _ _ _ _ (by omega)]
  have v1 : Expr.eval (a ++ [u]) (.var (1 + 2 ^ t)) = u := by
    rw [eval_var, List.getD_append_right _ _ _ _ (by omega), h1, Nat.sub_self]; rfl
  refine ⟨[u], rfl, List.forall_iff_forall_mem.1 ⟨hp.intro rfl rfl ?_, hc.intro rfl rfl ?_⟩⟩
  · show Expr.eval _ (.var _) = ((vars 1 _).map _).getD (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0
    rw [getD_vars _ _ _ _ hi, v1, List.getD_append _ _ _ _ (by omega), hu]
  · show Expr.eval _ (.var 0) = if parity ((if s then [Sel.bit 0] else [.bit 0, .one]).map (Sel.eval y))
      then Expr.eval _ (.var _) else -Expr.eval _ (.var _)
    rw [v0, v1, q, ← hu, ← eval_var]
    cases s <;> simp only [List.map, Sel.eval, Bool.false_eq_true, ↓reduceIte] <;> cases y.testBit 0 <;> rfl

/-- A pick by the raw bits `low ++ [top]` among alternatives that repeat is a look-up. -/
def rawPick (t : Nat) : Spec where
  nArg := 1 + 2 ^ t
  nBit := 1 + t
  pre := [{ rep := 9, bits := bitVars 1 t ++ [.bit 0],
            args := .var 0 :: (List.range (2 ^ (t + 1))).map fun j => .var (1 + rawPlace t j) }]
  post := [{ rep := 4, bits := .bit 0 :: bitVars 1 t, args := .var 0 :: vars 1 (2 ^ t) }]

theorem rawPick_sound {t : Nat} (ha : Has I (E.pickAt C) := by rfl) (hp : Has I (E.pick C) := by rfl) :
    Lemma I x (rawPick t) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  have hl : ((bitVars 1 t).map (Sel.eval y)).length = t := by simp [bitVars]
  have q : Expr.eval a (.var 0) = (((List.range (2 ^ (t + 1))).map fun j => Expr.var (1 + rawPlace t j)).map
      (Expr.eval a)).getD (binary ((bitVars 1 t ++ [Sel.bit 0]).map (Sel.eval y))) 0 :=
    ha.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  refine hp.intro rfl rfl ?_
  show Expr.eval a (.var 0) = ((vars 1 _).map _).getD (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0
  have h1 := place_lt (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))
  have h2 := binary_lt ((bitVars 1 t).map (Sel.eval y))
  have h3 := place_false ((bitVars 1 t).map (Sel.eval y))
  have h4 := place_true ((bitVars 1 t).map (Sel.eval y))
  rw [List.map_append, List.map_singleton, binary_snoc] at q
  rw [hl] at h1 h2 h3 q
  have e : rawPlace t (binary ((bitVars 1 t).map (Sel.eval y)) + 2 ^ t * (Sel.eval y (.bit 0)).toNat) =
      place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y)) := by
    unfold rawPlace
    show (if _ ≤ _ + _ * (y.testBit 0).toNat then _ + _ * (y.testBit 0).toNat - _ else _ - (_ + _ * (y.testBit 0).toNat)) = _
    cases y.testBit 0 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> split <;> omega
  have lt : binary ((bitVars 1 t).map (Sel.eval y)) + 2 ^ t * (Sel.eval y (.bit 0)).toNat < 2 ^ (t + 1) := by
    cases Sel.eval y (.bit 0) <;> simp only [Bool.toNat_false, Bool.toNat_true, pow_succ] <;> omega
  rw [getD_vars _ _ _ _ h1, q, ← e]
  simp [List.getD_eq_getElem?_getD, lt, Expr.eval]

/-- A pick by one bit between `u` and `-u`; `s` says that a set bit keeps the sign. -/
def rawSign1 (s : Bool) : Spec where
  nArg := 2
  nBit := 1
  pre := [{ rep := 9, bits := [.bit 0],
            args := if s then [.var 0, .neg (.var 1), .var 1] else [.var 0, .var 1, .neg (.var 1)] }]
  post := [{ rep := 5, bits := if s then [.bit 0] else [.bit 0, .one], args := [.var 0, .var 1] }]

theorem rawSign1_sound {s : Bool} (ha : Has I (E.pickAt C) := by rfl) (hc : Has I (E.csign C) := by rfl) :
    Lemma I x (rawSign1 s) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  have q := ha.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  refine hc.intro rfl rfl ?_
  cases s
  · have q : Expr.eval a (.var 0) = [Expr.eval a (.var 1), -Expr.eval a (.var 1)].getD (binary [y.testBit 0]) 0 := q
    show Expr.eval a (.var 0) = if parity [y.testBit 0, true] then Expr.eval a (.var 1) else -Expr.eval a (.var 1)
    rw [q]; cases y.testBit 0 <;> simp [binary, parity]
  · have q : Expr.eval a (.var 0) = [-Expr.eval a (.var 1), Expr.eval a (.var 1)].getD (binary [y.testBit 0]) 0 := q
    show Expr.eval a (.var 0) = if parity [y.testBit 0] then Expr.eval a (.var 1) else -Expr.eval a (.var 1)
    rw [q]; cases y.testBit 0 <;> simp [binary, parity]

/-- A pick by two bits: `u` if they are equal, else `-u`. -/
def rawSign2 : Spec where
  nArg := 2
  nBit := 2
  pre := [{ rep := 9, bits := [.bit 0, .bit 1], args := [.var 0, .var 1, .neg (.var 1), .neg (.var 1), .var 1] }]
  post := [{ rep := 5, bits := [.bit 0, .bit 1, .one], args := [.var 0, .var 1] }]

theorem rawSign2_sound (ha : Has I (E.pickAt C) := by rfl) (hc : Has I (E.csign C) := by rfl) :
    Lemma I x rawSign2 := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  have q : Expr.eval a (.var 0) = [Expr.eval a (.var 1), -Expr.eval a (.var 1), -Expr.eval a (.var 1),
      Expr.eval a (.var 1)].getD (binary [y.testBit 0, y.testBit 1]) 0 :=
    ha.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  refine hc.intro rfl rfl ?_
  show Expr.eval a (.var 0) =
    if parity [y.testBit 0, y.testBit 1, true] then Expr.eval a (.var 1) else -Expr.eval a (.var 1)
  rw [q]; cases y.testBit 0 <;> cases y.testBit 1 <;> simp [binary, parity]

/-- A pick by one bit between `-u` and `u`, read in both ways. -/
def rawSigns : Spec :=
  { rawSign1 true with post := [{ rep := 5, bits := [.bit 0], args := [.var 0, .var 1] },
      { rep := 5, bits := [.bit 0, .one], args := [.var 0, .neg (.var 1)] }] }

theorem rawSigns_sound (ha : Has I (E.pickAt C) := by rfl) (hc : Has I (E.csign C) := by rfl) :
    Lemma I x rawSigns := by
  refine .of rfl rfl rfl fun a P y _ _ hpre => ?_
  have q : Expr.eval a (.var 0) = [-Expr.eval a (.var 1), Expr.eval a (.var 1)].getD (binary [y.testBit 0]) 0 :=
    ha.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  refine List.forall_iff_forall_mem.1 ⟨hc.intro rfl rfl ?_, hc.intro rfl rfl ?_⟩
  · show Expr.eval a (.var 0) = if parity [y.testBit 0] then Expr.eval a (.var 1) else -Expr.eval a (.var 1)
    rw [q]; cases y.testBit 0 <;> simp [binary, parity]
  · show Expr.eval a (.var 0) = if parity [y.testBit 0, true] then -Expr.eval a (.var 1) else - -Expr.eval a (.var 1)
    rw [q]; cases y.testBit 0 <;> simp [binary, parity]

/-- A pick among `n` alternatives by constant bits with the value `i`. -/
def pickConst (b : List Sel) (n i : Nat) : Spec where
  nArg := 1 + n
  pre := [{ rep := 9, bits := b, args := .var 0 :: vars 1 n }]
  post := [{ rep := 0, args := [.var 0, .var (1 + i)] }]

theorem pickConst_sound {b : List Sel} {n i : Nat} (hi : i < n := by decide)
    (hb : ∀ y, binary (b.map (Sel.eval y)) = i := by intro _; rfl) (ha : Has I (E.pickAt C) := by rfl)
    (he : Has I (E.eq C) := by rfl) : Lemma I x (pickConst b n i) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  have q : Expr.eval a (.var 0) = ((vars 1 n).map (Expr.eval a)).getD (binary (b.map (Sel.eval y))) 0 :=
    ha.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  rw [hb, getD_vars _ _ _ _ hi, ← eval_var] at q
  exact he.intro rfl rfl q

/-- `lookTab` with the table first: the picks are found by their bits and alternatives. -/
def lookBy (id : Nat) (T : Table) (r : Nat) : Spec :=
  { lookTab id T r with pre := { rep := id, pt := [(1, 0)], args := vars 2 (1 + 2 * 2 ^ T.low.length) } :: (lookTab id T r).pre }

theorem lookBy_sound {id : Nat} {T : Table} {e : Entry C} (hp : Has I (E.pick C) := by rfl)
    (ht : Has I (E.tab id T e) := by rfl) (hw : Has I (E.tw e) := by rfl) : Lemma I x (lookBy id T e.id) :=
  fun a g b P y h1 h2 h3 h4 h5 h6 h7 =>
    lookTab_sound hp ht hw a g b P y h1 h2 h3 h4 h5 h6 fun f hf => h7 f (List.mem_cons_of_mem _ hf)

/-- Arguments: `o'`, `o`, `c`, `2 ^ t` products, those of the table `id`, and two more.  `o` is picked from the first (or second)
coordinates of the table, `o'` from `s` times their products by `c`.  With `sign`, both are negated under these bits. -/
def scaleBy (id t : Nat) (second : Bool) (s : Int) (n : Nat) (sign : Option (List Sel)) : Spec where
  nArg := 6 + 3 * 2 ^ t
  nPt := 1
  nBit := n
  pre := { rep := id, pt := [(1, 0)], args := vars (3 + 2 ^ t) (1 + 2 * 2 ^ t) } ::
    { rep := 4, bits := .bit 0 :: bitVars 1 t, args := .var 1 :: vars (4 + 2 ^ t + second.toNat * 2 ^ t) (2 ^ t) } ::
    ((List.range (2 ^ t)).map fun i =>
      { rep := 0, args := [.var (3 + i), .mul (.var (4 + 2 ^ t + second.toNat * 2 ^ t + i)) (.var 2)] }) ++
    { rep := 4, bits := .bit 0 :: bitVars 1 t, args := .var 0 :: (vars 3 (2 ^ t)).map (.smul s) } ::
    match sign with
    | none => []
    | some b => [{ rep := 5, bits := b, args := [.var (4 + 3 * 2 ^ t), .var 0] },
        { rep := 5, bits := b, args := [.var (5 + 3 * 2 ^ t), .var 1] }]
  post := { rep := 0, args := [.var 0, .smul s (.mul (.var 1) (.var 2))] } ::
    match sign with
    | none => []
    | some _ => [{ rep := 0, args := [.var (4 + 3 * 2 ^ t), .smul s (.mul (.var (5 + 3 * 2 ^ t)) (.var 2))] }]

theorem scaleBy_sound {id t n : Nat} {second : Bool} {s : Int} {sign : Option (List Sel)}
    (hp : Has I (E.pick C) := by rfl) (he : Has I (E.eq C) := by rfl) (hc : Has I (E.csign C) := by rfl) :
    Lemma I x (scaleBy id t second s n sign) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre => ?_
  have hi := place_lt (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))
  have hl : ((bitVars 1 t).map (Sel.eval y)).length = t := by simp [bitVars]
  rw [hl] at hi
  simp only [scaleBy, List.cons_append, List.forall_mem_cons, List.forall_mem_append] at hpre
  obtain ⟨-, p1, p2, p0, p3⟩ := hpre
  have q0 : Expr.eval a (.var 0) = (((vars 3 _).map (Expr.smul s)).map (Expr.eval a)).getD
      (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0 := hp.elim p0 rfl rfl
  have q1 : Expr.eval a (.var 1) = ((vars _ _).map (Expr.eval a)).getD
      (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0 := hp.elim p1 rfl rfl
  have q2 : Expr.eval a (.var (3 + _)) = Expr.eval a (.var _) * Expr.eval a (.var 2) :=
    he.elim (p2 _ (List.mem_map_of_mem (List.mem_range.2 hi))) rfl rfl
  rw [getD_vars _ _ _ _ hi, ← eval_var] at q1
  have q : Expr.eval a (.var 0) = (s : C.F) * (Expr.eval a (.var 1) * Expr.eval a (.var 2)) := by
    rw [q0, q1, ← q2]
    clear q0 q1 q2 p0 p1 p2 p3
    simp only [vars, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hi]
    simp [Expr.eval]
  cases sign with
  | none => exact List.forall_iff_forall_mem.1 (he.intro rfl rfl q)
  | some b =>
    obtain ⟨p3, p4⟩ := List.forall_iff_forall_mem.2 p3
    have q3 : Expr.eval a (.var _) = if parity _ then Expr.eval a (.var 0) else -Expr.eval a (.var 0) := hc.elim p3 rfl rfl
    have q4 : Expr.eval a (.var _) = if parity _ then Expr.eval a (.var 1) else -Expr.eval a (.var 1) := hc.elim p4 rfl rfl
    refine List.forall_iff_forall_mem.1 ⟨he.intro rfl rfl q, he.intro rfl rfl ?_⟩
    show Expr.eval a (.var _) = (s : C.F) * (Expr.eval a (.var _) * Expr.eval a (.var 2))
    rw [q3, q4, q]
    split <;> ring

/-- The same statement under another number (plus `2 ^ 22`), so that the search can tell two points with the same bits
apart. -/
def E.alias (e : Entry C) : Entry C := { e with id := e.id + 4194304 }

theorem Has.elim_tw' {e : Entry C} (h : Has I (E.alias (E.tw e))) {b Q Q' l l'} (p : I (twId e.id + 4194304) b Q l)
    (hQ : sg b • Q = Q') (hl : l = l') : e.pred [] Q' l' := by
  subst hQ hl; exact Has.elim h p rfl rfl

/-- `resign` with its result under the other number. -/
def resign' (r n : Nat) (b₁ b₂ b₃ : List Sel) : Spec :=
  { resign r n b₁ b₂ b₃ with
    pre := (resign r n b₁ b₂ b₃).pre.reverse
    post := [{ rep := twId r + 4194304, bits := b₃, pt := [(1, 0)], args := [.var 0, .var 1, .var 3] }] }

theorem resign'_sound {e : Entry C} {n : Nat} {b₁ b₂ b₃ : List Sel} (ho : e.Odd)
    (hb : ∀ y, parity (b₃.map (Sel.eval y)) = (parity (b₁.map (Sel.eval y)) == parity (b₂.map (Sel.eval y))) := by
      parities)
    (hc : Has I (E.csign C) := by rfl) (hw : Has I (E.tw e) := by rfl) (ha : Has I (E.alias (E.tw e)) := by rfl) :
    Lemma I x (resign' e.id n b₁ b₂ b₃) := by
  intro a g b P y h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨h, hh, q⟩ := resign_sound ho hb hc hw a g b P y h1 h2 h3 h4 h5 h6 (fun f hf => h7 f (List.mem_reverse.2 hf)) h8
  refine ⟨h, hh, fun f hf => ?_⟩
  obtain rfl := List.mem_singleton.1 hf
  exact ha.intro rfl rfl (hw.elim (q _ (List.mem_singleton_self _)) rfl rfl)

/-- `resign` with the point first: the conditional negation is found by its operand. -/
def resignBy (r n : Nat) (b₁ b₂ b₃ : List Sel) : Spec :=
  { resign r n b₁ b₂ b₃ with pre := (resign r n b₁ b₂ b₃).pre.reverse }

theorem resignBy_sound {e : Entry C} {n : Nat} {b₁ b₂ b₃ : List Sel} (ho : e.Odd)
    (hb : ∀ y, parity (b₃.map (Sel.eval y)) = (parity (b₁.map (Sel.eval y)) == parity (b₂.map (Sel.eval y))) := by
      parities)
    (hc : Has I (E.csign C) := by rfl) (hw : Has I (E.tw e) := by rfl) : Lemma I x (resignBy e.id n b₁ b₂ b₃) :=
  fun a g b P y h1 h2 h3 h4 h5 h6 h7 =>
    resign_sound ho hb hc hw a g b P y h1 h2 h3 h4 h5 h6 fun f hf => h7 f (List.mem_reverse.2 hf)

end NistP.Link
