import NistP.Models.Link.Interp
/-!
# Rules for digits, selections and look-ups

Statements with bits: a number, a choice among alternatives, a conditional negation, and points taken with a sign.
-/
namespace NistP.Link
open NistP.Sched

def parity : List Bool → Bool
  | [] => false
  | b :: l => xor b (parity l)

/-- `+1` if the number of set bits is odd, else `-1`. -/
def sg (b : List Bool) : Int := if parity b then 1 else -1

/-- The binary number with these bits, the lowest first. -/
def binary : List Bool → Nat
  | [] => 0
  | b :: l => b.toNat + 2 * binary l

/-- Bit `j` says whether tooth `j` has the sign `s` of the top tooth. -/
def place (s : Bool) : List Bool → Nat
  | [] => 0
  | b :: l => (if b = s then 1 else 0) + 2 * place s l

theorem place_eq (y : Nat) (s : Bool) : ∀ l : List Sel, place s (l.map (Sel.eval y)) = index y s l
  | [] => rfl
  | b :: l => by simp only [List.map_cons, place, index, place_eq y s l]

theorem place_lt (s : Bool) : ∀ l : List Bool, place s l < 2 ^ l.length
  | [] => by simp [place]
  | b :: l => by
    have := place_lt s l
    simp only [place, List.length_cons, pow_succ]; split <;> omega

theorem sg_smul_ne {A : Type} [AddCommGroup A] (b : List Bool) {Q : A} (h : Q ≠ 0) : sg b • Q ≠ 0 := by
  unfold sg; split <;> simpa using h

theorem Look.sg_val {A : Type} [AddCommGroup A] (y : Nat) (P : List A) (l : Look) :
    sg [l.top.eval y] • l.val y P = l.tbl.entry (index y (l.top.eval y) l.low) • Lin.eval P l.base := by
  unfold Look.val sg parity parity
  cases l.top.eval y <;> simp

variable (C : Curve)

/-- `[e, w]`: `e` is `w` times the binary number. -/
def E.num : Entry C := { id := 3, pred := fun b _ a => uncurry 2 (fun e w => e = w * (binary b : C.F)) a }
/-- `out :: alts`, bits `top :: low`: the alternative at the place that the teeth select. -/
def E.pick : Entry C :=
  { id := 4, pred := fun b _ a => a.headD 0 = a.tail.getD (place (b.headD false) b.tail) 0 }
/-- `[out, u]`: `u` if the parity of the bits is odd, else `-u`. -/
def E.csign : Entry C := { id := 5, pred := fun b _ a => uncurry 2 (fun o u => o = if parity b then u else -u) a }
/-- `[out, u, v]`: `u` if the parity of the bits is odd, else `v`. -/
def E.csel : Entry C := { id := 6, pred := fun b _ a => uncurry 3 (fun o u v => o = if parity b then u else v) a }
/-- The point is `H`. -/
def E.base (H : C.Point) : Entry C := { id := 7, pred := fun _ Q _ => Q = H }
/-- `[e, w]`: `w` if the parity of the bits is odd, else zero. -/
def E.mask : Entry C := { id := 8, pred := fun b _ a => uncurry 2 (fun e w => e = if parity b then w else 0) a }
/-- `out :: alts`: the alternative whose place is the binary number. -/
def E.pickAt : Entry C := { id := 9, pred := fun b _ a => a.headD 0 = a.tail.getD (binary b) 0 }

variable {C}

/-- The number of a statement taken with a sign ("twisted"): plus `2 ^ 21`, above the numbers of coordinate systems. -/
def twId (r : Nat) : Nat := r + 2097152

/-- The statement about the point with the sign of the bits. -/
def E.tw (e : Entry C) : Entry C where
  id := twId e.id
  pred b Q a := e.pred [] (sg b • Q) a
  fin := e.fin
  hfin h b Q a p := fun h0 => e.hfin h _ _ _ p (by rw [h0, zsmul_zero])

/-- `f :: xs ++ ys`: the entries of the table `T` of multiples of the point, over the denominator `f`. -/
def E.tab (id : Nat) (T : Table) (e : Entry C) : Entry C where
  id := id
  pred _ Q a := ∀ i < 2 ^ T.low.length,
    e.pred [] (T.entry i • Q) [a.getD (1 + i) 0, a.getD (1 + 2 ^ T.low.length + i) 0, a.getD 0 0]

variable {I : Interp C.Point C.F} {x : Nat}

theorem Has.elim_tw {e : Entry C} (h : Has I (E.tw e)) {b Q Q' l l'} (p : I (twId e.id) b Q l)
    (hQ : sg b • Q = Q') (hl : l = l') : e.pred [] Q' l' := by
  subst hQ hl; exact Has.elim h p rfl rfl

theorem Has.intro_tw {e : Entry C} (h : Has I (E.tw e)) {b Q Q' l l'} (hQ : sg b • Q = Q') (hl : l = l')
    (p : e.pred [] Q' l') : I (twId e.id) b Q l := by
  subst hQ hl; exact Has.intro h rfl rfl p

def vars (s n : Nat) : List Expr := (List.range' s n).map .var

def bitVars (s n : Nat) : List Sel := (List.range' s n).map .bit

theorem eval_var (a : List C.F) (i : Nat) : Expr.eval a (.var i) = a.getD i 0 := by simp [Expr.eval]

theorem getD_vars (a : List C.F) (s n i : Nat) (h : i < n) :
    ((vars s n).map (Expr.eval a)).getD i 0 = a.getD (s + i) 0 := by
  simp [vars, List.getD_eq_getElem?_getD, h, Expr.eval]

/-- A lemma: a rule without a program. -/
abbrev Lemma (I : Interp C.Point C.F) (x : Nat) (sp : Spec) : Prop := sp.Sound I x fun a b => noProg.eval a = b

theorem Lemma.of {sp : Spec} (hG : sp.nG = 0) (hO : sp.nOut = 0) (hH : sp.nH = 0)
    (h : ∀ (a : List C.F) (P : List C.Point) (y : Nat), a.length = sp.nArg → P.length = sp.nPt →
      (∀ f ∈ sp.pre, f.Holds I y (P ++ sp.looks.map (Look.val y P)) a) →
      ∀ f ∈ sp.post, f.Holds I y (P ++ sp.looks.map (Look.val y P)) a) : Lemma I x sp := by
  intro a g b P y ha hg hb hP _ _ hpre _
  obtain rfl := List.length_eq_zero_iff.1 (hg.trans hG)
  obtain rfl := List.length_eq_zero_iff.1 (hb.trans hO)
  refine ⟨[], hH.symm, ?_⟩
  simp only [List.append_nil] at hpre ⊢
  exact h a P y ha hP hpre

/-- Arguments: the denominator, the first and the second coordinates of all entries. -/
def mkTab (id : Nat) (T : Table) (r : Nat) : Spec where
  nArg := 1 + 2 * 2 ^ T.low.length
  nPt := 1
  pre := (List.range (2 ^ T.low.length)).map fun i =>
    { rep := r, pt := [(T.entry i, 0)], args := [.var (1 + i), .var (1 + 2 ^ T.low.length + i), .var 0] }
  post := [{ rep := id, pt := [(1, 0)], args := vars 0 (1 + 2 * 2 ^ T.low.length) }]

theorem mkTab_sound {id : Nat} {T : Table} {e : Entry C} (h : Has I e := by rfl)
    (ht : Has I (E.tab id T e) := by rfl) : Lemma I x (mkTab id T e.id) := by
  refine .of rfl rfl rfl fun a P y _ hP hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  refine ht.intro rfl rfl fun i hi => ?_
  rw [getD_vars _ _ _ _ (by omega), getD_vars _ _ _ _ (by omega), getD_vars _ _ _ _ (by omega)]
  refine h.elim (hpre _ (List.mem_map_of_mem (List.mem_range.2 hi))) ?_ ?_
  · simp [Lin.eval]
  · simp [Expr.eval]

/-- Arguments: the two coordinates that were picked, then those of `mkTab`.  Bit 0 is the top tooth.  The result is the
looked-up point with the sign of the top tooth, as the entry has not been negated. -/
def lookTab (id : Nat) (T : Table) (r : Nat) : Spec where
  nArg := 3 + 2 * 2 ^ T.low.length
  nPt := 1
  nBit := 1 + T.low.length
  looks := [⟨T, [(1, 0)], .bit 0, bitVars 1 T.low.length⟩]
  pre := [{ rep := 4, bits := .bit 0 :: bitVars 1 T.low.length, args := .var 0 :: vars 3 (2 ^ T.low.length) },
    { rep := id, pt := [(1, 0)], args := vars 2 (1 + 2 * 2 ^ T.low.length) },
    { rep := 4, bits := .bit 0 :: bitVars 1 T.low.length,
      args := .var 1 :: vars (3 + 2 ^ T.low.length) (2 ^ T.low.length) }]
  post := [{ rep := twId r, bits := [.bit 0], pt := [(1, 1)], args := [.var 0, .var 1, .var 2] }]

theorem lookTab_sound {id : Nat} {T : Table} {e : Entry C} (hp : Has I (E.pick C) := by rfl)
    (ht : Has I (E.tab id T e) := by rfl) (hw : Has I (E.tw e) := by rfl) : Lemma I x (lookTab id T e.id) := by
  refine .of rfl rfl rfl fun a P y _ hP hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  obtain ⟨p0, p1, p2⟩ := List.forall_iff_forall_mem.2 hpre
  have hi := place_lt (y.testBit 0) ((bitVars 1 T.low.length).map (Sel.eval y))
  have hl : ((bitVars 1 T.low.length).map (Sel.eval y)).length = T.low.length := by simp [bitVars]
  rw [hl] at hi
  have q0 : Expr.eval a (.var 0) = ((vars 3 _).map (Expr.eval a)).getD (place (y.testBit 0) ((bitVars 1 T.low.length).map (Sel.eval y))) 0 := hp.elim p0 rfl rfl
  have q2 : Expr.eval a (.var 1) = ((vars (3 + _) _).map (Expr.eval a)).getD (place (y.testBit 0) ((bitVars 1 T.low.length).map (Sel.eval y))) 0 :=
    hp.elim p2 rfl rfl
  have q1 := ht.elim p1 rfl rfl _ hi
  rw [getD_vars _ _ _ _ hi] at q0 q2
  rw [getD_vars _ _ _ _ (by omega), getD_vars _ _ _ _ (by omega), getD_vars _ _ _ _ (by omega)] at q1
  refine hw.intro_tw ?_ ?_ q1
  · have := Look.sg_val y [B] ⟨T, [(1, 0)], .bit 0, bitVars 1 T.low.length⟩
    rw [place_eq]
    simpa [Lin.eval, lookTab, Sel.eval] using this
  · simp only [List.map_cons, List.map_nil, q0, q2, eval_var]
    rw [show ∀ n, 2 + (1 + n) = 3 + n by omega, show ∀ n k, 2 + (1 + n + k) = 3 + n + k by omega]

/-- Arguments: `o'`, `o`, `c`, the alternatives of `o'`, those of `o`.  Picks at one place among alternatives that differ by
the factor `c` differ by that factor. -/
def pickScale (t : Nat) : Spec where
  nArg := 3 + 2 * 2 ^ t
  nBit := 1 + t
  pre := { rep := 4, bits := .bit 0 :: bitVars 1 t, args := .var 0 :: vars 3 (2 ^ t) } ::
    { rep := 4, bits := .bit 0 :: bitVars 1 t, args := .var 1 :: vars (3 + 2 ^ t) (2 ^ t) } ::
    (List.range (2 ^ t)).map fun i => { rep := 0, args := [.var (3 + i), .mul (.var (3 + 2 ^ t + i)) (.var 2)] }
  post := [{ rep := 0, args := [.var 0, .mul (.var 1) (.var 2)] }]

theorem pickScale_sound {t : Nat} (hp : Has I (E.pick C) := by rfl) (he : Has I (E.eq C) := by rfl) :
    Lemma I x (pickScale t) := by
  refine .of rfl rfl rfl fun a P y _ hP hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  have hi := place_lt (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))
  have hl : ((bitVars 1 t).map (Sel.eval y)).length = t := by simp [bitVars]
  rw [hl] at hi
  have q0 : Expr.eval a (.var 0) = ((vars 3 _).map (Expr.eval a)).getD (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0 :=
    hp.elim (hpre _ (List.mem_cons_self ..)) rfl rfl
  have q1 : Expr.eval a (.var 1) = ((vars (3 + _) _).map (Expr.eval a)).getD (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0 :=
    hp.elim (hpre _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) rfl rfl
  have q2 : Expr.eval a (.var (3 + _)) = Expr.eval a (.var (3 + 2 ^ t + _)) * Expr.eval a (.var 2) :=
    he.elim (hpre _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_range.2 hi))))) rfl rfl
  rw [getD_vars _ _ _ _ hi, ← eval_var] at q0 q1
  refine he.intro rfl rfl ?_
  show Expr.eval a (.var 0) = Expr.eval a (.var 1) * Expr.eval a (.var 2)
  rw [q0, q1, q2]

/-- Negating the second of three coordinates negates the point. -/
def Entry.Odd (e : Entry C) : Prop := ∀ Q X Y Z, e.pred [] Q [X, Y, Z] → e.pred [] (-Q) [X, -Y, Z]

/-- Arguments `X, Y, Y₀, Z`: a conditional negation of `Y₀` changes the sign with which the point is taken. -/
def resign (r n : Nat) (b₁ b₂ b₃ : List Sel) : Spec where
  nArg := 4
  nPt := 1
  nBit := n
  pre := [{ rep := 5, bits := b₂, args := [.var 1, .var 2] },
    { rep := twId r, bits := b₁, pt := [(1, 0)], args := [.var 0, .var 2, .var 3] }]
  post := [{ rep := twId r, bits := b₃, pt := [(1, 0)], args := [.var 0, .var 1, .var 3] }]

/-- Closes the side condition on parities, for up to four bits. -/
macro "parities" : tactic => `(tactic|
  (intro y; simp only [List.map, Sel.eval]
   cases y.testBit 0 <;> cases y.testBit 1 <;> cases y.testBit 2 <;> cases y.testBit 3 <;> rfl))

theorem resign_sound {e : Entry C} {n : Nat} {b₁ b₂ b₃ : List Sel} (ho : e.Odd)
    (hb : ∀ y, parity (b₃.map (Sel.eval y)) = (parity (b₁.map (Sel.eval y)) == parity (b₂.map (Sel.eval y))) := by
      parities)
    (hc : Has I (E.csign C) := by rfl) (hw : Has I (E.tw e) := by rfl) : Lemma I x (resign e.id n b₁ b₂ b₃) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨p0, p1⟩ := List.forall_iff_forall_mem.2 hpre
  have q0 : Expr.eval a (.var 1) = if parity _ then Expr.eval a (.var 2) else -Expr.eval a (.var 2) :=
    hc.elim p0 rfl rfl
  have q1 := hw.elim_tw p1 rfl rfl
  refine hw.intro_tw rfl rfl ?_
  simp only [List.map_cons, List.map_nil, sg, hb, q0] at q1 ⊢
  revert q1
  cases parity (b₁.map (Sel.eval y)) <;> cases parity (b₂.map (Sel.eval y)) <;> intro q1
  · simpa using ho _ _ _ _ q1
  · simpa using q1
  · simpa using ho _ _ _ _ q1
  · simpa using q1

/-- A statement about `n` elements as one with the constant sign `s`. -/
def toTw (r n : Nat) (s : Bool) : Spec where
  nArg := n
  nPt := 1
  pre := [{ rep := r, pt := [(sg [s], 0)], args := vars 0 n }]
  post := [{ rep := twId r, bits := [if s then .one else .zero], pt := [(1, 0)], args := vars 0 n }]

theorem toTw_sound {e : Entry C} {n : Nat} {s : Bool} (h : Has I e := by rfl) (hw : Has I (E.tw e) := by rfl) :
    Lemma I x (toTw e.id n s) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  refine hw.intro_tw ?_ rfl (h.elim (hpre _ (List.mem_singleton_self _)) rfl rfl)
  cases s <;> simp [Lin.eval, Sel.eval, sg, parity]

def ofTw (r n : Nat) (s : Bool) : Spec where
  nArg := n
  nPt := 1
  pre := [{ rep := twId r, bits := [if s then .one else .zero], pt := [(1, 0)], args := vars 0 n }]
  post := [{ rep := r, pt := [(sg [s], 0)], args := vars 0 n }]

theorem ofTw_sound {e : Entry C} {n : Nat} {s : Bool} (h : Has I e := by rfl) (hw : Has I (E.tw e) := by rfl) :
    Lemma I x (ofTw e.id n s) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  refine h.intro rfl rfl (hw.elim_tw (hpre _ (List.mem_singleton_self _)) ?_ rfl)
  cases s <;> simp [Lin.eval, Sel.eval, sg, parity]

/-- A conditional negation under bits of the known parity `s`. -/
def signConst (b : List Sel) (s : Bool) : Spec where
  nArg := 2
  pre := [{ rep := 5, bits := b, args := [.var 0, .var 1] }]
  post := [{ rep := 0, args := [.var 0, if s then .var 1 else .neg (.var 1)] }]

theorem signConst_sound {b : List Sel} {s : Bool} (hb : ∀ y, parity (b.map (Sel.eval y)) = s := by intro _; rfl)
    (hc : Has I (E.csign C) := by rfl) (he : Has I (E.eq C) := by rfl) : Lemma I x (signConst b s) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  have q : Expr.eval a (.var 0) = if parity _ then Expr.eval a (.var 1) else -Expr.eval a (.var 1) :=
    hc.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  rw [hb] at q
  refine he.intro rfl rfl ?_
  cases s <;> exact q

/-- A selection under bits of the known parity `s`. -/
def selConst (b : List Sel) (s : Bool) : Spec where
  nArg := 3
  pre := [{ rep := 6, bits := b, args := [.var 0, .var 1, .var 2] }]
  post := [{ rep := 0, args := [.var 0, if s then .var 1 else .var 2] }]

theorem selConst_sound {b : List Sel} {s : Bool} (hb : ∀ y, parity (b.map (Sel.eval y)) = s := by intro _; rfl)
    (hc : Has I (E.csel C) := by rfl) (he : Has I (E.eq C) := by rfl) : Lemma I x (selConst b s) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  have q : Expr.eval a (.var 0) = if parity _ then Expr.eval a (.var 1) else Expr.eval a (.var 2) :=
    hc.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  rw [hb] at q
  refine he.intro rfl rfl ?_
  cases s <;> exact q

/-- A selection between `u` and `-u` is a conditional negation. -/
def selSign (n : Nat) : Spec where
  nArg := 2
  nBit := n
  pre := [{ rep := 6, bits := bitVars 0 n, args := [.var 0, .var 1, .neg (.var 1)] }]
  post := [{ rep := 5, bits := bitVars 0 n, args := [.var 0, .var 1] }]

theorem selSign_sound {n : Nat} (hs : Has I (E.csel C) := by rfl) (hc : Has I (E.csign C) := by rfl) :
    Lemma I x (selSign n) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  exact hc.intro rfl rfl (hs.elim (hpre _ (List.mem_singleton_self _)) rfl rfl)

end NistP.Link
