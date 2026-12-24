import NistP.Models.Link.Picks
/-!
# Rules for windows whose two halves are read without sign

The entries are picked from tables by an index, conditionally negated, picked again from rescaled tables, and the sum
gets its sign at the end.  Rules with an argument `c` allow for a factor between the code's values and those of the facts.
Statement `5 + 4194304` is `E.alias (E.csign C)`.
-/
namespace NistP.Link
open NistP.Sched

variable {C : Curve} {I : Interp C.Point C.F} {x : Nat}

/-- The result is the alternative chosen by `len` bits of the first argument, from bit `lo` on.  The argument is read as
its least residue, so a stage can have this relation only if the word that it reads is known to be below `p`. -/
def BitPick (lo len : Nat) (a b : List C.F) : Prop := b = [a.tail.getD (((a.headD 0).val >>> lo) % 2 ^ len) 0]

/-- `[e]`, bits `top :: low`: where the table holds the entry that the teeth select. -/
def E.idx (C : Curve) (id : Nat) (perm : List Nat) : Entry C :=
  { id := id, pred := fun b _ a => a.headD 0 = (perm.getD (place (b.headD false) b.tail) 0 : Nat) }

/-- `[u, v, c]`: `u = v c`. -/
def E.ratio (C : Curve) (id : Nat) : Entry C :=
  { id := id, pred := fun _ _ a => uncurry 3 (fun u v c => u = v * c) a }

def teeth (t : Nat) : List Sel := .bit 0 :: bitVars 1 t

theorem place_teeth (y t : Nat) : place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y)) < 2 ^ t := by
  simpa [bitVars] using place_lt (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))

theorem getD_range {α : Type} (f : Nat → α) {n i : Nat} (h : i < n) (d : α) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

def pickIdx (id : Nat) (perm : List Nat) (t : Nat) : Spec where
  nArg := 1 + 2 ^ t
  nOut := 1
  nBit := 1 + t
  pre := [{ rep := id, bits := teeth t, args := [.var 0] }]
  post := [{ rep := 4, bits := teeth t,
             args := .var (1 + 2 ^ t) :: (List.range (2 ^ t)).map fun j => .var (1 + perm.getD j 0) }]

theorem pickIdx_sound {id t : Nat} {perm : List Nat} (hperm : ∀ j < 2 ^ t, perm.getD j 0 < 2 ^ t) (ht : 2 ^ t ≤ C.p)
    (hi : Has I (E.idx C id perm) := by rfl) (hp : Has I (E.pick C) := by rfl) :
    (pickIdx id perm t).Sound I x (BitPick 0 t) := by
  intro a g b P y ha hg _ _ _ hR hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  change a.length = 1 + 2 ^ t at ha
  rw [Nat.add_comm] at ha
  obtain ⟨d, a, rfl, ha'⟩ := cons_of_len ha
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain rfl := List.mem_singleton.1 hf
  have h1 := place_teeth y t
  have h2 := hperm _ h1
  have q : d = (perm.getD (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0 : Nat) :=
    hi.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  refine hp.intro rfl rfl ?_
  show Expr.eval _ (.var _) = (List.map _ (List.map _ _)).getD (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0
  rw [List.map_map, getD_range _ h1, hR, Function.comp_apply]
  generalize perm.getD _ 0 = j at *
  have hv : d.val = j := by rw [q]; exact ZMod.val_natCast_of_lt (by omega)
  simp [Expr.eval, hv, Nat.mod_eq_of_lt h2, Nat.add_comm 1, List.getD_eq_getElem?_getD, List.getElem?_append, ha', h2]

/-- A pick by bit `lo` of a mask that is `w` or zero. -/
def pickMask (w n : Nat) : Spec where
  nArg := 3
  nOut := 1
  nBit := n
  pre := [{ rep := 8, bits := bitVars 0 n, args := [.var 0, .const w] }]
  post := [{ rep := 6, bits := bitVars 0 n, args := [.var 3, .var 2, .var 1] }]

theorem pickMask_sound {w lo n : Nat} (hw : w < C.p) (hlo : (w >>> lo) % 2 = 1) (hm : Has I (E.mask C) := by rfl)
    (hs : Has I (E.csel C) := by rfl) : (pickMask w n).Sound I x (BitPick lo 1) := by
  intro a g b P y ha hg _ _ _ hR hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨d, u, v, rfl⟩ := List.length_eq_three.1 ha
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain rfl := List.mem_singleton.1 hf
  have q : d = if parity ((bitVars 0 n).map (Sel.eval y)) then ((w : ℤ) : C.F) else 0 :=
    hm.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  subst hR
  refine hs.intro rfl rfl ?_
  show [u, v].getD (d.val >>> lo % 2 ^ 1) 0 = if parity ((bitVars 0 n).map (Sel.eval y)) then v else u
  rw [q]
  split
  · rw [Int.cast_natCast, ZMod.val_natCast_of_lt hw, pow_one, hlo]; rfl
  · simp

/-- The first or second coordinates of a table whose arguments begin at `s`. -/
def coords (s t : Nat) (second : Bool) : Nat := s + 1 + second.toNat * 2 ^ t

/-- Arguments: `o, c`, the alternatives, those of the table.  If `c` times the alternatives are coordinates of the table,
`c o` is picked from these. -/
def pickAs (id t : Nat) (second : Bool) : Spec where
  nArg := 3 + 3 * 2 ^ t
  nPt := 1
  nBit := 1 + t
  pre := { rep := 4, bits := teeth t, args := .var 0 :: vars 2 (2 ^ t) } ::
    { rep := id, pt := [(1, 0)], args := vars (2 + 2 ^ t) (1 + 2 * 2 ^ t) } ::
    (List.range (2 ^ t)).map fun i =>
      { rep := 0, args := [.var (coords (2 + 2 ^ t) t second + i), .mul (.var (2 + i)) (.var 1)] }
  post := [{ rep := 4, bits := teeth t, args := .mul (.var 0) (.var 1) :: vars (coords (2 + 2 ^ t) t second) (2 ^ t) }]

theorem pickAs_sound {id t : Nat} {second : Bool} (hp : Has I (E.pick C) := by rfl) (he : Has I (E.eq C) := by rfl) :
    Lemma I x (pickAs id t second) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  have hi := place_teeth y t
  simp only [pickAs, List.forall_mem_cons] at hpre
  obtain ⟨p0, -, p2⟩ := hpre
  have q0 : Expr.eval a (.var 0) = ((vars 2 _).map (Expr.eval a)).getD
      (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0 := hp.elim p0 rfl rfl
  have q2 : Expr.eval a (.var _) = Expr.eval a (.var (2 + _)) * Expr.eval a (.var 1) :=
    he.elim (p2 _ (List.mem_map_of_mem (List.mem_range.2 hi))) rfl rfl
  rw [getD_vars _ _ _ _ hi, ← eval_var] at q0
  refine hp.intro rfl rfl ?_
  show Expr.eval a (.var 0) * Expr.eval a (.var 1) = ((vars _ _).map (Expr.eval a)).getD
      (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0
  rw [getD_vars _ _ _ _ hi, ← eval_var, q2, q0]

/-- `lookTab` that finds the table, then the second coordinate. -/
def lookSecond (id : Nat) (T : Table) (r : Nat) : Spec :=
  { lookTab id T r with
    pre := { rep := id, pt := [(1, 0)], args := vars 2 (1 + 2 * 2 ^ T.low.length) } :: (lookTab id T r).pre.reverse }

theorem lookSecond_sound {id : Nat} {T : Table} {e : Entry C} (hp : Has I (E.pick C) := by rfl)
    (ht : Has I (E.tab id T e) := by rfl) (hw : Has I (E.tw e) := by rfl) : Lemma I x (lookSecond id T e.id) :=
  fun a g b P y h1 h2 h3 h4 h5 h6 h7 =>
    lookTab_sound hp ht hw a g b P y h1 h2 h3 h4 h5 h6 fun f hf => h7 f (List.mem_cons_of_mem _ (List.mem_reverse.2 hf))

/-- Arguments `o, u, X, Y, Z, c`, with `Y = u c`.  A negation where two signs agree turns the point taken with the second
sign into minus the point taken with the first. -/
def takeSign (r : Nat) : Spec where
  nArg := 6
  nPt := 1
  nBit := 2
  pre := [{ rep := 5, bits := [.bit 0, .bit 1], args := [.var 0, .var 1] },
    { rep := twId r, bits := [.bit 1], pt := [(1, 0)], args := [.var 2, .var 3, .var 4] },
    { rep := 0, args := [.var 3, .mul (.var 1) (.var 5)] }]
  post := [{ rep := twId r, bits := [.bit 0], pt := [(-1, 0)], args := [.var 2, .mul (.var 0) (.var 5), .var 4] },
    { rep := 5 + 4194304, bits := [.bit 0, .bit 1], args := [.mul (.var 0) (.var 5), .var 3] }]

theorem takeSign_sound {e : Entry C} (ho : e.Odd) (hc : Has I (E.csign C) := by rfl) (hw : Has I (E.tw e) := by rfl)
    (he : Has I (E.eq C) := by rfl) (ha : Has I (E.alias (E.csign C)) := by rfl) : Lemma I x (takeSign e.id) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre => ?_
  obtain ⟨p0, p1, p2⟩ := List.forall_iff_forall_mem.2 hpre
  have q0 : Expr.eval a (.var 0) = if parity [y.testBit 0, y.testBit 1] then Expr.eval a (.var 1)
      else -Expr.eval a (.var 1) := hc.elim p0 rfl rfl
  have q2 : Expr.eval a (.var 3) = Expr.eval a (.var 1) * Expr.eval a (.var 5) := he.elim p2 rfl rfl
  have q : Expr.eval a (.var 0) * Expr.eval a (.var 5) = if parity [y.testBit 0, y.testBit 1] then Expr.eval a (.var 3)
      else -Expr.eval a (.var 3) := by rw [q0, q2]; split <;> ring
  have q1 := hw.elim_tw p1 rfl rfl
  refine List.forall_iff_forall_mem.1 ⟨hw.intro_tw rfl rfl ?_, ha.intro rfl rfl q⟩
  change e.pred [] (sg [y.testBit 1] • _) [Expr.eval a (.var 2), Expr.eval a (.var 3), Expr.eval a (.var 4)] at q1
  show e.pred [] (sg [y.testBit 0] • _) [Expr.eval a (.var 2), Expr.eval a (.var 0) * Expr.eval a (.var 5), Expr.eval a (.var 4)]
  rw [q]
  revert q1
  cases y.testBit 0 <;> cases y.testBit 1 <;> intro q1
  · simpa [sg, parity, Lin.eval] using ho _ _ _ _ q1
  · simpa [sg, parity, Lin.eval] using q1
  · simpa [sg, parity, Lin.eval] using q1
  · simpa [sg, parity, Lin.eval] using ho _ _ _ _ q1

/-- Arguments: `o', o, c`, the alternatives of `o'`, those of the table.  These alternatives are `c` times coordinates of the
table, among which `o` is picked. -/
def pickRatio (id t : Nat) (second : Bool) (r : Nat) : Spec where
  nArg := 4 + 3 * 2 ^ t
  nPt := 1
  nBit := 1 + t
  pre := { rep := 4, bits := teeth t, args := .var 0 :: vars 3 (2 ^ t) } ::
    { rep := id, pt := [(1, 0)], args := vars (3 + 2 ^ t) (1 + 2 * 2 ^ t) } ::
    { rep := 4, bits := teeth t, args := .var 1 :: vars (coords (3 + 2 ^ t) t second) (2 ^ t) } ::
    (List.range (2 ^ t)).map fun i =>
      { rep := 0, args := [.var (3 + i), .mul (.var (coords (3 + 2 ^ t) t second + i)) (.var 2)] }
  post := [{ rep := 0, args := [.var 0, .mul (.var 1) (.var 2)] },
    { rep := r, bits := [.bit 0], args := [.var 0, .var 1, .var 2] }]

theorem pickRatio_sound {id t r : Nat} {second : Bool} (hp : Has I (E.pick C) := by rfl)
    (he : Has I (E.eq C) := by rfl) (hr : Has I (E.ratio C r) := by rfl) : Lemma I x (pickRatio id t second r) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre => ?_
  have hi := place_teeth y t
  simp only [pickRatio, List.forall_mem_cons] at hpre
  obtain ⟨p0, -, p1, p2⟩ := hpre
  have q0 : Expr.eval a (.var 0) = ((vars 3 _).map (Expr.eval a)).getD
      (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0 := hp.elim p0 rfl rfl
  have q1 : Expr.eval a (.var 1) = ((vars _ _).map (Expr.eval a)).getD
      (place (y.testBit 0) ((bitVars 1 t).map (Sel.eval y))) 0 := hp.elim p1 rfl rfl
  have q2 : Expr.eval a (.var (3 + _)) = Expr.eval a (.var _) * Expr.eval a (.var 2) :=
    he.elim (p2 _ (List.mem_map_of_mem (List.mem_range.2 hi))) rfl rfl
  rw [getD_vars _ _ _ _ hi, ← eval_var] at q0 q1
  have q : Expr.eval a (.var 0) = Expr.eval a (.var 1) * Expr.eval a (.var 2) := by rw [q0, q1, q2]
  exact List.forall_iff_forall_mem.1 ⟨he.intro rfl rfl q, hr.intro rfl rfl q⟩

/-- Arguments `q, u, o', o, c, p, d`: `q` and `p` are `u = o' d = o c d` and `o` under one conditional negation. -/
def signRatio (r : Nat) : Spec where
  nArg := 7
  nBit := 2
  pre := [{ rep := 5, bits := [.bit 0, .bit 1], args := [.var 0, .var 1] },
    { rep := r, bits := [.bit 1], args := [.var 2, .var 3, .var 4] },
    { rep := 5 + 4194304, bits := [.bit 0, .bit 1], args := [.var 5, .var 3] },
    { rep := 0, args := [.var 1, .mul (.var 2) (.var 6)] }]
  post := [{ rep := 0, args := [.var 0, .mul (.var 5) (.mul (.var 4) (.var 6))] }]

theorem signRatio_sound {r : Nat} (hc : Has I (E.csign C) := by rfl) (hr : Has I (E.ratio C r) := by rfl)
    (he : Has I (E.eq C) := by rfl) (ha : Has I (E.alias (E.csign C)) := by rfl) : Lemma I x (signRatio r) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre => ?_
  obtain ⟨p0, p1, p2, p3⟩ := List.forall_iff_forall_mem.2 hpre
  have q0 : Expr.eval a (.var 0) = if parity [y.testBit 0, y.testBit 1] then Expr.eval a (.var 1)
      else -Expr.eval a (.var 1) := hc.elim p0 rfl rfl
  have q1 : Expr.eval a (.var 2) = Expr.eval a (.var 3) * Expr.eval a (.var 4) := hr.elim p1 rfl rfl
  have q2 : Expr.eval a (.var 5) = if parity [y.testBit 0, y.testBit 1] then Expr.eval a (.var 3)
      else -Expr.eval a (.var 3) := ha.elim p2 rfl rfl
  have q3 : Expr.eval a (.var 1) = Expr.eval a (.var 2) * Expr.eval a (.var 6) := he.elim p3 rfl rfl
  refine List.forall_iff_forall_mem.1 (he.intro rfl rfl ?_)
  show Expr.eval a (.var 0) = Expr.eval a (.var 5) * (Expr.eval a (.var 4) * Expr.eval a (.var 6))
  rw [q0, q2, q3, q1]
  split <;> ring

/-- Arguments `o, u, X, Y, Z, c`, with `Y = u c`.  A negation by the point's own sign (or, if not `s`, by its opposite) leaves the
point itself (or minus it). -/
def dropSign (r : Nat) (s : Bool) : Spec where
  nArg := 6
  nPt := 1
  nBit := 1
  pre := [{ rep := 5, bits := [.bit 0, if s then .zero else .one], args := [.var 0, .var 1] },
    { rep := twId r, bits := [.bit 0], pt := [(1, 0)], args := [.var 2, .var 3, .var 4] },
    { rep := 0, args := [.var 3, .mul (.var 1) (.var 5)] }]
  post := [{ rep := r, pt := [(if s then 1 else -1, 0)], args := [.var 2, .mul (.var 0) (.var 5), .var 4] }]

theorem dropSign_sound {e : Entry C} {s : Bool} (ho : e.Odd) (hc : Has I (E.csign C) := by rfl)
    (hw : Has I (E.tw e) := by rfl) (he : Has I (E.eq C) := by rfl) (h : Has I e := by rfl) :
    Lemma I x (dropSign e.id s) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre => ?_
  obtain ⟨p0, p1, p2⟩ := List.forall_iff_forall_mem.2 hpre
  have q0 : Expr.eval a (.var 0) = if parity [y.testBit 0, Sel.eval y (if s then .zero else .one)]
      then Expr.eval a (.var 1) else -Expr.eval a (.var 1) := hc.elim p0 rfl rfl
  have q2 : Expr.eval a (.var 3) = Expr.eval a (.var 1) * Expr.eval a (.var 5) := he.elim p2 rfl rfl
  have q : Expr.eval a (.var 0) * Expr.eval a (.var 5) = if parity [y.testBit 0, Sel.eval y (if s then .zero else .one)]
      then Expr.eval a (.var 3) else -Expr.eval a (.var 3) := by
    rw [q0, q2]; generalize parity _ = t; cases t <;> simp
  have q1 := hw.elim_tw p1 rfl rfl
  refine List.forall_iff_forall_mem.1 (h.intro rfl rfl ?_)
  change e.pred [] (sg [y.testBit 0] • _) [Expr.eval a (.var 2), Expr.eval a (.var 3), Expr.eval a (.var 4)] at q1
  show e.pred [] _ [Expr.eval a (.var 2), Expr.eval a (.var 0) * Expr.eval a (.var 5), Expr.eval a (.var 4)]
  rw [q]
  revert q1
  cases y.testBit 0 <;> cases s <;> intro q1
  · simpa [sg, parity, Lin.eval, Sel.eval] using q1
  · simpa [sg, parity, Lin.eval, Sel.eval] using ho _ _ _ _ q1
  · simpa [sg, parity, Lin.eval, Sel.eval] using ho _ _ _ _ q1
  · simpa [sg, parity, Lin.eval, Sel.eval] using q1

/-- A second table over the denominator of the table `id₀`; arguments: those of `mkTab`, then the coordinates of the first table. -/
def mkTabWith (id₀ id : Nat) (T : Table) (r : Nat) : Spec :=
  { mkTab id T r with
    nArg := 1 + 4 * 2 ^ T.low.length
    nPt := 2
    pre := { rep := id₀, pt := [(1, 1)], args := .var 0 :: vars (1 + 2 * 2 ^ T.low.length) (2 * 2 ^ T.low.length) } ::
      (mkTab id T r).pre }

theorem mkTabWith_sound {id₀ id : Nat} {T : Table} {e : Entry C} (h : Has I e := by rfl)
    (ht : Has I (E.tab id T e) := by rfl) : Lemma I x (mkTabWith id₀ id T e.id) := by
  refine .of rfl rfl rfl fun a P y _ hP hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  refine ht.intro rfl rfl fun i hi => ?_
  rw [getD_vars _ _ _ _ (by omega), getD_vars _ _ _ _ (by omega), getD_vars _ _ _ _ (by omega)]
  refine h.elim (hpre _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 hi)))) ?_ ?_
  · simp [Lin.eval]
  · simp [Expr.eval]

end NistP.Link
