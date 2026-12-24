import NistP.Models.Vartime.P521Ifma512
import NistP.Formulas.Standard.AddXyzz12m2s
/-!
# P-521, IFMA on 512-bit registers: rules for the sum with half-size numbers

The result's `Z` is assumed not to be zero; so no factor of it is, and no addition was exceptional.  The low digits of the
two numbers are added into the lanes of the comb.
-/
namespace NistP.Models.Vartime.P521Ifma512
open NistP.Link NistP.Sched NistP.Arith.Net NistP.Models.P521Ifma512

variable {C : Curve} {I : Interp C.Point C.F} {x : Nat}

/-- A stage without results whose argument is not zero. -/
def assume : Link.Spec := { nArg := 1, post := [{ rep := 1, args := [.var 0] }] }

theorem assume_sound (h : Has I (E.nz C) := by rfl) : assume.Sound I x fun a _ => a.headD 0 ≠ 0 := by
  intro a g b P y ha hg hb _ _ hR _ _
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 ha
  exact ⟨[], rfl, List.forall_iff_forall_mem.1 (h.intro rfl rfl hR)⟩

theorem apart_of_x {P Q : C.Point} {u w u' w' : C.F} (p : IsAff P u w) (q : IsAff Q u' w') (h : u ≠ u') :
    P - Q ≠ 0 ∧ P + Q ≠ 0 :=
  ⟨fun e => h (IsAff.unique p (sub_eq_zero.1 e ▸ q)).1,
    fun e => h (IsAff.unique p (eq_neg_of_add_eq_zero_left e ▸ IsAff.neg q)).1⟩

def apartPost : List Pat := [{ rep := 2, pt := [(1, 0), (-1, 1)] }, { rep := 2, pt := [(1, 0), (1, 1)] }]

theorem apartPost_holds {P Q : C.Point} {y a} (h : Has I (E.pnz C)) (e : P - Q ≠ 0 ∧ P + Q ≠ 0) :
    ∀ f ∈ apartPost, f.Holds I y [P, Q] a :=
  List.forall_iff_forall_mem.1 ⟨h.intro (Q' := P - Q) (by simp [Sched.Lin.eval, sub_eq_add_neg]) rfl e.1,
    h.intro (Q' := P + Q) (by simp [Sched.Lin.eval]) rfl e.2⟩

/-- Points over one denominator with different x-coordinates are neither equal nor opposite. -/
def apartSigned : Link.Spec :=
  { Specs.jacN_diff_signed.spec with
    pre := Specs.jacN_diff_signed.spec.pre ++ Specs.jacN_diff_signed.spec.post, forbid := [], post := apartPost }

theorem apartSigned_sound (hw : Has I (E.tw (E.jacN C)) := by rfl) (hn : Has I (E.nz C) := by rfl)
    (hp : Has I (E.pnz C) := by rfl) : Lemma I x apartSigned := by
  refine .of rfl rfl rfl fun a P y _ hP hpre => ?_
  obtain ⟨Q, S, rfl⟩ := List.length_eq_two.1 hP
  obtain ⟨p0, p1, p2⟩ := List.forall_iff_forall_mem.2 hpre
  obtain ⟨u, w, q, -, e, -⟩ := hw.elim_tw (Q' := sg [y.testBit 0] • Q) p0 (by simp [Sched.Lin.eval, Sel.eval]) rfl
  obtain ⟨u', w', s, -, e', -⟩ := hw.elim_tw (Q' := sg [y.testBit 0] • S) p1 (by simp [Sched.Lin.eval, Sel.eval]) rfl
  have h : Expr.eval a (.var 0) - Expr.eval a (.var 3) ≠ 0 := hn.elim p2 rfl rfl
  have := apart_of_x q s fun h' => h (by rw [e, e', h', sub_self])
  exact apartPost_holds hp ⟨fun h => this.1 (by rw [sub_eq_zero.1 h, sub_self]),
    fun h => this.2 (by rw [eq_neg_of_add_eq_zero_left h]; module)⟩

/-- The same for the operands of an addition of the ladder. -/
def apartReady : Link.Spec where
  nArg := 9
  nPt := 2
  pre := Specs.madd_ready_last_frame.spec.pre ++
    [{ rep := 1, args := [.sub (.mul (.var 5) (.sq (.var 4))) (.smul 4 (.sub (.var 2) (.var 0)))] }]
  post := apartPost

theorem apartReady_sound (he : Has I (E.eq C) := by rfl) (hr : Has I (E.readySq C) := by rfl)
    (hj : Has I (E.jacN C) := by rfl) (hn : Has I (E.nz C) := by rfl) (hp : Has I (E.pnz C) := by rfl) :
    Lemma I x apartReady := by
  refine .of rfl rfl rfl fun a P y _ hP hpre => ?_
  obtain ⟨Q, S, rfl⟩ := List.length_eq_two.1 hP
  obtain ⟨p0, p1, p2, p3⟩ := List.forall_iff_forall_mem.2 hpre
  have q0 : ((3 : ℤ) : C.F) * Expr.eval a (.var 8) = ((1 : ℤ) : C.F) := he.elim p0 rfl rfl
  obtain ⟨u, w, q, -, -, e, -⟩ := hr.elim (Q' := Q) p1 (by simp [Sched.Lin.eval]) rfl
  obtain ⟨u', w', s, -, e', -⟩ := hj.elim (Q' := S) p2 (by simp [Sched.Lin.eval]) rfl
  have h : Expr.eval a (.var 5) * (Expr.eval a (.var 4) * Expr.eval a (.var 4)) -
    ((4 : ℤ) : C.F) * (Expr.eval a (.var 2) - Expr.eval a (.var 0)) ≠ 0 := hn.elim p3 rfl rfl
  simp only [Expr.eval] at q0 e e' h
  push_cast at q0 h e e'
  refine apartPost_holds hp (apart_of_x q s ?_)
  rintro rfl
  exact h (by linear_combination 3 * (a.getD 4 0) ^ 2 * e' - e - a.getD 5 0 * (a.getD 4 0) ^ 2 * q0)

/-- The digit `+1` or `-1` by one bit. -/
def unit (base : PLin) (s : Sel) : Look := ⟨odd16, base, s, List.replicate 4 (selNot s)⟩

theorem unit_val (y : Nat) (P : List C.Point) (base : PLin) (p : Nat) :
    (unit base (.bit p)).val y P = sg [y.testBit p] • Sched.Lin.eval P base := by
  unfold unit Look.val
  cases h : y.testBit p <;> simp [h, selNot, List.replicate, index, Sel.eval, sg, parity, odd16, Table.entry, signedSum]

/-- Arguments `X, N, Z, o, u, c` with `N = u c`; `o` is `u` negated where the bit is set. -/
def unitSigned : Link.Spec where
  nArg := 6
  nPt := 1
  nBit := 1
  looks := [unit [(1, 0)] (.bit 0)]
  pre := [{ rep := Id.jacN, pt := [(1, 0)], args := vars 0 3 }, { rep := 5, bits := [.one, .bit 0], args := [.var 3, .var 4] },
    { rep := 0, args := [.var 1, .mul (.var 4) (.var 5)] }]
  post := [{ rep := Id.jacN, pt := [(1, 1)], args := [.var 0, .neg (.mul (.var 3) (.var 5)), .var 2] }]

theorem unitSigned_sound (hj : Has I (E.jacN C) := by rfl) (hc : Has I (E.csign C) := by rfl)
    (he : Has I (E.eq C) := by rfl) : Lemma I x unitSigned := by
  refine .of rfl rfl rfl fun a P y _ hP hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  obtain ⟨p0, p1, p2⟩ := List.forall_iff_forall_mem.2 hpre
  have q0 : Rep.jacN B (Expr.eval a (.var 0)) (Expr.eval a (.var 1)) (Expr.eval a (.var 2)) :=
    hj.elim p0 (by simp [Sched.Lin.eval]) rfl
  have q1 : Expr.eval a (.var 3) = if parity [true, y.testBit 0] then Expr.eval a (.var 4) else -Expr.eval a (.var 4) :=
    hc.elim p1 rfl rfl
  have q2 : Expr.eval a (.var 1) = Expr.eval a (.var 4) * Expr.eval a (.var 5) := he.elim p2 rfl rfl
  refine hj.intro (Q' := sg [y.testBit 0] • B)
    (l' := [Expr.eval a (.var 0), -(Expr.eval a (.var 3) * Expr.eval a (.var 5)), Expr.eval a (.var 2)])
    (by simp [Sched.Lin.eval, unitSigned, unit_val]) rfl ?_
  change Rep.jacN _ _ _ _
  rw [q2] at q0
  rw [q1]
  cases y.testBit 0
  · simpa [sg, parity] using Lemmas.jacN_opp q0
  · simpa [sg, parity] using q0

/-! ## The low digits -/

variable (Q₁ Q₂ : C.Point)

/-- What a lane takes, by its bits of the two low digits. -/
def extra (b : List Bool) : C.Point := (if b.getD 0 false then Q₁ else 0) + if b.getD 1 false then Q₂ else 0

def any (b : List Bool) : Bool := b.getD 0 false || b.getD 1 false

def E.named (id : Nat) (Q : C.Point) : Entry C := { id := id, pred := fun _ P _ => P = Q }

def E.chosen (id : Nat) (e : Entry C) : Entry C :=
  { id := id, pred := fun b _ a => any b → e.pred [] (extra Q₁ Q₂ b) a }

/-- From `old` to `new` the point grows by `e`, unless the new denominator is zero. -/
def Moves (e : C.Point) (new old : Nat → C.F) : Prop :=
  new 2 ≠ 0 → old 2 ≠ 0 ∧ ∀ Q, Rep.xyzz Q (old 0) (old 1) (old 2) (old 3) → Rep.xyzz (Q + e) (new 0) (new 1) (new 2) (new 3)

def E.sum : Entry C :=
  { id := 75, pred := fun b _ a => any b → Moves (extra Q₁ Q₂ b) (a.getD · 0) fun i => a.getD (4 + i) 0 }

def E.plus : Entry C :=
  { id := 76, pred := fun b _ a => Moves (extra Q₁ Q₂ b) (a.getD · 0) fun i => a.getD (4 + i) 0 }

def which (b : List Bool) : Nat := if b.getD 0 false == b.getD 1 false then 0 else if b.getD 0 false then 1 else 2

/-- `[e, j]`: the index of a lane, plus eight if the lane takes something. -/
def E.useWord (C : Curve) : Entry C :=
  { id := 81, pred := fun b _ a => a.headD 0 = a.getD 1 0 + if any b then 8 else 0 }
def E.whichWord (C : Curve) : Entry C := { id := 82, pred := fun b _ a => a.headD 0 = (which b : Nat) }
def E.useSel (C : Curve) : Entry C :=
  { id := 77, pred := fun b _ a => a.headD 0 = if any b then a.getD 1 0 else a.getD 2 0 }
def E.whichSel (C : Curve) : Entry C := { id := 78, pred := fun b _ a => a.headD 0 = a.getD (1 + which b) 0 }

variable {Q₁ Q₂}

def two : List Sel := [.bit 0, .bit 1]

theorem bitPick_small {d : C.F} {a b : List C.F} {i : Nat} (e : d = (i : Nat)) (hi : i < 16) (h : BitPick 0 4 (d :: a) b) :
    b = [a.getD i 0] := by
  have : 16 ≤ C.p := by
    have := C.p_lower; have := C.bits_large
    have : 2 ^ 4 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [h, List.headD_cons, List.tail_cons, e, ZMod.val_natCast_of_lt (by omega), Nat.shiftRight_zero, Nat.mod_eq_of_lt (show i < 2 ^ 4 from hi)]

def pickWhich : Link.Spec where
  nArg := 17
  nOut := 1
  nBit := 2
  pre := [{ rep := 82, bits := two, args := [.var 0] }]
  post := [{ rep := 78, bits := two, args := [.var 17, .var 1, .var 2, .var 3] }]

theorem pickWhich_sound (hw : Has I (E.whichWord C) := by rfl) (hs : Has I (E.whichSel C) := by rfl) :
    pickWhich.Sound I x (BitPick 0 4) := by
  intro a g b P y ha hg _ _ _ hR hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨d, a, rfl, ha'⟩ := cons_of_len (n := 16) ha
  have q : d = (which (two.map (Sel.eval y)) : Nat) := hw.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  have l : which (two.map (Sel.eval y)) < 3 := by unfold which; split_ifs <;> omega
  obtain rfl := bitPick_small q (by omega) hR
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 (hs.intro rfl rfl ?_)⟩
  simp only [E.whichSel]
  generalize which _ = i at *
  interval_cases i <;> simp [Expr.eval, List.getD_eq_getElem?_getD, ha']

def pickUse (j : Nat) : Link.Spec where
  nArg := 17
  nOut := 1
  nBit := 2
  pre := [{ rep := 81, bits := two, args := [.var 0, .const j] }]
  post := [{ rep := 77, bits := two, args := [.var 17, .var (9 + j), .var (1 + j)] }]

theorem pickUse_sound {j : Nat} (hj : j < 8) (hw : Has I (E.useWord C) := by rfl) (hs : Has I (E.useSel C) := by rfl) :
    (pickUse j).Sound I x (BitPick 0 4) := by
  intro a g b P y ha hg _ _ _ hR hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨d, a, rfl, ha'⟩ := cons_of_len (n := 16) ha
  have q : d = ((j : ℤ) : C.F) + if any (two.map (Sel.eval y)) then 8 else 0 :=
    hw.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  obtain rfl := bitPick_small (i := j + if any (two.map (Sel.eval y)) then 8 else 0) (q.trans (by split <;> simp))
    (by split <;> omega) hR
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 (hs.intro rfl rfl ?_)⟩
  simp only [E.useSel]
  split <;> simp [Expr.eval, List.getD_eq_getElem?_getD, List.getElem?_append, ha', Nat.add_comm _ j,
    show j + 8 < 16 by omega, show j < 16 by omega]

/-- Arguments: two picked elements, their alternatives, `1/3`, the denominator.  The alternatives are `3 x, 3 y` of
`Q₁ + Q₂, Q₁, Q₂`. -/
def chosen : Link.Spec where
  nArg := 10
  nPt := 2
  nBit := 2
  pre := [{ rep := 78, bits := two, args := [.var 0, .var 2, .var 3, .var 4] },
    { rep := 78, bits := two, args := [.var 1, .var 5, .var 6, .var 7] },
    { rep := 0, args := [.smul 3 (.var 8), .const 1] }, { rep := 83, pt := [(1, 0)] }, { rep := 84, pt := [(1, 1)] },
    { rep := Id.jacN, pt := [(1, 0)], args := [.mul (.var 3) (.var 8), .smul 2 (.mul (.var 6) (.var 8)), .var 9] },
    { rep := Id.jacN, pt := [(1, 1)], args := [.mul (.var 4) (.var 8), .smul 2 (.mul (.var 7) (.var 8)), .var 9] },
    { rep := Id.jacN, pt := [(1, 0), (1, 1)], args := [.mul (.var 2) (.var 8), .smul 2 (.mul (.var 5) (.var 8)), .var 9] }]
  post := [{ rep := 73, bits := two, args := [.mul (.var 0) (.var 8), .smul 2 (.mul (.var 1) (.var 8)), .var 9] }]

theorem chosen_sound (hs : Has I (E.whichSel C) := by rfl) (h1 : Has I (E.named 83 Q₁) := by rfl)
    (h2 : Has I (E.named 84 Q₂) := by rfl) (hj : Has I (E.jacN C) := by rfl)
    (hc : Has I (E.chosen Q₁ Q₂ 73 (E.jacN C)) := by rfl) : Lemma I x chosen := by
  refine .of rfl rfl rfl fun a P y _ hP hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨Q, S, rfl⟩ := List.length_eq_two.1 hP
  obtain ⟨p0, p1, -, p3, p4, p5, p6, p7⟩ := List.forall_iff_forall_mem.2 hpre
  obtain rfl : Q = Q₁ := h1.elim p3 (by simp [Sched.Lin.eval]) rfl
  obtain rfl : S = Q₂ := h2.elim p4 (by simp [Sched.Lin.eval]) rfl
  have q0 := hs.elim p0 rfl rfl
  have q1 := hs.elim p1 rfl rfl
  have q5 := hj.elim (Q' := Q) p5 (by simp [Sched.Lin.eval]) rfl
  have q6 := hj.elim (Q' := S) p6 (by simp [Sched.Lin.eval]) rfl
  have q7 := hj.elim (Q' := Q + S) p7 (by simp [Sched.Lin.eval]) rfl
  refine hc.intro rfl rfl ?_
  simp only [E.whichSel, E.chosen, two, List.map, Sel.eval, which, any, extra, List.getD_cons_zero, List.getD_cons_succ,
    List.headD_cons, Expr.eval] at q0 q1 q5 q6 q7 ⊢
  rw [q0, q1]
  cases y.testBit 0 <;> cases y.testBit 1 <;> intro h
  · cases h
  · simpa using q6
  · simpa using q5
  · simpa using q7

/-- From `X, N, Z` to XYZZ coordinates over `3 Z`; the last input is `1/2`. -/
def tripled : Slp :=
  ⟨4, [.smul 3 (.var 2), .sq (.var 4), .mul (.var 5) (.var 4), .smul 9 (.var 0), .smul 27 (.mul (.var 1) (.var 3))], [7, 8, 5, 6]⟩

def chosenXyzz : Link.Spec where
  nArg := 4
  nOut := 4
  nBit := 2
  pre := [{ rep := 73, bits := two, args := vars 0 3 }, { rep := 0, args := [.smul 2 (.var 3), .const 1] }]
  post := [{ rep := 74, bits := two, args := vars 4 4 }]

theorem chosenXyzz_sound (he : Has I (E.eq C) := by rfl) (hc : Has I (E.chosen Q₁ Q₂ 73 (E.jacN C)) := by rfl)
    (hx : Has I (E.chosen Q₁ Q₂ 74 (E.xyzz C)) := by rfl) : chosenXyzz.Sound I x fun a b => tripled.eval a = b := by
  intro a g b P y ha hg _ _ _ hR hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨X, N, Z, t, rfl⟩ := list_four ha
  subst hR
  obtain ⟨p0, p1⟩ := List.forall_iff_forall_mem.2 hpre
  have q1 : ((2 : ℤ) : C.F) * t = ((1 : ℤ) : C.F) := he.elim p1 rfl rfl
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 (hx.intro rfl rfl fun h => ?_)⟩
  have q0 : Rep.jacN _ X N Z := hc.elim p0 rfl rfl h
  have z : ((3 : ℤ) : C.F) * Z ≠ 0 := mul_ne_zero (by exact_mod_cast three_ne C) q0.over.2
  change Rep.xyzz _ (((9 : ℤ) : C.F) * X) (((27 : ℤ) : C.F) * (N * t)) (((3 : ℤ) : C.F) * Z * (((3 : ℤ) : C.F) * Z))
    (((3 : ℤ) : C.F) * Z * (((3 : ℤ) : C.F) * Z) * (((3 : ℤ) : C.F) * Z))
  push_cast at q1 z ⊢
  exact Lemmas.jacN_xyzz (two_ne C) q0 (mul_ne_zero z z) (by ring) (by linear_combination 27 * N * Z ^ 3 * q1) (by ring)

def laneSum : Link.Spec where
  nArg := 8
  nOut := 4
  nBit := 2
  pre := [{ rep := 74, bits := two, args := vars 4 4 }]
  post := [{ rep := 75, bits := two, args := vars 8 4 ++ vars 0 4 }]

theorem lane_sum {X Y ZZ ZZZ X₂ Y₂ ZZ₂ ZZZ₂ X' Y' ZZ' ZZZ' : C.F} {e : C.Point}
    (hR : Formulas.add_xyzz_12m2s.prog.eval [X, Y, ZZ, ZZZ, X₂, Y₂, ZZ₂, ZZZ₂] = [X', Y', ZZ', ZZZ'])
    (q : Rep.xyzz e X₂ Y₂ ZZ₂ ZZZ₂) (hz : ZZ' ≠ 0) :
    ZZ ≠ 0 ∧ ∀ Q, Rep.xyzz Q X Y ZZ ZZZ → Rep.xyzz (Q + e) X' Y' ZZ' ZZZ' := by
  refine ⟨?_, fun Q hQ => ?_⟩
  · refine Formulas.add_xyzz_12m2s.lines hR ?_
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _
    rw [h] at hz
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  · have c := fun χ => hz (Formulas.add_xyzz_12m2s.case1 (two_ne C) (three_ne C) hQ q hR χ).1
    exact Formulas.add_xyzz_12m2s.correct (two_ne C) (three_ne C) hQ q hR (fun h => c (.inl h)) fun h => c (.inr h)

theorem laneSum_sound (hx : Has I (E.chosen Q₁ Q₂ 74 (E.xyzz C)) := by rfl) (hs : Has I (E.sum Q₁ Q₂) := by rfl) :
    laneSum.Sound I x fun a b => Formulas.add_xyzz_12m2s.prog.eval a = b := by
  intro a g b P y ha hg hb _ _ hR hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨X, Y, ZZ, ZZZ, X₂, Y₂, ZZ₂, ZZZ₂, ea⟩ := list_eight ha
  obtain ⟨X', Y', ZZ', ZZZ', eb⟩ := list_four hb
  rw [ea, eb] at hR ⊢
  rw [ea] at hpre
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 (hs.intro rfl (l' := [X', Y', ZZ', ZZZ', X, Y, ZZ, ZZZ]) rfl fun h => ?_)⟩
  have q : Rep.xyzz _ X₂ Y₂ ZZ₂ ZZZ₂ := hx.elim (hpre _ (List.mem_singleton_self _)) rfl rfl h
  exact fun hz => lane_sum hR q hz

/-- Arguments: the four chosen elements, the sum, the old values. -/
def laneUse : Link.Spec where
  nArg := 12
  nBit := 2
  pre := { rep := 75, bits := two, args := vars 4 8 } ::
    (List.range 4).map fun i => { rep := 77, bits := two, args := [.var i, .var (4 + i), .var (8 + i)] }
  post := [{ rep := 76, bits := two, args := vars 0 4 ++ vars 8 4 }]

theorem laneUse_sound (hs : Has I (E.sum Q₁ Q₂) := by rfl) (hu : Has I (E.useSel C) := by rfl)
    (hp : Has I (E.plus Q₁ Q₂) := by rfl) : Lemma I x laneUse := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨p, p0, p1, p2, p3⟩ := List.forall_iff_forall_mem.2 hpre
  have q := hs.elim p rfl rfl
  have q0 := hu.elim p0 rfl rfl
  have q1 := hu.elim p1 rfl rfl
  have q2 := hu.elim p2 rfl rfl
  have q3 := hu.elim p3 rfl rfl
  refine hp.intro rfl rfl ?_
  simp only [E.sum, E.useSel, E.plus, Moves, vars, List.range', List.map, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, List.headD_cons, Nat.reduceAdd] at q q0 q1 q2 q3 ⊢
  rw [q0, q1, q2, q3]
  cases h : any (two.map (Sel.eval y))
  · have : extra Q₁ Q₂ (two.map (Sel.eval y)) = 0 := by
      simp only [any, Bool.or_eq_false_iff] at h; simp only [extra, h.1, h.2]; simp
    rw [this]
    simp
  · simpa using q h

theorem horner_moves (e : Nat → C.Point) (new old : Nat → C.F) : ∀ (k : Nat),
    (∀ j < k, Moves (e j) (fun i => new (4 * j + i)) fun i => old (4 * j + i)) → ∀ H T D,
    Horner ((List.range k).reverse.flatMap fun j => [old (4 * j), old (4 * j + 1), old (4 * j + 2), old (4 * j + 3)]) H T →
    Horner ((List.range k).reverse.flatMap fun j => [new (4 * j), new (4 * j + 1), new (4 * j + 2), new (4 * j + 3)])
      (H + D) (T + (2 ^ k • D + ∑ j ∈ Finset.range k, 2 ^ j • e j))
  | 0, _, H, T, D, h => by simpa [Horner] using h
  | k + 1, hm, H, T, D, h => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons] at h ⊢
    intro hz
    obtain ⟨z, m⟩ := hm k (by omega) hz
    obtain ⟨A, hA, h⟩ := h z
    refine ⟨_, m A hA, ?_⟩
    have := horner_moves e new old k (fun j hj => hm j (by omega)) _ _ (2 • D + e k) h
    rwa [show 2 • H + A + (2 • D + e k) = 2 • (H + D) + (A + e k) by module,
      show 2 ^ k • (2 • D + e k) + ∑ j ∈ Finset.range k, 2 ^ j • e j =
        2 ^ (k + 1) • D + ∑ j ∈ Finset.range (k + 1), 2 ^ j • e j by rw [Finset.sum_range_succ, pow_succ, mul_smul]; module]
      at this

/-- The bits of the two low digits for lane `j`. -/
def lowBits (j : Nat) : List Sel := [.bit (600 + j), .bit (620 + j)]

/-- Arguments: the new lanes, then the old ones. -/
def lanesPlus : Link.Spec where
  nArg := 64
  abs := true
  pre := { rep := 80, args := downward fun i => .var (32 + i) } ::
    (List.range 8).map fun j => { rep := 76, bits := lowBits j, args := vars (4 * j) 4 ++ vars (32 + 4 * j) 4 }
  post := [{ rep := 70, args := downward .var }]

theorem lanesPlus_sound {B : C.Point} (h0 : Has I { E.lanes 8 B with id := 80 } := by rfl) (hp : Has I (E.plus Q₁ Q₂) := by rfl)
    (h1 : Has I (E.lanes 8 (B + ∑ j ∈ Finset.range 8, 2 ^ j • extra Q₁ Q₂ ((lowBits j).map (Sel.eval x)))) := by rfl) :
    Lemma I x lanesPlus := by
  intro a g b P y _ hg hb _ hy _ hpre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain rfl := List.length_eq_zero_iff.1 hb
  simp only [List.append_nil] at hpre ⊢
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 ?_⟩
  rw [List.append_nil]
  refine h1.intro (Q' := 0) (l' := downward fun i => a.getD i 0) rfl (by simp [downward, List.map_flatMap, Expr.eval]) fun H => ?_
  have q := h0.elim (Q' := 0) (l' := downward fun i => a.getD (32 + i) 0) (hpre _ (List.mem_cons_self ..)) rfl
    (by simp [downward, List.map_flatMap, Expr.eval]) H
  have := horner_moves (fun j => extra Q₁ Q₂ ((lowBits j).map (Sel.eval y))) (a.getD · 0) (fun i => a.getD (32 + i) 0) 8
    (fun j hj => by
      have := hp.elim (hpre _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 hj)))) rfl rfl
      simpa [E.plus, Moves, vars, List.range', Expr.eval, Nat.add_assoc] using this) H _ 0 q
  simpa [downward, add_assoc] using this

end NistP.Models.Vartime.P521Ifma512
