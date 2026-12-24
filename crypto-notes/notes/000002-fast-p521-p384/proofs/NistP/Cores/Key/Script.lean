import NistP.Cores.Key.Apart
import NistP.OverScript.IfSound
import NistP.Models.Common.Chars
/-!
# A chain of programs that passes a script meets `KeyRel`
-/
namespace NistP.Cores
open NistP.OverScript NistP.Sched

/-- The stored pairs are points at scale 1. -/
def keyGiven (k : KeyForm) : List Fact := (List.range (4 * k.cols)).map fun i =>
  .over [(1, i)] (.const 1) (.smul k.s (.var (2 * i))) (.smul (2 * k.s) (.sub (.var (2 * i + 1)) (.const k.h)))

def keyLin (cols flips : Nat) : Lin := (List.range (4 * cols)).map fun i => (keyWeight cols flips i, i)

/-- The results are X, Y, Z. -/
def keyClaims (k : KeyForm) (flips : Nat) : List Fact := [.over (keyLin k.cols flips) (.var 2) (.var 0) (.smul 2 (.var 1))]

/-- The check of a chain with the inputs of the sum and the results X, Y, Z; the script may assume that Z is not 0. -/
def sumScript (c : Params) (k : KeyForm) (flips : Nat) (t : Chain) (s : Script) : Bool :=
  t.nIn == 8 * k.cols && s.provesIf c.p c.n (-3) c.b t (keyGiven k) [.nz (.var 2)] (keyClaims k flips)

/-- A script for the sum, combinations of points, and a script that shows Z ≠ 0 if these do not vanish. -/
structure KeyScript where
  sums : Script
  nz : List Lin
  decides : Script

/-- Three texts with `#` between them.  Not trusted. -/
def KeyScript.read (s : String) : KeyScript :=
  let part := (s.splitOn "#").getD
  ⟨.read (part 0 ""), (many lin : Rd _).run' (((part 1 "").split Char.isWhitespace).toList.filterMap (·.toString.toInt?)), .read (part 2 "")⟩

/-- The sum, and that Z is not 0 on the comb entries of one point. -/
def keyScript (c : Params) (k : KeyForm) (flips : Nat) (t : Chain) (s : KeyScript) : Bool :=
  sumScript c k flips t s.sums &&
  (decide (2 < t.outs.length) && s.decides.provesIf c.p c.n (-3) c.b t (keyGiven k ++ s.nz.map .pnz) [] [.nz (.var 2)]) && apartOk c.n k.cols k.teeth flips s.nz

theorem eval_keyLin {A : Type} [AddCommGroup A] (cols flips : Nat) (E : Nat → A) :
    (keyLin cols flips).eval ((List.range (4 * cols)).map E) = keySum cols flips E := by
  have : ∀ l : List Nat, (∀ i ∈ l, i < 4 * cols) →
      Lin.eval ((List.range (4 * cols)).map E) (l.map fun i => (keyWeight cols flips i, i)) =
        (l.map fun i => keyWeight cols flips i • E i).sum := by
    intro l
    induction l with
    | nil => intro _; simp [Lin.eval]
    | cons i l ih =>
      intro h
      have hi := h i (by simp)
      have := ih fun j hj => h j (by simp [hj])
      simp only [List.map_cons, List.sum_cons, ← this]
      simp [Lin.eval, List.getD_eq_getElem?_getD, hi]
  exact this _ fun i hi => List.mem_range.1 hi

theorem keyGiven_holds {F : Type} [Field F] [DecidableEq F] {a' b' : ℤ} {k : KeyForm} {a : List F} {E : ℕ → Pt (a' : F) (b' : F)}
    (hE : ∀ i < 4 * k.cols, IsAff (E i) (k.s * a.getD (2 * i) 0) (k.s * (a.getD (2 * i + 1) 0 - k.h))) :
    All (fun i => a.getD i 0) ((List.range (4 * k.cols)).map E) (keyGiven k) := fun f hf => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
  have hi := List.mem_range.1 hi
  refine ⟨_, _, by simpa [Lin.eval, List.getD_eq_getElem?_getD, hi] using hE i hi, ?_, ?_⟩ <;> simp [ev] <;> ring

/-- STATUS: a chain of programs that passes the check adds up the points of a key's rows, unless its Z is 0. -/
theorem sumScript_sound (C : Curve) {k flips t s} (h : sumScript C.toParams k flips t s = true) (a : List C.F)
    (ha : a.length = 8 * k.cols) : KeySums C k flips a (t.eval a) := by
  simp only [sumScript, Bool.and_eq_true, beq_iff_eq] at h
  have ea : (-3 : C.F) = ((-3 : ℤ) : C.F) := by simp
  have eb : ((C.b : ℕ) : C.F) = (((C.b : ℕ) : ℤ) : C.F) := by simp
  have ord : ∀ Q : C.Point, Q ≠ 0 → addOrderOf Q = C.n := fun _ => C.addOrderOf_eq
  have two : (2 : C.F) ≠ 0 := C.two_ne'
  unfold KeySums KeyIn
  unfold Curve.Point at *
  generalize (-3 : C.F) = a', ((C.b : ℕ) : C.F) = b' at *
  subst ea eb
  have os : Orders (Pt ((-3 : ℤ) : C.F) (((C.b : ℕ) : ℤ) : C.F)) C.n := fun Q _ hQ => by rw [← ord Q hQ, addOrderOf_dvd_iff_zsmul_eq_zero]
  intro E hE hz
  obtain ⟨g, key⟩ := provesIf_sound (m := C.p) two os h.2 a (ha.trans h.1.symm) ((List.range (4 * k.cols)).map E) (keyGiven_holds hE)
    (fun f hf => by obtain rfl := List.mem_singleton.1 hf; simpa [Fact.Holds, ev] using hz)
  have := key _ (List.mem_singleton_self _)
  have l : 2 < (t.eval a).length := by
    by_contra c
    exact hz (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt c)])
  obtain ⟨x, y, hp, hx, hy⟩ := this
  rw [eval_keyLin] at hp
  simp only [ev, getD_prefix _ _ l, getD_prefix _ _ (show 0 < (t.eval a).length by omega),
    getD_prefix _ _ (show 1 < (t.eval a).length by omega)] at hx hy
  refine ⟨x, y, hp, hz, hx, ?_⟩
  have : (2 : C.F) * (t.eval a).getD 1 0 = 2 * (y * (t.eval a).getD 2 0 ^ 3) := by push_cast at hy; linear_combination hy
  exact mul_left_cancel₀ two this

/-- STATUS: a chain of programs that passes the check adds up the points of a key's rows, unless its Z is 0; on the points that a number of `High` picks it is not. -/
theorem keyScript_sound (C : Curve) {k flips t s} (h : keyScript C.toParams k flips t s = true) (a : List C.F)
    (ha : a.length = 8 * k.cols) : KeyRel C k flips a (t.eval a) := by
  simp only [keyScript, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h, hd⟩, ok⟩ := h
  refine ⟨sumScript_sound C h a ha, ?_⟩
  simp only [sumScript, Bool.and_eq_true, beq_iff_eq] at h
  have ea : (-3 : C.F) = ((-3 : ℤ) : C.F) := by simp
  have eb : ((C.b : ℕ) : C.F) = (((C.b : ℕ) : ℤ) : C.F) := by simp
  have ord : ∀ Q : C.Point, Q ≠ 0 → addOrderOf Q = C.n := fun _ => C.addOrderOf_eq
  have two : (2 : C.F) ≠ 0 := C.two_ne'
  unfold KeyDecides KeyIn
  unfold Curve.Point at *
  generalize (-3 : C.F) = a', ((C.b : ℕ) : C.F) = b' at *
  subst ea eb
  have os : Orders (Pt ((-3 : ℤ) : C.F) (((C.b : ℕ) : ℤ) : C.F)) C.n := fun Q _ hQ => by rw [← ord Q hQ, addOrderOf_dvd_iff_zsmul_eq_zero]
  intro P x hP hx hE
  obtain ⟨g, key⟩ := provesIf_sound (m := C.p) two os hd.2 a (ha.trans h.1.symm) _
    ((keyGiven_holds hE).append fun f hf => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hf
      exact apartOk_sound ok (ord P hP) hx l hl) nofun
  have := key _ (List.mem_singleton_self _)
  have l : 2 < (t.eval a).length := by simpa [Chain.eval] using hd.1
  simpa only [Fact.Holds, ev, getD_prefix _ _ l] using this

end NistP.Cores
