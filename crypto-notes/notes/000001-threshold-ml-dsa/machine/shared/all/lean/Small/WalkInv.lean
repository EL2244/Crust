import Small.WalkBase
import Small.WalkBits
/-! The invariant in the body of a function. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store

/-- The function under way: frame pointer, sp at entry, return address, both states at entry, and the leakage of callees. -/
structure Scope where
  c : Call
  (N Fin : Next)
  m0 : Array Nat
  (gap frame mask : Nat)
  me : Info
  (fp sp ra : Nat)
  s0 : Ir.St
  mE : State
  cal : Nat → Tr → Nat → Nat → Nat → K Unit
namespace Scope
variable (x : Scope)
@[reducible] def F : Fr := ⟨x.c.T, x.gap, x.frame, x.mask⟩
/-- sp in the body -/
def spb : Nat := x.sp - (16 - 2 * over x.c.T)
@[reducible] def site (ex : Tr) : Site := ⟨x.c.P.code, x.fp, x.spb, x.ra, ex, x.cal⟩
structure Ok : Prop where
  lay : Lay x.c x.m0.size
  covers : Covers x.c x.N
  T : x.c.T.Ok
  okd : ∀ {d w}, x.F.okd d w = true →
    d ∈ x.c.T.free ++ x.c.T.own ∧ d ≠ x.c.T.sp ∧ d ≠ x.c.T.fp ∧ d ≠ 30 ∧ d < 64 ∧ (w = true ↔ 32 ≤ d)
  frame : x.gap ≤ x.frame ∧ x.frame % 8 = 0 ∧ x.frame + 256 ≤ x.me.room ∧ x.c.P.work ≤ x.fp ∧ x.fp + x.me.room ≤ x.c.P.work + x.c.work
  stack : x.c.rights.stack.1 + x.me.deep ≤ x.sp ∧ x.sp ≤ x.c.top ∧ x.sp % 8 = 0 ∧ (x.c.T.pushes = false → x.sp % 16 = 0) ∧
    16 - 2 * over x.c.T ≤ x.me.deep ∧ x.ra < 2 ^ 64
  entry : x.mE.mem.size = x.m0.size ∧ x.s0.read = x.c.rights.read ∧
    ∀ r, r ∉ x.c.T.free ++ x.c.T.own → r ≠ x.c.T.sp → r ≠ x.c.T.fp → x.mE.reg r = rd x.c.P.regs r
  write0 : ∀ r ∈ x.s0.write, r ∈ x.c.rights.write.drop 1 ∨ (x.c.P.work ≤ r.1 ∧ r.1 + r.2 ≤ x.fp)
/-- The value of a number. -/
def den (val : Nat → Nat) (k : Nat) : Nat :=
  if k % 4 = 1 then k / 4 else if k % 4 = 2 then x.fp + k / 4 else if k % 4 = 3 then x.c.P.code + k / 4 else val k
/-- The address of word l of the frames. -/
def word (l : Nat) : Nat := if l < 96 then x.fp + x.frame + 8 * (l - 64) else x.fp + 8 * (l - 96)
def loc (m : State) (l : Nat) : Nat := if l < 64 then m.reg l else load m.mem (x.word l) 8
end Scope

/-- All but the numbers. -/
structure Base (x : Scope) (s : Ir.St) (m : State) : Prop where
  regs : Sized m ∧ m.reg x.c.T.fp = x.fp ∧ m.reg x.c.T.sp = x.spb
  others : ∀ r, r ∉ x.c.T.free ++ x.c.T.own → r ≠ x.c.T.sp → r ≠ x.c.T.fp → m.reg r = rd x.c.P.regs r
  back : load m.mem x.spb 8 = x.ra
  size : m.mem.size = x.m0.size
  read : s.read = x.c.rights.read
  write : (∀ r ∈ s.write, r ∈ x.s0.write ∨ (x.fp + x.gap ≤ r.1 ∧ r.1 + r.2 ≤ x.fp + x.frame)) ∧ ∀ r ∈ x.s0.write, r ∈ s.write
  agree : Agree s m
  fixed : Fixed x.c x.m0 m
  frame : ∀ a, inside x.s0.write a 1 = false → ¬(x.fp ≤ a ∧ a < x.c.P.work + x.c.work) → ¬(x.c.rights.stack.1 ≤ a ∧ a < x.sp) →
    x.c.foreign a = false → rd m.mem a = rd x.mE.mem a
/-- The number k can stand in E. -/
def Num.Has (E : Num) (k : Nat) : Prop := k < 2 ^ 72 ∧ (k % 4 = 0 → k < E.n)
/-- Variables and locations have the values of their numbers. -/
structure Val (x : Scope) (val : Nat → Nat) (E : Num) (s : Ir.St) (m : State) : Prop where
  var : ∀ v, fget E.A v ≠ 0 → s.var v = x.den val (fget E.A v)
  loc : ∀ l, fget E.B l ≠ 0 → x.loc m l = x.den val (fget E.B l) ∧ (96 ≤ l → 8 * (l - 96) + 8 ≤ x.gap)
  n : E.n % 4 = 0 ∧ 0 < E.n ∧ E.n < 2 ^ 70
  hasA : ∀ v, E.Has (fget E.A v)
  hasB : ∀ l, E.Has (fget E.B l)
def Inv (x : Scope) (E : Num) (s : Ir.St) (m : State) : Prop := Base x s m ∧ ∃ val, Val x val E s m
/-- At pc, with the numbers E. -/
def At (x : Scope) (E : Num) (pc : Nat) (s : Ir.St) (m : State) : Prop := Inv x E s m ∧ m.ip = x.c.P.code + pc
/-- From m the machine does what has the events t in the intermediate code, in at most cost steps, with the leakage f. It ends at p
(b false), or has returned (b true). -/
def Sim (x : Scope) (m : State) (cost : Nat) (t : Events) (f : Frag) (b : Bool) (s' : Ir.St) (p : Pos) : Prop :=
  ∃ n u m', n ≤ cost ∧ Ends x.N x.Fin b n m u m' ∧
    (∀ ex k, Turns (f (x.site ex) k) t u (if b then ex else k ())) ∧
    if b then Leaves x.c x.fp x.sp x.ra x.s0 s' x.mE m' else ∃ E, p.E = some E ∧ At x E p.pc s' m'

variable {x : Scope} {val : Nat → Nat} {E : Num} {s s' s'' : Ir.St} {m m' : State}
theorem Base.ip (h : Base x s m) (i : Nat) (f : Option (Nat × Nat)) : Base x s { m with ip := i, flag := f } :=
  ⟨h.regs, h.others, h.back, h.size, h.read, h.write, h.agree, h.fixed, h.frame⟩
theorem Val.ip (h : Val x val E s m) (i : Nat) (f : Option (Nat × Nat)) : Val x val E s { m with ip := i, flag := f } :=
  ⟨h.var, h.loc, h.n, h.hasA, h.hasB⟩
theorem Inv.ip (h : Inv x E s m) (i : Nat) (f : Option (Nat × Nat)) : Inv x E s { m with ip := i, flag := f } :=
  ⟨h.1.ip i f, h.2.imp fun _ k => k.ip i f⟩

/-- One operation that leaves sp as it is. -/
theorem Dec.go {pc n : Nat} {o : Mop} {w : List Nat} (ok : x.Ok) (h : Dec x.c x.m0 pc o n) (b : Base x s m) (ip : m.ip = x.c.P.code + pc)
    (run : o.run x.c.rights { m with ip := x.c.P.code + (pc + n) } m.flag = some (m', w)) (b' : Base x s' m') :
    Steps x.N 1 m [.leak ((x.c.P.code + pc) :: w)] m' :=
  h.step ok.covers ip b.fixed run (.inl (b.regs.2.2.trans b'.regs.2.2.symm))

theorem Sim.mono {c c' t f b p} (h : Sim x m c t f b s' p) (hc : c ≤ c') : Sim x m c' t f b s' p := by
  obtain ⟨n, u, m', a, r⟩ := h
  exact ⟨n, u, m', Nat.le_trans a hc, r⟩
theorem Sim.nil {p : Pos} (hE : p.E = some E) (h : At x E p.pc s m) : Sim x m 0 [] .nil false s p :=
  ⟨0, [], m, Nat.le_refl _, .inl (.refl _), fun _ _ => .refl _, E, hE, h⟩
/-- After a part that ends at p, the rest. -/
theorem Sim.seq {c c' t t' f g b p p'} (h : Sim x m c t f false s' p)
    (h' : ∀ E m', p.E = some E → At x E p.pc s' m' → Sim x m' c' t' g b s'' p') : Sim x m (c + c') (t ++ t') (f.seq g) b s'' p' := by
  obtain ⟨n, u, m', a1, a2, a4, E, a5, a6⟩ := h
  obtain ⟨n', u', m'', b1, b2, b4, b5⟩ := h' E m' a5 a6
  exact ⟨n + n', u ++ u', m'', by omega, a2.steps.ends b2, fun ex k => (a4 ex _).trans (b4 ex k), b5⟩
/-- After a return nothing follows. -/
theorem Sim.left {c c' t f g p p'} (h : Sim x m c t f true s' p) : Sim x m (c + c') t (f.seq g) true s' p' := by
  obtain ⟨n, u, m', a1, a2, a4, a5⟩ := h
  exact ⟨n, u, m', by omega, a2, fun ex k => a4 ex _, a5⟩
theorem Sim.cast_t {c t t' f b p} (h : Sim x m c t f b s' p) (e : t = t') : Sim x m c t' f b s' p := e ▸ h
/-- The same end, with other numbers. -/
theorem Sim.then {c t f} {p p' : Pos} (h : Sim x m c t f false s' p)
    (e : ∀ E m', p.E = some E → At x E p.pc s' m' → ∃ E', p'.E = some E' ∧ At x E' p'.pc s' m') : Sim x m c t f false s' p' := by
  obtain ⟨n, u, m', a1, a2, a4, E, a5, a6⟩ := h
  exact ⟨n, u, m', a1, a2, a4, e E m' a5 a6⟩
/-- Steps without events of the intermediate code before the rest. -/
theorem Sim.before {n c t b p} {f g : Frag} {ls : List (List Nat)} (h : Steps x.N n m (ls.map .leak) m')
    (hf : ∀ ex k, Turns (f (x.site ex) k) [] (ls.map .leak) (k ())) (h' : Sim x m' c t g b s' p) : Sim x m (n + c) t (f.seq g) b s' p := by
  obtain ⟨n', u', m'', b1, b2, b4, b5⟩ := h'
  exact ⟨n + n', ls.map Ev.leak ++ u', m'', by omega, h.ends b2, fun ex k => ((hf ex fun _ => g (x.site ex) k).trans (b4 ex k) :), b5⟩

end Small
