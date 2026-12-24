import NistP.Edge.Rules
import NistP.Edge.Lists
import NistP.Edge.Ops
import NistP.Edge.Call
/-!
# The rules in the form that the tactic `edge` applies

Each premise is a chain of small marked goals: a side condition (`Need`), a term to be brought to normal form (`Eqn`),
an optional value to be computed (`Opt`), a branch (`If`).
-/
namespace NistP.Edge

def Need (A B : Prop) : Prop := A ∧ B
def Eqn {α : Type} (x : α) (k : α → Prop) : Prop := k x
def If (t : Bool) (A B : Prop) : Prop := if t then A else B
def Put (v : Array Val) (x : Nat) (w : Val) (k : Array Val → Prop) : Prop := x < v.size ∧ k (v.setIfInBounds x w)
def Ptr4 (k : Nat → Nat → Nat → Nat → Array Val → Mem → Prop) : Val → Array Val → Mem → Prop :=
  Ptr' fun p => k p.blk p.lo p.hi p.off
/-- The end of a piece of code that is run by itself. -/
def Done (x : Val) (v : Array Val) (m : Mem) : Val → Array Val → Mem → Prop := fun x' v' m' => x' = x ∧ v' = v ∧ m' = m
def Never : Jump → Array Val → Mem → Prop := fun _ _ _ => False

theorem Need.intro {A B : Prop} (a : A) (b : B) : Need A B := ⟨a, b⟩
theorem Eqn.intro {α : Type} {x y : α} {k : α → Prop} (e : x = y) (h : k y) : Eqn x k := e ▸ h
theorem Opt.intro {α : Type} {o : Option α} {a : α} {k : α → Prop} (e : o = some a) (h : k a) : Opt o k := e ▸ h
theorem If.yes {A B : Prop} (h : A) : If true A B := h
theorem If.no {A B : Prop} (h : B) : If false A B := h
theorem If.pos {p A B : Prop} [Decidable p] (hp : p) (h : A) : If (decide p) A B := by simpa [If, hp] using h
theorem If.neg {p A B : Prop} [Decidable p] (hp : ¬p) (h : B) : If (decide p) A B := by simpa [If, hp] using h
theorem If.both {p A B : Prop} [Decidable p] (h : p → A) (k : ¬p → B) : If (decide p) A B :=
  if hp : p then .pos hp (h hp) else .neg hp (k hp)
theorem Put.intro {v v' : Array Val} {x : Nat} {w : Val} {k : Array Val → Prop} (h : x < v.size)
    (e : v.setIfInBounds x w = v') (hk : k v') : Put v x w k := ⟨h, e ▸ hk⟩
theorem Done.intro {x : Val} {v : Array Val} {m : Mem} : Done x v m x v m := ⟨rfl, rfl, rfl⟩

def onRet (b : Nat) (K : Val → Mem → Prop) : Jump → Array Val → Mem → Prop
  | .ret w, _, m => Eqn (w.outlive b) fun w => Eqn (m.shrink b) fun m => K w m
  | _, _, _ => False
def onEnd (b : Nat) (J : Jump → Array Val → Mem → Prop) : Jump → Array Val → Mem → Prop := fun j v m =>
  Eqn (j.outlive b) fun j => Eqn (v.map (·.outlive b)) fun v => Eqn (m.shrink b) fun m => J j v m
def onTurn (N : Array Val → Mem → Prop) (E : Jump → Array Val → Mem → Prop) : Jump → Array Val → Mem → Prop
  | .cont => N
  | j => E j

def stepTo (size : Int) (t : Ty) (lo hi off k : Nat) : Option Nat :=
  if (lo : Int) ≤ off + size * t.val k ∧ off + size * t.val k ≤ hi then some (off + size * t.val k).toNat else none

variable {P : Program} {X : Outside} {v : Array Val} {m : Mem} {Q : Val → Array Val → Mem → Prop}
  {J : Jump → Array Val → Mem → Prop}

namespace St
theorem glob {g : Nat} (h : Need (g < m.size) (Eqn (m.extent g) fun k => Q (.ptr ⟨g, 0, k, 0⟩) v m)) : Wp P X (.glob g) v m Q J := by
  apply Wp.glob
  have := h.2
  simp only [Eqn, Mem.extent, Array.getElem?_eq_getElem h.1] at this ⊢
  exact this
theorem set {x : Nat} {e : Code} (h : Wp P X e v m (fun w v m => Put v x w fun v => Q w v m) J) : Wp P X (.set x e) v m Q J :=
  Wp.set h
theorem cast {s t : Ty} {a : Code} (h : Wp P X a v m (Nat' fun a' v m => Eqn (t.pat (s.val a')) fun r => Q (.int r) v m) J) :
    Wp P X (.cast s t a) v m Q J := Wp.cast h
theorem step {size : Int} {t : Ty} {p i : Code}
    (h : Wp P X p v m (Ptr4 fun b lo hi off v m => Wp P X i v m (Nat' fun k v m =>
      Opt (stepTo size t lo hi off k) fun o => Q (.ptr ⟨b, lo, hi, o⟩) v m) J) J) : Wp P X (.step size t p i) v m Q J := by
  refine Wp.step (h.mono (fun x v m hx => ?_) fun _ _ _ h => h)
  cases x <;> try exact hx
  refine Wp.mono hx (fun y v m hy => ?_) fun _ _ _ h => h
  cases y <;> try exact hy
  simp only [Nat', stepTo] at hy ⊢
  split at hy
  · rename_i c; exact ⟨c.1, c.2, hy⟩
  · exact hy.elim
theorem narrow {p n : Code}
    (h : Wp P X p v m (Ptr4 fun b lo hi off v m => Wp P X n v m (Nat' fun k v m =>
      Need (lo ≤ off ∧ off + k ≤ hi) (Eqn (off + k) fun e => Q (.ptr ⟨b, off, e, off⟩) v m)) J) J) :
    Wp P X (.narrow p n) v m Q J := by
  refine Wp.narrow (h.mono (fun x v m hx => ?_) fun _ _ _ h => h)
  cases x <;> try exact hx
  refine Wp.mono hx (fun y v m hy => ?_) fun _ _ _ h => h
  cases y <;> try exact hy
  exact ⟨hy.1.1, hy.1.2, hy.2⟩
theorem span {p : Code} (h : Wp P X p v m (Ptr4 fun _ _ hi off v m => Eqn (hi - off) fun r => Q (.int r) v m) J) :
    Wp P X (.span p) v m Q J := Wp.span h
theorem toInt {p : Code}
    (h : Wp P X p v m (Ptr4 fun b _ _ off v m => Opt (m[b]?.bind (·.addr)) fun a => Eqn (a + off) fun r => Q (.int r) v m) J) :
    Wp P X (.toInt p) v m Q J := Wp.toInt h
theorem load {n : Nat} {p : Code}
    (h : Wp P X p v m (Ptr4 fun b lo hi off v m => Need (m.ok ⟨b, lo, hi, off⟩ n n = true)
      (Eqn (m.read ⟨b, lo, hi, off⟩ n) fun c => Opt (decode c) fun w => Q w v m)) J) : Wp P X (.load n p) v m Q J := Wp.load h
theorem store {n : Nat} {p e : Code}
    (h : Wp P X p v m (Ptr4 fun b lo hi off v m => Wp P X e v m (fun w v m => Opt (encode n w) fun l =>
      Need (m.room ⟨b, lo, hi, off⟩ l.length n = true) <| Need (Before (b + 1) l) <|
        Eqn (m.write ⟨b, lo, hi, off⟩ l) fun m => Q w v m) J) J) : Wp P X (.store n p e) v m Q J := Wp.store h
theorem probe {n : Nat} {p : Code}
    (h : Wp P X p v m (Ptr4 fun b lo hi off v m => Need (m.ok ⟨b, lo, hi, off⟩ n n = true) (Q .unset v m)) J) :
    Wp P X (.probe n p) v m Q J := Wp.probe h
theorem copy {over : Bool} {d s n : Code}
    (h : Wp P X d v m (Ptr4 fun b lo hi off v m => Wp P X s v m (Ptr4 fun b' lo' hi' off' v m => Wp P X n v m (Nat' fun k v m =>
      Need ((over || Ptr.apart ⟨b, lo, hi, off⟩ k ⟨b', lo', hi', off'⟩ k) = true) <| Need (m.ok ⟨b', lo', hi', off'⟩ k 1 = true) <|
      Need (m.room ⟨b, lo, hi, off⟩ k 1 = true) <| Eqn (m.read ⟨b', lo', hi', off'⟩ k) fun c => Need (Before (b + 1) c) <|
      Eqn (m.write ⟨b, lo, hi, off⟩ c) fun m => Q (.ptr ⟨b, lo, hi, off⟩) v m) J) J) J) :
    Wp P X (.copy over d s n) v m Q J := Wp.copy h
theorem fill {d e n : Code}
    (h : Wp P X d v m (Ptr4 fun b lo hi off v m => Wp P X e v m (Nat' fun x v m => Wp P X n v m (Nat' fun k v m =>
      Need (m.room ⟨b, lo, hi, off⟩ k 1 = true) <| Eqn (UInt8.ofNat x) fun y =>
      Eqn (m.write ⟨b, lo, hi, off⟩ (bytes (.replicate k y))) fun m => Q (.ptr ⟨b, lo, hi, off⟩) v m) J) J) J) :
    Wp P X (.fill d e n) v m Q J := by
  simp only [bytes_replicate] at h; exact Wp.fill h
theorem apart {p n q k : Code}
    (h : Wp P X p v m (Ptr4 fun b lo hi off v m => Wp P X n v m (Nat' fun n' v m => Wp P X q v m (Ptr4 fun b' lo' hi' off' v m =>
      Wp P X k v m (Nat' fun k' v m => Need (Ptr.apart ⟨b, lo, hi, off⟩ n' ⟨b', lo', hi', off'⟩ k' = true) (Q .unset v m)) J) J) J) J) :
    Wp P X (.apart p n q k) v m Q J := Wp.apart h
theorem alloca {n : Code}
    (h : Wp P X n v m (Nat' fun k v m => Eqn m.size fun b =>
      Q (.ptr ⟨b, 0, k, 0⟩) v (m.push ⟨(List.replicate k .unset).toArray, true, 16, none⟩)) J) : Wp P X (.alloca n) v m Q J := by
  simp only [List.toArray_replicate] at h; exact Wp.alloca h
theorem scope {x : Nat} {n : Code} {al : Nat} {body : Code}
    (h : Wp P X n v m (Nat' fun k v m => Eqn m.size fun b => Put v x (.ptr ⟨b, 0, k, 0⟩) fun v =>
      Wp P X body v (m.push ⟨(List.replicate k .unset).toArray, true, al, none⟩)
        (fun w v m => Eqn (w.outlive b) fun w => Eqn (v.map (·.outlive b)) fun v => Eqn (m.shrink b) fun m => Q w v m)
        (onEnd b J)) J) : Wp P X (.scope x n al body) v m Q J := by
  simp only [List.toArray_replicate] at h; exact Wp.scope h
theorem ite {c a b : Code}
    (h : Wp P X c v m (fun w v m => Opt w.truth fun t => If t (Wp P X a v m Q J) (Wp P X b v m Q J)) J) :
    Wp P X (.ite c a b) v m Q J := Wp.ite h
theorem arg {a r : Code} {Q : List Val → Array Val → Mem → Prop}
    (h : Wp P X a v m (fun w v m => Need (w ≠ .unset) (Wps P X r v m (fun xs v m => Q (w :: xs) v m) J)) J) :
    Wps P X (.arg a r) v m Q J := Wp.arg h

theorem enter {f : String} {args : List Val} {F : Func} {K : Val → Mem → Prop} {vars : Array Val} {c : Code}
    (hf : P.funcs.lookup f = some F) (hn : args.length = F.params) (hv : F.params ≤ F.vars)
    (e : args.toArray ++ Array.replicate (F.vars - F.params) .unset = vars) (ec : F.body = c)
    (h : Eqn m.size fun b => Wp P X c vars m (fun _ _ m => Eqn (m.shrink b) fun m => K .unset m) (onRet b K)) :
    Call P X f args m K := by
  subst e ec
  exact Call.enter hf hn hv (Wp.mono h (fun _ _ _ h => h) fun j _ _ h => by cases j <;> exact h)

theorem ran {f : String} {args : List Val} {K : Val → Mem → Prop} {r : Val} {m' : Mem} (h : Ran P X f args m r m')
    (k : Eqn m' fun m' => K r m') : Call P X f args m K := ⟨r, m', h, k⟩
theorem ran_of {f : String} {args : List Val} {r : Val} {m' : Mem} (h : Call P X f args m fun r' m'' => r' = r ∧ m'' = m') :
    Ran P X f args m r m' := by obtain ⟨_, _, h, rfl, rfl⟩ := h; exact h

theorem merge {p : Prop} [Decidable p] {a b : Code} {x x1 x2 : Val} {v' v1 v2 : Array Val}
    (h1 : p → Wp P X a v m (Done x1 v1 m) Never) (h2 : ¬p → Wp P X b v m (Done x2 v2 m) Never)
    (e1 : p → x = x1 ∧ v' = v1) (e2 : ¬p → x = x2 ∧ v' = v2) (h : Q x v' m) :
    If (decide p) (Wp P X a v m Q J) (Wp P X b v m Q J) :=
  .both (fun hp => (h1 hp).mono (fun _ _ _ ⟨a, b, c⟩ => by rw [a, b, c, ← (e1 hp).1, ← (e1 hp).2]; exact h) fun _ _ _ => False.elim)
    (fun hp => (h2 hp).mono (fun _ _ _ ⟨a, b, c⟩ => by rw [a, b, c, ← (e2 hp).1, ← (e2 hp).2]; exact h) fun _ _ _ => False.elim)

/-- What follows a piece of code is proved from `R`. -/
theorem join {c : Code} (R : Val → Array Val → Mem → Prop) (h : Wp P X c v m R J) (k : ∀ x v m, R x v m → Q x v m) :
    Wp P X c v m Q J := h.mono k fun _ _ _ h => h
end St

/-- The state is that of some `a` with `R a` and a measure below `k`; `j` gives the variables that don't matter. -/
def Again {α : Type} (R : α → Prop) (μ : α → Nat) (V : α → (Nat → Val) → Array Val) (M : α → Mem) (k : Nat)
    (v : Array Val) (m : Mem) : Prop := ∃ a j, μ a < k ∧ R a ∧ v = V a j ∧ m = M a

theorem Again.intro {α : Type} {R : α → Prop} {μ : α → Nat} {V : α → (Nat → Val) → Array Val} {M : α → Mem} {k : Nat}
    (a : α) (j : Nat → Val) (h1 : μ a < k) (h2 : R a) (h3 : v = V a j) (h4 : m = M a) : Again R μ V M k v m :=
  ⟨a, j, h1, h2, h3, h4⟩

theorem St.loop {α : Type} {body next : Code} (R : α → Prop) (μ : α → Nat) (V : α → (Nat → Val) → Array Val) (M : α → Mem)
    (k : Nat) (h0 : Again R μ V M k v m)
    (step : ∀ a j, R a → Wp P X body (V a j) (M a)
      (fun _ v m => Wp P X next v m (fun _ => Again R μ V M (μ a)) (Jump.leave Q J))
      (onTurn (fun v m => Wp P X next v m (fun _ => Again R μ V M (μ a)) (Jump.leave Q J)) (Jump.leave Q J))) :
    Wp P X (.loop body next) v m Q J := by
  obtain ⟨a, j, _, h2, h3, h4⟩ := h0
  refine Wp.loop (fun a v m => ∃ j, R a ∧ v = V a j ∧ m = M a) μ ⟨j, h2, h3, h4⟩ ?_
  rintro a v m ⟨j, h, rfl, rfl⟩
  have again : ∀ v m, Wp P X next v m (fun _ => Again R μ V M (μ a)) (Jump.leave Q J) →
      Wp P X next v m (fun _ v m => ∃ a', μ a' < μ a ∧ ∃ j, R a' ∧ v = V a' j ∧ m = M a') (Jump.leave Q J) :=
    fun v m h => h.mono (fun _ _ _ ⟨a', j, b, c⟩ => ⟨a', b, j, c⟩) fun _ _ _ h => h
  refine (step a j h).mono (fun _ => again) fun j v m h => ?_
  cases j
  · exact h
  · exact again _ _ h
  · exact h

/-- Both ways of a branch end in a state of the form that `V` and `M` give. -/
theorem St.meet {α : Type} {t : Bool} {a b : Code} (R : α → Prop) (V : α → (Nat → Val) → Array Val) (M : α → Mem)
    (h : If t (Wp P X a v m (fun _ => Again R (fun _ => 0) V M 1) J) (Wp P X b v m (fun _ => Again R (fun _ => 0) V M 1) J))
    (k : ∀ x j, R x → ∀ w, Q w (V x j) (M x)) : If t (Wp P X a v m Q J) (Wp P X b v m Q J) := by
  cases t <;> exact Wp.mono h (fun _ _ _ ⟨x, j, _, r, e, e'⟩ => e ▸ e' ▸ k x j r _) fun _ _ _ h => h

/-! ## Numbers -/

def Pow (t : Ty) (N : Nat) : Prop := 2 ^ t.bits = N
def Bits (t : Ty) (w : Nat) : Prop := t.bits = w
def Up (size : Int) (s : Nat) : Prop := size = s
def Down (size : Int) (s : Nat) : Prop := size = -(s : Int)

namespace Ar
variable {t s : Ty} {a b N w : Nat}
theorem add_lt (hs : t.signed = false) (hN : Pow t N) (h : a + b < N) : Op.eval .add t a b = some (a + b) := Op.add_lt hs (hN ▸ h)
theorem add_wrap (hs : t.signed = false) (hw : t.wraps = true) (hN : Pow t N) : Op.eval .add t a b = some ((a + b) % N) :=
  hN ▸ Op.add_wrap hs hw
theorem add_small (hN : Pow t N) (h : 2 * (a + b) < N) : Op.eval .add t a b = some (a + b) := by
  unfold Pow at hN; exact Op.add_small (by omega) (by omega) (by omega)
theorem sub_le (hs : t.signed = false) (hN : Pow t N) (h : b ≤ a ∧ a < N) : Op.eval .sub t a b = some (a - b) :=
  Op.sub_le hs h.1 (hN ▸ h.2)
theorem sub_wrap (hs : t.signed = false) (hw : t.wraps = true) (hN : Pow t N) (h : b < N) :
    Op.eval .sub t a b = some ((a + (N - b)) % N) := hN ▸ Op.sub_wrap hs hw (hN ▸ h)
theorem sub_small (hN : Pow t N) (h : b ≤ a ∧ 2 * a < N) : Op.eval .sub t a b = some (a - b) := by
  unfold Pow at hN; exact Op.sub_small (by omega) (by omega) h.1
theorem sub_below (hs : t.signed = true) (hN : Pow t N) (h : a < b ∧ 2 * b < N) : Op.eval .sub t a b = some (N - (b - a)) := by
  unfold Pow at hN
  have e : t.pat ((a : Int) - b) = N - (b - a) := by
    unfold Ty.pat
    rw [Ty.two_pow, hN, ← Int.add_emod_right, show (a : Int) - b + N = (N - (b - a) : Nat) by omega, ← Int.natCast_emod,
      Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  simp only [Op.eval, Ty.val_small (show 2 * a < 2 ^ t.bits by omega), Ty.val_small (show 2 * b < 2 ^ t.bits by omega), Ty.fit, e]
  rw [if_pos]
  right
  simp only [Ty.val, hs, Ty.two_pow, hN]
  rw [if_pos ⟨trivial, by omega⟩]; omega
theorem sub_neg (hs : t.signed = true) (hN : Pow t N) (h : a < N ∧ 2 * b < N ∧ b ≤ a ∧ N ≤ 2 * (a - b)) :
    Op.eval .sub t a b = some (a - b) := by
  unfold Pow at hN
  have va : t.val a = a - (N : Int) := by simp only [Ty.val, hs, Ty.two_pow, hN]; rw [if_pos ⟨trivial, by omega⟩]
  have e : t.pat ((a : Int) - N - b) = a - b := by
    unfold Ty.pat
    rw [Ty.two_pow, hN, ← Int.add_emod_right, show (a : Int) - N - b + N = (a - b : Nat) by omega, ← Int.natCast_emod,
      Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  simp only [Op.eval, va, Ty.val_small (show 2 * b < 2 ^ t.bits by omega), Ty.fit, e]
  rw [if_pos]
  right
  simp only [Ty.val, hs, Ty.two_pow, hN]
  rw [if_pos ⟨trivial, by omega⟩]; omega
theorem mul_lt (hs : t.signed = false) (hN : Pow t N) (h : a * b < N) : Op.eval .mul t a b = some (a * b) := Op.mul_lt hs (hN ▸ h)
theorem mul_wrap (hs : t.signed = false) (hw : t.wraps = true) (hN : Pow t N) : Op.eval .mul t a b = some (a * b % N) :=
  hN ▸ Op.mul_wrap hs hw
theorem mul_small (hN : Pow t N) (h : 2 * a < N ∧ 2 * b < N ∧ 2 * (a * b) < N) : Op.eval .mul t a b = some (a * b) :=
  Op.mul_small (hN ▸ h.1) (hN ▸ h.2.1) (hN ▸ h.2.2)
theorem div_u (hs : t.signed = false) (hN : Pow t N) (h : b ≠ 0 ∧ a < N) : Op.eval .div t a b = some (a / b) :=
  Op.div_unsigned hs h.1 (hN ▸ h.2)
theorem mod_u (hs : t.signed = false) (hN : Pow t N) (h : b ≠ 0 ∧ a < N) : Op.eval .mod t a b = some (a % b) :=
  Op.mod_unsigned hs h.1 (hN ▸ h.2)
theorem div_small (hN : Pow t N) (h : b ≠ 0 ∧ 2 * a < N ∧ 2 * b < N) : Op.eval .div t a b = some (a / b) := by
  have := Nat.div_le_self a b
  unfold Pow at hN
  simp only [Op.eval, h.1, ite_false, Ty.val_small (hN ▸ h.2.1), Ty.val_small (hN ▸ h.2.2),
    Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg a), ← Int.natCast_ediv, Ty.fit_small (show 2 * (a / b) < 2 ^ t.bits by omega)]
theorem mod_small (hN : Pow t N) (h : b ≠ 0 ∧ 2 * a < N ∧ 2 * b < N) : Op.eval .mod t a b = some (a % b) := by
  have := Nat.div_le_self a b
  have := Nat.mod_le a b
  unfold Pow at hN
  simp only [Op.eval, h.1, ite_false, Ty.val_small (hN ▸ h.2.1), Ty.val_small (hN ▸ h.2.2),
    Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg a), ← Int.natCast_ediv, Ty.fit_small (show 2 * (a / b) < 2 ^ t.bits by omega),
    Option.map_some, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg a), ← Int.natCast_emod, Ty.pat_nat]
  rw [Nat.mod_eq_of_lt (show a % b < 2 ^ t.bits by omega)]
theorem shl_lt (hs : t.signed = false) (hw : Bits t w) (hN : Pow t N) (h : b < w ∧ a <<< b < N) :
    Op.eval .shl t a b = some (a <<< b) := Op.shl_lt hs (hw ▸ h.1) (hN ▸ h.2)
theorem shl_wrap (hs : t.signed = false) (hv : t.wraps = true) (hw : Bits t w) (hN : Pow t N) (h : b < w) :
    Op.eval .shl t a b = some (a <<< b % N) := hN ▸ Op.shl_wrap hs hv (hw ▸ h)
theorem shl_small (hw : Bits t w) (hN : Pow t N) (h : b < w ∧ 2 * a < N ∧ 2 * (a <<< b) < N) :
    Op.eval .shl t a b = some (a <<< b) := by
  unfold Pow at hN; unfold Bits at hw
  simp only [Op.eval, hw, h.1, Ty.val_small (hN ▸ h.2.1), Int.natCast_nonneg, or_true, and_self, ite_true]
  rw [show (a : Int) * 2 ^ b = ((a <<< b : Nat) : Int) by simp [Nat.shiftLeft_eq], Ty.fit_small (hN ▸ h.2.2)]
theorem shr_u (hs : t.signed = false) (hw : Bits t w) (hN : Pow t N) (h : b < w ∧ a < N) : Op.eval .shr t a b = some (a >>> b) :=
  Op.shr_unsigned hs (hw ▸ h.1) (hN ▸ h.2)
theorem shr_small (hw : Bits t w) (hN : Pow t N) (h : b < w ∧ 2 * a < N) : Op.eval .shr t a b = some (a >>> b) := by
  unfold Pow at hN; unfold Bits at hw; subst hw
  have := Nat.shiftRight_le a b
  simp only [Op.eval, h.1, ite_true, Ty.val_small (hN ▸ h.2), ← Int.natCast_shiftRight, Ty.pat_nat]
  rw [Nat.mod_eq_of_lt (by omega)]
theorem lt_small (hN : Pow t N) (h : 2 * a < N ∧ 2 * b < N) : Op.eval .lt t a b = some (decide (a < b)).toNat :=
  Op.lt_small (hN ▸ h.1) (hN ▸ h.2)
theorem le_small (hN : Pow t N) (h : 2 * a < N ∧ 2 * b < N) : Op.eval .le t a b = some (decide (a ≤ b)).toNat :=
  Op.le_small (hN ▸ h.1) (hN ▸ h.2)
theorem gt_small (hN : Pow t N) (h : 2 * a < N ∧ 2 * b < N) : Op.eval .gt t a b = some (decide (a > b)).toNat :=
  Op.gt_small (hN ▸ h.1) (hN ▸ h.2)
theorem ge_small (hN : Pow t N) (h : 2 * a < N ∧ 2 * b < N) : Op.eval .ge t a b = some (decide (a ≥ b)).toNat :=
  Op.ge_small (hN ▸ h.1) (hN ▸ h.2)
theorem eq : Op.eval .eq t a b = some (decide (a = b)).toNat := by rw [Op.eq']; by_cases h : a = b <;> simp [h]
theorem ne : Op.eval .ne t a b = some (decide (a ≠ b)).toNat := by rw [Op.ne']; by_cases h : a = b <;> simp [h]

theorem cast_u_lt (hs : s.signed = false) (hN : Pow t N) (h : a < N) : t.pat (s.val a) = a := by
  rw [cast_unsigned hs, hN, Nat.mod_eq_of_lt h]
theorem cast_u (hs : s.signed = false) (hN : Pow t N) : t.pat (s.val a) = a % N := by rw [cast_unsigned hs, hN]
theorem cast_s_lt {K : Nat} (hK : Pow s K) (hN : Pow t N) (h : 2 * a < K ∧ a < N) : t.pat (s.val a) = a := by
  rw [cast_small (hK ▸ h.1), hN, Nat.mod_eq_of_lt h.2]
theorem cast_s {K : Nat} (hK : Pow s K) (hN : Pow t N) (h : 2 * a < K) : t.pat (s.val a) = a % N := by
  rw [cast_small (hK ▸ h), hN]
/-- To a type that is no wider. -/
theorem cast_down {K : Nat} (hK : Pow s K) (hN : Pow t N) (h : K % N = 0) : t.pat (s.val a) = a % N := by
  unfold Pow at hK hN
  unfold Ty.val
  split
  · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
    rw [← hN, ← Ty.pat_nat]; unfold Ty.pat
    rw [Ty.two_pow s.bits, hK, hc, Ty.two_pow, hN, Int.natCast_mul, Int.sub_mul_emod_self_left]
  · rw [Ty.pat_nat, hN]

variable {size : Int} {lo hi off k z : Nat}
theorem step_up (h1 : Up size z) (hs : t.signed = false) (h : lo ≤ off + z * k ∧ off + z * k ≤ hi) :
    stepTo size t lo hi off k = some (off + z * k) := by
  unfold Up at h1
  simp only [stepTo, h1, Ty.val_unsigned hs, ← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]; rw [if_pos (by omega)]
theorem step_up_small (h1 : Up size z) (hN : Pow t N) (h : 2 * k < N ∧ lo ≤ off + z * k ∧ off + z * k ≤ hi) :
    stepTo size t lo hi off k = some (off + z * k) := by
  unfold Up at h1
  simp only [stepTo, h1, Ty.val_small (hN ▸ h.1), ← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]; rw [if_pos (by omega)]
theorem step_down (h1 : Down size z) (hN : Pow t N) (h : 2 * k < N ∧ lo + z * k ≤ off ∧ off ≤ hi + z * k) :
    stepTo size t lo hi off k = some (off - z * k) := by
  unfold Down at h1
  simp only [stepTo, h1, Ty.val_small (hN ▸ h.1), Int.neg_mul, ← Int.natCast_mul]; rw [if_pos (by omega)]; congr 1; omega
theorem step_back (h1 : Up size z) (hs : t.signed = true) (hN : Pow t N)
    (h : N ≤ 2 * k ∧ k ≤ N ∧ lo + z * (N - k) ≤ off ∧ off ≤ hi + z * (N - k)) :
    stepTo size t lo hi off k = some (off - z * (N - k)) := by
  unfold Up at h1; unfold Pow at hN
  have e : t.val k = -((N - k : Nat) : Int) := by
    simp only [Ty.val, hs, Ty.two_pow, hN]; rw [if_pos ⟨trivial, h.1⟩]; omega
  simp only [stepTo, h1, e, Int.mul_neg, ← Int.natCast_mul]; rw [if_pos (by omega)]; congr 1; omega

theorem truth_decide (p : Prop) [Decidable p] : (Val.int (decide p).toNat).truth = some (decide p) := by
  by_cases h : p <;> simp [Val.truth, h]
theorem truth_int (n : Nat) : (Val.int n).truth = some (decide (n ≠ 0)) := by by_cases h : n = 0 <;> simp [Val.truth, h]
theorem toNat_ne (p : Prop) [Decidable p] : ((decide p).toNat ≠ 0) = p := by by_cases h : p <;> simp [h]
theorem toNat_eq (p : Prop) [Decidable p] : ((decide p).toNat = 0) = ¬p := by by_cases h : p <;> simp [h]
theorem ite_and (p q : Prop) [Decidable p] [Decidable q] : (if p then (decide q).toNat else 0) = (decide (p ∧ q)).toNat := by
  by_cases h : p <;> simp [h]
theorem ite_or (p q : Prop) [Decidable p] [Decidable q] : (if p then 1 else (decide q).toNat) = (decide (p ∨ q)).toNat := by
  by_cases h : p <;> simp [h]
theorem ite_one (p : Prop) [Decidable p] : (if p then 1 else 0) = (decide p).toNat := by by_cases h : p <;> simp [h]
theorem ite_not (p : Prop) [Decidable p] : (if p then 0 else 1) = (decide (¬p)).toNat := by by_cases h : p <;> simp [h]

theorem ite_cases (p : Prop) [Decidable p] (a b : Nat) : p ∧ ite p a b = a ∨ ¬p ∧ ite p a b = b := by by_cases h : p <;> simp [h]

/-! Bounds by powers of two -/
def Lt2 (a k : Nat) : Prop := a < 2 ^ k
theorem Lt2.mono {j : Nat} (h : Lt2 a j) (hk : j ≤ k) : Lt2 a k := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk)
theorem Lt2.or (h : Lt2 a k) (h' : Lt2 b k) : Lt2 (a ||| b) k := Nat.or_lt_two_pow h h'
theorem Lt2.xor (h : Lt2 a k) (h' : Lt2 b k) : Lt2 (a ^^^ b) k := Nat.xor_lt_two_pow h h'
theorem Lt2.and_left (b : Nat) (h : Lt2 a k) : Lt2 (a &&& b) k := Nat.lt_of_le_of_lt Nat.and_le_left h
theorem Lt2.and_right (a : Nat) (h : Lt2 b k) : Lt2 (a &&& b) k := Nat.lt_of_le_of_lt Nat.and_le_right h
theorem Lt2.shr (b : Nat) (h : Lt2 a k) : Lt2 (a >>> b) k := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h
theorem Lt2.shr_lit (b : Nat) (h : Lt2 a (k + b)) : Lt2 (a >>> b) k := by
  unfold Lt2 at *; rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact h
theorem Lt2.shl {j : Nat} (h : Lt2 a k) (hb : b ≤ j) : Lt2 (a <<< b) (k + j) := by
  unfold Lt2 at *; rw [Nat.shiftLeft_eq, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hb) (Nat.two_pow_pos _)
theorem Lt2.mul {j : Nat} (h : Lt2 a k) (h' : Lt2 b j) : Lt2 (a * b) (k + j) := by
  unfold Lt2 at *; rw [Nat.pow_add]; exact Nat.mul_lt_mul'' h h'
theorem Lt2.add (h : Lt2 a k) (h' : Lt2 b k) : Lt2 (a + b) (k + 1) := by unfold Lt2 at *; rw [Nat.pow_succ]; omega
theorem Lt2.mod (a : Nat) (h : 0 < b) (h' : b ≤ 2 ^ k) : Lt2 (a % b) k := Nat.lt_of_lt_of_le (Nat.mod_lt _ h) h'
theorem Lt2.sub (b : Nat) (h : Lt2 a k) : Lt2 (a - b) k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) h
theorem Lt2.div (b : Nat) (h : Lt2 a k) : Lt2 (a / b) k := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
theorem Lt2.ite (p : Prop) [Decidable p] (h : Lt2 a k) (h' : Lt2 b k) : Lt2 (if p then a else b) k := by split <;> assumption
theorem Lt2.u8 (x : UInt8) : Lt2 x.toNat 8 := x.toNat_lt
theorem Lt2.u32 (x : UInt32) : Lt2 x.toNat 32 := x.toNat_lt
theorem Lt2.u64 (x : UInt64) : Lt2 x.toNat 64 := x.toNat_lt
theorem Lt2.bool (x : Bool) : Lt2 x.toNat 1 := by cases x <;> simp [Lt2]
theorem Lt2.unle {l : Bytes} (h : l.length ≤ k) : Lt2 (unle l) (8 * k) := by
  unfold Lt2; rw [Nat.pow_mul]; exact Nat.lt_of_lt_of_le (unle_lt l) (Nat.pow_le_pow_right (by decide) h)
end Ar

end NistP.Edge
