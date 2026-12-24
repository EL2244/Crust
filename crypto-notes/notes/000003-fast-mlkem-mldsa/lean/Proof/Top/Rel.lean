import Proof.Top.Exec
import Proof.Top.Serves
import Proof.Port.Touching
import NistP.Edge.Rules
import NistP.Edge.Memory
/-! # The relation between symbolic and concrete states -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

/-- The context of a call: the number of objects at its start, the pointer arguments, the strings of variable length. -/
structure Ctx where
  size : Nat
  ptr : Nat → Ptr
  far : Nat → Option (Ptr × Nat)
  /-- Size of the buffer of an argument, and whether it is written. -/
  shape : Nat → Nat × Bool

namespace Ctx
variable (Γ : Ctx) (σ : List Bytes)

def blk : Ref → Nat
  | .arg j => (Γ.ptr j).blk
  | .glob g => g
  | .loc i => Γ.size + i
def off : Ref → Nat
  | .arg j => (Γ.ptr j).off
  | _ => 0

def place (p : Place) : Ptr :=
  match p.r, p.whole with
  | .arg j, true => ⟨(Γ.ptr j).blk, (Γ.ptr j).lo, (Γ.ptr j).hi, (Γ.ptr j).off + p.off + shift σ p.ix⟩
  | r, _ => ⟨Γ.blk r, Γ.off r + p.lo, Γ.off r + p.hi, Γ.off r + p.off + shift σ p.ix⟩

def link : Link → Val
  | .near p => .ptr (Γ.place σ p)
  | .far a => .ptr ((Γ.far a).map (·.1) |>.getD ⟨0, 0, 0, 0⟩)

def Out (nArg b o : Nat) : Prop :=
  ∃ j, j < nArg ∧ (Γ.shape j).2 = true ∧ b = (Γ.ptr j).blk ∧ (Γ.ptr j).off ≤ o ∧ o < (Γ.ptr j).off + (Γ.shape j).1
end Ctx

/-- The strings that the place names exist, its index is within its bound, and the caller's objects are older than the call. -/
def Place.Known (Γ : Ctx) (σ : List Bytes) (p : Place) : Prop :=
  (∀ x, p.ix = some x → x.s.a < σ.length ∧ x.s.nat σ ≤ x.most) ∧ ((∃ i, p.r = .loc i) ∨ Γ.blk p.r < Γ.size)

def Piece.Is (Γ : Ctx) (σ : List Bytes) (i : Nat) (c : Cell) : Piece → Prop
  | p@(.const ..) => c = .byte ⟨(p.byte σ i).getD 0⟩
  | p@(.seg s) => s.a < σ.length ∧ c = .byte ⟨(p.byte σ i).getD 0⟩
  | .junk _ => plainCell c
  | .any _ => True
  | .link v lo _ => (∀ p, v = .near p → p.Known Γ σ) ∧ (∀ a, v = .far a → (Γ.far a).isSome) ∧ ((encode 8 (Γ.link σ v)).getD [])[lo + i]? = some c

/-- Cell `i` of the string may be `c`. -/
def Str.Is (Γ : Ctx) (σ : List Bytes) : Str → Nat → Cell → Prop
  | [], _, _ => True
  | p :: r, i, c => if i < p.len then p.Is Γ σ i c else Str.Is Γ σ r (i - p.len) c

/-- The strings that `l` names exist. -/
def Str.Has (Γ : Ctx) (σ : List Bytes) (l : Str) : Prop := ∀ i, i < l.len → l.Is Γ σ i (.byte ⟨(l.byte σ i).getD 0⟩)

def V.Is (Γ : Ctx) (σ : List Bytes) : V → Val → Prop
  | .k n, x => x = .int n
  | .sym l, x => x = .int (l.nat σ) ∧ l.all Piece.data = true ∧ l.len ≤ 8 ∧ l.Has Γ σ
  | .ptr p, x => x = .ptr (Γ.place σ p) ∧ p.Known Γ σ
  | .far a, x => x = Γ.link σ (.far a) ∧ (Γ.far a).isSome
  | .fn f, x => x = .fn f
  | .void, x => x = .unset
  | .top, _ => True

/-- The object is in memory. -/
structure Lies (Γ : Ctx) (σ : List Bytes) (m : Mem) (r : Ref) (o : Obj) : Prop where
  len : o.l.len = o.size
  blk : Γ.blk r < m.size
  room : Γ.off r + o.size ≤ m.extent (Γ.blk r)
  align : 0 < o.align ∧ m.aligned (Γ.blk r) (Γ.off r) o.align = true
  out : o.out = true → m.opened (Γ.blk r) = true
  cells : ∀ i, i < o.size → o.l.Is Γ σ i (m.cell (Γ.blk r) (Γ.off r + i))

structure Ctx.Ok (Γ : Ctx) (E : Env) (P : Program) (m0 : Mem) : Prop where
  size : m0.size = Γ.size
  loaded : P.Loaded m0
  bounds : ∀ j, j < E.nArg → 0 < (Γ.shape j).1 → (Γ.ptr j).blk < Γ.size ∧ (Γ.ptr j).lo ≤ (Γ.ptr j).off ∧
    (Γ.ptr j).off + (Γ.shape j).1 ≤ (Γ.ptr j).hi ∧ (Γ.ptr j).hi ≤ m0.extent (Γ.ptr j).blk ∧
    ((Γ.shape j).2 = true → m0.opened (Γ.ptr j).blk = true)
  apart : ∀ i j, i < E.nArg → j < E.nArg → i ≠ j → (Γ.shape i).2 = true → 0 < (Γ.shape j).1 →
    (Γ.ptr i).apart (Γ.shape i).1 (Γ.ptr j) (Γ.shape j).1 = true
  far : ∀ a p n, Γ.far a = some (p, n) → m0.ok p n 1 = true ∧ ∀ j, j < E.nArg → (Γ.shape j).2 = true →
    (Γ.ptr j).apart (Γ.shape j).1 p n = true

/-- `m0` is the memory at the start of the call. -/
structure Rel (E : Env) (P : Program) (Γ : Ctx) (m0 : Mem) (σ : List Bytes) (s : S) (v : Array Val) (m : Mem) : Prop where
  ok : Γ.Ok E P m0
  next : s.next = σ.length
  vars : v.size = s.vars.length ∧ ∀ (x : Nat) (a : V), s.vars[x]? = some a → a.Is Γ σ (v.getD x .unset)
  size : E.nArg ≤ s.top ∧ m.size = Γ.size + (s.top - E.nArg)
  /-- An argument that is not a buffer has an object of size 0, of which nothing is claimed. -/
  args : ∀ j, j < E.nArg → ∃ o, s.objs.get j = some o ∧ (o.size, o.out) = Γ.shape j ∧ o.l.len = o.size ∧ (0 < o.size → Lies Γ σ m (.arg j) o)
  locs : ∀ i, E.nArg + i < s.top → ∃ o, s.objs.get (E.nArg + i) = some o ∧ o.out = true ∧ Lies Γ σ m (.loc i) o
  far : ∀ a p n, Γ.far a = some (p, n) → ∃ b, σ[a]? = some b ∧ m0.read p n = cells b
  frame : ∀ b, b < Γ.size → form m b = form m0 b ∧
    ∀ o, m.cell b o = m0.cell b o ∨ Γ.Out E.nArg b o ∧ plainCell (m.cell b o)
  clean : ∀ j, j < E.nArg → j ∉ s.dirty → ∀ i, i < (Γ.shape j).1 →
    m.cell (Γ.ptr j).blk ((Γ.ptr j).off + i) = m0.cell (Γ.ptr j).blk ((Γ.ptr j).off + i)

def Timed (P : Program) (X : Outside) (Λ : Leak) (f : String) (μ : Meaning) (g : Sig) : Prop :=
  Steady P X Λ f { μ with sig := g } ∨ μ.sig.params.all (!isFree ·) ∧ Port.Touching P X Λ f { μ with sig := g }

/-- `q`: constant time is claimed as well. -/
structure Env.Ok (E : Env) (P : Program) (X : Outside) (Λ : Leak) (M : List Nat → Meaning) (q : Prop) : Prop where
  globs : ∀ g o, E.globs.get g = some o → (globsOf P.data 0).get g = some o
  sig : ∀ f l tag, E.pick f l = some tag → (M tag).sig.params = (E.sig tag).params ∧ (M tag).sig.status = (E.sig tag).status
  called : ∀ f l tag, E.pick f l = some tag →
    if E.strict tag then (∀ i, ¬(M tag).fails i) ∧ ∀ g, Like (M tag).sig g → Serves P X Λ f { M tag with sig := g } ∧ (q → Timed P X Λ f (M tag) g)
    else P.funcs.lookup f = none ∧ Obeys X f (M tag) ∧ (M tag).sig.params.all (!isFree ·) ∧ (q → Shows Λ f (M tag))

def Timely {ι : Type} (P : Program) (X : ι → Outside) (Λ : ι → Leak) (f : String) (μ : ι → Meaning) (g : Sig) : Prop :=
  Steadily P X Λ f (fun w => { μ w with sig := g }) ∨
    (∀ w, (μ w).sig.params.all (!isFree ·)) ∧ Port.Touchingly P X Λ f fun w => { μ w with sig := g }

/-- The same for a family of worlds; a function of the program has one trace function for all of them. -/
structure Env.All {ι : Type} (E : Env) (P : Program) (X : ι → Outside) (Λ : ι → Leak) (M : ι → List Nat → Meaning) (q : Prop) : Prop where
  globs : ∀ g o, E.globs.get g = some o → (globsOf P.data 0).get g = some o
  sig : ∀ w f l tag, E.pick f l = some tag → (M w tag).sig.params = (E.sig tag).params ∧ (M w tag).sig.status = (E.sig tag).status
  called : ∀ f l tag, E.pick f l = some tag →
    if E.strict tag then (∀ w i, ¬(M w tag).fails i) ∧ ∀ g, Like (E.sig tag) g → (∀ w, Like (M w tag).sig g) →
      (∀ w, Serves P (X w) (Λ w) f { M w tag with sig := g }) ∧ (q → Timely P X Λ f (M · tag) g)
    else P.funcs.lookup f = none ∧ ∀ w, Obeys (X w) f (M w tag) ∧ (M w tag).sig.params.all (!isFree ·) ∧ (q → Shows (Λ w) f (M w tag))

theorem Env.Ok.all {E : Env} {P X Λ M q} (h : E.Ok P X Λ M q) : E.All P (fun _ : Unit => X) (fun _ => Λ) (fun _ => M) q where
  globs := h.globs
  sig _ := h.sig
  called f l tag e := by
    have := h.called f l tag e
    split <;> rename_i c <;> simp only [c, ite_true, Bool.false_eq_true, ite_false] at this
    · refine ⟨fun _ => this.1, fun g _ k => ⟨fun _ => (this.2 g (k ())).1, fun q => ?_⟩⟩
      rcases (this.2 g (k ())).2 q with ⟨s, t⟩ | ⟨n, s, t⟩
      · exact .inl ⟨s, fun _ => t⟩
      · exact .inr ⟨fun _ => n, s, fun _ => t⟩
    · exact ⟨this.1, fun _ => this.2⟩

def Vals (Γ : Ctx) (σ : List Bytes) (l : List V) (x : List Val) : Prop :=
  l.length = x.length ∧ ∀ e ∈ l.zip x, e.1.Is Γ σ e.2

def Out.Is (Γ : Ctx) (σ : List Bytes) : Out → End → Prop
  | .ok a, e => ∃ x, e = .ok [x] ∧ a.Is Γ σ x
  | .ret a, e => ∃ x, e = .error (.ret x) ∧ a.Is Γ σ x
  | .brk, e => e = .error .brk
  | .cont, e => e = .error .cont

def Det (ω : Option (Nat → Obs)) {α : Type} (R : α → Prop) : Prop := ω.isSome = true → ∀ a b, R a → R b → a = b

/-- What is fixed in a proof. -/
structure Scene where
  E : Env
  P : Program
  ι : Type
  Xs : ι → Outside
  Λs : ι → Leak
  Ms : ι → List Nat → Meaning
  ω : Option (Nat → Obs)
  Γ : Ctx
  ok : E.All P Xs Λs Ms (ω.isSome = true)

/-- The world in which a concrete run takes place. -/
class Scene.At (Z : Scene) where
  w : Z.ι

abbrev Scene.X (Z : Scene) [a : Z.At] := Z.Xs a.w
abbrev Scene.Λ (Z : Scene) [a : Z.At] := Z.Λs a.w
abbrev Scene.M (Z : Scene) [a : Z.At] := Z.Ms a.w

/-- The symbolic step `run` from `s` is matched by a concrete step `J`. Its events and final symbolic state are determined by the observations, in all worlds alike. -/
def Sim (Z : Scene) {α β γ : Type} (Pre : List Bytes → γ → Prop) (run : (α → S → Tree) → Tree) (s : S)
    (Is : List Bytes → α → β → Prop) (J : [Z.At] → γ → Array Val → Mem → β → Array Val → Mem → List Event → Prop) : Prop :=
  ∀ p, ∃ R : List Event × α × S × Nat → Prop, Det Z.ω R ∧ ∀ [Z.At] k m0 σ v m Φ g, Pre σ g → Rel Z.E Z.P Z.Γ m0 σ s v m →
    Calm Z.M Z.ω (run k) σ p Φ → ∃ l a s' p' ρ b v' m', R (l, a, s', p') ∧ J g v m b v' m' l ∧ Is (σ ++ ρ) a b ∧
      Rel Z.E Z.P Z.Γ m0 (σ ++ ρ) s' v' m' ∧ s'.top = s.top ∧ Calm Z.M Z.ω (k a s') (σ ++ ρ) p' Φ

/-- An operation on the values of its operands. -/
def Acts (Z : Scene) (c : Code) (l : List V) (s : S) (run : (V → S → Tree) → Tree) : Prop :=
  Sim Z (Vals Z.Γ · l) run s (fun σ a => a.Is Z.Γ σ) fun x v m r v' m' e => action c x ⟨v, m, []⟩ = some (.ok r, ⟨v', m', e⟩)

end PQ.Top
