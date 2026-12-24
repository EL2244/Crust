import Rep3.Spec.Circuit
import Rep3.Basic.Fields
/-! Affine functions, as those that preserve quadruples with sum zero. The tactic `aff` proves that an expression is affine. -/
namespace Faest.Rep3

abbrev Quads (X : Type) := X → X → X → X → Prop

/-- `Bal a b c d`: the four have the same shape and `d = a + b + c`. -/
class Space (V : Type) where
  Bal : Quads V
  same : ∀ a d, Bal a a a d ↔ d = a
export Space (Bal)

variable {X V W α β ι : Type} [Space V] [Space W] {n k : Nat}

theorem Space.refl (a : V) : Bal a a a a := (Space.same a a).2 rfl

instance : Space Bool := ⟨fun a b c d => d = (a ^^ b ^^ c), by simp⟩
instance : Space (BitVec n) := ⟨fun a b c d => d = a ^^^ b ^^^ c, by simp⟩
/-- Numbers as polynomials over `F₂`. -/
instance : Space Nat := ⟨fun a b c d => d = a ^^^ b ^^^ c, by simp⟩
instance : Space (GF n) := ⟨fun a b c d => d = a + b + c, fun a d => by
  rw [(GF.add_eq_zero_iff (a := a)).2 rfl]; grind⟩
instance : Space (ι → V) := ⟨fun a b c d => ∀ i, Bal (a i) (b i) (c i) (d i), by simp [Space.same, funext_iff]⟩
instance : Space (V × W) := ⟨fun a b c d => Bal a.1 b.1 c.1 d.1 ∧ Bal a.2 b.2 c.2 d.2, by simp [Space.same]⟩

inductive BalList : Quads (List V) where
  | nil : BalList [] [] [] []
  | cons {a b c d as bs cs ds} : Bal a b c d → BalList as bs cs ds → BalList (a :: as) (b :: bs) (c :: cs) (d :: ds)

instance : Space (List V) := ⟨BalList, fun a => by
  induction a with
  | nil => exact fun d => ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩
  | cons x a ih =>
    exact fun d => ⟨fun h => by cases h with | cons p q => rw [(Space.same _ _).1 p, (ih _).1 q],
      fun h => h ▸ .cons (Space.refl x) ((ih a).2 rfl)⟩⟩
instance : Space (Vector V n) := ⟨fun a b c d => Bal a.toList b.toList c.toList d.toList, fun _ _ => by
  rw [Space.same, Vector.toList_inj]⟩

structure Aff (R : Quads X) (f : X → V) : Prop where
  bal : ∀ {a b c d}, R a b c d → Bal (f a) (f b) (f c) (f d)

/-- Public. -/
structure Fixed (R : Quads X) (f : X → α) : Prop where
  eq : ∀ {a b c d}, R a b c d → f b = f a ∧ f c = f a ∧ f d = f a

variable {R R' : Quads X}

namespace Fixed
theorem const (v : α) : Fixed R fun _ => v := ⟨fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem app {f : X → α → β} {x : X → α} (hf : Fixed R f) (hx : Fixed R x) : Fixed R fun s => f s (x s) :=
  ⟨fun h => by simp only [hf.eq h, hx.eq h, and_self]⟩
theorem map (f : α → β) {x : X → α} (hx : Fixed R x) : Fixed R fun s => f (x s) := (const f).app hx
theorem map₂ (f : α → β → ι) {x : X → α} {y : X → β} (hx : Fixed R x) (hy : Fixed R y) : Fixed R fun s => f (x s) (y s) :=
  (hx.map f).app hy
theorem pi {x : X → ι → α} (h : ∀ i, Fixed R fun s => x s i) : Fixed R x :=
  ⟨fun q => ⟨funext fun i => ((h i).eq q).1, funext fun i => ((h i).eq q).2.1, funext fun i => ((h i).eq q).2.2⟩⟩
/-- Coefficients may depend on public values. -/
theorem param {m : X → α} (hm : Fixed R m) (f : α → X → V) (h : ∀ p, Aff R (f p)) : Aff R fun s => f (m s) s :=
  ⟨fun q => by simp only [hm.eq q]; exact (h _).bal q⟩
theorem aff {m : X → V} (hm : Fixed R m) : Aff R m := ⟨fun q => by simp only [hm.eq q]; exact Space.refl _⟩
end Fixed

namespace Aff
theorem const (v : V) : Aff R fun _ => v := (Fixed.const v).aff
theorem id : Aff Bal fun v : V => v := ⟨fun h => h⟩
theorem comp {f : V → W} {x : X → V} (hf : Aff Bal f) (hx : Aff R x) : Aff R fun s => f (x s) := ⟨fun q => hf.bal (hx.bal q)⟩
theorem congr {x y : X → V} (hx : Aff R x) (e : ∀ s, y s = x s) : Aff R y := by rwa [funext e]
theorem pi {x : X → ι → V} (h : ∀ i, Aff R fun s => x s i) : Aff R x := ⟨fun q i => (h i).bal q⟩
theorem app {x : X → ι → V} (h : Aff R x) (i) : Aff R fun s => x s i := ⟨fun q => h.bal q i⟩
theorem pair {x : X → V} {y : X → W} (hx : Aff R x) (hy : Aff R y) : Aff R fun s => (x s, y s) := ⟨fun q => ⟨hx.bal q, hy.bal q⟩⟩
theorem fst {x : X → V × W} (h : Aff R x) : Aff R fun s => (x s).1 := ⟨fun q => (h.bal q).1⟩
theorem snd {x : X → V × W} (h : Aff R x) : Aff R fun s => (x s).2 := ⟨fun q => (h.bal q).2⟩
theorem ite {p : Prop} [Decidable p] {x y : X → V} (hx : p → Aff R x) (hy : ¬ p → Aff R y) : Aff R fun s => if p then x s else y s := by
  by_cases h : p <;> simp only [h, ite_true, ite_false]; exact hx h; exact hy h

section
variable {x y : X → GF n}
theorem gf (h : Aff R x) {a b c d} (q : R a b c d) : x d = x a + x b + x c := h.bal q
theorem add (hx : Aff R x) (hy : Aff R y) : Aff R fun s => x s + y s :=
  ⟨fun q => show _ = _ by rw [hx.gf q, hy.gf q]; grind⟩
theorem additive (f : GF n → GF k) (hf : ∀ a b, f (a + b) = f a + f b) (hx : Aff R x) : Aff R fun s => f (x s) :=
  ⟨fun q => show _ = _ by rw [hx.gf q, hf, hf]⟩
theorem smul (c : GF n) (hx : Aff R x) : Aff R fun s => c * x s := hx.additive (c * ·) (by grind)
theorem muls (c : GF n) (hx : Aff R x) : Aff R fun s => x s * c := hx.additive (· * c) (by grind)
theorem frob [GF.IsField n] (j : Nat) (hx : Aff R x) : Aff R fun s => x s ^ 2 ^ j := by
  induction j with
  | zero => exact hx.congr (by grind)
  | succ j ih =>
    exact (ih.additive (fun v => v * v) (by grind)).congr fun s => by
      rw [Nat.pow_succ, Nat.mul_two]; exact Lean.Grind.Semiring.pow_add ..
theorem pow2 [GF.IsField n] (hx : Aff R x) : Aff R fun s => x s ^ 2 := hx.frob 1
theorem pow4 [GF.IsField n] (hx : Aff R x) : Aff R fun s => x s ^ 4 := hx.frob 2
theorem pow16 [GF.IsField n] (hx : Aff R x) : Aff R fun s => x s ^ 16 := hx.frob 4
theorem pow64 [GF.IsField n] (hx : Aff R x) : Aff R fun s => x s ^ 64 := hx.frob 6
theorem val (hx : Aff R x) : Aff R fun s => (x s).val := ⟨fun q => congrArg GF.val (hx.gf q)⟩
theorem toField {x : X → BitVec n} (hx : Aff R x) : Aff R fun s => GF.mk (x s) := ⟨fun q => congrArg GF.mk (hx.bal q)⟩
end

section
variable {x y : X → Bool}
theorem bool (h : Aff R x) {a b c d} (q : R a b c d) : x d = (x a ^^ x b ^^ x c) := h.bal q
theorem xor (hx : Aff R x) (hy : Aff R y) : Aff R fun s => x s ^^ y s := ⟨fun q => show _ = _ by
  rw [hx.bool q, hy.bool q]
  exact (by decide : ∀ a b c a' b' c' : Bool, (a ^^ b ^^ c ^^ (a' ^^ b' ^^ c')) = (a ^^ a' ^^ (b ^^ b') ^^ (c ^^ c'))) _ _ _ _ _ _⟩
theorem not (hx : Aff R x) : Aff R fun s => !x s := (hx.xor (const true)).congr (by simp)
theorem cand (c : Bool) (hx : Aff R x) : Aff R fun s => c && x s := by cases c; exact const false; exact hx
theorem andc (c : Bool) (hx : Aff R x) : Aff R fun s => x s && c := (hx.cand c).congr fun _ => Bool.and_comm ..
theorem ofBool (hx : Aff R x) : Aff R fun s => (.ofBool (x s) : GF n) :=
  ⟨fun q => show _ = _ by rw [hx.bool q, GF.ofBool_xor, GF.ofBool_xor]⟩
end

section
variable {x y : X → BitVec n}
theorem bv (h : Aff R x) {a b c d} (q : R a b c d) : x d = x a ^^^ x b ^^^ x c := h.bal q
theorem getLsbD (hx : Aff R x) (i) : Aff R fun s => (x s).getLsbD i := ⟨fun q => show _ = _ by simp only [hx.bv q, BitVec.getLsbD_xor]⟩
theorem of_bits (h : ∀ i, i < n → Aff R fun s => (x s).getLsbD i) : Aff R x :=
  ⟨fun q => bv_ext fun i hi => by simp only [BitVec.getLsbD_xor]; exact (h i hi).bool q⟩
theorem bvXor (hx : Aff R x) (hy : Aff R y) : Aff R fun s => x s ^^^ y s :=
  of_bits fun i _ => ((hx.getLsbD i).xor (hy.getLsbD i)).congr fun _ => BitVec.getLsbD_xor
theorem bvOfFn {f : X → Nat → Bool} (h : ∀ i, i < n → Aff R fun s => f s i) : Aff R fun s => bvOfFn n (f s) :=
  of_bits fun i hi => (h i hi).congr fun _ => by rw [getLsbD_bvOfFn]; simp [hi]
theorem extractLsb' (hx : Aff R x) (a k) : Aff R fun s => (x s).extractLsb' a k :=
  of_bits fun i _ => ((hx.getLsbD (a + i)).cand _).congr fun _ => BitVec.getLsbD_extractLsb' ..
theorem setWidth (hx : Aff R x) (k) : Aff R fun s => (x s).setWidth k :=
  of_bits fun i _ => ((hx.getLsbD i).cand _).congr fun _ => BitVec.getLsbD_setWidth ..
theorem dotc (hx : Aff R x) (c) : Aff R fun s => dot (x s) c := ⟨fun q => show _ = _ by simp only [hx.bv q, dot_xor_left]⟩
theorem cdot (hx : Aff R x) (c) : Aff R fun s => dot c (x s) := (hx.dotc c).congr fun _ => dot_comm ..
end

theorem coord {x : X → K} (hx : Aff R x) (i) : Aff R fun s => K.coord (x s) i := hx.val.dotc _
theorem bit {x : X → K} (hx : Aff R x) : Aff R fun s => K.bit (x s) := hx.coord 0

theorem cons {x : X → V} {l : X → List V} (hx : Aff R x) (hl : Aff R l) : Aff R fun s => x s :: l s :=
  ⟨fun q => .cons (hx.bal q) (hl.bal q)⟩
theorem append {l m : X → List V} (hl : Aff R l) (hm : Aff R m) : Aff R fun s => l s ++ m s := ⟨fun {a b c d} q => by
  have h : BalList _ _ _ _ := hl.bal q
  generalize l a = a', l b = b', l c = c', l d = d' at h
  induction h with
  | nil => exact hm.bal q
  | cons p _ ih => exact .cons p ih⟩
theorem length {l : X → List V} (hl : Aff R l) : Fixed R fun s => (l s).length := ⟨fun {a b c d} q => by
  have h : BalList _ _ _ _ := hl.bal q
  generalize l a = a', l b = b', l c = c', l d = d' at h
  induction h <;> simp [*]⟩
theorem getD {l : X → List V} (hl : Aff R l) (i z) : Aff R fun s => (l s).getD i z := ⟨fun {a b c d} q => by
  have h : BalList _ _ _ _ := hl.bal q
  generalize l a = a', l b = b', l c = c', l d = d' at h
  induction h generalizing i with
  | nil => exact Space.refl z
  | cons p _ ih => cases i; exact p; exact ih _⟩
/-- A fixed affine function on each entry. -/
theorem map {l : X → List V} {f : V → W} (hl : Aff R l) (hf : Aff Bal f) : Aff R fun s => (l s).map f := ⟨fun {a b c d} q => by
  have h : BalList _ _ _ _ := hl.bal q
  generalize l a = a', l b = b', l c = c', l d = d' at h
  induction h with
  | nil => exact .nil
  | cons p _ ih => exact .cons (hf.bal p) ih⟩
/-- An entry for each member of a fixed list. -/
theorem mapOver {f : X → ι → V} : ∀ {l : List ι}, (∀ i ∈ l, Aff R fun s => f s i) → Aff R fun s => l.map (f s)
  | [], _ => const []
  | _ :: _, h => cons (h _ (.head _)) (mapOver fun i hi => h i (.tail _ hi))
theorem flatMapOver {f : X → ι → List V} : ∀ {l : List ι}, (∀ i ∈ l, Aff R fun s => f s i) → Aff R fun s => l.flatMap (f s)
  | [], _ => const []
  | _ :: _, h => append (h _ (.head _)) (flatMapOver fun i hi => h i (.tail _ hi))
theorem tab {f : X → Nat → V} (h : ∀ i, i < n → Aff R fun s => f s i) : Aff R fun s => tab n (f s) :=
  mapOver fun i hi => h i (List.mem_range.1 hi)
theorem of_getD {l : X → List V} (z : V) (hn : Fixed R fun s => (l s).length) (h : ∀ i, Aff R fun s => (l s).getD i z) : Aff R l :=
  (hn.param (fun n s => Faest.tab n fun i => (l s).getD i z) fun _ => tab fun i _ => h i).congr fun s =>
    List.ext_getElem (by simp [Faest.tab]) fun i hi _ => by simp [Faest.tab, hi]
theorem total {f : X → ι → K} : ∀ {l : List ι}, (∀ i ∈ l, Aff R fun s => f s i) → Aff R fun s => Rep3.total l (f s)
  | [], _ => const 0
  | _ :: _, h => add (h _ (.head _)) (total fun i hi => h i (.tail _ hi))
theorem toBits {x : X → BitVec n} (hx : Aff R x) : Aff R fun s => toBits (x s) := mapOver fun i _ => hx.getLsbD i
theorem toList {v : X → Vector V n} (h : Aff R v) : Aff R fun s => (v s).toList := ⟨h.bal⟩
theorem vgetD {v : X → Vector V n} (h : Aff R v) (i z) : Aff R fun s => (v s).getD i z :=
  (h.toList.getD i z).congr fun s => by simp [Vector.getD]
theorem vget {v : X → Vector V n} [Inhabited V] (h : Aff R v) (i) (hi : i < n) : Aff R fun s => (v s)[i] :=
  (h.vgetD i default).congr fun s => by simp [Vector.getD, hi]
theorem ofFn {f : X → Fin n → V} (h : ∀ i, Aff R fun s => f s i) : Aff R fun s => Vector.ofFn (f s) :=
  ⟨((mapOver (l := List.finRange n) fun i _ => h i).congr (y := fun s => (Vector.ofFn (f s)).toList) fun s =>
    List.ext_getElem (by simp) (by simp)).bal⟩
theorem mix {κ : Type} {l : Layer κ} (hl : l.Affine) {x : X → κ → B8} (hx : ∀ j, Aff R fun s => x s j) (i) :
    Aff R fun s => l.mix (x s) i := ⟨fun {a b c d} q => show _ = _ by
  rw [show x d = fun j => x a j + x b j + x c j from funext fun j => (hx j).gf q, hl, hl]; grind⟩
end Aff

theorem Layer.Affine.of_aff {κ : Type} {l : Layer κ} (h : ∀ i, Aff Bal fun v => l.mix v i) : l.Affine :=
  fun u v i => (h i).gf (a := u) (b := v) (c := fun _ => 0) fun j => show _ = _ by grind

/-- One step of `aff`. Add rules with `aff_rules`. -/
syntax "aff_step" : tactic
macro "aff_rules " ts:ident,+ : command =>
  `(macro_rules | `(tactic| aff_step) => `(tactic| with_reducible first $[| apply $ts:ident]*))
macro "aff" : tactic =>
  `(tactic| repeat' first | with_reducible (first | assumption | exact Aff.const _ | exact Aff.id | intro _) | aff_step)

aff_rules Aff.add, Aff.smul, Aff.muls, Aff.xor, Aff.bvXor, Aff.ite, Aff.pow2, Aff.pow4, Aff.pow16, Aff.pow64, Aff.frob, Aff.not, Aff.cand,
  Aff.andc, Aff.ofBool, Aff.getLsbD, Aff.bvOfFn, Aff.extractLsb', Aff.setWidth, Aff.dotc, Aff.cdot, Aff.coord, Aff.bit, Aff.cons,
  Aff.append, Aff.getD, Aff.mapOver, Aff.flatMapOver, Aff.tab, Aff.total, Aff.toBits, Aff.vgetD, Aff.ofFn

end Faest.Rep3
