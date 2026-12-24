import Spec.Call
import Proof.Model.Memory

/-! # What a step of the shared model does, by the shape of its instruction -/

namespace FrodoAsm.Bridge

open Isa Isa.Core

/-- The value of an expression in a step. -/
def value (μ : Micro) (nx : W) (t : State) : E → W :=
  E.eval (fun _ => 0) nx t.reg
    (μ.acc.elim (fun _ => 0) fun x =>
      if x.load then t.mem.word (x.addr.eval (fun _ => 0) nx t.reg fun _ => 0) x.size else fun _ => 0)

def size (μ : Micro) : Nat := μ.acc.elim 0 (·.size)

def isStore (μ : Micro) : Bool := μ.acc.any (!·.store.isEmpty)

/-- The locations that an instruction writes. -/
def written (μ : Micro) : List Loc := μ.sets.map (·.1) ++ μ.undef

theorem setAll_other {l : Loc} {z : List (Loc × W)} (h : l ∉ z.map (·.1)) (r : Loc → W) :
    setAll r z l = r l := by
  induction z generalizing r with
  | nil => rfl
  | cons a z ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [setAll, ih h.2, ite_eq_right h.1]

theorem setAll_of_one {l : Loc} {v : W} {z : List (Loc × W)}
    (h : z.filter (·.1 == l) = [(l, v)]) (r : Loc → W) : setAll r z l = v := by
  induction z generalizing r with
  | nil => cases h
  | cons a z ih =>
    rw [List.filter_cons] at h
    split at h
    next e =>
      obtain ⟨rfl, h2⟩ := List.cons.inj h
      rw [setAll, setAll_other, ite_eq_left rfl]
      intro m
      obtain ⟨x, hx, e⟩ := List.mem_map.1 m
      exact List.filter_eq_nil_iff.1 h2 x hx (beq_iff_eq.2 e)
    next => exact ih h _

structure Does (μ : Micro) (nx : W) (t t' : State) (e : Event) : Prop where
  rip : e.rip = t.rip
  size : e.size = size μ
  isStore : e.isStore = isStore μ
  addr : μ.acc = none → e.addr = 0
  leaks : e.leaks = μ.leaks.map (value μ nx t)
  mem : ∀ a, (e.isStore = true → e.size ≤ (a - e.addr).toNat) → t'.mem a = t.mem a
  reg : ∀ l, l ∉ written μ → t'.reg l = t.reg l
  set : ∀ l x, l ∉ μ.undef → μ.sets.filter (·.1 == l) = [(l, x)] → t'.reg l = value μ nx t x
  next : t'.rip = match μ.next with
    | .fall => nx
    | .jump x => value μ nx t x
    | .branch c x => if value μ nx t c = 0 then nx else value μ nx t x

theorem does {μ : Micro} {nx : W} {u : Loc → W} {t t' : State} {e : Event}
    (h : μ.step (fun _ => 0) nx u t = some (t', e)) : Does μ nx t t' e := by
  obtain ⟨acc, sets, undef, leaks, req, next⟩ := μ
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  have reg (f : E → W) (l) (hl : l ∉ sets.map (·.1) ++ undef) :
      setAll t.reg (sets.map (fun p => (p.1, f p.2)) ++ undef.map fun l => (l, u l)) l = t.reg l :=
    setAll_other (by simpa [Function.comp_def] using hl) _
  have set (f : E → W) (l x) (h1 : l ∉ undef) (h2 : sets.filter (·.1 == l) = [(l, x)]) :
      setAll t.reg (sets.map (fun p => (p.1, f p.2)) ++ undef.map fun l => (l, u l)) l = f x := by
    refine setAll_of_one ?_ _
    rw [List.filter_append, List.filter_map, List.filter_map]
    have : undef.filter ((fun p : Loc × W => p.1 == l) ∘ fun l => (l, u l)) = [] :=
      List.filter_eq_nil_iff.2 fun a ha e => h1 (beq_iff_eq.1 e ▸ ha)
    rw [this]
    exact (List.append_nil _).trans (congrArg (List.map _) h2)
  cases h
  cases acc with
  | none => exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl, fun _ _ => rfl, reg _, set _, by cases next <;> rfl⟩
  | some x =>
    refine ⟨rfl, rfl, rfl, nofun, rfl, fun a ha => ?_, reg _, set _, by cases next <;> rfl⟩
    dsimp only at ha ⊢
    split
    · rfl
    next s => exact ite_eq_right (Nat.not_lt.2 (ha (by simpa using s)))

/-- The same step, with other words shown. -/
theorem step_shown {μ : Micro} {nx : W} {u : Loc → W} {t t' : State} {e : Event} (l : List E)
    (h : μ.step (fun _ => 0) nx u t = some (t', e)) :
    Micro.step { μ with leaks := l } (fun _ => 0) nx u t =
      some (t', { e with leaks := l.map (value μ nx t) }) := by
  obtain ⟨acc, sets, undef, leaks, req, next⟩ := μ
  obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  cases acc <;> exact ite_eq_left c

end FrodoAsm.Bridge
