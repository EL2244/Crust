import NistP.SmallBase.Words.ModulusModel
import NistP.Word.NormSound
import NistP.Cert.Inv.PortableArith
import NistP.Cert.Inv.PortableParts
import NistP.Inversion.InverseWord
/-! # The values of the parts -/
namespace NistP.SmallBase.Words.Modulus
open Isa NistP.Word Isa.Word NistP.Cert.Inv NistP.Inversion

set_option maxHeartbeats 400000
set_option maxRecDepth 10000
variable {F : Calls} {σ : Nat → W}

theorem evC (v : W) : (Atom.c v).eval σ = v := rfl
theorem evN (n : Nat) : (Atom.n n).eval σ = σ n := rfl

abbrev Gives (F : Calls) (T : Table) : Prop := ∀ i g, T[i]?.join = some g → ∀ x, F.fn i x = g.eval F x

theorem Gives.inlines {T} (h : Gives F T) (p : Nat → Bool) : Inlines F (pickTable p T 0) :=
  fun i g hg => h i g (by have := (pickTable_get T 0 i g hg).2; simp at this; simp [this])

def seg (σ : Nat → W) (s k : Nat) : List W := (List.range k).map fun i => σ (s + i)

@[simp] theorem seg_length (s k : Nat) : (seg σ s k).length = k := by simp [seg]
theorem seg_getD {s k i : Nat} (h : i < k) : (seg σ s k).getD i 0 = σ (s + i) := by simp [seg, h]
theorem nodes_eval (s k : Nat) : (nodesTo s k).map (·.eval σ) = seg σ s k := by simp [nodesTo, seg, Atom.eval]
theorem seg_add (s a b : Nat) : seg σ s (a + b) = seg σ s a ++ seg σ (s + a) b := by
  simp [seg, List.range_add, Function.comp_def, Nat.add_assoc]
theorem seg_of {s k : Nat} {y : List W} (h : ∀ j, j < k → σ (s + j) = y.getD j 0) (l : y.length = k) : y = seg σ s k := by
  rw [← range_map_getD l]; exact List.map_congr_left fun j hj => (h j (List.mem_range.1 hj)).symm

theorem opened (f : Fn) (x : List W) (w : wfBody f.nIn f.body = true) (l : x.length = f.nIn) :
    ∃ σ, Sat F σ f.nIn f.body ∧ x = seg σ 0 f.nIn ∧ f.eval F x = f.outs.map (·.eval σ) :=
  ⟨_, f.nodes_sat F x w, seg_of (fun j hj => by rw [Nat.zero_add, f.nodes_in F x j hj]) l, rfl⟩

theorem consts_eval (b n v) : (consts b n v).map (·.eval σ) = (consts b n v).map (·.eval fun _ => 0) := by
  simp [consts, k, Function.comp_def, Atom.eval]
def constWords (b n : Nat) (v : Int) : List W := (consts b n v).map (·.eval fun _ => 0)
theorem consts_words (b n v) : (consts b n v).map (·.eval σ) = constWords b n v := consts_eval ..
@[simp] theorem constWords_length (b n v) : (constWords b n v).length = 9 := by simp [constWords, consts]

theorem id_eval {n} {x : List W} (l : x.length = n) : (idFn n).eval F x = x := by
  obtain ⟨σ, -, e, r⟩ := opened (F := F) (idFn n) x rfl l
  rw [r, e]; exact nodes_eval ..

theorem step_eval (a g c : W) : stepFn.eval F [a, g, c] =
    [(halvedStep ⟨a, g, c⟩).a, (halvedStep ⟨a, g, c⟩).g, (halvedStep ⟨a, g, c⟩).c] := by
  simp [stepFn, o, k, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, List.range, List.range.loop, halvedStep, sar]

theorem and_ones (a : W) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
theorem mask_eval {m sub : Nat} {x z : List W} {c : W} (l : x.length = 9) (lz : z.length = 9) (h : F.fn sub (x ++ constWords 64 9 m) = z ++ [c]) :
    (c = 0 → (maskFn m sub).eval F x = z) ∧ (c = 1 → (maskFn m sub).eval F x = x) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (maskFn m sub) x (by rfl) l
  rw [r]; clear r
  simp only [maskFn, o, k, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.map, List.cons_append, List.nil_append, Sat, Stmt.Sat,
    Stmt.width, evC, evN, Nat.reduceAdd, Nat.reduceMul, Op.eval, List.map_append, nodes_eval, consts_words] at s e ⊢
  obtain ⟨a, h19, s⟩ := s
  rw [← e, h] at a
  have a := seg_of a (by simp [lz])
  rw [seg_add 9 9 1] at a
  obtain ⟨a, a'⟩ := List.append_inj a (by simp [lz])
  have hc : σ 18 = c := by simpa [seg] using a'.symm
  rw [a, e]
  constructor <;> rintro rfl <;> simp [seg, List.range, List.range.loop, s, h19, hc, and_ones, ← BitVec.xor_assoc]

theorem mul_eval {fr rd} {x : List W} (l : x.length = 18) (lf : (F.fn fr x).length = 9) (lr : ∀ y, (F.fn rd y).length = 9) :
    (mulFn fr rd).eval F x = F.fn rd (F.fn fr x) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (mulFn fr rd) x (by rfl) l
  rw [r]; clear r
  simp only [mulFn, Sat, Stmt.Sat, Stmt.width, nodes_eval, Nat.reduceAdd] at s e ⊢
  rw [← e] at s
  rw [← seg_of s.1 lf] at s
  rw [seg_of s.2.1 (lr _)]

end NistP.SmallBase.Words.Modulus
