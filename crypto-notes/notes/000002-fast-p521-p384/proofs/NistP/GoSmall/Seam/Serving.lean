import NistP.GoSmall.Seam.Memory
/-! # Units that word code calls (part of the statements) -/
namespace NistP.GoSmall.Seam
open Isa Words

/-- A word, or a pointer to a whole object of bytes. -/
def Fits (m : Edge.Mem) : T → Edge.Val → Prop
  | .int 64 _, .int n => n < 2 ^ 64
  | .ptr e, .ptr p => m.ok p (size e) e.unit ∧ ∀ o < size e, (held m (p.blk, p.off + o)).isSome
  | _, _ => False

/-- The number of the parameter, the pointer, and the bytes of its object. -/
def object : (T × Edge.Val) × ℕ → Option (ℕ × Edge.Ptr × ℕ)
  | ((.ptr e, .ptr p), i) => some (i, p, size e) | _ => none
def objects (ts : List T) (args : List Edge.Val) := (ts.zip args).zipIdx.filterMap object
def slot (a : ℕ → ℕ) : Edge.Val × ℕ → W
  | (.int n, _) => .ofNat 64 n | (_, i) => .ofNat 64 (a i)
def back (M : Isa.Core.Mem) (a n : ℕ) : List Edge.Cell := (List.range n).map fun j => .byte ⟨M (.ofNat 64 (a + j))⟩

/-- The unit runs on copies at `a` of the objects to which its arguments point; if it ends, these are copied back.
A truth value comes last, is one byte, and is part of the name under which word code calls the function (`key`). -/
def Serves (arm : Bool) (env : Isa.Core.Env) (code : Isa.Core.Program) (X : Edge.Outside) (name : String) (params : List T) : Prop :=
  ∀ ts (flag : Option Bool) args m, params = ts ++ flag.toList.map (fun _ => .bool) → List.Forall₂ (Fits m) ts args →
    (objects ts args).Pairwise (fun x y => x.2.1.apart x.2.2 y.2.1 y.2.2) →
    ∃ (u : ℕ → Isa.Core.Loc → W) (σ : Isa.Core.State) (a : ℕ → ℕ) (last : W), (∀ b ∈ flag, last.toNat % 256 = b.toNat) ∧
      Enter arm env code name (args.zipIdx.map (slot a) ++ flag.toList.map fun _ => last) (fun _ _ => False) (fun x n => ∃ o ∈ objects ts args, x = (0, a o.1) ∧ n = o.2.2) σ ∧
      (objects ts args).Pairwise (fun x y => Apart (0, a x.1) x.2.2 (0, a y.1) y.2.2) ∧
      (∀ o ∈ objects ts args, ∀ j < o.2.2, seen σ.mem (0, a o.1 + j) = held m (o.2.1.blk, o.2.1.off + j)) ∧
      ∀ σ', Returns arm env u (fun x => ∃ o ∈ objects ts args, m.opened o.2.1.blk ∧ ∃ j < o.2.2, x = (0, a o.1 + j))
          (Touch arm env code params.length (fun x n => ∃ o ∈ objects ts args, m.opened o.2.1.blk ∧ x = (0, a o.1) ∧ n = o.2.2) (fun x n => ∃ o ∈ objects ts args, x = (0, a o.1) ∧ n = o.2.2) σ) σ σ' →
        X (key name none (flag.toList.map fun b => (ts.length, b.toNat))) args m =
        some (.unset, (objects ts args).foldl (fun m o => if m.opened o.2.1.blk then m.write o.2.1 (back σ'.mem (a o.1) o.2.2) else m) m)

/-- So for each function without a body, in the first text that has it; a text lies at one place. -/
def Serving (T : Target) (P : Package) (X : Edge.Outside) : Prop :=
  ∃ env : String → Isa.Core.Env, ∀ d ∈ P.funcs, d.body = .none → ∀ code ∈ T.texts.find? fun p => (p.labels.lookup ("Lgo_" ++ d.name.toLower)).isSome,
    Serves T.arm (env d.name) code X d.name (d.params.map (·.2))

end NistP.GoSmall.Seam
