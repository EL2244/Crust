import TowerProofs.LeafFromBytes
/-! Advice for a program of Keccak calls. The compiler in code/shared/wallet-proof writes it beside the program:
three numbers of the layout, the op list, a script that answers the ops with lanes and wires, and further maps. -/
namespace Advice.Keccak
open TowerProofs SlotProgramsModel
open KeccakPrograms (lv pa)

/-- reads words from an array, in order -/
abbrev Rd := ReaderT (Array ℕ) (StateM ℕ)
def word : Rd ℕ := do let w ← read; modifyGet fun i => (w.getD i 0, i + 1)
def many {α} (n : ℕ) (x : Rd α) : Rd (List α) := do
  let mut a := #[]
  for _ in [0:n] do a := a.push (← x)
  pure a.toList
def field : Rd Q := do let l ← word; let h ← word; pure (Q.of (l + 2 ^ 64 * h))
def two : Rd (ℕ × ℕ) := do let a ← word; let b ← word; pure (a, b)
def tag : Rd (ℕ × Q) := do let (m, t) ← two; pure (m, Q.of t)
def lanes : Rd (List (Option Q)) := many 21 do let (k, c) ← two; pure (if k = 0 then none else some (Q.of c))

def op : Rd KeccakPrograms.HI := do
  match ← word with
  | 0 => pure (.cap (← lanes))
  | 1 => pure (.stm (← word))
  | 2 => let a ← lanes; let k ← word; let t ← tag; pure (.step a (if k = 0 then none else some t))
  | 3 => pure (.seed ((← many 21 word).map Q.of))
  | 4 =>
    let s ← word; let (shift, bits) ← two; let (p, n) ← two; let t ← tag
    let l ← many (← word) do let (a, b) ← two; let u ← tag; pure (a, b, u)
    let (o, k) ← two; let b ← word
    pure (.qry (s, shift, bits) p n t l o (if k = 0 then none else some b))
  | 5 => let c ← field; let ts ← many (← word) do let a ← field; let x ← two; pure (a, x)
         pure (.ar (.form ts c))
  | 6 => let ps ← many (← word) two; pure (.ar (.dot ps (← word)))
  | 7 => let ps ← many (← word) two; pure (.ar (.enf ps (← word)))
  | 8 => let (a, b) ← two; pure (.ar (.div a b))
  | 9 => pure (.ar .inp)
  | _ => pure (.ar (.mux (← word) 0 0))

/-- an answer: a lane or slot, and a form made of lanes, wires and products of two wires -/
def answer (P : KeccakPrograms.Prog) : Rd (List Fm × ℕ) := do
  let c ← word
  let f ← many (← word) do
    let k ← word; let (a, b) ← two
    pure (if k < 2 then lv k [a] else if k = 2 then P.fw a else pa (a, b))
  pure ([f.flatten], c)

structure File where
  (hh nb hd : ℕ)
  kv : List KeccakPrograms.HI
  script : Array (List Fm × ℕ)
  /-- maps on a lane that only the reference uses -/
  maps : Array (Array Q)
def file (P : KeccakPrograms.Prog) (b : ByteArray) : File :=
  ((do
      let hh ← word; let (nb, hd) ← two; let kv ← many (← word) op; let s ← many (← word) (answer P)
      let v ← many (← word) (many 64 field); pure ⟨hh, nb, hd, kv, s.toArray, (v.map List.toArray).toArray⟩ : Rd File).run ((Array.range (b.size / 8)).map fun i => KeccakPrograms.ByteWires.le b (8 * i) 8)).run' 0

/-- forms, zero tests and public words need no answer; find gives the number of a row -/
def run (find : Row → ℕ) (s : Array (List Fm × ℕ)) : Adv ℕ × ℕ :=
  (⟨fun n i => match i with | .form .. | .enf .. | .pub _ => (n, [], 0) | _ => (n + 1, s.getD n ([], 0)), find, fun n _ => n⟩, 0)

def matrixKey (m : Array Q) : UInt64 := m.foldl (fun h x => mixHash (mixHash h (Q.loF x)) (Q.hiF x)) 0
def lead (m : Array Q) : Q := (m.find? (· ≠ 0)).getD 0
/-- the views of the atoms: powers of Frobenius, the low lane, and the program's views scaled to a leading 1; and the number and factor of a view -/
def views (P : KeccakPrograms.Prog) (more : Array (Array Q)) : Array (Array Q) × (Array Q → ℕ × Q) := Id.run do
  let mut VT := (Array.range 128).map fun j => ReferenceVerifier.mat fun i => ReferenceVerifier.sq j (Q.of (2 ^ i))
  let mut H : Std.HashMap UInt64 (ℕ × Q) := {}
  for v in #[P.VT.getD 0 #[]] ++ P.VT ++ more do
    let m := ReferenceVerifier.mat (v.getD · 0); let u := lead m
    if u = 0 then continue
    let w := u⁻¹; let n := m.map (w * ·); let k := matrixKey n
    if !H.contains k then H := H.insert k (VT.size, 1); VT := VT.push n
    H := H.insertIfNew (matrixKey m) ((H.getD k (0, 0)).1, u)
  let T := H
  pure (VT, fun m => match T[matrixKey m]? with
    | some x => x
    | none => let u := lead m; if u = 0 then (128, 0) else let w := u⁻¹; ((T.getD (matrixKey (m.map (w * ·))) (0, 0)).1, u))

end Advice.Keccak
