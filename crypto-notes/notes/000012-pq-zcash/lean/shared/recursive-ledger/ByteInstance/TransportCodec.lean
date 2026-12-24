import Lean.Elab.Command
/-! Transport codec (not consensus bytes). Total: get fails on short or ill-tagged input. -/
namespace WalletNet
abbrev Rd := ReaderT ByteArray (StateT Nat Option)
class Cod (α : Type) where
  put : α → ByteArray → ByteArray
  get : Rd α
export Cod (put)
/-- the only ways into bytes: total on every number -/
@[inline] def at8 (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0
def cut (b : ByteArray) (i j : Nat) : ByteArray := b.extract (min i b.size) (min j b.size)
@[noinline] def byte : Rd UInt8 := fun b i => if i < b.size then some (at8 b i, i + 1) else none
def putN (n : Nat) (b : ByteArray) : ByteArray :=
  if n < 128 then b.push n.toUInt8 else putN (n / 128) (b.push (n % 128 + 128).toUInt8)
def getN : Nat → Rd Nat
  | 0 => failure
  | f + 1 => fun b i => if b.size ≤ i then none else let x := (at8 b i).toNat; if x < 128 then some (x, i + 1) else
    match getN f b (i + 1) with | some (r + 1, j) => some (x - 128 + 128 * (r + 1), j) | _ => none      -- one spelling a number
instance : Cod Nat := ⟨putN, getN 80⟩
instance : Cod Int := ⟨fun k => putN (if k < 0 then 2 * k.natAbs - 1 else 2 * k.natAbs),
  do let n ← getN 40; pure (if n % 2 = 1 then - Int.ofNat ((n + 1) / 2) else Int.ofNat (n / 2))⟩
instance : Cod Bool := ⟨fun x b => b.push (if x then 1 else 0), do let x ← byte; if x > 1 then failure else pure (x == 1)⟩
@[noinline] def put64 (x : UInt64) (b : ByteArray) : ByteArray :=
  (((((((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8).push
    (x >>> 32).toUInt8).push (x >>> 40).toUInt8).push (x >>> 48).toUInt8).push (x >>> 56).toUInt8
@[inline] def at64 (b : ByteArray) (i : Nat) : UInt64 :=
  (at8 b i).toUInt64 ||| (at8 b (i+1)).toUInt64 <<< 8 ||| (at8 b (i+2)).toUInt64 <<< 16 ||| (at8 b (i+3)).toUInt64 <<< 24 |||
  (at8 b (i+4)).toUInt64 <<< 32 ||| (at8 b (i+5)).toUInt64 <<< 40 ||| (at8 b (i+6)).toUInt64 <<< 48 ||| (at8 b (i+7)).toUInt64 <<< 56
@[noinline] def get64 : Rd UInt64 := fun b i => if i + 8 ≤ b.size then some (at64 b i, i + 8) else none
instance : Cod UInt64 := ⟨put64, get64⟩
def getB : Rd ByteArray := fun b i => match getN 8 b i with
  | some (n, j) => if j + n ≤ b.size then some (if n = 0 then .empty else cut b j (j + n), j + n) else none | none => none
instance : Cod ByteArray := ⟨fun x b => putN x.size b ++ x, getB⟩
instance : Cod String := ⟨fun x => put x.toUTF8, do let x : ByteArray ← Cod.get; fun _ i => (String.fromUTF8? x).map (·, i)⟩
instance [Cod α] [Cod β] : Cod (α × β) := ⟨fun x b => put x.2 (put x.1 b), do let a ← Cod.get; let b ← Cod.get; pure (a, b)⟩
instance [Cod α] : Cod (Option α) := ⟨fun x b => match x with | none => b.push 0 | some a => put a (b.push 1),
  do let t ← byte; if t == 0 then pure none else if t == 1 then some <$> Cod.get else failure⟩
@[nospecialize] def getA [Cod α] : Nat → Array α → Rd (Array α)
  | 0, a => pure a
  | n + 1, a => fun b i => match (Cod.get : Rd α) b i with | none => none | some (x, j) => if i < j ∧ j ≤ b.size then getA n (a.push x) b j else none      -- an item costs a byte
@[nospecialize] def getAe [Cod α] (k : Nat) : Rd (Array α) := fun b i => match getN 8 b i with
  | some (n, j) => if n ≤ k ∧ j + n ≤ b.size then getA n #[] b j else none | none => none
instance [Cod α] : Cod (Array α) := ⟨fun x b => x.foldl (fun b a => put a b) (putN x.size b),
  fun b => getAe b.size b⟩
/-- a list of k items at most -/
@[noinline, nospecialize] def getLe [Cod α] (k : Nat) : Rd (List α) := fun b i => (getAe k b i).map fun x => (x.1.toList, x.2)
@[noinline, nospecialize] def putL [Cod α] (x : List α) (b : ByteArray) : ByteArray := x.foldl (fun b a => put a b) (putN x.length b)
@[noinline, nospecialize] def getL [Cod α] : Rd (List α) := fun b i => ((do let a : Array α ← Cod.get; pure a.toList) : Rd (List α)) b i
instance [Cod α] : Cod (List α) := ⟨putL, getL⟩
def enc [Cod α] (x : α) : ByteArray := put x ByteArray.empty
def dec [Cod α] (b : ByteArray) : Option α :=
  match (Cod.get : Rd α) b 0 with | some (x, i) => if i = b.size then some x else none | none => none
theorem at8_eq (b : ByteArray) (i : Nat) : at8 b i = b.get! i := by
  unfold at8; split
  · next h => exact (getElem!_pos b.data i h).symm
  · next h => exact (getElem!_neg b.data i h).symm
theorem cut_le (b : ByteArray) (i j : Nat) : (cut b i j).size ≤ b.size ∧ (cut b i j).size ≤ j - i := by simp [cut, ByteArray.size_extract]; omega
theorem getN_le : ∀ f b i x j, getN f b i = some (x, j) → x < 128 ^ f ∧ i < j ∧ j ≤ b.size
  | 0, _, _, _, _, h => by cases h
  | f + 1, b, i, x, j, h => by
    have p : 0 < 128 ^ f := Nat.pow_pos (by omega); have q := (at8 b i).toNat_lt
    unfold getN at h; dsimp only at h; split at h; · cases h
    split at h; · cases h; omega
    split at h
    · next r k e => cases h; have := getN_le f b _ _ _ e; omega
    · cases h
/-- a string is no longer than the bytes that it took -/
theorem getB_le {b i x j} (h : getB b i = some (x, j)) : i + x.size < j ∧ j ≤ b.size := by
  unfold getB at h; split at h
  · next n k e =>
    have := getN_le _ _ _ _ _ e; split at h
    · cases h; have := cut_le b k (k + n); split <;> simp_all <;> omega
    · cases h
  · cases h
theorem getA_le [Cod α] : ∀ n (a : Array α) b i x j, i ≤ b.size → getA n a b i = some (x, j) → x.size = a.size + n ∧ i + n ≤ j ∧ j ≤ b.size
  | 0, _, _, _, _, _, _, h => by cases h; omega
  | n + 1, a, b, i, x, j, _, h => by
    unfold getA at h; split at h; · cases h
    split at h
    · next c => have := getA_le n _ b _ x j c.2 h; simp at this; omega
    · cases h
/-- whatever the item's reader: at most k items, and fewer than the bytes taken -/
theorem getAe_le [Cod α] {k b i j} {x : Array α} (h : getAe k b i = some (x, j)) : x.size ≤ k ∧ i + x.size < j ∧ j ≤ b.size := by
  unfold getAe at h; split at h
  · next n m e =>
    have := getN_le _ _ _ _ _ e; split at h
    · have := getA_le n #[] b m x j (by omega) h; simp at this; omega
    · cases h
  · cases h

open Lean Elab Command Meta in
/-- cod T : instance for a non-recursive inductive type applied to closed arguments -/
elab "cod " ty:term : command => do
  let (cs, src) ← runTermElabM fun _ => do
    let t ← whnfD (← Term.elabType ty)
    let iv ← getConstInfoInduct t.getAppFn.constName!
    let cs ← iv.ctors.mapM fun c => do pure (c, (← getConstInfoCtor c).numFields)
    pure (cs, ty.raw.reprint.getD "")
  let one := cs.length == 1
  let vars (n : Nat) := (List.range n).map fun i => s!"a{i}"
  let puts := cs.zipIdx.map fun ((c, n), k) =>
    let b0 := if one then "b" else s!"(b.push {k})"
    s!"| .{c.getString!} {" ".intercalate (vars n)} => " ++ (vars n).foldl (fun r v => s!"(WalletNet.Cod.put {v} {r})") b0
  let gets := cs.map fun (c, n) =>
    s!"(do " ++ String.join ((vars n).map fun v => s!"let {v} ← WalletNet.Cod.get; ") ++
      s!"pure (.{c.getString!} {" ".intercalate (vars n)} : {src}))"
  let g := if one then gets.head! else
    "WalletNet.byte >>= fun t => " ++ String.join (gets.zipIdx.map fun (s, k) => s!"if t == {k} then {s} else ") ++ "failure"
  let nm := String.ofList (src.toList.filter Char.isAlphanum)
  let arg := if (src.splitOn " ").any (·.trimAscii.toString == "n") then " (n := n)" else ""
  for s in [s!"@[noinline] def put{nm} (x : {src}) (b : ByteArray) : ByteArray := match x with {" ".intercalate puts}",
      s!"@[noinline] def get{nm} : WalletNet.Rd ({src}) := fun b i => ({g} : WalletNet.Rd ({src})) b i",
      s!"instance : WalletNet.Cod ({src}) := ⟨put{nm}{arg}, get{nm}{arg}⟩"] do
    match Parser.runParserCategory (← getEnv) `command s with
    | .ok stx => elabCommand stx
    | .error e => throwError e
end WalletNet
