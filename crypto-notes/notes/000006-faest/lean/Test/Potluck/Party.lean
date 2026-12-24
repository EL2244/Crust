import Rep3.Spec.Plans
import Rep3.Spec.Simulator
import Rep3.Spec.Circuit
import Test.Potluck.Common
import Test.Potluck.Mutant
/-!
Runs the three-party protocol of `Rep3/Spec/Party.lean` on a small listing. The variable CHEAT names the corrupt party,
which ignores its own checks, and may name a length and a position: the party then flips that bit in each message of
that length to its predecessor, consistently. MUTANT removes a check or the pad of a tag. Both act in the copy of
the definitions that build.py compiles.
usage: party (honest|plain|equivocate|share|fixup|early) (right|stops|wrong)
-/
open Faest Faest.Rep3 Faest.Rep3.Three Test

def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)
def expand (j : Party) (s : Seed) (n : Nat) : Bool :=
  (mix (mix (s.toNat.toUInt64 + j.val.toUInt64) + (n / 64).toUInt64 * 0x9e3779b97f4a7c15) >>> (n % 64).toUInt64) &&& 1 == 1
def seedOf (a : Nat) : Seed := BitVec.ofNat 256 (mix a.toUInt64).toNat

def inp (i : Party) (j : Nat) : Lin := (·.val (.input i j))
def nib (i : Party) : Lin := fun s => total (List.range 4) fun j => K.basis j * s.val (.input i j)
def res (n : Nat) : Lin := (·.val (.result [n]))
def bitsOf (x : Lin) (n : Nat) : List Lin := (List.range n).map fun j s => .ofBool (K.coord (x s) j)
def big (x : Lin) : List Lin := (List.range 128).map fun j s => .ofBool ((x s).val.getLsbD j)
def cst : K := ⟨0x1234567890abcdef1122334455667788⟩

/-- Products in each subfield, a masked product whose published value is used, a coin, a branch and a private output. -/
def L : Listing :=
  .seq [.coin 0, .mask [5] .F16,
    .layer [⟨[1], .F2, inp 1 0, inp 2 0, fun _ => 0, false⟩, ⟨[2], .F4, nib 1, nib 2, fun _ => 0, false⟩,
            ⟨[3], .F16, nib 1, nib 2, nib 0, false⟩, ⟨[4], .big, fun s => cst * nib 1 s, fun s => cst * nib 2 s + 1, fun _ => 0, false⟩],
    .layer [⟨[5], .F16, res 3, nib 1, nib 2, true⟩, ⟨[6], .F2, res 1, (·.val (.coin 0)), fun _ => 0, false⟩], .check] <|
  .step (.opening [(·.val (.coin 0))]) fun v =>
  .step (.opening ([res 1, res 6] ++ bitsOf (res 2) 2 ++ bitsOf (res 3) 4 ++ bitsOf (fun s => s.pub [5] + s.val (.mask [5])) 4 ++
      if v = [true] then big (res 4) else [])) fun _ =>
  .step (.give fun i => if i = 1 then some (bitsOf (res 3) 4) else none) fun _ => .done

def plan (ps : List Product) : Plan := { plainPlan ps with folds := [{k := 2, length := 2}, {k := 2, length := 1}] }
def choice (fixed : Party) (sh : Bool) : Choice := ⟨L, ⟨fixed, fun _ => { shamir _ := sh }, fun before => plan (unchecked before)⟩⟩
def inputs : Party → Nat := fun _ => 4

/-- From the receiver, the number of the message, the message and what the sender has received from each side. -/
abbrev Tamper := Party → Nat → Bits → List Bits → List Bits → Bits
/-- A message that the corrupt party holds back for now. -/
def hold : Bits := [true,false,true,true,false,true,true,true,false]

/-- `Proc.run`, incrementally -/
structure St where
  p : Proc Result
  sent : Bool := false
  (usedP usedN : Nat := 0)
  (toP toN : Array Bits := #[])

partial def St.go (s : St) (p n : Array Bits) : St :=
  match s.p with
  | .round a b wp wn k =>
    let s := if s.sent then s else { s with sent := true, toP := s.toP ++ a.toList, toN := s.toN ++ b.toList }
    if (!wp || s.usedP < p.size) && (!wn || s.usedN < n.size) then
      St.go { s with p := k (if wp then p[s.usedP]! else []) (if wn then n[s.usedN]! else []), sent := false,
                     usedP := s.usedP + wp.toNat, usedN := s.usedN + wn.toNat } p n
    else s
  | _ => s
def St.status (s : St) : Status Result := match s.p with | .done a => .output a | .stop => .stopped | _ => .waiting

def run (c : Option Party) (seed : Nat) (fixed : Party) (sh : Bool) (input : Party → Bits) (t : Tamper) : IO (Array St) := do
  let π := protocol inputs fun _ => choice fixed sh
  let code (i : Party) := π.start expand (seedOf (seed * 10 + 2 * i.val), seedOf (seed * 10 + 2 * i.val + 1)) i [true] (input i)
  let mut S : Array St := #[{p := code 0}, {p := code 1}, {p := code 2}]
  let mut arr : Array (Array Bits) := Array.replicate 9 #[]   -- entry 3 · sender + receiver
  for _ in [0:60] do
    for i in List.finRange 3 do
      let s := (S[i.val]?.getD {p := .stop}).go arr[3 * (i + 2).val + i.val]! arr[3 * (i + 1).val + i.val]!
      S := S.set! i.val s
      for (j, l) in [(i + 2, s.toP), (i + 1, s.toN)] do
        let q := 3 * i.val + j.val
        for (m, idx) in l.toList.zipIdx.drop arr[q]!.size do
          let x := if c = some i then t j idx m arr[3 * (i + 2).val + i.val]!.toList arr[3 * (i + 1).val + i.val]!.toList else m
          if x == hold then break
          arr := arr.modify q (·.push x)
  pure S

def flipB (b : Nat) (m : Bits) : Bits := m.modify b (!·)

/-- For an error `δ` in the product in `K`. The successor does not wait for the corrupt party's reshares, so its tag on the toss `α` of the
first fold comes early. The corrupt party reads the tags as if they had no pad, solves for `α`, and cancels the error in its reshares. -/
def early (c : Party) (seed : Nat) (δ : K) : Tamper := fun j i m p n =>
  let σ (j : Party) := expand j (seedOf (seed * 10 + 2 * j.val) ^^^ seedOf (seed * 10 + 2 * (j + 2).val + 1))
  -- Steps 6, 8 and 10 are the first three tosses.
  let drawn (j : Party) (step : Nat) := block ((choice 0 true).path inputs []) j (σ j) step
  if j = c + 2 ∧ i = 8 then
    match p[3]?, p[4]?, n[7]?, n[9]? with
    | some share₀, some share₁, some tag₁, some tag₂ =>
      let w := element (drawn c 6 .main ⊻ drawn (c + 1) 6 .main ⊻ share₀) 4
      let H := element tag₁ 0 + Three.hash (drawn (c + 1) 8 .keys) (share₁.take 256)
      let keys := drawn (c + 1) 10 .keys
      let hidden := (element tag₂ 0 + H) * (element keys 0 * element keys 16).inverse
      let α := element (drawn c 10 .main ⊻ drawn (c + 1) 10 .main) 0 + hidden
      elements [element m 0, element m 1 + α * w * δ]
    | _, _, _, _ => hold
  else if (j = c + 2 ∧ i = 12) ∨ (j = c + 1 ∧ i = 7) then
    match p[7]?, n[12]? with
    | some a, some b => elements ((List.range 3).map fun l => K.g * element b l + K.g * K.g * element a l)
    | _, _ => hold
  else m

/-- For each honest party: `some true` for the right output, `some false` for a wrong one, `none` for no output. -/
def outcomes (c : Option Party) (seed : Nat) (fixed : Party) (sh : Bool) (t : Tamper) : IO (List (Option Bool)) := do
  let input (i : Party) : Bits := (List.range 4).map fun j => expand i (seedOf (seed + 77)) j
  let N ← run c seed fixed sh input t
  let want (coin : Bool) := L.run (fun _ => coin) (fun _ => 0) (.start fun i j => (input i).getD j false)
  pure <| ((List.finRange 3).filter (c ≠ some ·)).map fun i => match (N[i.val]?.getD {p := .stop}).status with
    | .output r => some (r == (want (r.1.headD false)).to i)
    | _ => none

/-- The product and the inverse as Spec defines them, which build.py replaces by faster code. -/
def slowMul (a b : K) : K := ⟨BitVec.ofNat 128 (pmod (clmul a.val.toNat b.val.toNat) (modulus 128))⟩
def slowInverse (a : K) : K := Nat.repeat (fun x => slowMul (slowMul x a) (slowMul x a)) 127 1

def main : List String → IO Unit
  | [name, expected] => do
    let r (i : Nat) : K := ⟨BitVec.ofNat 128 ((mix i.toUInt64).toNat <<< 64 ||| (mix (i + 9999).toUInt64).toNat)⟩
    unless ((List.range 200).all fun i => r i * r (i + 1) == slowMul (r i) (r (i + 1))) &&
        (List.range 16).all fun i => (nibble i).inverse == slowInverse (nibble i) do
      throw (.userError "the fast arithmetic differs from that of Spec")
    let id : Tamper := fun _ _ m _ _ => m
    let c : Party := Fin.ofNat 3 (cheat.getD 0 0)
    -- To the predecessor, message 12 is step V5. To the successor, 2 is the masked layer, 7 is V5 and 9 the second opening.
    let runs ← match name with
      | "honest" => [1, 2, 3, 4].mapM fun s => outcomes none s (Fin.ofNat 3 s) (s % 2 == 0) id
      | "plain" => [()].mapM fun _ => outcomes (some c) 5 0 true id
      | "equivocate" =>
        (List.finRange 3).mapM fun f => outcomes (some c) 6 f true fun j i m _ _ => if j = c + 1 ∧ i = 2 then flipB 1 m else m
      | "share" => [()].mapM fun _ => outcomes (some c) 7 0 true fun j i m _ _ => if j = c + 1 ∧ i = 9 then flipB 3 m else m
      | "fixup" =>
        [()].mapM fun _ => outcomes (some c) 8 0 true fun j i m p n =>
          if (j = c + 2 ∧ i = 12) ∨ (j = c + 1 ∧ i = 7) then
            match p[7]?, n[12]? with
            | some a, some b => let v := element (m ⊻ a ⊻ b); elements [element m 0, element m 1, element m 2 + v 2 + v 0 * v 1]
            | _, _ => hold
          else m
      | "early" => (List.range' 11 6).mapM fun s => outcomes (some c) s 0 true (early c s ⟨1#128 <<< (cheat.getD 2 7 - 7)⟩)
      | _ => throw (.userError name)
    let verdict := if runs.flatten.contains (some false) then "wrong" else if runs.all (·.contains none) then "stops"
      else if runs.flatten.contains none then "mixed" else "right"
    check s!"{name} {verdict}, cheat {cheat}, mutation: {(← IO.getEnv "MUTANT").getD "none"}" (verdict == expected)
  | _ => throw (.userError "usage")
