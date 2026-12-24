import Selection.Spec.HiddenKinds
/-! # Small signers, to test the lemma on hidden calls -/
namespace Selection.HiddenToy
open Faest
open Faest.Prog hiding pure bind

abbrev O (n : Nat) : Sig := ⟨CipherQ n n, fun _ => BitVec n⟩

def cipher (n : Nat) : CipherIn (O n) n n where
  asks := some
  block _ a := a
  fns E := E.answer
  block_fns _ _ _ h := Option.some.inj h ▸ rfl
  fns_congr _ _ _ h := Option.some.inj h

variable {n : Nat}

def enc (k x : BitVec n) : Prog (O n) (BitVec n) := ask (S := O n) (.enc k x)

/-- A scheme of which only the public part of a presignature matters. -/
abbrev scheme (n : Nat) (pub : Prog (O n) (List (BitVec n))) : Scheme where
  lam := n
  O := O n
  PK := Unit
  Pub := List (BitVec n)
  Ch := Unit
  Signature := Unit
  r := 0
  k := 0
  l := 0
  d := 0
  γ := 0
  c := 0
  h := 0
  gen := pure ((), #v[])
  pre _ _ := do pure (← pub, #v[], #v[])
  link _ _ _ v := v
  place _ x := x
  place_link _ _ _ _ _ _ := rfl
  sel _ := pure none
  sel_det _ := trivial
  rows _ := []
  enc _ _ _ _ _ := pure ()
  verify _ _ _ := pure false

variable {pub : Prog (O n) (List (BitVec n))}

def triple (x : List (BitVec n)) : (scheme n pub).Triple := (x, #v[], [])
def simOf (p : Prog Sig.empty (List (BitVec n))) : (scheme n pub).Simulator := fun _ _ => do pure (triple (← coinsOnly p))
def blocks (n m : Nat) : Prog Sig.empty (List (BitVec n)) := do pure (← vec (bits n) m).toList

/-! ## Seeds as keys -/

/-- The values of the cipher at the labels, under a uniform key. -/
def keyed (labels : List (BitVec n)) : Prog (O n) (List (BitVec n)) := do mapList (enc (← bits n)) labels

def keyedT (labels : List (BitVec n)) : Transcripts (scheme n (keyed labels)) n n where
  Coins := BitVec n
  Seen := List (BitVec n)
  Further := BitVec n
  coins _ := bits n
  real _ _ _ k := do pure (triple (← mapList (enc k) labels))
  seen _ := blocks n labels.length
  further _ := bits n
  hybrid _ _ _ v := pure (triple v)
  hidden _ _ v k := List.zipWith (⟨k, ·, ·⟩) labels v
  roots _ _ _ k := k

def test (P : List (BitVec n) → Prog (O n) Bool) : (scheme n pub).Distinguisher := fun _ sessions =>
  P (sessions.flatMap (·.2.1))

def adv (sim : (scheme n pub).Simulator) (qp : Nat) (D : (scheme n pub).Distinguisher) : Rat :=
  icm fun E => (scheme n pub).advZk ((cipher n).fns E) sim qp D

def clash (T : Transcripts (scheme n pub) n n) (qp : Nat) (D : (scheme n pub).Distinguisher) : Rat :=
  icm fun E => T.clashProb (cipher n) E qp D

/-! ## Signers without hidden calls -/

def plainT (coins seen further : Prog Sig.empty (List (BitVec n))) (out : List (BitVec n) → List (BitVec n)) :
    Transcripts (scheme n (do pure (out (← coinsOnly coins)))) n n where
  Coins := List (BitVec n)
  Seen := List (BitVec n)
  Further := List (BitVec n)
  coins _ := coins
  real _ _ _ ρ := pure (triple (out ρ))
  seen _ := seen
  further _ := further
  hybrid _ _ _ v := pure (triple v)
  hidden _ _ _ _ := []
  roots _ _ v _ := v

def isZero : (scheme n pub).Distinguisher := test fun x => pure (x == [0])

/-! ## Two kinds of sessions: with a key, or with uniform blocks -/

def kindPre (labels : List (BitVec n)) : Bool → Unit → Vector (GF n) 0 → Prog (O n) (scheme n (keyed labels)).Presig
  | true => (scheme n (keyed labels)).pre
  | false => fun _ _ => do pure (← coinsOnly (blocks n labels.length), #v[], #v[])

def kindVariant (labels : List (BitVec n)) : Bool → (keyedT labels).Variant
  | true => let T := keyedT labels; ⟨T.Coins, T.coins, T.real, T.hidden, T.roots⟩
  | false =>
    { Coins := List (BitVec n) × BitVec n
      coins _ := do pure (← blocks n labels.length, ← bits n)
      real _ _ _ ρ := pure (triple ρ.1)
      hidden _ _ _ _ := []
      roots _ _ v k := (v, k) }

def askApart (kind : Bool) : (scheme n pub).Asker Bool := fun _ =>
  .query (.session kind) fun r => pure (r.any fun s => s.2.1[0]? != s.2.1[1]?)

end HiddenToy
open Faest HiddenToy

/-- The suppositions hold, and the bound is small. -/
def KeyedFits : Prop := ∀ n (labels : List (BitVec n)),
  (keyedT labels).Fit (cipher n) (simOf (blocks n labels.length)) ∧
  (labels.Nodup → ∀ (qp q : Nat) D, (∀ s, (D () s).AtMost (fun _ => true) q) →
    clash (keyedT labels) qp D ≤ (qp * q + qp ^ 2 + qp * labels.length ^ 2) / 2 ^ n)

/-- The bound is met by two hidden calls with one output. -/
def KeyedTight : Prop := ∀ n, 0 < n →
  let D := test fun x => pure (x[0]? != x[1]?)
  adv (simOf (blocks n 2)) 1 D = 1 / 2 ^ n ∧ clash (keyedT [0, 1]) 1 D = 1 / 2 ^ n

/-- The calls of the distinguisher count: it guesses the key. -/
def KeyedGuess : Prop := ∀ n,
  let D := test fun x => do pure (x == [← enc 0 0])
  adv (simOf (blocks n 1)) 1 D = (1 - 1 / 2 ^ n) / 2 ^ n ∧ clash (keyedT [0]) 1 D = 1 / 2 ^ n

/-- Clashes between sessions count, and so do equal labels. -/
def KeyedPairs : Prop := ∀ n,
  let D₂ := test fun x => pure (x[0]? == x[1]?)
  let D₁ := test fun x => pure (x[0]? == x[1]?)
  adv (simOf (blocks n 1)) 2 D₂ = (1 - 1 / 2 ^ n) / 2 ^ n ∧ clash (keyedT [0]) 2 D₂ = 1 / 2 ^ n ∧
  adv (simOf (blocks n 2)) 1 D₁ = 1 - 1 / 2 ^ n ∧ clash (keyedT [0, 0]) 1 D₁ = 1

/-- Each of the last three suppositions is needed: the other four hold, nothing clashes, and the worlds are far apart. -/
def SuppositionsNeeded : Prop := ∀ n E pk w ch,
  let C := cipher n
  let one := blocks n 1
  let zero : Prog Sig.empty (List (BitVec n)) := pure [0]
  let nothing : Prog Sig.empty (List (BitVec n)) := pure []
  (let T := plainT one one nothing fun _ => [0]
   let D := isZero
   T.RealLaw C E pk w ch ∧ T.IdealLaw C (simOf one) E pk w ch ∧ T.Unique E pk w ch ∧ T.Count E pk w ch ∧
     clash T 1 D = 0 ∧ adv (simOf one) 1 D = 1 - 1 / 2 ^ n) ∧
  (let T := plainT one zero one id
   let D := isZero
   T.RealLaw C E pk w ch ∧ T.IdealLaw C (simOf zero) E pk w ch ∧ T.Yields C E pk w ch ∧ T.Count E pk w ch ∧
     clash T 1 D = 0 ∧ -adv (simOf zero) 1 D = 1 - 1 / 2 ^ n) ∧
  (let T := plainT zero one nothing id
   let D := isZero
   T.RealLaw C E pk w ch ∧ T.IdealLaw C (simOf one) E pk w ch ∧ T.Yields C E pk w ch ∧ T.Unique E pk w ch ∧
     clash T 1 D = 0 ∧ adv (simOf one) 1 D = 1 - 1 / 2 ^ n)

/-- The suppositions for several kinds hold, the kind that is named is served, and requests beyond `qp` are refused. -/
def KindsToy : Prop := ∀ n,
  (∀ labels kind, ((keyedT labels).vary (kindVariant labels kind) (kindPre labels kind)).Fit (cipher n)
      (simOf (pub := keyed labels) (blocks n labels.length)) ∧
    ∀ pk w v β, ((kindVariant labels kind).hidden pk w v β).Sublist ((keyedT labels).hidden pk w v β)) ∧
  let adv qp kind := icm fun E => (scheme n (keyed [0, 1])).advAsk ((cipher n).fns E) (kindPre [0, 1])
    (simOf (blocks n 2)) qp (askApart kind)
  0 < n → adv 1 true = 1 / 2 ^ n ∧ adv 1 false = 0 ∧ adv 0 true = 0

end Selection
