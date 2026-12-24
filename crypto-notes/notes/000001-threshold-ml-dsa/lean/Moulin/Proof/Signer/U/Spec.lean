import Shared.Games.Signatures.SpecMoulin
import Moulin.Model.Reduction
open Common Moulin.Proof.Chain
noncomputable section
namespace Moulin.Proof.Firm
open Classical Finset Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Gauss (Chal Key selfTarget)
open Common (Game Layer Gains Nothing Sends)
open Common.Hop (lower)
open Shared.Gauss.Numbers (gaussAt coin)
variable (C : Caps) {Q σ : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)

def point (pk : PK) (m : Bytes) (s : Sig) : Prog Q R (Option Bytes) := do
  let ok ← verify hash pk m s; let x ← recompute hash pk m s
  pure (if ok then some (x.1 ++ w1Encode x.2.1) else none)
abbrev Two' := Bytes × Sig × Sig
def spots (pk : PK) (f : Two') : Prog Q R (Option (Bytes × Bool)) := do
  let a ← point hash pk f.1 f.2.1; let b ← point hash pk f.1 f.2.2
  pure (a.bind fun p => b.map fun p' => (p, decide (f.2.1 ≠ f.2.2 ∧ p = p')))
def picked (A : Mat) (mu : Bytes) (wt : Digits) (p : Pick) : Bytes := mu ++ w1Encode (bucket (moved A wt p.k))
abbrev Log := List ((u : Use) × u.Value)
def given (r : Row) (pk : PK) (l : Log) : Log → Prog Q R (List Bytes)
  | [] => pure []
  | ⟨.commit no i m aw sh, w⟩ :: t => do
    let mu ← digest hash pk m; let p ← pickOffset r hash pk.A mu (digits w aw sh); let rest ← given r pk l t
    pure (if ∃ z, ⟨.release no i, z⟩ ∈ l then (p.map (picked pk.A mu (digits w aw sh))).toList ++ rest else rest)
  | _ :: t => given r pk l t
def wins (r : Row) (pk : PK) (l : Log) (f : Two') : Prog Q R Bool := do
  let x ← spots hash pk f; let G ← given hash r pk l l
  pure (decide (∃ y ∈ x, y.1 ∉ G ∨ y.2))

def listing {Q' L : Type} {R' : Q' → Type} (h : (x : Q') → σ → Prog Q R (R' x × σ)) (add : (x : Q') → R' x → σ → L → L)
    (x : Q') (s : σ × L) : Prog Q R (R' x × σ × L) := (fun y => (y.1, y.2, add x y.1 y.2 s.2)) <$> h x s.1
def logged : (x : Call) → x.Reply → (ℕ → Log) → ℕ → Log
  | .under κ (.use u), some v, b => update b κ (⟨u, v⟩ :: b κ)
  | _, _, b => b
structure Plea where (pair : Option (ℕ × Two')) (guesses : List (ℕ × Pair))
def verdict (o : Plea) (l : List KeyState) (b : ℕ → Log) : X Bool := do
  let won ← match o.pair with
    | some (κ, f) => match l[κ]? with
      | some { cls := cls, live := some (pk, _), .. } => wins (fun y => call (Ora.h y)) cls.row pk (b κ) f
      | _ => pure false
    | none => pure false
  pure (won || decide (∃ g ∈ o.guesses, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2))
def firm : Game Unit Call.Reply Plea := .on Ora.law (pure ((), [], fun _ => []))
  (listing (answer C (step C)) fun x v _ => logged x v) fun o s => verdict o s.1 s.2
abbrev Caller := Unit → Prog Call Call.Reply Plea

def toOne (r : ℕ) : Layer Unit Call.Reply Plea Unit Call.Reply Plea :=
  { Chain.toOne C r with last := fun o _ => pure ⟨o.pair.bind fun f => if f.1 = r then some (0, f.2) else none,
      (o.guesses.filter (·.1 = r)).map fun g => (0, g.2)⟩ }
abbrev Claim := Option Two' × List Pair
abbrev Inner := Mat → Prog Ask Ask.Reply Claim
def toCore : Layer Unit Call.Reply Plea Mat Ask.Reply Claim :=
  { Chain.toCore C with last := fun o _ => pure (o.pair.bind fun f => if f.1 = 0 then some f.2 else none,
      (o.guesses.filter (·.1 = 0)).map (·.2)) }

def early (r : Row) (pk : PK) (T : Vec 6 Fq) : (u : Use) → Attempts × Cover → Common.P (Option (u.Value × Attempts × Cover))
  | .commit no i m aw sh, (t, set) => match t.get no i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let mu ← digest (Chain.read set) pk m; let gv ← sample (unif Fp); let acc ← sample (coin (rate r gv))
        let o ← sample (unif (Fin 16 → Out)); let c ← each 16 fun j => sampleInBall <$> Chain.read set (take 48 (o j))
        let Z ← sample (gaussAt (width r.d1) (width r.d2) (centre r τ))
        let w ← (if acc then first c else none).elim (sample (unif _)) fun j => pure (Common.image pk.A Z - scale (c j) T)
        let wt := digits w aw sh; let p := (first c).map fun j => ⟨least r pk.A wt j, take 48 (o j), c j⟩
        pure (some (w, { t.put no i { τ with gn := acc.toNat, gr := gv, y := Z, stage := .opened mu w p } with
          mus := mu :: t.mus }, set.put (points r pk.A mu wt) o))
      else pure none
    | _ => pure none
  | .test no i c, (t, set) => pure <| match t.get no i with
    | some τ@{ stage := .opened mu w p, .. } => some (τ.gr, t.put no i { τ with stage := .gated mu w p c τ.gr }, set)
    | _ => none
  | .release no i, (t, set) => pure <| match t.get no i with
    | some τ@{ stage := .gated _ _ (some p) c _, .. } => if p.c = c then
        some (if τ.gn = 1 then some (modq τ.y.1) else none, t.put no i { τ with stage := .done }, set) else none
    | _ => none
  | u, x => simulate C r pk T u x
abbrev Picks := List ((ℕ × Fin 4) × Bytes)
def noted : (x : Ask) → x.Reply → State → Picks → Picks
  | .use (.commit no i _ aw sh), some w, s, l => match s.tries.get no i with
    | some { stage := .opened mu _ (some p), .. } => ((no, i), picked s.A mu (digits w aw sh) p) :: l
    | _ => l
  | _, _, _, l => l
def New (t : Attempts) (l : Picks) (p : Bytes) : Prop :=
  ∀ e ∈ l, e.2 = p → ∀ τ ∈ t.get e.1.1 e.1.2, ¬ τ.stage matches .done
def Hidden (t : Attempts) (l : Picks) (p : Bytes) : Prop :=
  ∃ e ∈ l.find? (·.2 = p), ∃ τ ∈ t.get e.1.1 e.1.2, τ.gn = 1
def both (set : Cover) (pk : PK) (o : Claim) : Common.P (Option (Bytes × Bool)) := o.1.elim (pure none) (spots (Chain.read set) pk)
def judged (o : Claim) (s : State × Picks) : Common.P Bool := s.1.named.elim (pure false) fun n => do
  let x ← both s.1.set (s.1.pk n.2) o
  if ∃ y ∈ x, New s.1.tries s.2 y.1 then pure (decide (∃ y ∈ x, ¬ Hidden s.1.tries s.2 y.1))
  else if (∃ y ∈ x, y.2) ∨ ∃ g ∈ o.2, Finds s.1.A s.1.T g then sample (coin (131 / 500)) else pure false

def toKey : Layer Mat Ask.Reply Claim (Mat × Vec 6 Fq) Nothing Bool where
  σ := State × Picks
  Z := Bytes
  V _ := Out
  ν _ := unif Out
  first i := pure (i.1, .start i.1 i.2, [])
  host x s := lower (listing (reply (early C)) noted x s)
  last o s := lower (judged o s)
def toShort : Layer Mat Ask.Reply Claim Mat (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq) where
  σ := State
  Z := Empty
  V := Nothing
  ν e := e.elim
  first A := (fun T => (A, .start A T)) <$> sample (unif _)
  host x s := upper (reply (early C) x s)
  last o s := pure (o.1.elim 0 fun f => (f.2.1.z - f.2.2.z, -s.A.app (f.2.1.z - f.2.2.z)))
abbrev Slot := Fin (2 ^ 256)
abbrev Side := Slot × Vec 6 (ZMod 16)
abbrev Marks := Bytes → Option Slot
def Marks.put (s : Marks) (y : Fin 16 → Bytes) (v : Fin 16 → Option Slot) : Marks :=
  (List.finRange 16).foldl (fun T j => update T (y j) (v j)) s
def look (set : Cover) (y : Bytes) : Prog Q R Out := (set y).elim (hash y) pure
structure Kept where (w : Vec 6 Fq) (Z : Pair) (o : Fin 16 → Out) (c : Fin 16 → Chal) (marks : Fin 16 → Option Slot)
variable (fresh : Side → Prog Q R Out)
def round (r : Row) (A : Mat) (T : Vec 6 Fq) (τ : Attempt) (aw : Fin 768 → Fp) (sh : Digits) (set : Cover) (acc : Bool)
    (k : ℕ) : Prog Q R (Option Kept) := do
  let J ← sample (if acc then unif (Option (Fin 16)) else pure none); let v ← sample (unif Out)
  let b ← sampleInBall <$> look hash set (take 48 v); let Z ← sample (gaussAt (width r.d1) (width r.d2) (centre r τ))
  let w ← J.elim (sample (unif _)) fun _ => pure (Common.image A Z - scale b T)
  let wt := digits w aw sh; let a (j : Fin 16) : Slot := .ofNat _ (16 * k + j)
  let o' ← each 16 fun j => fresh (a j, bucket (moved A wt (least r A wt j))); let o := J.elim o' (update o' · v)
  let c ← each 16 fun j => sampleInBall <$> look hash set (take 48 (o j))
  pure (if acc → first c = J then some ⟨w, Z, o, c, fun j => if J = some j then none else some (a j)⟩ else none)
def again {β : Type} (f : ℕ → Prog Q R (Option β)) : (n k : ℕ) → Prog Q R (Option β)
  | 0, _ => pure none
  | n + 1, k => f k >>= fun | some y => pure (some y) | none => again f n (k + 1)
def looping : (x : Ask) → State × Marks → Prog Q R (x.Reply × State × Marks)
  | .use (.commit no i m aw sh), (s, marks) => match s.named, s.tries.get no i with
    | some (cls, rho), some τ@{ stage := .made, .. } => if s.tries.mus.length < C.opens then do
        let r := cls.row; let t := s.tries; let mu ← digest (look hash s.set) (s.pk rho) m
        let gv ← sample (unif Fp); let acc ← sample (coin (rate r gv))
        let z ← again (round hash fresh r s.A s.T τ aw sh s.set acc) 1024 (1024 * t.mus.length)
        pure <| z.elim (some 0, { s with tries := { t.put no i { τ with stage := .opened mu 0 none } with mus := mu :: t.mus } }, marks)
          fun y => let wt := digits y.w aw sh; let p := (first y.c).map fun j => ⟨least r s.A wt j, take 48 (y.o j), y.c j⟩
          (some y.w, { s with
            tries := { t.put no i { τ with gn := acc.toNat, gr := gv, y := y.Z, stage := .opened mu y.w p } with mus := mu :: t.mus }
            set := s.set.put (points r s.A mu wt) y.o }, marks.put (points r s.A mu wt) y.marks)
      else pure (none, s, marks)
    | _, _ => pure (none, s, marks)
  | x, (s, marks) => (fun y => (y.1, y.2, marks)) <$> (reply (early C) x s).via hash
def route (nu : Key) (y : Bytes) : Bytes :=
  if y.length = 48 ∨ y.length = 832 ∧ y.take 32 ≠ List.ofFn nu then y else List.replicate 833 0 ++ y
def standIn (nu : Key) (a : Slot) : Bytes := List.ofFn nu ++ bitPack 256 fun _ : Fin 1 => a.val
def toSis : Layer Mat Ask.Reply Claim (Mat × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) where
  σ := Key × State × Marks
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := (fun nu => (i.1, nu, .start i.1 i.2, fun _ => none)) <$> sample (unif Key)
  host x s := upper ((fun y => (y.1, s.1, y.2)) <$>
    looping C (fun y => call (route s.1 y)) (fun a => call (standIn s.1 a.1 ++ w1Encode a.2)) x s.2)
  last o s := upper <| match s.2.1.named, o.1 with
    | some n, some f => (fun x => ((s.2.2 (x.1 ++ w1Encode x.2.1)).elim x.1 (standIn s.1), x.2.1, f.2.1.z)) <$>
        recompute (look (fun y => call (route s.1 y)) s.2.1.set) (s.2.1.pk n.2) f.1 f.2.1
    | _, _ => pure ([], 0, 0)

def looped : ℝ := 1 / (1 - (16 / 17) ^ 1024)
variable (L : Constants)
def coreBound (v : Gains) (n : ℕ) (B : Inner) : ℝ :=
  let Y8 := 500 / 131 * (Chain.mlwe ((toKey C).run B) + looped ^ C.opens * (selfTarget ((toSis C).run B) + 1 / 2 ^ 256)) +
    Shared.GamesMoulin.Strong.msis ((toShort C).run B) + eKey
  let Y7 := (√(swapped ^ C.opens * Y8 + v.freshE 1 n C.opens eCell) + v.freshX 1 n C.opens eCell) ^ 2
  let N := min C.blocks C.opens
  eMatrix + dithered ^ (4 * C.blocks) *
    ((L.s0 ^ N * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * Y7 ^ (511 / 512 : ℝ) + N * L.eps)
def bound (a : ℝ) (v : Gains) (M : ℕ) (B : Caller) : ℝ := ∑ κ ∈ range C.keys, (eTable + psibar a ^ ((1 + C.resharings) / a) *
  coreBound C L v (34 * C.opens + 68 * M + 278) ((toCore C).run ((toOne C κ).run B)) ^ (1 - 1 / a))
def Bound : Prop := Each fun C L a => C.opens ≤ 2 ^ 200 → ∀ B v M, v.Bounds Call.isOra B → Sends Call.isOra B M →
  (firm C).chance B ≤ bound C L a v M B
def Looped : Prop := ∀ n ≤ 2 ^ 64, looped ^ n ≤ 1 + 1 / 2 ^ 24
end Moulin.Proof.Firm
