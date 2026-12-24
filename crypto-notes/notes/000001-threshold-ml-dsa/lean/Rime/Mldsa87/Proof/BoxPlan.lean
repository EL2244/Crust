import Rime.Mldsa87.Proof.BoxSpec
/-! # The stamped form: the games between the box and the ideal box

held' holds vectors and heads (Tokens.Head), and serves both sides of the step to the gadget. staged holds images, and
draws all flags and sums of a session with a full slot at its first answer. With Tokens.Jump and Ideal.Ends, the
claims at the end are the steps of the proof of Box.Bound. -/
open Rime.Lemmas.OneRound Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Tokens (Head realHead lateHead drawn)
open Rime.Mldsa87.Constants (wide onCoset centre gaussAt flagLaw)
open Rime.Constants (coin)
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {κ : Type} (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
/-- The tables of these games, with one point for the digits and session identifier of an entry and one for its offsets. -/
inductive Deep (ρ : Row) (W : World ρ.n)
  | f (y : Bytes) | gm (h : B 55) | entry (tk : Fin W.qC) (mu : Dig) | offsets (tk : Fin W.qC) (mu : Dig)
abbrev Deep.Ans : Deep ρ W → Type | f _ => Out | gm _ => B 9 | entry .. => Mixes ρ × Dig | offsets .. => Fin ρ.K → Offsets
def Deep.law : (z : Deep ρ W) → PMF z.Ans | f _ | gm _ | entry .. | offsets .. => unif _
abbrev D (ρ : Row) (W : World ρ.n) := Prog (Deep ρ W) Deep.Ans
def deep (z : Deep ρ W) : D ρ W z.Ans := call z
/-- The calls that all these games answer alike. -/
def common : (x : Call ρ W) → Front ρ W κ → D ρ W (x.Reply × Front ρ W κ)
  | .f y, s => (·, s) <$> deep (.f y)
  | .gm h, s => (·, s) <$> deep (.gm h)
  | .ct tk mu, s => (·, s) <$> if (s.book.slots tk).isSome then (·.2) <$> deep (.entry tk mu) else pure 0
  | .digits tk mu k, s => (·, s) <$> if (s.book.slots tk).isSome then (·.1 k) <$> deep (.entry tk mu) else pure 0
  | .offset tk mu k, s => (·, s) <$>
      if (s.book.slots tk).isSome then (· k) <$> deep (.offsets tk mu) else pure (Classical.arbitrary _)
  | .tries, s => pure s.tries
  | .deal img, s => pure (s.deal C' img)
  | .load i E, s => pure (s.load C' i E)
  | .activate tk total lists, s => pure (s.activate tk total lists)
  | .commit .., s | .ask .., s | .askOff .., s => pure (none, s)
/-- The start, which is lost unless the matrix meets the guard. -/
def opening (exact : Bool) (guard : Mat → Prop) (x : κ) : D ρ W ((Key × Mat) × Front ρ W κ) := do
  let i ← sample (unif (Key × Mat)); let r ← sample (count (Gs ρ W))
  let s ← sample (if exact then ρ.dist.exact else ρ.dist.given)
  pure (i, ⟨⟨i.1, i.2, r, s⟩, false, none, fun _ => none, decide (¬ guard i.2), .empty, x⟩)
/-- The digits of an entry, if it passes the checks of an ask. -/
def tested (tk : Fin W.qC) (mu : Dig) : D ρ W (Option (Mixes ρ)) := do
  let g ← deep (.gm (head mu)); let e ← deep (.entry tk mu)
  pure (if Named tk mu g ∧ low ρ.wb e.2 ∧ narrow e.1 then some e.1 else none)
/-- The challenge inputs and picks of an entry. -/
def picked (A : Mat) (total : Parts ρ) (tk : Fin W.qC) (mu : Dig) (u : Mixes ρ) :
    D ρ W ((Fin ρ.K → Bytes) × (Fin ρ.K → Option Pick)) := do
  let x := points A total mu (← deep (.offsets tk mu)) u
  pure (x, ← each ρ.K fun k => Stamped.pick (fun y => deep (.f y)) ρ.filt (x k))

/-- The vectors of commitments that are not eligible, the heads of eligible ones, and the responses before the masks. -/
structure Kept (ρ : Row) (W : World ρ.n) where
  (body : Fin W.qC → Body ρ) (head : Fin W.qC → Head ρ) (bares : Fin W.qC → Fin ρ.K → Vec 7 Fq)
def holding (exact : Bool) (H : Mat → PMF (Head ρ)) (serves : Mldsa87.Bound 13 → Prop) :
    (x : Call ρ W) → Front ρ W (Kept ρ W) → D ρ W (x.Reply × Front ρ W (Kept ρ W))
  | .commit i S, s => match s.fresh i S with
    | some n => do
      if ← sample (voidLaw ρ) then pure (none, { s with book := s.book.made n none }) else
        let s := { s with book := s.book.made n (some (i, S)) }
        if Leads i S then (fun h => (some (h.d, fun a => encode ρ.nu (h.D a)),
          { s with lost := decide (¬ ∀ k, serves (h.d k)), x := { s.x with head := update s.x.head n h } })) <$> sample (H s.k.A)
        else (fun b => (some (shown s.k.A b), { s with x := { s.x with body := update s.x.body n b } })) <$> sample (bodies ρ exact)
    | none => pure (none, s)
  | .ask n tk mu, s => match (s.book.may n tk mu).filter fun _ => ¬ s.lost with
    | some (i, a) => do (← tested tk mu).elim (pure (none, s)) fun u => do
        let v ← sample ((if n = tk then s.x.head tk else realHead s.k.A (s.x.body n)).late u)
        v.elim (pure (some none, { s with book := s.book.stop n })) fun v => do
          let p ← picked s.k.A a.total tk mu u
          (fun r => (some (some r.1), { s with book := r.2.1, x := { s.x with bares := r.2.2 } })) <$>
            sample (respond s.book s.x.bares n a (tk, mu) (s.share i a.S) v p.1 p.2)
    | none => pure (none, s)
  | .askOff n ct c, s => match (s.book.mayOff n ct).filter fun _ => ¬ s.lost with
    | some (i, S) => do
      if ← sample (abortLaw ρ) then pure (some none, { s with book := s.book.stop n }) else
        (fun f => (some (some f), { s with book := s.book.note n (.inr ct) f })) <$>
          sample (flags (fun k => (c k).filter (admissible ρ.filt)) (s.share i S) (s.x.body n).x)
    | none => pure (none, s)
  | x, s => common C' x s
/-- The game in which exact picks the exact laws, H is the law of heads, and a cell that is not served loses the game. -/
def held' (exact : Bool) (guard : Mat → Prop) (H : Mat → PMF (Head ρ)) (serves : Mldsa87.Bound 13 → Prop) :
    Game (Key × Mat) (Call.Reply (ρ := ρ) (W := W)) (Dig × Bytes) :=
  .on Deep.law (opening exact guard ⟨fun _ => ⟨0, 0, 0⟩, fun _ => ⟨0, 0, fun _ => pure none⟩, 0⟩) (holding C' exact H serves)
    fun o s => s.ending (fun y => deep (.f y)) o
/-- The heads of real commitments. -/
abbrev real (ρ : Row) (exact : Bool) (A : Mat) : PMF (Head ρ) := (bodies ρ exact).map (realHead A)

/-- real has the true laws given the images. near draws the image and the free part first. ideal has the simulator's laws
for each signer. peeled draws one sum, with coins on the grid. -/
inductive Law | real | near | ideal | peeled deriving DecidableEq
def free (ρ : Row) : PMF Pair := gaussAt √ρ.vx1 √ρ.vx2 0
def nonce (ρ : Row) : PMF (Pair × Pair) := (wide 1 ρ.V 0).bind fun x => (free ρ).map (x, ·)
/-- The images that nonce k of a commitment may have, under the digits u. -/
def Img.cell (A : Mat) (k : Fin ρ.K) (u : Digits ρ) : Img ρ → Vec 8 Fq → Prop
  | .plain _ w, v => v = w k | .lead _ d, v => encode 13 (v - mix u (O.gad A)) = d k | .mute, _ => True
variable (l : Law) (A : Mat) (c : Challenge)
def imageLaw (ρ : Row) (l : Law) (A : Mat) : PMF (Vec 8 Fq) :=
  if l = .real then (nonce ρ).map fun z => image A (z.1 + z.2) else unif _
/-- A core around m and a free part, with the image of their sum in Y. -/
def member (ρ : Row) (l : Law) (A : Mat) (Y : Vec 8 Fq → Prop) (m : RealPair) : PMF (Pair × Pair) :=
  if l = .real then given (nonce ρ) fun z => Y (image A (z.1 + z.2))
  else (given (unif _) Y).bind fun w => (free ρ).bind fun g => (onCoset A (wide 1 ρ.V m) (w - image A g)).map (·, g)
/-- The law of one flag. -/
def flag (ρ : Row) (l : Law) (A : Mat) (c : Challenge) (N : Pair) (Y : Vec 8 Fq → Prop) : PMF Bool := match l with
  | .ideal => coin (1 / ρ.M) | .peeled => coin ρ.rate | _ => (member ρ l A Y 0).bind fun z => flagLaw ρ.Z ρ.L ρ.lnMZ c N z.1
/-- The sum of the signers' cores and free parts at a release, under the simulator's laws. -/
def released (H : Finset (Fin ρ.n)) (N : Fin ρ.n → Pair) (Y : Fin ρ.n → Vec 8 Fq → Prop) : PMF Pair :=
  if l = .ideal then (each ρ.n fun j => if j ∈ H then member ρ l A (Y j) (centre ρ.L c (N j)) else pure 0).map
    fun z => ∑ j ∈ H, ((z j).1 + (z j).2)
  else given (sumLaw ρ #H c (∑ j ∈ H, N j)) fun y => ∃ w : Fin ρ.n → Vec 8 Fq, (∀ j ∈ H, Y j (w j)) ∧ image A y = ∑ j ∈ H, w j
/-- The flags of the signers H, and the sum of their cores and free parts if all flags are set. -/
def planLaw (H : Finset (Fin ρ.n)) (N : Fin ρ.n → Pair) (Y : Fin ρ.n → Vec 8 Fq → Prop) : PMF ((Fin ρ.n → Bool) × Option Pair) :=
  if l = .real ∨ l = .near then (each ρ.n fun j => if j ∈ H then member ρ l A (Y j) 0 else pure 0).bind fun z =>
    (each ρ.n fun j => if j ∈ H then flagLaw ρ.Z ρ.L ρ.lnMZ c (N j) (z j).1 else pure false).map fun f =>
      (f, if ∀ j ∈ H, f j then some (∑ j ∈ H, ((z j).1 + (z j).2)) else none)
  else (each ρ.n fun j => if j ∈ H then flag ρ l A c (N j) (Y j) else pure false).bind fun f =>
    if ∀ j ∈ H, f j then (released l A c H N Y).map fun y => (f, some y) else pure (f, none)
/-- For each attempt, the signers' flags and the sum of their responses before the masks. -/
abbrev Plan (ρ : Row) := Fin ρ.K → (Fin ρ.n → Bool) × Option (Vec 7 Fq)
structure Staged (ρ : Row) (W : World ρ.n) where (img : Fin W.qC → Img ρ) (plan : Fin W.qC × Dig → Option (Plan ρ))
/-- The plan of an entry with the digits u and the picks p. -/
def planned (s : Front ρ W (Staged ρ W)) (a : Slot ρ W) (u : Mixes ρ) (p : Fin ρ.K → Option Pick) : PMF (Plan ρ) :=
  each ρ.K fun k => (p k).elim (pure (fun _ => false, none)) fun y =>
    (planLaw l s.k.A y.c (honest a.S) (s.share · a.S) fun j => ((a.mates j).elim .mute s.x.img).cell O s.k.A k (u k)).map fun r =>
      (r.1, r.2.map fun z => modq z.1 + a.mixed s.x.img (u k) +
        scale y.c ((ρ.L : Fq)⁻¹ • modq (∑ j ∈ honest a.S, s.share j a.S).1))
/-- The answer of commitment n on an entry, from the plan if the slot is full. -/
def reply (s : Front ρ W (Staged ρ W)) (n tk : Fin W.qC) (mu : Dig) (i : Fin ρ.n) (a : Slot ρ W) (u : Mixes ρ)
    (x : Fin ρ.K → Bytes) (p : Fin ρ.K → Option Pick) : PMF ((Call.ask n tk mu : Call ρ W).Reply × Front ρ W (Staged ρ W)) :=
  if (a.full s.x.img tk).isSome then ((s.x.plan (tk, mu)).elim (planned O l s a u p) pure).map fun q =>
    let b := s.book.give n a (.inl (tk, mu)) (fun k => (q k).1 i) x
    (some (some fun k => ((q k).1 i, if b.Released a (.inl (tk, mu)) k then (q k).2 else none)),
      { s with book := b, x := { s.x with plan := update s.x.plan (tk, mu) (some q) } })
  else (each ρ.K fun k => (p k).elim (pure false) fun y =>
      flag ρ l s.k.A y.c (s.share i a.S) ((s.x.img n).cell O s.k.A k (u k))).map fun f =>
    (some (some fun k => (f k, none)), { s with book := s.book.note n (.inl (tk, mu)) f })
def staging : (x : Call ρ W) → Front ρ W (Staged ρ W) → D ρ W (x.Reply × Front ρ W (Staged ρ W))
  | .commit i S, s => match s.fresh i S with
    | some n => do
      if ← sample (voidLaw ρ) then pure (none, { s with book := s.book.made n none }) else
        (fun r => (some r.1, { s with
          book := s.book.made n (some (i, S)), lost := decide (Leads i S ∧ ¬ ∀ k, O.serves (r.1.1 k))
          x := { s.x with img := update s.x.img n r.2 } })) <$> sample (makeLaw O s.k.A (imageLaw ρ l s.k.A) (Leads i S))
    | none => pure (none, s)
  | .ask n tk mu, s => match (s.book.may n tk mu).filter fun _ => ¬ s.lost with
    | some (i, a) => do (← tested tk mu).elim (pure (none, s)) fun u => do
        if ← sample ((s.x.img n).stops O) then pure (some none, { s with book := s.book.stop n }) else do
          let p ← picked s.k.A a.total tk mu u
          sample (reply O l s n tk mu i a u p.1 p.2)
    | none => pure (none, s)
  | .askOff n ct c, s => match (s.book.mayOff n ct).filter fun _ => ¬ s.lost with
    | some (i, S) => do
      if ← sample (abortLaw ρ) then pure (some none, { s with book := s.book.stop n }) else
        (fun f => (some (some f), { s with book := s.book.note n (.inr ct) f })) <$>
          sample (each ρ.K fun k => ((c k).filter (admissible ρ.filt)).elim (pure false) fun c =>
            flag ρ l s.k.A c (s.share i S) ((s.x.img n).cell O s.k.A k 0))
    | none => pure (none, s)
  | x, s => common C' x s
/-- The matrix is good in both senses that the proof uses. -/
def Both (ρ : Row) (A : Mat) : Prop := Lat.Good ρ.V A ∧ Good A
/-- The game that holds images, under the law l. -/
def staged : Game (Key × Mat) (Call.Reply (ρ := ρ) (W := W)) (Dig × Bytes) :=
  .on Deep.law (opening true (Both ρ) ⟨fun _ => .mute, fun _ => none⟩) (staging C' O l) fun o s => s.ending (fun y => deep (.f y)) o

def Each (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Gs ρ W) → ∀ (Cn : Type) [Fintype Cn] [Nonempty Cn], Opener ρ Cn →
    Caller ρ W → Prop) : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) (Cn : Type) [Fintype Cn] [Nonempty Cn]
  (O : Opener ρ Cn) B, ρ.Fine → W.C ⊆ C'.1 → W.qC ≤ 2 ^ 68 → O.Ok → P ρ W C' Cn O B
/-- The redraw costs 1 / passRate, and the hidden piece may be drawn at the start. -/
def Early : Prop := Each fun ρ W C' _ _ _ _ B =>
  (box ρ W C').chance B ≤ 1 / passRate (Gs ρ W) * (held' C' false (fun _ => True) (real ρ false) fun _ => True).chance B
/-- A further guard on the matrix costs the chance that it fails. -/
def Guards : Prop := Each fun _ _ C' _ _ _ _ B => ∀ exact (G G' : Mat → Prop) H serves (ε : ℝ), 0 ≤ ε →
  chance (unif Mat) (¬ G' ·) ≤ .ofReal ε →
  (held' C' exact G H serves).chance B ≤ (held' C' exact (fun A => G A ∧ G' A) H serves).chance B + ε
/-- Exact Gaussians in place of the sampler, at the order 16,384. -/
def Samples : Prop := Each fun ρ W C' _ _ _ _ B => ∀ G, (held' C' false G (real ρ false) fun _ => True).chance B ≤
  Real.exp (ρ.lossS W.qC) * (held' C' true G (real ρ true) fun _ => True).chance B ^ (1 - 1 / 16384 : ℝ)
/-- With exact laws and the guard of a good matrix, the game held' is the game of commitments under toTokens. -/
def Fronts : Prop := Each fun ρ _ C' _ _ _ _ B => ∀ H serves,
  (held' C' true (Lat.Good ρ.V) H serves).chance B = (drawn H serves).chance ((toTokens C').run B)
/-- Nonces may be drawn late and plans early. -/
def Lates : Prop := Each fun ρ _ C' _ _ _ O B =>
  (held' C' true (Both ρ) (lateHead O) O.serves).chance B ≤ (staged C' O .real).chance B
/-- Images become uniform, at the factor spread. -/
def Images : Prop := Each fun ρ W C' _ _ _ O B => (staged C' O .real).chance B ≤ spread ρ W * (staged C' O .near).chance B
/-- Ideal rejection, at each order a from 2 on. -/
def Rejects : Prop := Each fun ρ W C' _ _ _ O B => ∀ a : ℝ, 2 ≤ a → (staged C' O .near).chance B ≤
  Real.exp (ρ.loss #W.C W.qS a / a) * (staged C' O .ideal).chance B ^ (1 - 1 / a)
/-- One sum and coins on the grid, at the factor peel. -/
def Peels : Prop := Each fun ρ W C' _ _ _ O B => (staged C' O .ideal).chance B ≤ peel ρ W * (staged C' O .peeled).chance B
/-- The chance in the last game is at most the chance in the ideal box under toIdeal. -/
def Joins : Prop := Each fun _ W C' _ _ _ O B =>
  (staged C' O .peeled).chance B ≤ (Ideal.world W.qC O true true .first .given).chance ((toIdeal C' O).run B)
end Rime.Mldsa87.Box
