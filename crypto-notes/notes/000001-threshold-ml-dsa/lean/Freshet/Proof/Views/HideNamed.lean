import Freshet.Proof.Views.HideVia
/-! # Two locks: the named game

The named game answers the step's lock calls (`stepL`) so that the free parts of the views are read only through
functionals, by the lock of `Lin`:
* An honest call of `G` at a lock point is answered by a table of *names* (the kind, the digest and the party), not by
  the point, so it reads no element of the lock. When a name is made, the points of the adversary's earlier calls with
  that name are guesses of the name's scalar, unless the scalar is fixed by the rows read so far, in which case the
  name takes the value of the point with the true element, if the table has it.
* The adversary's call at the point of a name that exists is a guess of the name's scalar, or, when the rows fix the
  scalar, the name's value if the element is true.
* Before the vote that makes a digest full, each salt point of that digest in the table, and each check point with no name, is a guess of its key.
* The tables raise a flag of collision when a new digest, multiplier or check value meets an old one where the game
  would tell them apart.
Rows and the key of a full digest are reads. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- A name: a kind, a digest and an honest party. -/
abbrev NameK (St : Setting) := LLab St × Dig × Fin St.N
/-- The state of the named game's tables: the points, the names with their view and multipliers, the known parts,
the salt points already guessed, and the flag of collision. -/
structure NB (St : Setting) where
  (T : PTab St) (TN : (n : NameK St) → Option (n.1.Ans × ℕ × (Fin 2 → St.F))) (ψs : ℕ → Option (Known St))
  (marked : Set (GIn St)) (coll : Prop)
def NB.empty : NB St := ⟨fun _ => none, fun _ => none, fun _ => none, ∅, False⟩

/-- The calls to the named game's tables. -/
inductive ZB (St : Setting)
  | snap | pt (z : Point St) | mkName (n : NameK St) (v : ℕ) (α : Fin 2 → St.F) (copy : Option n.1.Ans)
  | mark (ms : Set (GIn St)) | dealK (v : ℕ) (ψ : Known St)
abbrev ZB.Reply : ZB St → Type
  | .snap => NB St | .pt z => z.Ans | .mkName n .. => n.1.Ans | .mark _ => Unit | .dealK .. => Unit

/-- The law of a name's value: that of its points. -/
def nameLaw : (lab : LLab St) → PMF lab.Ans
  | .tag .. => unif St.Tag | .check => unif (Fin 32 → Fin 256) | .key => unif (Fin 24 → Fin 256) | .pad => unif (Share St)
/-- A new value at a point meets an old one where the game tells them apart: two table digests, two digests, two
multipliers, or a check and the name of its digest and party. -/
def newColl (σ : NB St) : (z : Point St) → z.Ans → Prop
  | .g (.table ex es), a => ∃ ex' es', (ex', es') ≠ (ex, es) ∧ σ.T (.g (.table ex' es')) = some a
  | .g (.digest b), a => ∃ b', b' ≠ b ∧ σ.T (.g (.digest b')) = some a
  | .g (.mult d), a => ∃ d', d' ≠ d ∧ σ.T (.g (.mult d')) = some a
  | .g (.check d j _), a => ∃ v α, σ.TN (.check, d, j) = some (a, v, α)
  | _, _ => False
/-- The view of a digest, from a block of it in the table. -/
def digViewOf (σ : NB St) (dig : Dig) : Option ℕ :=
  if h : ∃ b, σ.T (.g (.digest b)) = some dig then some (St.view ((Classical.choose h).drop 64)) else none
/-- A new name's value meets a check of the same digest and party. -/
def nameColl (σ : NB St) : (n : NameK St) → n.1.Ans → Prop
  | (.check, d, j), a => ∃ e, σ.T (.g (.check d j e)) = some a
  | _, _ => False

variable (St)
/-- **The named game's tables.** -/
def hostNB : (c : ZB St) → NB St → PMF (c.Reply × NB St)
  | .snap, σ => .pure (σ, σ)
  | .pt z, σ => match σ.T z with
    | some a => .pure (a, σ)
    | none => (Point.law z).map fun a => (a, { σ with T := update σ.T z (some a), coll := σ.coll ∨ newColl σ z a })
  | .mkName n v α copy, σ => match σ.TN n with
    | some (a, _, _) => .pure (a, σ)
    | none => match copy with
      | some c => .pure (c, { σ with TN := update σ.TN n (some (c, v, α)) })
      | none => (nameLaw n.1).map fun a =>
          (a, { σ with TN := update σ.TN n (some (a, v, α)), coll := σ.coll ∨ nameColl σ n a })
  | .mark ms, σ => .pure ((), { σ with marked := σ.marked ∪ ms })
  | .dealK v ψ, σ => .pure ((), { σ with ψs := fun w => if w = v ∧ σ.ψs w = none then some ψ else σ.ψs w })
variable {St}

/-- The programs of the named game: calls to its tables, and to the lock. -/
abbrev ON (St : Setting) := Prog (ZB St ⊕ Lin.LCall St.F (Free St) ℕ) (Two ZB.Reply Lin.LCall.Reply)

/-- The value at the point of a kind with element `e`, if the table holds it. -/
def nameCopy (σ : NB St) : (lab : LLab St) → Dig → Fin St.N → St.F → Option lab.Ans
  | .tag b j, dig, i, e => σ.T (.g (.tag dig b i j e)) | .check, dig, i, e => σ.T (.g (.check dig i e))
  | .key, dig, i, e => σ.T (.g (.key dig i e)) | .pad, dig, i, e => σ.T (.g (.pad dig i e))
/-- The known part of a kind's element at party `i`, for the known parts of view `v`. -/
def knownOf (σ : NB St) (v : ℕ) (lab : LLab St) (α : Fin 2 → St.F) (i : Fin St.N) : St.F :=
  match σ.ψs v with
  | some ψ => elemOf ψ 0 lab.second α (ptOf lab.at) i
  | none => 0
/-- The scale of a kind's scalar in its element at party `i`. -/
def zcOf (lab : LLab St) (i : Fin St.N) : St.F := Zc (ptOf lab.at) * Zc (St.x i)

/-- An honest call of `G` at a lock point, by name. -/
def namedB (v : ℕ) (α : Fin 2 → St.F) (lab : LLab St) (dig : Dig) (i : Fin St.N) : ON St lab.Ans := do
  let σ ← call (Sum.inl ZB.snap)
  match σ.TN (lab, dig, i) with
  | some (a, _, _) => pure a
  | none =>
    let k := lockFun lab.second α (ptOf lab.at)
    let kn := knownOf σ v lab α i
    if zcOf lab i = 0 then call (Sum.inl (ZB.mkName (lab, dig, i) v α (nameCopy σ lab dig i kn)))
    else do
      let det ← call (Sum.inr (Lin.LCall.span v k))
      if det then do
        let L ← call (Sum.inr (Lin.LCall.read v k))
        call (Sum.inl (ZB.mkName (lab, dig, i) v α (nameCopy σ lab dig i (kn + zcOf lab i * L))))
      else do
        let es := (univ : Finset St.F).filter fun e => (nameCopy σ lab dig i e).isSome
        es.toList.forM fun e => call (Sum.inr (Lin.LCall.guess v k ((e - kn) / zcOf lab i)))
        call (Sum.inl (ZB.mkName (lab, dig, i) v α none))

/-- The adversary's call at a point of kind `lab` with element `e`; `ord` is the call at the point itself. -/
def advNamed (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) (ord : ON St lab.Ans) : ON St lab.Ans := do
  let σ ← call (Sum.inl ZB.snap)
  match σ.TN (lab, dig, i) with
  | none => ord
  | some (a, v, α) =>
    let k := lockFun lab.second α (ptOf lab.at)
    let kn := knownOf σ v lab α i
    if zcOf lab i = 0 then (if e = kn then pure a else ord)
    else do
      let det ← call (Sum.inr (Lin.LCall.span v k))
      if det then do
        let L ← call (Sum.inr (Lin.LCall.read v k))
        if e = kn + zcOf lab i * L then pure a else ord
      else do
        call (Sum.inr (Lin.LCall.guess v k ((e - kn) / zcOf lab i)))
        ord

/-- The adversary's calls of `G` in the named game. -/
def advB : (z : GIn St) → ON St z.Ans
  | .tag dig b i j e => advNamed (.tag b j) dig i e (call (Sum.inl (ZB.pt (.g (.tag dig b i j e)))))
  | .check dig i e => do
    let σ ← call (Sum.inl ZB.snap)
    match σ.TN (.check, dig, i), digViewOf σ dig, σ.T (.g (.mult dig)) with
    | none, some v, some α => if σ.ψs v = none then call (Sum.inl (ZB.pt (.g (.check dig i e)))) else do
      let det ← call (Sum.inr (Lin.LCall.span v (fstFun α 0)))
      if det then do
        let L ← call (Sum.inr (Lin.LCall.read v (fstFun α 0)))
        if e = knownOf σ v .check α i + zcOf .check i * L then
          call (Sum.inl (ZB.mkName (.check, dig, i) v α (nameCopy σ .check dig i e)))
        else call (Sum.inl (ZB.pt (.g (.check dig i e))))
      else call (Sum.inl (ZB.pt (.g (.check dig i e))))
    | _, _, _ => advNamed .check dig i e (call (Sum.inl (ZB.pt (.g (.check dig i e)))))
  | .key dig i e => advNamed .key dig i e (call (Sum.inl (ZB.pt (.g (.key dig i e)))))
  | .pad dig i e => advNamed .pad dig i e (call (Sum.inl (ZB.pt (.g (.pad dig i e)))))
  | z => call (Sum.inl (ZB.pt (.g z)))

/-- Before the vote that makes a digest full: each salt point of the digest in the table, not yet guessed, is a guess of the key's scalar, read off
its top coefficient. So is each check point with no name, not yet guessed, read off its element. Nothing is guessed once a collision is flagged. -/
def preFullB (v : ℕ) (dig : Dig) (α : Fin 2 → St.F) : ON St Unit := do
  let σ ← call (Sum.inl ZB.snap)
  if σ.coll then pure () else do
    let kn0 : Fin (St.f + 1) → St.F := match σ.ψs v with | some ψ => keyFrom (knownP ψ) α 0 | none => 0
    let pts := (univ : Finset (Fin (St.f + 1) → St.F)).filter fun φq =>
      (σ.T (.g (.salt dig φq))).isSome ∧ GIn.salt dig φq ∉ σ.marked
    pts.toList.forM fun φq =>
      call (Sum.inr (Lin.LCall.guess v (fstFun α 0) ((φq (Fin.last St.f) - kn0 (Fin.last St.f)) / Zc 0)))
    call (Sum.inl (ZB.mark ((fun φq => GIn.salt dig φq) '' (pts : Set (Fin (St.f + 1) → St.F)))))
    let cks := (univ : Finset (Fin St.N × St.F)).filter fun p =>
      (σ.T (.g (.check dig p.1 p.2))).isSome ∧ σ.TN (.check, dig, p.1) = none ∧ GIn.check dig p.1 p.2 ∉ σ.marked
    cks.toList.forM fun p =>
      call (Sum.inr (Lin.LCall.guess v (fstFun α 0) ((p.2 - knownOf σ v .check α p.1) / zcOf .check p.1)))
    call (Sum.inl (ZB.mark ((fun p : Fin St.N × St.F => GIn.check dig p.1 p.2) '' (cks : Set (Fin St.N × St.F)))))

/-- **The named game's answers to the step's calls.** -/
def tB : (c : LC St) → ON St c.Reply
  | .pt z => call (Sum.inl (ZB.pt z))
  | .deal v ψ => do
    call (Sum.inl (ZB.dealK v ψ))
    call (Sum.inr (Lin.LCall.deal v))
  | .rowVal v b α i => call (Sum.inr (Lin.LCall.read v (lockFun b α (St.x i))))
  | .keyVal v α => call (Sum.inr (Lin.LCall.read v (fstFun α 0)))
  | .named v α lab dig i => namedB v α lab dig i
  | .preFull v dig α => preFullB v dig α
  | .adv z => advB z
end Freshet.Views
