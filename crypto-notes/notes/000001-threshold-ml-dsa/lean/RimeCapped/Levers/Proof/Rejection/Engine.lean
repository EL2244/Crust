import RimeCapped.Levers.Proof.Plan
import RimeCapped.Levers.Proof.Pick
import RimeCapped.Proof.Rejection.Local
/-! # One host for the games between the core and the simulator

The games differ only in the laws of an attempt's draws and in what stays hidden. So one host keeps the books, the table of H and the public record of
each attempt, and an *engine* gives the laws. Each call reads and writes the record of one attempt. -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row}

/-- The values of H at the inputs of all candidates, and the rank of the pick. -/
abbrev Deal (ρ : Row) := (Fin ρ.G → Out) × Fin ρ.k
/-- The score of each candidate, once index and refinement are drawn. -/
abbrev Score (ρ : Row) := ρ.Index → Vec 6 ℤ → (Fin ρ.G → Challenge) → Fin ρ.G → ℕ
/-- A value with a uniform rank beside it. -/
def withRank (p : PMF ρ.Index) : PMF (ρ.Index × Fin ρ.k) := p.bind fun k => (unif (Fin ρ.k)).map (k, ·)
/-- Writes n values in turn. -/
def puts : (n : ℕ) → (Fin n → Bytes) → (Fin n → Out) → (Bytes → Option Out) → Bytes → Option Out
  | 0, _, _, T => T
  | n + 1, y, v, T => puts n (fun j => y j.succ) (fun j => v j.succ) (update T (y 0) (some (v 0)))

/-- The laws of the draws of an attempt, with a hidden value in H. draw gives the indices modulo the cells, refine the keep bit, shown the index of an attempt that
was not kept, reveal the index, the refinement, the values of H at all candidates and the rank, flag a value if the flag is set, and release the response. -/
structure Engine (ρ : Row) where
  H : Type
  draw : PMF (ρ.Low × H)
  refine : ρ.Low → ρ.Places → H → PMF (Bool × H)
  shown : ρ.Low → Option (ρ.Places) → H → PMF ρ.Index
  reveal : ρ.Low → ρ.Places → Option (Score ρ) → H → PMF (ρ.Index × Vec 6 ℤ × Deal ρ × H)
  flag : ρ.Places → Vec 6 Fq → Challenge → H → PMF (Option H)
  release : ρ.Places → Vec 6 Fq → Challenge → H → PMF (Vec 5 ℤ)

/-- The stages of an attempt. A dropped attempt keeps the set on which its refinement failed, and w is the refined point. An attempt that is done has no
record. -/
inductive Stage (ρ : Row)
  | drawn | dropped (I : Option (ρ.Places)) | kept (o : Vec 6 Fq) (I : ρ.Places)
  | aimed (I : ρ.Places) (w : Vec 6 Fq) (input : Bytes) (c : Challenge) | flagged (I : ρ.Places) (w : Vec 6 Fq) (c : Challenge)
/-- The public record of an attempt. -/
structure Rec (ρ : Row) where (slot : ℕ) (base : Option (Core.Base ρ)) (keys : ρ.Keys) (low : ρ.Low) (stage : Stage ρ)
/-- The common state. met holds the inputs that were asked or aimed at, old says that an input was met before, long that a shift passed ν_Z, and spent is the charge so far. -/
structure Shared (ρ : Row) where
  (key : Option (Vec 6 Fq)) (books : Books ρ) (aimed flagged met : List Bytes) (table : Bytes → Option Out) (old long : Prop) (spent : ℝ)
def Shared.lost (t : Shared ρ) : Prop := t.old ∨ t.long
def Shared.pay (t : Shared ρ) (v : ℝ) : Shared ρ := { t with spent := t.spent + v }
def touch : Core.Call ρ → Shared ρ → ℕ
  | .draw .., t => t.books.att | .refine j _, _ | .reveal j _, _ | .flag j, _ | .release j, _ => j | _, _ => 0

variable (κ : Choice) (A : Mat) (g : Seed → Out) (x : Pair)
/-- The vector a, the inputs of the candidates and their scores under an aim. -/
def place (aim : Core.Aim ρ) (o : Vec 6 Fq) (I : ρ.Places) (k : ρ.Index) (r : Vec 6 ℤ) : Vec 6 ℤ := position o I (k + aim.up) (steps I r + aim.fine)
def inputs (mu : Bytes) (I : ρ.Places) (a : Vec 6 ℤ) (n : Fin ρ.G) : Bytes := mu ++ w1Encode (candidate I a n)
def scoreOf (aim : Option (Core.Aim ρ)) (o : Vec 6 Fq) (I : ρ.Places) : Option (Score ρ) :=
  (aim.filter (·.mu.length = 64)).map fun aim k r => aim.rate I (place aim o I k r)
/-- A kept attempt meets its aim, once its index k, its refinement r, the values and the rank are drawn. -/
def aimAt (t : Shared ρ) (v : Rec ρ) (aim : Option (Core.Aim ρ)) (o : Vec 6 Fq) (I : ρ.Places) (k : ρ.Index) (r : Vec 6 ℤ) (d : Deal ρ) :
    Shared ρ × Option (Rec ρ) :=
  (aim.filter (·.mu.length = 64)).elim (t, none) fun aim =>
    let y := inputs aim.mu I (place aim o I k r)
    if ∃ n, y n ∈ t.met then ({ t with old := True }, none) else
    let t' : Shared ρ := { t with table := puts _ y d.1 t.table, met := List.ofFn y ++ t.met, aimed := aim.mu :: t.aimed }
    (picked aim.rate aim.mu I (place aim o I k r) (chal g ∘ d.1) d.2).elim (t', none) fun z =>
      if ρ.Over x (ρ.level ρ.Z) (I, z.2) then ({ t' with long := True }, none) else (t', some { v with stage := .aimed I (point k + modq r) z.1 z.2 })
variable (E : Engine ρ)
def step : (c : Core.Call ρ) → Shared ρ → Option (Rec ρ × E.H) → PMF (c.Reply × Shared ρ × Option (Rec ρ × E.H))
  | .hash y, t, u => (ro (fun _ => unif Out) y t.table).map fun r => (r.1, { t with table := r.2, met := y :: t.met }, u)
  | .deal rest, t, u => .pure (if t.key.isSome then (none, t, u) else
      (some (image A (whole x)), { t with key := some (image A (whole x) + rest) }, u))
  | .books, t, u => .pure (t.books, t, u)
  | .slot, t, u => .pure ((), if t.books.MayOpen then { t with books := t.books.opened 1 } else t, u)
  | .close ℓ, t, u => .pure ((), { t with books := t.books.closed {ℓ} }, u)
  | .draw ℓ base, t, u => if t.key.isSome ∧ t.books.MayDraw ℓ then E.draw.bind fun r => (unif ρ.Keys).map fun keys =>
      (some (r.1, keys), { t with books := t.books.drawn 1 }.pay (κ.a * (κ.e1 - 1)), some (⟨ℓ, base, keys, r.1, .drawn⟩, r.2))
    else .pure (none, t, u)
  | .refine _ e, t, u => match u with
    | some (⟨ℓ, some base, keys, l, .drawn⟩, h) =>
      (offer base.offsets (l + base.low) keys e).elim (.pure (false, t, some (⟨ℓ, some base, keys, l, .dropped none⟩, h))) fun v =>
        (E.refine l v.2 h).map fun r => (r.1, t.pay (κ.a * (2 ^ 22 * (κ.e1 - 1))),
          some (⟨ℓ, some base, keys, l, if r.1 then .kept v.1 v.2 else .dropped (some v.2)⟩, r.2))
    | _ => .pure (false, t, u)
  | .reveal _ aim, t, u => match u with
    | some (⟨_, _, _, l, .drawn⟩, h) => (withRank (E.shown l none h)).map fun k => (some (k.1, none, k.2), t, none)
    | some (⟨_, _, _, l, .dropped I⟩, h) => (withRank (E.shown l I h)).map fun k => (some (k.1, none, k.2), t, none)
    | some (⟨ℓ, base, keys, l, .kept o I⟩, h) => (E.reveal l I (scoreOf aim o I) h).map fun r =>
      let z := aimAt g x t ⟨ℓ, base, keys, l, .kept o I⟩ aim o I r.1 r.2.1 r.2.2.1
      (some (r.1, some (steps I r.2.1), r.2.2.1.2), z.1, z.2.map (·, r.2.2.2))
    | _ => .pure (none, t, u)
  | .flag _, t, u => match u with
    | some (⟨ℓ, base, keys, l, .aimed I w y c⟩, h) => if ρ.admits I c then (E.flag I w c h).map fun r =>
        (r.isSome, { t with flagged := if r.isSome then y :: t.flagged else t.flagged }.pay (κ.flagCost ρ.M (nu I c (real x))),
          r.map (⟨ℓ, base, keys, l, .flagged I w c⟩, ·))
      else .pure (false, t, none)
    | _ => .pure (false, t, u)
  | .release _, t, u => match u with
    | some (⟨ℓ, _, _, _, .flagged I w c⟩, h) => if t.books.MayAnswer ℓ then (E.release I w c h).map fun z =>
        (some z, { t with books := t.books.answered ℓ I c }.pay (κ.releaseCost ρ.M (nu I c (real x))), none)
      else .pure (none, t, u)
    | _ => .pure (none, t, u)
def host := atOne touch (step κ A g x E)
def start : Shared ρ := ⟨none, .empty, [], [], [], preload g, False, False, 0⟩
/-- The mean of φ over the caller's result and the last common state. -/
def value (φ : Forgery → Shared ρ → ℝ≥0∞) (B : Core.Player ρ) : ℝ≥0∞ :=
  mean (lawWith (host κ A g x E) B (start g, fun _ => none)) fun r => φ r.1 r.2.1
/-- The chance that the forgery wins, from the last common state. -/
def win (w : Win) (a : Rho × Mat) (o : Forgery) (t : Shared ρ) : ℝ≥0∞ :=
  t.key.elim 0 fun key => law (forged call (.of a key) o (RimeCapped.Core.New w t.aimed t.flagged)) t.table True

/-! ## The engines -/
/-- The signer, whose hidden value is the nonce with its refinement, and from Reveal on the refined nonce. -/
def signer (Λ : Laws ρ) : Engine ρ where
  H := Pair × Vec 6 ℤ
  draw := (Λ.nonce A).map fun y => (low (index (image A y)), y, 0)
  refine _ I h := (Λ.finer A h.1 I).map fun r => (r.isSome, h.1, r.getD 0)
  shown _ _ h := .pure (index (image A h.1))
  reveal _ _ _ h := (unif (Deal ρ)).map fun o => (index (image A h.1), h.2, o, (h.1.1, h.1.2 + h.2), 0)
  flag I _ c h := (Λ.accept (theta I c (real x) h.1)).map fun b => if b then some h else none
  release _ _ c h := .pure (h.1.1 + scale c (whole x).1)
/-- The laws of an index, of a refinement given the index, and of a flag and a response given the refined point. -/
structure Reads (ρ : Row) where
  index : PMF ρ.Index
  finer : ρ.Index → ρ.Places → PMF (Option (Vec 6 ℤ))
  flag : ρ.Places → Vec 6 Fq → Challenge → PMF Bool
  release : ρ.Places → Vec 6 Fq → Challenge → PMF (Vec 5 ℤ)
/-- The engine that holds the index and the refinement up to Reveal, and no nonce. -/
def Reads.engine (L : Reads ρ) : Engine ρ where
  H := ρ.Index × Vec 6 ℤ
  draw := L.index.map fun k => (low k, k, 0)
  refine _ I h := (L.finer h.1 I).map fun r => (r.isSome, h.1, r.getD 0)
  shown _ _ h := .pure h.1
  reveal _ _ _ h := (unif (Deal ρ)).map fun o => (h.1, h.2, o, 0, 0)
  flag I w c h := (L.flag I w c).map fun b => if b then some h else none
  release I w c _ := L.release I w c
/-- An exact nonce, and the nonce with its index and the outcome of its refinement on I. -/
def nonce (ρ : Row) (A : Mat) : PMF Pair := sure (ρ.coarse 0 ρ.Ns A 0 0)
def full (I : ρ.Places) : PMF (Pair × ρ.Index × Option (Vec 6 ℤ)) :=
  (nonce ρ A).bind fun y => (y, index (image A y), ·) <$> finer 0 A 0 0 y I
/-- A refined nonce on the coset of w, with its flag. -/
def tested (accept : ℝ → PMF Bool) (I : ρ.Places) (w : Vec 6 Fq) (c : Challenge) : PMF (Pair × Bool) :=
  (onCoset 0 A 0 I w).bind fun y => (y, ·) <$> accept (theta I c (real x) y)
/-- The readings of an exact nonce. -/
def exactReads (accept : ℝ → PMF Bool) : Reads ρ where
  index := (nonce ρ A).map fun y => index (image A y)
  finer k I := (·.2.2) <$> given (full A I) (·.2.1 = k)
  flag I w c := Prod.snd <$> tested A x accept I w c
  release I w c := (Prod.fst <$> given (tested A x accept I w c) (·.2)).map fun y => y.1 + scale c (whole x).1
/-- The ideal readings. -/
def idealReads : Reads ρ where
  index := unif _
  finer := idealFiner
  flag _ _ _ := coin (1 / ρ.M)
  release I w c := (onCoset 0 A (turn ρ.υ1 ρ.υ2 c (real x) - turn 1 1 c (fraction x)) I (w + scale c (image A (whole x)))).map (·.1)
/-- An attempt is armed with chance (g/k)/M, by the law p. -/
def arming (ρ : Row) (p : PMF (Option Out)) : PMF (Option Out) := (coin (ρ.g / ρ.k / ρ.M)).bind fun b => if b then p else .pure none
/-- One try for a value with a fit challenge. -/
def seeking (ρ : Row) (g : Seed → Out) : PMF (Option Out) := (unif Out).map fun o => if ρ.Fits (chal g o) then some o else none
/-- The values and the rank after the armed value is planted at the fit candidate with the number i, and the coin. If fewer than g are fit, the coin is b. -/
def planted (s : (Fin ρ.G → Challenge) → Fin ρ.G → ℕ) (arm : Option Out) (d : Deal ρ) (i : ℕ) (b : Bool) : Deal ρ × Bool :=
  (nth (chal g) d.1 i).elim (d, b) fun n => arm.elim (d, false) fun o =>
    let os := update d.1 n o; let hit := Sim.ranked (chal g ∘ os) (s (chal g ∘ os)) n
    ((os, hit.getD d.2), hit.isSome)
def planting (s : Option ((Fin ρ.G → Challenge) → Fin ρ.G → ℕ)) (arm : Option Out) : PMF (Deal ρ × Bool) :=
  (unif (Deal ρ)).bind fun d => (unif (Fin ρ.g)).bind fun i => (coin (1 / ρ.M)).map fun b => s.elim (d, b) fun s => planted g s arm d i b
/-- The ideal engine that arms at the draw, by the law p. From Reveal on it holds the coin. -/
def early (p : PMF (Option Out)) : Engine ρ where
  H := (ρ.Index × Vec 6 ℤ) × Option Out
  draw := (unif ρ.Index).bind fun k => (arming ρ p).map fun b => (low k, (k, 0), b)
  refine _ I h := (idealFiner h.1.1 I).map fun r => (r.isSome, (h.1.1, r.getD 0), h.2)
  shown _ _ h := .pure h.1.1
  reveal _ _ s h := (planting g (s.map fun s => s h.1.1 h.1.2) h.2).map fun z => (h.1.1, h.1.2, z.1, (0, 0), if z.2 then some 0 else none)
  flag _ _ _ h := .pure (if h.2.isSome then some h else none)
  release I w c _ := (idealReads A x).release I w c
end RimeCapped.Levers.Reject
