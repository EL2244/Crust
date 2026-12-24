import MoulinUnaided.Statement.EchoTags
/-! # Tosses by commitments, and the seed of the escrow matrices

A *step* names a session and one of its tosses. Each holder of a piece commits to it as `(fp, pad + piece)`, where
`G` gives `fp` and `pad` on a secret `r`, and later opens by showing `r`. A reader holds a *view*, which lists the commitments. It
tests all openings, adds the pieces to the total, and reads the value of the toss from `G` at the total. At a *seeded* step
the total also serves as a seed, and the reader expands it by `G` into matrices.

In the ideal form some honest holders are *late*. A late commitment is a uniform string, and `G` is set to fit it at the
opening. When the last late holder opens, all on one view that lists their commitments, the value and the matrices are drawn
afresh. The simulator forms the total from the table of `G` and writes them there. Each later reader on this view gets them,
whichever openings it was given. So the adversary can stop a toss, and it cannot choose or foresee the value. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses
open Common Classical Function Finset

/-- Steps `S`, parties, views `κ`, pieces `M` with their encoding in `W`, values `V` and matrices `U`. A step has `N` holders at most. -/
structure Plan : Type 1 where
  (S Id κ M W Rnd Fp V U : Type) [ord : LinearOrder Id] [addM : AddCommGroup M] [addW : AddCommGroup W]
  [finM : Fintype M] [finW : Fintype W] [finR : Fintype Rnd] [finF : Fintype Fp]
  [neR : Inhabited Rnd] [neF : Inhabited Fp] [neU : Inhabited U]
  (enc : M ≃ W) (μ : PMF V) (ν : PMF U) (who late : S → Finset Id) (seeded : S → Prop) (list : S → κ → Id → Fp × W)
  (N : ℕ) (few : ∀ s, #(who s) ≤ N) (among : ∀ s, late s ⊆ who s)
attribute [instance] Plan.ord Plan.addM Plan.addW Plan.finM Plan.finW Plan.finR Plan.finF Plan.neR Plan.neF Plan.neU
variable (P : Plan)
/-- The three uses of `G`, which anyone may call. -/
inductive Hash | commit (s : P.S) (j : P.Id) (r : P.Rnd) | toss (s : P.S) (total : P.M) | crs (seed : P.M)
abbrev Hash.Ans : Hash P → Type | .commit .. => P.Fp × P.W | .toss .. => P.V | .crs _ => P.U
/-- A call of `G`, or a step of an honest party. -/
inductive Call | G (x : Hash P) | commit (s : P.S) (j : P.Id) | reveal (s : P.S) (j : P.Id) (k : P.κ)
  | read (s : P.S) (k : P.κ) (r : P.Id → P.Rnd)
abbrev Call.Ans : Call P → Type
  | .G x => x.Ans | .commit .. => P.Fp × P.W | .reveal .. => P.Rnd | .read .. => Option (P.V × P.U)
/-- The tables of `G`, the honest commitments with their openings as far as they are fixed, the view on which each late
holder opened, and the tosses that are settled. -/
structure State where
  (com : P.S × P.Id × P.Rnd → Option (P.Fp × P.W)) (toss : P.S × P.M → Option P.V) (crs : P.M → Option P.U)
  (vowed : P.S × P.Id → Option ((P.Fp × P.W) × Option P.Rnd)) (opened : P.S × P.Id → Option P.κ)
  (done : P.S → Option (P.κ × P.V × P.U))
def State.init : State P := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
variable {P}
def hash : (x : Hash P) → State P → PMF (x.Ans × State P)
  | .commit s j r, z => (value (unif _) z.com (s, j, r)).map fun y => (y.1, { z with com := y.2 })
  | .toss s m, z => (value P.μ z.toss (s, m)).map fun y => (y.1, { z with toss := y.2 })
  | .crs m, z => (value P.ν z.crs m).map fun y => (y.1, { z with crs := y.2 })
/-- The real commitment to a uniform piece. -/
def vow (s : P.S) (j : P.Id) (z : State P) : PMF ((P.Fp × P.W) × State P) :=
  (unif P.M).bind fun x => (unif P.Rnd).bind fun r => (hash (.commit s j r) z).map fun y =>
    let c := (y.1.1, y.1.2 + P.enc x); (c, { y.2 with vowed := update z.vowed (s, j) (some (c, some r)) })
/-- Tests the openings of the parties in the list, and adds their pieces to `m`. -/
def total (s : P.S) (k : P.κ) (r : P.Id → P.Rnd) : List P.Id → P.M → State P → PMF (Option P.M × State P)
  | [], m, z => .pure (some m, z)
  | j :: l, m, z => (hash (.commit s j (r j)) z).bind fun y => let c := P.list s k j
    if y.1.1 = c.1 then total s k r l (m + P.enc.symm (c.2 - y.1.2)) y.2 else .pure (none, y.2)
/-- The value at the total, and the matrices at a seeded step. -/
def expand (s : P.S) (m : P.M) (z : State P) : PMF (Option (P.V × P.U) × State P) :=
  (hash (.toss s m) z).bind fun v => if P.seeded s then (hash (.crs m) v.2).map fun u => (some (v.1, u.1), u.2)
    else .pure (some (v.1, default), v.2)
/-- What the table of `G` opens the listed commitment of `j` to, or 0. -/
def extract (z : State P) (s : P.S) (k : P.κ) (j : P.Id) : P.M := let c := P.list s k j
  if h : ∃ y : P.Fp × P.W, (∃ r, z.com (s, j, r) = some y) ∧ y.1 = c.1 then P.enc.symm (c.2 - h.choose.2) else 0
/-- The opening of the late commitment `c`. If all late holders have now opened on the view `k`, and `k` lists their commitments, `v` is written at the total,
and `u` too at a seeded step. -/
def opening (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (v : P.V) (u : P.U) (z : State P) : PMF (P.Rnd × State P) :=
  (unif P.Rnd).bind fun r => (unif P.W).map fun pad =>
    let z := { z with com := update z.com (s, j, r) (some (c.1, pad)), vowed := update z.vowed (s, j) (some (c, some r))
                      opened := update z.opened (s, j) (some k) }
    let m := ∑ i ∈ P.who s, extract z s k i
    (r, if ∀ i ∈ P.late s, z.opened (s, i) = some k ∧ (z.vowed (s, i)).map (·.1) = some (P.list s k i) then
      { z with toss := update z.toss (s, m) (some v), crs := if P.seeded s then update z.crs m (some u) else z.crs
               done := update z.done s (some (k, v, if P.seeded s then u else default)) } else z)
/-- A party commits once at a step. -/
def host (real : Bool) : (x : Call P) → State P → PMF (x.Ans × State P)
  | .G x, z => hash x z
  | .commit s j, z => match z.vowed (s, j) with
    | some c => .pure (c.1, z)
    | none => if real ∨ j ∉ P.late s then vow s j z else
      (unif _).map fun c => (c, { z with vowed := update z.vowed (s, j) (some (c, none)) })
  | .reveal s j k, z => match z.vowed (s, j) with
    | some (_, some r) => .pure (r, z)
    | some (c, none) => P.μ.bind fun v => P.ν.bind fun u => opening s j k c v u z
    | none => .pure (default, z)
  | .read s k r, z => (total s k r ((P.who s).sort (· ≤ ·)) 0 z).bind fun y => match y.1, y.2.done s with
    | none, _ => .pure (none, y.2)
    | some m, some (k', v) => if k' = k then .pure (some v, y.2) else expand s m y.2
    | some m, none => expand s m y.2
/-- Guessed openings, colliding or late fingerprints, and totals that were read before, for `t` entries of `G`. -/
def guesses (P : Plan) (t : ℕ) : ENNReal :=
  2 * t ^ 2 / Fintype.card P.Rnd + 2 * t ^ 2 / Fintype.card P.Fp + 2 * t ^ 2 / Fintype.card P.M
/-- **Tosses and seeds.** The program makes `q` calls of `G` and `n` steps of honest parties at most. -/
def Claim : Prop := ∀ (P : Plan) (A : Prog (Call P) (Call.Ans P) Prop) (q n : ℕ), A.Calls (· matches .G _) q →
  A.Calls (fun x => !(x matches .G _)) n →
  wins (host true) (.init P) A ≤ wins (host false) (.init P) A + guesses P (q + n * (P.N + 2))
end MoulinUnaided.EngineWire.Tosses
