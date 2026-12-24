import LargeTables.Proof.Engine.Public

/-! The events that read hidden values, and the facts on states and logs. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting
variable {G : Setting} (C C' : Finset G.H) (X : G.Profile)
variable (G) in
abbrev Log := Peeks.Log (Peek.Ans (G := G))

section Events
variable (fake : Bool) (ω : Omega G)
def Snap.Fits (S : Snap G) (Pr : G.Program) : Prop := Pr.FitsOn Cᶜ (S.points C C' fake ω.1)
/-- No other honest party has sent the message after k replies. -/
def Snap.Alone (S : Snap G) (j : G.H) (k : ℕ) : Prop := ∀ l ≠ j, ∀ p ∈ S.runs l, p.L.taken < k
/-- The batch fits where Blind completes, and at a first pass it fits, all rows hold and all honest parties have sent the last list. -/
def Sound (τ : Log G) : Prop := ∀ e ∈ τ, match e.1 with
  | .send j p S => S.Completes C j p → S.Fits C C' fake ω p.L.prog
  | .first Pr S _ => S.Fits C C' fake ω Pr ∧ Pr.RowsHold (S.values C C' fake ω.1) ∧ ∀ l ∉ C, ∃ p ∈ S.runs l, p.L.levels + 3 ≤ p.L.taken
  | _ => True
/-- Where Blind completes, x₀ does not spread S over I*. -/
def Stuck (τ : Log G) : Prop := ∃ e ∈ τ, match e.1 with
  | .send j p S => S.Completes C j p ∧ ∃ ρ ∈ p.L.prog.rings, let w := S.values C C' fake ω.1
      p.L.prog.Stuck w p.L.seen p.L.opened ρ (p.L.prog.star w p.L.seen p.L.opened ρ)
  | _ => False
/-- Where Blind completes, D does not generate the ideal of all rows and slips. -/
def Drop (τ : Log G) : Prop := ∃ e ∈ τ, match e.1 with
  | .send j p S => S.Completes C j p ∧ ∃ ρ ∈ p.L.prog.rings, let w := S.values C C' fake ω.1
      ¬ p.L.prog.reach w p.L.seen ρ ≤ Ideal.span {p.L.prog.error w p.L.seen ρ (p.L.prog.blocks ρ).length}
  | _ => False
/-- The first message of Open on a name. -/
def FirstOpen : Peek G → Prop
  | .send j p S => S.good ∧ p.L.taken = p.L.levels + 1 ∧ S.Alone j (p.L.levels + 1) ∧ S.Others C j p p.L.levels (p.L.prog.height + 1)
  | _ => False
def OpenHit : Peek G → Prop
  | .send j p S => FirstOpen C (.send j p S) ∧ S.Fits C C' fake ω p.L.prog ∧ ∃ ρ ∈ p.L.prog.rings, let w := S.values C C' fake ω.1
      p.L.prog.Stuck w p.L.seen (p.L.prog.trueOpen w p.L.seen) ρ (spanOf ρ (Program.gamma w ρ))
  | _ => False
/-- The last message of Blind on a name. -/
def LastBlind : Peek G → Prop | .send j p S => S.good ∧ S.Completes C j p | _ => False
def BlindHit : Peek G → Prop
  | .send j p S => LastBlind C (.send j p S) ∧ S.Fits C C' fake ω p.L.prog ∧ ∃ ρ ∈ p.L.prog.rings, let w := S.values C C' fake ω.1
      spanOf ρ (Program.gamma w ρ) ≤ spanOf ρ (p.L.prog.delta w p.L.seen p.L.opened ρ) ∧
      p.L.prog.Stuck w p.L.seen p.L.opened ρ (p.L.prog.star w p.L.seen p.L.opened ρ)
  | _ => False
/-- The first message of the last list on a name. -/
def FirstLast : Peek G → Prop | .send j p S => S.good ∧ p.L.taken = p.L.levels + 3 ∧ S.Alone j (p.L.levels + 3) | _ => False
def LastHit : Peek G → Prop
  | .send j p S => FirstLast (.send j p S) ∧ S.Fits C C' fake ω p.L.prog ∧
      (∀ ρ x, (G.kind ρ).Fits Cᶜ G.f' fun l => S.points C C' fake ω.1 l ρ (.prog x)) ∧ ∃ ρ ∈ p.L.prog.rings, let w := S.values C C' fake ω.1
      p.L.prog.lastPoint (w G.base) ρ + p.L.blinded ρ = 0 ∧ ¬ (S.Others C j p (p.L.levels + 2) (p.L.prog.height + 2) ∧
        p.L.prog.error w p.L.seen ρ (p.L.prog.blocks ρ).length = 0 ∧ p.L.prog.star w p.L.seen p.L.opened ρ = ⊥)
  | _ => False
/-- Some peek of the log meets E. -/
def Has (E : Peek G → Prop) (τ : Log G) : Prop := ∃ e ∈ τ, E e.1
/-- A view that holds all honest notes and all levels has lucky weights or coins, or lucky weights for the test of form. -/
def Lucky (z : Pub G) : Prop := ∃ rid j, ∃ p ∈ z.past rid j, let S := z.snap p; let Pr := p.L.prog; let w := S.values C C' fake ω.1
  p.L.levels ≤ p.L.taken ∧ (∀ n c, p.L.seen[0]? = some (.notes n, c) → ∀ l ∉ C, ∃ p' ∈ S.runs l, Pr.depth ≤ p'.L.taken ∧ n l = p'.L.note) ∧
  ((S.Fits C C' fake ω Pr ∧ ∃ ρ ∈ Pr.rings, (∃ y : G.Row ρ, Pr.rowValue w y ≠ 0) ∧ Pr.error w p.L.seen ρ (Pr.blocks ρ).length = 0) ∨
    (p.L.levels < p.L.taken ∧ ¬ S.Fits C C' fake ω Pr ∧ ∀ ρ ∈ Pr.rings, ∃ g : Polynomial (G.Λ ρ), g.natDegree ≤ G.f' ∧ ∀ l ∉ C,
      g.eval (algebraMap _ _ ((G.kind ρ).pts.x l)) = Pr.formPoint l (S.points C C' fake ω.1 l) p.L.formCoins ρ))
end Events

/-! ## Facts -/
/-- The number of public replies among the first k replies. -/
def pubs (Pr : G.Program) (k : ℕ) : ℕ :=
  if k ≤ Pr.depth + 1 + Pr.height then k - Pr.depth else min (k - Pr.depth - 1) (Pr.height + 3)
/-- The run as it stood after k replies. -/
def Past.upto (p : Past G) (k : ℕ) : Past G := let n := pubs p.L.prog k
  { p with
    L := { p.L with
      taken := k, slices := fun ρ x => if p.L.prog.slice x ≤ k then p.L.slices ρ x else 0, seen := p.L.seen.take n, now := p.digest n
      note := if p.L.prog.depth ≤ k then p.L.note else 0, formCoins := if p.L.levels < k then p.L.formCoins else 0 }
    trail := p.trail.take n }
/-- The party, run and snapshot of a peek. -/
def Peek.who : Peek G → Option (G.H × Past G × Snap G) | .send j p S | .test j p S _ | .result j p S _ => some (j, p, S) | .first .. => none
/-- The snapshot is an earlier state of the runs on the name. -/
def Snap.Before (S : Snap G) (z : Pub G) (rid : G.Dg) : Prop :=
  ∀ l p, S.runs l = some p → ∃ p' ∈ z.past rid l, p.L.taken ≤ p'.L.taken ∧ p = p'.upto p.L.taken ∧ S.known = (z.snap p').known
/-- What holds of one run. -/
structure RunOk (z : Pub G) (j : G.H) (n : ℕ) (p : Past G) (a : Status) : Prop where
  honest : j ∉ C
  named : z.run p.L.rid j = some n ∧ ∃ x y, X x = some y ∧ y.prog = p.L.prog ∧ z.tab (.name x) = some p.L.rid
  known : z.known.isSome
  shape : p = p.upto p.L.taken ∧ p.L.seen.length = pubs p.L.prog p.L.taken ∧ p.trail.length = p.L.seen.length ∧
    (∀ ρ x, p.L.prog.slice x = 0 → p.L.slices ρ x = 0) ∧ p.L.taken ≤ p.L.levels + 4 ∧ (a = .passed ↔ p.L.taken = p.L.levels + 4)
  chain : ∀ i e c, p.L.seen[i]? = some (e, c) → z.tab (.chain i (p.digest i) e) = some (p.digest (i + 1), c)
  kinds : ∀ i (e : G.Pub) c, p.L.seen[i]? = some (e, c) → match e with
    | .notes n => i = 0 ∧ n j = p.L.note | .level _ => 1 ≤ i ∧ i ≤ p.L.prog.height | .opened .. => i = p.L.prog.height + 1 | .blind _ => i = p.L.prog.height + 2
  form : p.L.levels < p.L.taken → z.tab (.form (p.digest (p.L.prog.height + 1))) = some p.L.formCoins
  clear : p.L.prog.Clear p.L.seen
  said : (z.said j n).length = min (p.L.taken + 1) (p.L.levels + 4)
structure Facts (z : Pub G) (τ : Log G) : Prop where
  runs : ∀ j n p a, z.runs j n = some (p, a) → RunOk C X z j n p a
  run : ∀ rid j n, z.run rid j = some n → ∃ p a, z.runs j n = some (p, a) ∧ p.L.rid = rid
  /-- One program for a name, and a digest fixes name, place and view. -/
  one : ∀ rid j l p p', z.past rid j = some p → z.past rid l = some p' → p.L.prog = p'.L.prog
  views : ∀ j n p a l n' p' a' i i', z.runs j n = some (p, a) → z.runs l n' = some (p', a') → i ≤ p.trail.length → i' ≤ p'.trail.length →
    p.digest i = p'.digest i' → i = i' ∧ p.L.rid = p'.L.rid ∧ p.L.seen.take i = p'.L.seen.take i ∧ ∀ m ≤ i, p.digest m = p'.digest m
  peeks : ∀ e ∈ τ, ∀ j p S, e.1.who = some (j, p, S) → S.runs j = some p ∧ S.Before z p.L.rid ∧ (z.Good → S.good)
  firsts : ∀ Pr S y m, ⟨.first Pr S y, m⟩ ∈ τ → ∃ j p, S.runs j = some p ∧ p.L.prog = Pr ∧ p.L.taken = p.L.levels + 4 ∧ S.Before z p.L.rid ∧
    z.first p.L.rid = some p.L.now ∧ z.made p.L.now = m
  /-- Each message has one peek, whose answer was said. -/
  sends : ∀ j n p a k m, z.runs j n = some (p, a) → (z.said j n)[k]? = some m → ∃ S, ⟨.send j (p.upto k) S, m⟩ ∈ τ
  once : ∀ i i' : Fin τ.length, ∀ j p S p' S', p.L.rid = p'.L.rid → p.L.taken = p'.L.taken →
    (τ[i].1 = .send j p S ∧ τ[i'].1 = .send j p' S') ∨ (∃ e e', τ[i].1 = .test j p S e ∧ τ[i'].1 = .test j p' S' e') → i = i'
  onceFirst : ∀ i i' : Fin τ.length, ∀ Pr S y Pr' S' y' j p l p', τ[i].1 = .first Pr S y → τ[i'].1 = .first Pr' S' y' →
    S.runs j = some p → S'.runs l = some p' → p.L.rid = p'.L.rid → i = i'
  /-- Snapshots on a name grow along the log. -/
  grow : ∀ i i' : Fin τ.length, i ≤ i' → ∀ j p S j' p' S', τ[i].1.who = some (j, p, S) → τ[i'].1.who = some (j', p', S') → p.L.rid = p'.L.rid →
    ∀ l, ∀ q ∈ S.runs l, ∃ q' ∈ S'.runs l, q.L.taken ≤ q'.L.taken

end LargeTables.Engine
