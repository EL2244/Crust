import LargeTables.Proof.Engine.Worlds
import Common.Tools.OracleTable

/-! The public program: the environment, the oracle and all public state, with peeks at the hidden values. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting
variable {G : Setting} (C C' : Finset G.H) (X : G.Profile)

inductive Status | live | stopped | passed
variable (G) in
structure Pub where
  known : Option (G.Program → G.Table) := none
  store : G.Store := fun _ _ => none
  salts : G.Salts := {}
  runs : G.H → ℕ → Option (Past G × Status) := fun _ _ => none
  /-- The messages of a run, in order. -/
  said : G.H → ℕ → List G.Sent := fun _ _ => []
  results : G.H → ℕ → Option (G.Dg × G.Outs) := fun _ _ => none
  memory : G.H → G.Dg → G.Outs := fun _ _ _ _ => none
  run : G.Dg → G.H → Option ℕ := fun _ _ => none
  /-- The digest of the first pass on a name, and the outputs by digest. -/
  first : G.Dg → Option G.Dg := fun _ => none
  made : G.Dg → Option (G.H → G.Outs) := fun _ => none
  tab : Tab (Hash.Ans G) := fun _ => none
  drawn : Set G.Dg := ∅
  (clash early forged : Prop := False)
variable (G) in
abbrev Looks := Prog (Peek G) Peek.Ans

/-- The digests that a call holds, and the digest that an answer gives. -/
def holds : G.Hash → Set G.Dg | .name x => {g | ∃ y j, X x = some y ∧ y.salt j = g} | .chain _ g _ | .form g => {g}
def gives : (z : G.Hash) → Hash.Ans G z → Option G.Dg | .name _, a => some a | .chain .., a => some a.1 | .form _, _ => none
def Clash (T : Tab (Hash.Ans G)) (z : G.Hash) (a : Hash.Ans G z) : Prop := T z = none ∧ ∃ g, gives z a = some g ∧
  ((∃ z' a', T z' = some a' ∧ gives z' a' = some g) ∨ ∃ z', (T z' ≠ none ∨ z' = z) ∧ g ∈ holds X z')

namespace Pub
variable (s : Pub G)
def past (rid : G.Dg) (j : G.H) : Option (Past G) := ((s.run rid j).bind (s.runs j)).map (·.1)
def Good : Prop := ¬ s.clash ∧ ¬ s.early ∧ ¬ s.forged
def snap (p : Past G) : Snap G := ⟨s.known.getD (fun _ => Classical.arbitrary _) p.L.prog, s.past p.L.rid, s.Good⟩
def outs (j : G.H) (g : G.Dg) : G.Outs := ((s.made g).map (· j)).getD fun _ _ => none
def given (Pr : G.Program) : G.Vectors := fun ρ x j => (Pr.given j s.store (s.outs j) ρ x).getD 0
/-- The point that l has listed on the name, in its message after k replies. -/
def listed (rid : G.Dg) (l : G.H) (k : ℕ) : Option G.Ver := ((s.run rid l).bind fun n => (s.said l n)[k]?).bind fun
  | .form _ a _ | .last _ a => some a | _ => none
/-- A sum of MACs in the reply holds one that its honest sender has not sent. -/
def Forges (j : G.H) (p : Past G) : G.Reply → Prop
  | .slices .. => p.L.taken ≤ 1 ∧ ¬ (s.snap p).Others C j p p.L.taken 0
  | .echo _ => ¬ (s.snap p).Others C j p p.L.levels (p.L.prog.height + 1)
  | .form _ y _ => ¬ ((s.snap p).Others C j p (p.L.levels + 1) (p.L.prog.height + 1) ∧
      ∀ l ∉ C, l ≠ j → s.listed p.L.rid l (p.L.levels + 1) = some (p.L.computed G.f' y l))
  | .last _ y => ¬ ((s.snap p).Others C j p (p.L.levels + 3) (p.L.prog.height + 3) ∧
      ∀ l ∉ C, l ≠ j → s.listed p.L.rid l (p.L.levels + 3) = some (p.L.computed G.f y l))
  | _ => False
/-- All honest parties have drawn their notes on the name, and the chain was called on them before. -/
def Early (rid : G.Dg) : Prop := ∃ n, s.tab (.chain 0 rid (.notes n)) ≠ none ∧ ∀ l ∉ C, ∃ p ∈ s.past rid l, p.L.prog.depth ≤ p.L.taken ∧ n l = p.L.note
def set (i : G.H) (n : ℕ) (p : Past G) (a : Status) : Pub G := { s with runs := put s.runs i n (some (p, a)) }
end Pub

/-- A call of the hash. -/
def ask (z : G.Hash) (s : Pub G) : Looks G (Hash.Ans G z × Pub G) :=
  (fun r => (r.1, { s with tab := r.2, clash := s.clash ∨ Clash X s.tab z r.1 })) <$> sample (ro (Hash.law G) z s.tab)
/-- Live.take, once all tests but that on the coin of a level have held. -/
def takeAs (L : G.Live) : G.Reply → G.Code (Option G.Live)
  | .slices _ y => let r := L.taken + 1; do
      let n ← if r = L.prog.depth then sample (unif G.Mac) else pure 0
      pure (some { L with taken := r, note := n, slices := fun ρ x => if L.prog.slice x = r then y ρ x else L.slices ρ x })
  | .notes n => some <$> L.chain (.notes n)
  | .level e => (fun L' : G.Live =>
      if ∃ ρ ∈ L.prog.rings, L.seen.length ≤ (L.prog.blocks ρ).length ∧ Meets (G.kind ρ).node (L'.seen.coins L.seen.length ρ).2 then none
      else some L') <$> L.chain (.level e)
  | .echo _ => (fun c : G.Coins => some { L with taken := L.taken + 1, formCoins := c }) <$> call (Hash.form L.now)
  | .form _ y o => some <$> L.chain (.opened (L.computed G.f' y) o)
  | .blind e => some <$> L.chain (.blind e)
  | .last .. => pure (some { L with taken := L.taken + 1 })
/-- The run sends its next message. -/
def sends (i : G.H) (n : ℕ) (p : Past G) (s : Pub G) : Looks G (G.Sent × Pub G) :=
  (fun m : G.Sent => (m, { s with said := put s.said i n (s.said i n ++ [m]) })) <$> call (Peek.send i p (s.snap p))
/-- The run passes. -/
def passes (i : G.H) (n : ℕ) (p : Past G) (s : Pub G) : Looks G (Pub G) := do
  let s : Pub G ← (if s.first p.L.rid = none then (fun m : Option (G.H → G.Outs) => ({ s with
      first := update s.first p.L.rid (some p.L.now), made := update s.made p.L.now ((s.made p.L.now).or m) } : Pub G)) <$>
        call (R := Peek.Ans) (Peek.first p.L.prog (s.snap p) (s.given p.L.prog)) else pure s)
  let r : G.Outs ← call (Peek.result i p (s.snap p) (s.made p.L.now))
  pure { s with results := put s.results i n (some (p.L.now, r)), memory := update s.memory i (update (s.memory i) p.L.now r) }
/-- One call of the environment. -/
def whole : (c : G.Call) → Pub G → Looks G (Call.Ans G c × Pub G)
  | .hash z, s => ask X z s
  | .fix k, s => pure ((), { s with known := some (s.known.getD k) })
  | .store ρ l y, s => pure ((), { s with store := s.store.put ρ l y })
  | .draw i, s => if i ∉ C ∧ s.known.isSome then (fun a => (some a, { s with
      salts := s.salts.draw i a, drawn := insert a s.drawn, clash := s.clash ∨ a ∈ s.drawn ∨ ∃ z, s.tab z ≠ none ∧ a ∈ holds X z })) <$> sample (unif G.Dg)
    else pure (none, s)
  | .start i x priv, s => match X x with
    | none => pure (none, s)
    | some y => let given := y.prog.given i s.store (s.memory i)
      if s.salts.newest i = some (y.salt i) ∧ ∀ ρ x, (given ρ x).isSome then do
        let (rid, s) ← ask X (.name x) s
        let n := s.salts.count i
        let p : Past G := ⟨{ prog := y.prog, rid, priv, given := fun ρ x => (given ρ x).getD 0 },
          fun ρ x => (G.kind ρ).fill (y.prog.shape ρ x).used C' 0 (s.given y.prog ρ x) i, []⟩
        let (m, s) ← sends i n p { s.set i n p .live with
          salts := s.salts.spend i, run := update s.run rid (update (s.run rid) i (some n)), said := put s.said i n [] }
        pure (some (rid, m), s)
      else pure (none, s)
  | .reply i n e, s => match s.runs i n with
    | some (p, .live) => if Due p.L i e then do
        let b : Prop ← call (Peek.test i p (s.snap p) e)
        if b then do
          let (o, s) ← (takeAs p.L e).serve (ask X) { s with forged := s.forged ∨ s.Forges C i p e }
          match o with
          | none => pure (.stop, s.set i n p .stopped)
          | some L =>
            let p' : Past G := { p with L, trail := if p.L.seen.length < L.seen.length then p.trail ++ [L.now] else p.trail }
            if L.taken = L.levels + 4 then (.stop, ·) <$> passes i n p' (s.set i n p' .passed) else
              let s := s.set i n p' .live
              sends i n p' { s with early := s.early ∨ (L.taken = L.prog.depth ∧ s.Early C L.rid) }
        else pure (.stop, s.set i n p .stopped)
      else pure (.stop, s.set i n p .stopped)
    | _ => pure (.stop, s)
  | .result i n, s => pure (s.results i n, s)
/-- The public program for an environment. -/
def looks {α : Type} (A : Prog G.Call (Call.Ans G) α) : Looks G (α × Pub G) := A.serve (whole C C' X) {}
/-- The states and logs between calls, on any answers of the peeks. -/
inductive Reach : Pub G → Peeks.Log (Peek.Ans (G := G)) → Prop
  | start : Reach {} []
  | step {s τ} (c : G.Call) {r τ'} : Reach s τ → (¬ Peeks.Ends (fun r' τ'' => ¬ (r' = r ∧ τ'' = τ')) (whole C C' X c s) τ) → Reach r.2 τ'

end LargeTables.Engine
