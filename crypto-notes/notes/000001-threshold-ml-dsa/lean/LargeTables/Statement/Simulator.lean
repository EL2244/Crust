import LargeTables.Statement.Signers
import MoulinTables.Statement.Simulator

/-! # Frazil for large groups: the simulator and the key-only forger

The simulator answers the vault's calls from t alone (the game after hop 8 in proofs/frazil.md). At Commit it draws the 16 values of the hash for the attempt,
the response and so Ω. When a list is complete it walks the positions, writes the values of each live attempt at its candidates, and draws D
and the verdict. At dead positions it writes fresh values, where hop 4 there writes none. It never reads the shares that a Commit names, only the known parts
of their sums.

The model does not count running time. The forger runs the adversary once, and each call costs a few products and draws and at most 16 rankings of
offsets. Exact draws count as one step each, and a move counts as long as its digits. The shares that a Commit names are neither tested nor
evaluated. So the claims have content for a profile whose maps are cheap. -/
noncomputable section
namespace LargeTables
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Row Plus Position Ahead lookUp firstAdmitted)
open MoulinCores (Chal)
variable {p : Profile}

/-- The response of an attempt, drawn from public values: the table on its grid around the known offset, plus the noise of the honest members. -/
def Split.response (s : Split p) (C : Finset p.Party) (a : Name) : PMF Pair := do
  let x ← Row.three.table
  indep₂ (fun i => let H := p.wide a i \ C
      gauss (√(#H) * p.dev.1) (Row.three.step₁ * x.1 i + q * (s.base₁ i).val / 2 ^ 17 + ∑ j ∈ H, s.move₁ j i))
    fun i => let H := p.narrow a i \ C
      gauss (√(#H) * p.dev.2) (Row.three.step₂ * x.2 i + q * (s.base₂ i).val / 2 ^ 17 + ∑ j ∈ H, s.move₂ j i)

/-- What the simulator fixes for the kit at a live position: the attempt, the challenge, D and the verdict. -/
structure Plan where (attempt : Name) (chal : Chal) (number : Long) (pass : Bool)
variable (p) in
structure Sim where
  ahead : Name → Ahead := fun _ => {}
  plans : Name → Option Plan := fun _ => none
  shifts : p.Toss × Listing p × ℕ → Option Plus := fun _ => none
/-- The walk along a complete list, from position i on. It gives the values that the hash shall take. -/
def walk (A : Mat) (l : Listing p) (κ : p.Toss) : List Position → ℕ → Bool → Sim p → PMF (Writes × Sim p)
  | [], _, _, s => pure ([], s)
  | x :: rest, i, live, s => do
    let r ← lookUp s.shifts (κ, l, i); let h := s.ahead x.attempt
    let o ← if live then pure h.values else unif (Fin 16 → Out)
    let D ← unif Long; let b ← biased (.ofReal (passRate D))
    let tested := live && h.chal.isSome
    let plans := if tested then update s.plans x.kit (some ⟨x.attempt, h.chal.getD 0, D, b⟩) else s.plans
    let w ← walk A l κ rest (i + 1) (tested && !b) { s with shifts := r.2, plans }
    pure ((l.msg, List.ofFn fun j => (p.base.candidate A x.commit r.1 j, o j)) :: w.1, w.2)
/-- The answers of the simulator. -/
def simulate (k : Public) : (x : Ask p) → Sim p → Prog Seed (fun _ => Out) ((x.Reply × Writes) × Sim p)
  | .key, s => pure ((some k, []), s)
  | .nonce _, s | .kit _, s | .coin _, s => pure (((), []), s)
  | .commit a C split, s => do
    let o ← sample (unif (Fin 16 → Out)); let c ← each 16 fun j => sampleInBall <$> call fun i => o j (i.castLE (by norm_num))
    let e ← sample (unif (Vec 5 Fq)); let z ← sample (split.response C a); let Ω ← sample (unif (Vec 6 Fq))
    let Ω := (firstAdmitted c).elim Ω fun c => image k.1.2 z - scale c k.2
    pure (((e, Ω - k.1.2.app e), []), { s with ahead := update s.ahead a ⟨o, firstAdmitted c, modq z.1 - e⟩ })
  | .plus κ l i, s => (fun r => ((r.1, []), { s with shifts := r.2 })) <$> sample (lookUp s.shifts (κ, l, i))
  | .complete l, s => do
    let κ ← sample (unif p.Toss); let w ← sample (walk k.1.2 l κ (l.positions.take 16) 0 true s)
    pure ((κ, w.1.take 16), w.2)
  | .number a κ c, s => (fun D => (((s.plans κ).elim D fun π => if π.attempt = a ∧ π.chal = c then π.number else D, []), s)) <$> sample (unif Long)
  | .verdict a κ _ _, s => pure (((s.plans κ).bind fun π => if π.pass then some (s.ahead a).response else none, []), s)
variable (p) in
/-- The simulator alone, as a signer of Common/KeyOnly whose own steps are not used. -/
abbrev bare : Signer where
  Call := Ask p
  Reply := Ask.Reply
  State := Vault p
  Side := Unit
  Sim := Sim p
  key := pure 0
  start := {}
  step k x s := sample (Vault.answer k x s)
  valid _ := True
  simStart := {}
  sim := simulate
/-- The key-only forger. It runs the adversary once, with the honest holders around it, beside the simulator. -/
def forger (C : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (k : Public) : P (Bytes × Sig) :=
  toNma (bare p) (Prod.fst <$> around C Q A) k

end LargeTables
