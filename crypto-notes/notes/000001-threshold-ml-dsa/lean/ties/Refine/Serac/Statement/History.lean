import Refine.Serac.Statement.Joined
/-! # The history of a holder

All states of a run from new on, newest first, with a log. The last digests of its batches differ. That fresh salts give new digests is
argued in section 5 of proofs/seed-engine.md and not shown in Lean. A copy or a restore is no step, nothing is claimed across branches, and each new starts the counts at zero. The claim
speaks of names: values, flights and replies are not read. Values come from the identifier of a request, so a salt whose input repeats (fresh bytes after another salt
or another new, and in the sealed form print and count with them, across starts, copies or restores) may give old values under new names. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open serac.party (Party)
open Refine.NunatakCores (Ident)
open Refine.SeedEngine.Batch (Aligns)
open Common (Bytes)
variable [X : serac.Ext] (aes : Cipher)

/-- The names of items, kits, attempts and pools, each with its list, and those of nonces. -/
def Memory.held {φ : Type} (m : Memory φ) : List (ℕ × Ident) :=
  m.names.map (0, ·) ++ m.kits.map (fun x => (1, x.1)) ++ m.keys.map (2, ·) ++ m.pools.map fun x => (3, x.1, 0)
def Memory.nonces {φ : Type} (m : Memory φ) : List Ident := (m.items.filter (partOf ·.item = 0)).map (·.id)
/-- The digests at which batches met verdict, the attempts of all joins, the joins that started a batch, the nonces that left in calls of sign, and how many of these left in
a call with a false Check, which sends nothing. -/
structure Log where
  digests : List Bytes := []
  joined : ℕ := 0
  batches : ℕ := 0
  erased : List Ident := []
  lost : ℕ := 0
/-- The log after a call that takes P to P'. -/
def Call.logs (P P' : Party) (l : Log) : Call → Log
  | join .. => { l with
      joined := l.joined + if P.work = none then P'.work.elim 0 fun w => (named w.2).length else 0
      batches := l.batches + if P.work = none ∧ P'.work ≠ none then 1 else 0 }
  | verdict _ => { l with digests := (P.work.toList.map fun w => bytes (runOf w.1).g.val) ++ l.digests }
  | sign A b => let gone := (memory id P.pool).nonces.filter (· ∉ (memory id P'.pool).names)
    { l with
      erased := gone ++ l.erased
      lost := l.lost + if ∃ x ∈ Signing.signs P A (secretsOf aes P) (bytes b.val), x.2.failed ∧ ∀ y, x.1 ≠ .ok y then gone.length else 0 }
  | _ => l
inductive Story : List Party → Log → Prop
  | new share keys P : FitShare share → Either keys → Party.new share keys = .ok (.Ok P) → Story [P] {}
  | call P past l (c : Call) P' : Story (P :: past) l → c.Wet aes P → (c.logs aes P P' l).digests.Nodup → c.run P = .ok P' →
      Story (P' :: P :: past) (c.logs aes P P' l)

/-- **A name that has left its list stays away.** The first count is that of the attempts joined. The second count is at most the number of
distinct nonces that left in calls of sign, and misses only those that were lost. The count of batches is that of the joins that started one, up to 2^64 - 1. -/
def History : Prop := Words64 → ∀ aes, Aes inferInstance aes → Aligns inferInstance → ∀ P past l, Story aes (P :: past) l →
  Holder aes P ∧ (∀ later Q earlier, past = later ++ Q :: earlier → ∀ R ∈ earlier, ∀ x ∈ (memory id R.pool).held,
    x ∉ (memory id Q.pool).held → x ∉ (memory id P.pool).held) ∧
  P.used.1.val = l.joined ∧ l.erased.Nodup ∧ (∀ x ∈ l.erased, x ∉ (memory id P.pool).names) ∧
  P.used.2.val ≤ l.erased.length ∧ l.erased.length ≤ P.used.2.val + l.lost ∧ P.batches.val = min l.batches (2 ^ 64 - 1)

end Refine.Serac
