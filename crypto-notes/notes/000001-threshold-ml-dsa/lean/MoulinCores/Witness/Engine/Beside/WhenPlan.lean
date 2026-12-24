import MoulinCores.Witness.Engine.Beside.Plan
import MoulinCores.Witness.Engine.When.Plan

/-! # The run beside corrupt parties signs whenever the tests pass

A positive chance can be met by luck. Here all oracles and hidden streams are fixed, and the claim holds on each path. The run is cut after all preparers
have joined the batch of attempts, where the two engines hold the entries `W_j`. Points, noise and notes are read from the merged memory. -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (c : p.Crew)
  (write : ℕ → (F.setting C C').Msg → F.Str) (lead : p.Party) (back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)

/-- The premises of a run. -/
def Fit (k : ℕ) (ε : ℝ) (N : Counts) (key : Key) (a₀ : F.Index) : Prop := Joined X k ∧ F.tagged = false ∧ F.rings.Ok ε ∧ a₀.val = 0 ∧
  1 ≤ N.tries ∧ 1 ≤ N.tests ∧ 5 ≤ p.r ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2.1
/-- `mailRun` up to the joins of the batch of attempts, with the last digests of the pool and of the nonces. -/
def opening (g : F.Dg) : F.MailPlayer C C' (F.Dg × F.Dg × F.Dg × (p.Party → p.Party → F.Mac)) := do
  let r₀ ← mailBatch X c write lead back .kits 0 g
  let r₁ ← mailBatch X c write lead back .nonces 1 g
  let M := inOrder C (F.preparers c)
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD r₁.1)) <$> mail (.inr (.draw j))) fun _ => r₁.1
  let b ← M.foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) => a.elim t fun y => (y.1, update t.2 j y.2)) <$>
    mail (.inr (.start j (.inl (order c .attempts r₁.1 salt))))) (r₁.1, 0)
  pure (r₀.1, r₁.1, b)
/-- The rest. -/
def ending (a₀ : F.Index) (k : Public) (msg : Bytes) (y : F.Dg × F.Dg × F.Dg × (p.Party → p.Party → F.Mac)) : F.MailPlayer C C' (Option Sig) := do
  let u := plan X c .attempts y.2.1 0 (blank F C C') 0 write lead (back .attempts)
  let e ← (Post.post u.prog u.gather write 3 () y.2.2.1 y.2.2.2).via toMail
  (inOrder C (p.signers c)).forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j 3))
  (afterAt c 2 k msg fun i => (Order.sumOfCells a₀ e.2 i / 2 ^ (p.r - 4) : ℕ)).via (lateOn _ _)
/-- The entry of a party that waits for the reply to Join. -/
def entryOf (a₀ : F.Index) : (F.setting C C').Run → Vec 6 Fq | .joining L => L.priv a₀ | _ => 0
/-- The chain keeps its digest, and requests for the pool and for nonces get different names. -/
def Named (hash : (z : (F.setting C C').Hash) → Hash.Ans _ z) : Prop := (∀ r d e, (hash (.chain r d e)).1 = d) ∧
  ∀ g ν ν', hash (.name (.inl (order c .kits g ν))) ≠ hash (.name (.inl (order c .nonces g ν')))
variable (F C C') in
/-- Both sides after key generation and the naming of the known streams. -/
def begun (key : Key) (hid : (F.setting C C').Table) : Own F C C' × F.Home C C' × (F.setting C C').Real :=
  (firstOwn F C C' key.pub, { desk := { book := { key := some key.pub, keyed := True } } },
    { Real.first hid with known := some fun _ => blank F C C', store := keyStore F C C' key })
/-- **`SignsWhenOnEngine` beside corrupt parties that follow the steps,** under its premises, for each corrupt set inside `C⁺`. The run of `coordinator` in the game is
the run of `mailRun` on both sides. -/
def SignsWhenBeside : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (c : p.Crew) write lead back
  (a₀ : F.Index) (g : F.Dg) (msg : Bytes), (∀ k, mailRun X c write lead back a₀ g k msg = opening X c write lead back g >>= ending X c write lead back a₀ k msg) ∧
  ∀ k ε N H T hash key hid, Fit X k ε N key a₀ → (∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) →
    (∀ P r y, X.read P r (write r y) = some y) → ReadsBack X c write lead back → (∀ k g d, Misses X c hash k g d) →
    lawWith (onMail X N hash H T key) (coordinator X N c write lead back a₀ g msg) ({}, Real.first hid) =
      (lawWith (both X N hash H T key) (mailRun X c write lead back a₀ g key.pub msg) (begun F C C' key hid)).map (fun r => (r.1, r.2.2)) ∧
    ∀ m ∈ (lawWith (both X N hash H T key) (opening X c write lead back g) (begun F C C' key hid)).support, m.1.1 ≠ m.1.2.1 →
      ∀ r ∈ (lawWith (both X N hash H T key) (ending X c write lead back a₀ key.pub msg m.1) m.2).support,
        SignsTrue c H key msg a₀ (fun j => entryOf a₀ ((if j ∈ C then m.2.1.2 else m.2.2.2).runs j 3)) r.1 (merged r.2.1.1 r.2.2.1)

end MoulinCores.Run.Mixed
