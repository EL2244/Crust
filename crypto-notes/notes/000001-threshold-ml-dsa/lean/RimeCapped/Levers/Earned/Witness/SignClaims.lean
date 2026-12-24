import RimeCapped.Levers.Earned.Witness.Claims
import RimeCapped.Levers.Earned.Plain.Statement
/-! # Witness: an honest run with earned responses and levers signs

All parties run the code of Levers/Earned/Statement, each with a credit of its own. -/
noncomputable section
namespace RimeCapped.Levers.Wit.Earns
open Classical Finset Function Common Levers.Row RimeCapped.Wit Earned
open RimeEarned (Price Purse Answer)
variable {ρ : Row} (pr : Price) (D : Draws ρ) (i : Fin ρ.T)

abbrev Asks := Prog (Request ρ Bool) (Request.Reply D)
abbrev Team := StateT (Fin ρ.T → State ρ × Purse ρ.K Bool) (Asks D)
/-- Requests of the base, sent by the caller true. -/
def sentBy {α : Type} (p : Lead D α) : Asks D α := p.via fun m => call (Request.base true m)
/-- All replies come. -/
def all {β : Type} [Inhabited β] (p : Team D (Fin ρ.T → Option β)) : OptionT (Team D) (Fin ρ.T → β) := do need (every (← p))
/-- The one response of a reply, if it holds one. -/
def single {β : Type} : Answer β → Option β | .sent [z] => some z | _ => none
variable (a : Rho × Mat) (x : Fin ρ.T → Pair) (F : Bytes)
/-- One request to each party. The game answers for i, and the code of the party l with the piece x l answers for each other. -/
def turn (m : Request ρ Bool) : Team D (Fin ρ.T → m.Reply D) := each _ fun l s =>
  if l = i then (·, s) <$> call m else (fun r => (r.1, update s l r.2)) <$> sentBy D (byCode D (party pr D l a (x l) m (s l)))
/-- Commit and Open of the session h at all parties. It gives the list, the sums and the first seeds. -/
def opens (h : ℕ) : OptionT (Team D) ((Fin ρ.T → Dig × Dig) × (Fin ρ.K → ρ.Index) × (Fin ρ.T → Seed)) := do
  let c ← all D (turn pr D i a x (.base true .commit))
  let sds ← all D (turn pr D i a x (.base true (.open h F (fun l => ((c l).1, (c l).2.1)) (∑ l, (c l).2.2))))
  pure (fun l => ((c l).1, (c l).2.1), ∑ l, (c l).2.2, sds)
/-- The sessions 1 to n open. -/
def refill : ℕ → OptionT (Team D) Unit
  | 0 => pure ()
  | n + 1 => do refill n; let _ ← opens pr D i a x F (n + 1); pure ()
/-- The session of RimeCapped/Levers/Witness/Claims, with n further sessions opened before Respond. -/
def signing (n ω : ℕ) (t : Vec 6 Fq) (gid : Dig) (msg : Bytes) : OptionT (Team D) Forgery := do
  let o ← opens pr D i a x F 0
  let r : Asked ρ := ⟨gid, (a, t), F, o.1, o.2.1, o.2.2, 0, fun _ => none, fun _ => none⟩
  let sets ← (sentBy D (each _ fun j => (placed D r j).run) : Asks D _)
  let r := { r with es := fun j => (sets j).bind fun v => if h : ∃ e, (offer (ρ.offsets r.pk F) v.1 v.2 e).isSome then some h.choose else none }
  let kept ← all D (turn pr D i a x (.base true (.refine 0 r.sds r.es)))
  let r := { r with live := fun j => (every fun l => kept l j).map fun v : Fin ρ.T → ρ.Fine => ∑ l, v l }
  let r := { r with sds' := ← all D (turn pr D i a x (.base true (.reveal 0 msg r.live))) }
  let flags ← all D (turn pr D i a x (.base true (.sign 0 r.sds')))
  let j ← need (if h : ∃ j, ∀ l, flags l j then some h.choose else none)
  refill pr D i a x F n
  let z ← all D ((fun v l => single (v l)) <$> turn pr D i a x (.respond true 0 [j]))
  let k := PK.of a t; let mu ← (sentBy D (digest (hash D) k msg) : Asks D _)
  let (u, w) ← need (← (sentBy D (aimed D r mu j).run : Asks D _))
  let z := u + ∑ l, z l
  let (ct, c) ← (sentBy D (challengeOf (hash D) mu w) : Asks D _)
  let σ := combine k ct c w z
  test (size z < 524288 - 196 ∧ (∀ p, useHint (σ.h p) (reached k c z p) = w p) ∧ weight σ.h ≤ ω)
  pure (msg, σ)
/-- The whole run. The caller draws the other pieces by the search, deals the sum of their images, and signs once. -/
def honest (F : Bytes) (n ω : ℕ) (gid : Dig) (msg : Bytes) : Attacker D Bool := fun (a, _) => do
  let x ← each _ fun _ => (·.elim 0 (·.1)) <$> sample (D.search 64)
  let rest := ∑ l ∈ univ.erase i, image a.2 (whole (x l))
  let t := (← call (Request.base true (.deal rest))).getD 0 + rest
  call (Request.base true (.name gid))
  (·.1.getD nothing) <$> (signing pr D i a x F n ω t gid msg).run.run fun _ => (⟨some t, some gid, [], .empty, [], []⟩, .empty)
/-- The chance that the verifier with at most 55 hints accepts the result on msg, at an input that the party flagged, after one approval, one response, n + 1 opened
sessions and no copy. -/
def signs (F : Bytes) (n : ℕ) (gid : Dig) (msg : Bytes) : ℝ :=
  Pr <| aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) <| show Code D Prop from do
    let a ← sample (unif (Rho × Mat))
    (← sample (D.search 64)).elim (pure False) fun (y, checks) => do
      let (o, s, p) ← (honest pr D i F n 55 gid msg (a, checks)).serve (party pr D i a y) Earned.start
      s.key.elim (pure False) fun t => forged (Code.hash D) (.of a t) o fun _ input => weight o.2.h ≤ 55 ∧
        o.1 = msg ∧ s.approved = [msg] ∧ input ∈ s.flagged ∧ s.books.res = 1 ∧ s.books.att = (n + 1) * ρ.K ∧ p.copies = 0
/-- **The honest run can sign at rows 1 and 2,** on three opened sessions, for each score, each list and each Off that is short on the file at the key 0 and β = 0 (Witness/Offset). The path in the proof has the matrix 0, which is
not good, keys and nonces 0 and a constant hash, so no rate follows. -/
def RowsSign : Prop := ∀ r ∈ Earned.rows, ∀ (t : Earned.Programs r) F, (∀ e, size (t.off ((0, 0), 0) F e 0) < 524288 - 196) →
  ∃ D : Draws (r.row (Earned.Wit.widest t)), D.Near (r.choice (1 / 2 ^ 60) 0) ∧ ∀ i gid msg, 0 < signs r.price D i F 2 gid msg
/-- After an honest run that gave a signature on msg, the caller bets that the key is t = 0, and signs msg' with z = 0 and no hint. -/
def later (F : Bytes) (gid : Dig) (msg msg' : Bytes) : Attacker D Bool := fun y => do
  if (← honest pr D i F 2 55 gid msg y) = nothing then pure nothing else
  sentBy D do pure (msg', ⟨(← challengeOf (hash D) (← digest (hash D) (.of y.1 0) msg') 0).1, 0, fun _ => false⟩)
/-- **The budgets are met with moves made, and the game can be won after them.** At rows 1 and 2 this caller lies within all counts of Plain.Statement, and it wins on approvals with
positive chance, after an approval and a response on another message. -/
def RowsPinned : Prop := ∀ r ∈ Earned.rows, ∀ (t : Earned.Programs r) F, (∀ e, size (t.off ((0, 0), 0) F e 0) < 524288 - 196) →
  ∃ D : Draws (r.row (Earned.Wit.widest t)), D.Near (r.choice (1 / 2 ^ 60) 0) ∧ ∀ i gid msg, ∀ msg' ≠ msg, let 𝒜 := later r.price D i F gid msg msg'
    (Earned.Counted D 𝒜 (2 ^ 26) (2 ^ 26) ∧ Sparing D 𝒜 (2 ^ 26) 0 ∧ r.K * 2 ^ 26 ≤ 2 ^ 44 ∧ hashes (r.row (Earned.Wit.widest t)) (2 ^ 26) (4 * 2 ^ 26) ≤ 2 ^ 128) ∧
      0 < plainChance r.price D i .approval 𝒜
end RimeCapped.Levers.Wit.Earns
