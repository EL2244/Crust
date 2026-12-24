import RimeEarned.Witness.Claims
import RimeEarned.Plain.Statement
/-! # Witness: an honest run with earned responses signs

All parties run the code of RimeEarned/Statement/Game, each with a credit of its own. The setting in which a run always signs is a toy, and not secure. -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function Common RimeCapped Row
open RimeCapped.Wit (Lead Asked Steady Short byCode placed aimed combine nothing)
variable {ρ : Row} (pr : Price) (D : Draws ρ) (i : Fin ρ.T)

abbrev Asks := Prog (Request ρ Bool) (Request.Reply D)
abbrev Team := StateT (Fin ρ.T → State ρ × Purse ρ.K Bool) (Asks D)
/-- All replies come. -/
def all {β : Type} [Inhabited β] (p : Team D (Fin ρ.T → Option β)) : OptionT (Team D) (Fin ρ.T → β) := do need (every (← p))
/-- The one response of a reply, if it holds one. -/
def single {β : Type} : Answer β → Option β | .sent [z] => some z | _ => none
variable (a : Rho × Mat) (x : Fin ρ.T → Pair)
/-- One request to each party. The game answers for i, and the code of the party l with the piece x l answers for each other. -/
def turn (m : Request ρ Bool) : Team D (Fin ρ.T → m.Reply D) := each _ fun l s =>
  if l = i then (·, s) <$> call m else (fun r => (r.1, update s l r.2)) <$> sentBy D true (byCode D (party pr D l a (x l) m (s l)))
/-- Commit and Open of the session h at all parties. It gives the list, the sums and the first seeds. -/
def opens (h : ℕ) : OptionT (Team D) ((Fin ρ.T → Dig × Dig) × (Fin ρ.K → ρ.Index) × (Fin ρ.T → Seed)) := do
  let c ← all D (turn pr D i a x (.base true .commit))
  let sds ← all D (turn pr D i a x (.base true (.open h (fun l => ((c l).1, (c l).2.1)) (∑ l, (c l).2.2))))
  pure (fun l => ((c l).1, (c l).2.1), ∑ l, (c l).2.2, sds)
/-- The sessions 1 to n open. -/
def refill : ℕ → OptionT (Team D) Unit
  | 0 => pure ()
  | n + 1 => do refill n; let _ ← opens pr D i a x (n + 1); pure ()
/-- The session of RimeCapped/Witness/Claims, with n further sessions opened before Respond. -/
def signing (n ω : ℕ) (t : Vec 6 Fq) (gid : Dig) (msg : Bytes) : OptionT (Team D) Forgery := do
  let o ← opens pr D i a x 0
  let r : Asked ρ := ⟨gid, o.1, o.2.1, o.2.2, 0, fun _ => none, fun _ => none⟩
  let sets ← (sentBy D true (each _ fun j => (placed D a.2 r j).run) : Asks D _)
  let r := { r with es := fun j => (sets j).bind fun f => if h : ∃ e, (f e).isSome then some h.choose else none }
  let kept ← all D (turn pr D i a x (.base true (.refine 0 r.sds r.es)))
  let r := { r with live := fun j => (every fun l => kept l j).map fun v : Fin ρ.T → ρ.Fine => ∑ l, v l }
  let r := { r with sds' := ← all D (turn pr D i a x (.base true (.reveal 0 msg r.live))) }
  let flags ← all D (turn pr D i a x (.base true (.sign 0 r.sds')))
  let j ← need (if h : ∃ j, ∀ l, flags l j then some h.choose else none)
  refill pr D i a x n
  let z ← all D ((fun v l => single (v l)) <$> turn pr D i a x (.respond true 0 [j]))
  let (e, w) ← need (← (sentBy D true (aimed D a.2 r j).run : Asks D _))
  let k := PK.of a t; let z := ρ.offset e + ∑ l, z l
  let (ct, c) ← (sentBy D true do challengeOf (RimeCapped.Wit.hash D) (← digest (RimeCapped.Wit.hash D) k msg) w : Asks D _)
  let σ := combine k ct c w z
  test (size z < 524288 - 196 ∧ (∀ p, useHint (σ.h p) (RimeCapped.Wit.reached k c z p) = w p) ∧ weight σ.h ≤ ω)
  pure (msg, σ)
/-- The whole run. The caller draws the other pieces by the search, deals the sum of their images, and signs once. -/
def honest (n ω : ℕ) (gid : Dig) (msg : Bytes) : Attacker D Bool := fun (a, _) => do
  let x ← each _ fun _ => (·.elim 0 (·.1)) <$> sample (D.search 64)
  let rest := ∑ l ∈ univ.erase i, image a.2 (whole (x l))
  let t := (← call (Request.base true (.deal rest))).getD 0 + rest
  call (Request.base true (.name gid))
  (·.1.getD nothing) <$> (signing pr D i a x n ω t gid msg).run.run fun _ => (⟨some t, some gid, [], .empty, [], []⟩, .empty)
/-- The chance that the verifier accepts the result on msg, at an input that the party flagged, after one approval, one response, n + 1 opened sessions and no copy. -/
def signs (n : ℕ) (gid : Dig) (msg : Bytes) : ℝ :=
  Pr <| aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) <| show Code D Prop from do
    let a ← sample (unif (Rho × Mat))
    (← sample (D.search 64)).elim (pure False) fun (y, checks) => do
      let (o, s, p) ← (honest pr D i n 1536 gid msg (a, checks)).serve (party pr D i a y) start
      s.key.elim (pure False) fun t => forged (Code.hash D) (.of a t) o fun _ input =>
        o.1 = msg ∧ s.approved = [msg] ∧ input ∈ s.flagged ∧ s.books.res = 1 ∧ s.books.att = (n + 1) * ρ.K ∧ p.copies = 0
/-- The toy with nine attempts in a session and no ledger. -/
def toyEarned : Row := { toy with υ1 := 0, υ2 := 0, Qa := 9728 }
/-- **The protocol signs.** If nothing can fail and n + 1 sessions earn the price of a response, the honest run surely gives a signature, up to the limit on hints. A toy with
K = 9 at the price 19 meets these conditions with n = 2, and it meets the premise Earned of the theorems. -/
def Signs : Prop :=
  (∀ (ρ : Row) (pr : Price) (D : Draws ρ) η γ1 γ2 γ β n, Steady D 1 → Short D η γ1 γ2 γ β → (∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) →
    1 ≤ pr.cap → pr.D ≤ min pr.C ((n + 1) * ρ.K) → ∀ i gid msg, signs pr D i n gid msg = 1) ∧
  Earned toyEarned (price 19) 0 ∧ ∃ D : Draws toyEarned, ∀ i gid msg, signs (price 19) D i 2 gid msg = 1
/-- After an honest run that gave a signature on msg, the caller bets that the key is t = 0, and signs msg' with z = 0 and no hint. -/
def later (gid : Dig) (msg msg' : Bytes) : Attacker D Bool := fun y => do
  if (← honest pr D i 2 1536 gid msg y) = nothing then pure nothing else sentBy D true do
    pure (msg', ⟨(← challengeOf (RimeCapped.Wit.hash D) (← digest (RimeCapped.Wit.hash D) (.of y.1 0) msg') 0).1, 0, fun _ => false⟩)
/-- **The budgets are met with moves made, and the game can be won after them.** On the toy, with a sampler that always gives the piece 0, this caller lies within the counts of
Plain/Statement, and it surely wins on approvals, after an approval and a response on another message. -/
def Pinned : Prop := ∃ D : Draws toyEarned, ∀ i gid msg, ∀ msg' ≠ msg, let 𝒜 := later (price 19) D i gid msg msg'
  (Counted D 𝒜 1000 1000 ∧ Sparing D 𝒜 1000 0 ∧ toyEarned.K * 1000 ≤ toyEarned.Qa) ∧ plainChance (price 19) D i .approval 𝒜 = 1
end RimeEarned.Wit
