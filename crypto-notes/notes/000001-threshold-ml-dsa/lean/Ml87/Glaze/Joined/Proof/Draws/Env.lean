import Ml87.Glaze.Centred.Game.Proof.Fixed.FactorTools
import Ml87.Glaze.Joined.Proof.Draws.Compose
-- A copy of `Glaze.Joined.Proof.Draws.Env` at the constants of ML-DSA-87.
/-! # The game as one program over units -/
noncomputable section
namespace Glaze.Game.Joined.Redraw
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
open Glaze.Game.Fixed.Factor (drawing Sim wp_only wp_call wp_map wp_via)
variable {Γ : Setting} {S : Session Γ} {α : Type}

/-- Units start while the count lasts. -/
def cap {ι : Type} {R : Rotation} : (y : Σ _ : ι, Use R) → ℕ → Over ι R (y.2.Ans × ℕ)
  | ⟨j, .list x κ⟩, m => if m = 0 then pure (none, m) else (·, m - 1) <$> call (R := fun y : Σ _ : ι, Use R => y.2.Ans) ⟨j, .list x κ⟩
  | y, m => (·, m) <$> call y
theorem cap_calls {ι : Type} {R : Rotation} (p : Over ι R α) (m : ℕ) : (p.serve cap m).Calls starts m := by
  induction p generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b m
  | ask y k ih =>
    obtain ⟨j, _ | _ | _⟩ := y
    · rcases m with _ | m
      · exact ih _ _
      · exact ⟨by simp [starts], fun r => ih r _⟩
    all_goals exact ⟨Nat.zero_le _, fun r => ih r _⟩

/-! ## The layers below the operations -/
abbrev Table (S : Session Γ) := (argued Γ S).world.env.σ
def hashes : (x : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Table S → PMF (Hashes₃ Γ x × Table S) := (argued Γ S).world.env.answer
def lifted (S : Session Γ) : (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Run Γ) → Prog _ (Two (Hashes₃ Γ) S.Ans₃) (Two (Hashes₃ Γ) Run.Ans y)
  | .inl y => call (R := Two (Hashes₃ Γ) S.Ans₃) (.inl y) | .inr y => call (R := Two (Hashes₃ Γ) S.Ans₃) (.inr (.inr y))
abbrev Low (S : Session Γ) := (Kept × Option Evidence) × S.State × Table S
abbrev Mid (S : Session Γ) := Rounds Γ × Low S
variable (T : Tester) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (os : Party Γ.ρ → Option Evidence)
def reach (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Run Γ) (s : S.State × Table S) : PMF (Two (Hashes₃ Γ) Run.Ans y × S.State × Table S) :=
  lawWith (under hashes ((argued Γ S).scheme.link bad i)) (lifted S y) s
def low : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Low S → PMF (Two (Hashes₂ Γ) Ask₂.Ans y × Low S) := under (reach bad i) (T.argue i os)
def mid (pair : Party Γ.ρ → B32) (marked : Party Γ.ρ → Bool) : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Mid S → PMF (Two (Hashes Γ) Ask.Ans x × Mid S) :=
  under (low T bad i os) (adapt false i pair marked)

/-! ## The operations over units -/
/-- Entries, radii and nonces. -/
structure Seen where
  listed : Sid × ℕ → Option Entry := fun _ => none
  drawn : Sid × ℕ → Option (ℤ × Pair) := fun _ => none
abbrev Both (Γ : Setting) := Prog (((Bytes ⊕ Ora Γ) ⊕ Ask Γ) ⊕ Σ _ : Slot Γ, Use Γ.R) (Two (Two (Hashes Γ) Ask.Ans) fun y => y.2.Ans)
def slot (id : Sid) (n : ℕ) : Slot Γ := (i, id, Fin.ofNat _ n)
def use (id : Sid) (n : ℕ) (y : Use Γ.R) : Both Γ y.Ans :=
  call (R := Two (Two (Hashes Γ) Ask.Ans) fun y : Σ _ : Slot Γ, Use Γ.R => y.2.Ans) (.inr ⟨slot i id n, y⟩)
def operating (k : Public) : (x : Op Γ) → Vault Γ × Seen → Both Γ (x.Ans × Vault Γ × Seen)
  | .join id S B, (s, t) => do
    if ← onOracles (ask (.join id S B)) then
      let d ← each B.size fun n => use i id n (.list (B.row, Γ.Δ.rest s.key S i) (Γ.Δ.shape B.row (Γ.Δ.rest s.key S i)))
      let d : ℕ → Option Entry := padWith none d
      onOracles (ask (.enter id fun n => (d n).map fun e => ⟨e, 0, 0⟩))
      pure (true, s, { t with listed := fun x => if x.1 = id then d x.2 else t.listed x })
    else pure (false, s, t)
  | .commit id _ B b, (s, t) => do
    let sd ← sample (Common.unif B32); let cm ← onOracles (ora (.padCommit id i b sd)); let w ← onOracles (ask (.spin id b))
    let r ← each B.K fun n => do
      match w, t.listed (id, B.number b n) with
      | some w, some _ => do
        let d : Option (ℤ × Pair) ← use i id (B.number b n) (.commit ((w i).at n))
        pure (d, cells (image k.1.2 (d.getD 0).2) + (← onOracles (ora (.cellPad id i b sd n))))
      | _, _ => pure (none, 0)
    pure ((cm, padWith 0 fun n => (r n).2), { s with seed := update s.seed (id, b) sd },
      { t with drawn := fun x => if h : ∃ n : Fin B.K, x = (id, B.number b n) then (r h.choose).1 else t.drawn x })
  | .score id _ _ n c, (s, t) => do
    match ← onOracles (ask (.share id n)), t.listed (id, n), t.drawn (id, n) with
    | some E, some _, some _ => (fun x : Option ℤ => (E + x.getD 0, s, t)) <$> use i id n (.score c)
    | _, _, _ => pure (0, s, t)
  | .prove id n ct x o, (s, t) => onOracles do
    let ℓ := (← ask (.link id (n / 4))).elim 0 (·.2 i)
    (fun ok : Bool => (if ok then some ℓ else none, s, t)) <$> ask (.prove id ⟨n, i, ct, x, o, ℓ⟩ ((t.drawn (id, n)).elim 0 (·.1)))
  | .respond id S n _ label x .., (s, t) => do
    let r ← onOracles (masks (fun l => ora (.mask (s.pair l) label)) S i)
    pure (modp ((t.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) x.2 (s.key.share S i) + r, s, t)
  | x, (s, t) => (fun r => (r.1, r.2, t)) <$> onOracles (operate k i x s)

/-! ## Steps and moves -/
variable (run : ℕ)
def inside (y : Inner Γ) (t : Seen × Low S) : Over (Slot Γ) Γ.R ((Said Γ × State₂ Γ) × Seen × Low S) :=
  let s := y.2.2
  (fun r => ((r.1.1.1, (s.1.1, r.1.1.2, r.1.2.1), r.2.1), r.1.2.2, r.2.2)) <$>
    ((control s.1.1 i run y.2.1 s.1.2.1).serve (operating i s.1.1) (s.1.2.2, t.1)).serve (drawing (mid T bad i os s.1.2.2.pair y.1)) (s.2, t.2)
def outside : (y : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ) → Seen × Low S → Over (Slot Γ) Γ.R (Steps.Ans Γ y × Seen × Low S)
  | .inl y, t => (fun r => (r.1, t.1, r.2)) <$> sample (low T bad i os y t.2)
  | .inr y, t => inside T bad i os run y t
structure Scene (S : Session Γ) where
  (log : Log (argued Γ S).scheme) (state : Party Γ.ρ → (State₂ Γ × Kept) × Seen) (shared : S.State) (table : Table S)
variable (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ)
def hosting : (x : Move (argued Γ S).scheme) → Scene S → Over (Slot Γ) Γ.R (x.Reply × Scene S)
  | .oracle x, w => (fun r => (r.1, { w with table := r.2 })) <$> sample (hashes x w.table)
  | .corrupt _, w => pure (none, w)
  | .ideal c x, w => if ∀ i ∈ c, w.log.Corrupt i then
      (fun r => (some r.1, { w with shared := r.2 })) <$> sample (ideal₃ S w.log.Corrupt c x w.shared) else pure (none, w)
  | .step i run x, w =>
    if ¬ w.log.Corrupt i ∧ ((argued Γ S).model Qa Qs).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then
      (fun r => (some ((r.1.1, r.2.2.1.2), []), ⟨w.log.add (.step i run x (r.1.1, r.2.2.1.2) []),
          update w.state i ((r.1.2, r.2.2.1.1), r.2.1), r.2.2.2.1, r.2.2.2.2⟩)) <$>
        (outer i (x.map id (·.1)) (w.state i).1.1).serve (outside T w.log.Corrupt i (x.elim (fun _ _ => none) (·.2)) run)
          ((w.state i).2, ((w.state i).1.2, none), w.shared, w.table)
    else pure (none, w)
def first (a : Rho × Mat) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (i : Party Γ.ρ) : State₂ Γ × Kept :=
  ((dealt (a, image a.2 d.secret) d K i, fun _ => none), 0, fun _ => none)
def verdict (f : Forgery (types Γ)) (w : Scene S) : PMF Prop :=
  (lawWith hashes (((argued Γ S).model Qa Qs).unapproved 0 f ⟨w.log, fun i => (w.state i).1, w.shared⟩) w.table).map Prod.fst
/-- The moves and the verdict, from the start `w`. -/
def play (p : Prog (Move (argued Γ S).scheme) Move.Reply (Forgery (types Γ))) (w : Scene S) : Over (Slot Γ) Γ.R Prop := do
  let r ← p.serve (hosting T Qa Qs) w
  sample (verdict Qa Qs r.1 r.2)
variable (A : Adversary (argued Γ S).scheme (Forgery (types Γ))) (a : Rho × Mat)
def whole : Over (Slot Γ) Γ.R Prop := do
  let τ ← sample (argued Γ S).world.env.start; let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let K ← sample (Common.unif _); let z ← sample S.start
  let pub : (types Γ).Pub := ((a, image a.2 d.secret), d.estimate ∅)
  play T Qa Qs (A (pub, fun i => if i ∈ C then some (first a d K i) else none)) ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (first a d K i, {}), z, τ⟩
/-- **The program over units**, with the draws `T` in each trial. -/
def env : Over (Slot Γ) Γ.R Prop := Prod.fst <$> (whole T C Qa Qs A a).serve cap (Qa * (Γ.ρ.N - #C))
/-- The row is in use, and the rest passes. -/
def Serves (Γ : Setting) (x : Rest) (κ : Fin 128 → ℤ) : Prop := Γ.Δ.Uses x.1 ∧ (Γ.line x.1).Passes x.2 κ

end Glaze.Game.Joined.Redraw
