import Glaze.Centred.Game.Proof.Fixed.Plan
import Glaze.Finer.Game.Proof.Argument.Argues.Tools
-- A copy of `Glaze.Game.Proof.Fixed.FactorDefs` for lists of rows, files and three widths.
/-! # The game as one program over units -/
noncomputable section
namespace Glaze.Game.Fixed.Factor
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
variable {Γ : Setting} {α : Type}

/-- Calls of the first family are drawn from the host `h`, and the others pass. -/
def drawing {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → PMF (R x × σ)) :
    (x : Q ⊕ Q') → σ → Prog Q' R' (Two R R' x × σ)
  | .inl x, s => sample (h x s)
  | .inr y, s => (·, s) <$> call y
/-- Units start while the count lasts. -/
def cap {ι : Type} {R : Rotation} : (y : Σ _ : ι, Use R) → ℕ → Over ι R (y.2.Ans × ℕ)
  | ⟨j, .list x κ⟩, m => if m = 0 then pure (none, m) else (·, m - 1) <$> call (R := fun y : Σ _ : ι, Use R => y.2.Ans) ⟨j, .list x κ⟩
  | y, m => (·, m) <$> call y

/-! ## The layers below the operations -/
abbrev Table (Γ : Setting) := (world₃ Γ).env.σ
def hashes : (x : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Table Γ → PMF (Hashes₃ Γ x × Table Γ) := (world₃ Γ).env.answer
abbrev Low (Γ : Setting) := (Kept × Option Opening) × Ideal Γ × Table Γ
abbrev Mid (Γ : Setting) := Rounds Γ × Low Γ
variable (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (os : Party Γ.ρ → Option Opening)
def low : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Low Γ → PMF (Two (Hashes₂ Γ) Ask₂.Ans y × Low Γ) :=
  under (under hashes ((scheme₃ Γ).link bad i)) (argue i os)
def mid (pair : Party Γ.ρ → B32) (sent : Party Γ.ρ → Option Four) :
    (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Mid Γ → PMF (Two (Hashes Γ) Ask.Ans x × Mid Γ) := under (low bad i os) (adapt i pair sent)

/-! ## The operations over units -/
/-- Entries, radii and nonces. -/
structure Seen where
  listed : B32 × ℕ → Option Entry := fun _ => none
  drawn : B32 × ℕ → Option (ℤ × Pair) := fun _ => none
abbrev Both (Γ : Setting) :=
  Prog (((Bytes ⊕ Ora Γ) ⊕ Ask Γ) ⊕ Σ _ : Slot Γ, Use Γ.R) (Two (Two (Hashes Γ) Ask.Ans) fun y => y.2.Ans)
def slot (id : B32) (n : ℕ) : Slot Γ := (i, id, Fin.ofNat _ n)
def use (id : B32) (n : ℕ) (y : Use Γ.R) : Both Γ y.Ans :=
  call (R := Two (Two (Hashes Γ) Ask.Ans) fun y : Σ _ : Slot Γ, Use Γ.R => y.2.Ans) (.inr ⟨slot i id n, y⟩)
def operating (k : Public) : (x : Op Γ) → Vault Γ × Seen → Both Γ (x.Ans × Vault Γ × Seen)
  | .join id S B, (s, t) => do
    if ← onOracles (ask (.join id S B)) then
      let d ← each B.size fun n => use i id n (.list (B.row, Γ.Δ.rest s.key S i) (Γ.Δ.shape B.row (Γ.Δ.rest s.key S i)))
      let d (n : ℕ) : Option Entry := if h : n < B.size then d ⟨n, h⟩ else none
      if ∀ n, ∀ e ∈ d n, e.Fits then
        onOracles (ask (.enter id d))
        pure (true, s, { t with listed := fun x => if x.1 = id then d x.2 else t.listed x })
      else pure (false, s, t)
    else pure (false, s, t)
  | .commit id _ B b, (s, t) => do
    let sd ← sample (Common.unif B32); let cm ← onOracles (ora (.padCommit id i b sd))
    let r ← each B.K fun n => do
      match ← onOracles (ask (.twist id (B.number b n))), t.listed (id, B.number b n) with
      | some w, some _ => do
        let d : Option (ℤ × Pair) ← use i id (B.number b n) (.commit (w i))
        pure (d, cellsAt B.rules.ten (image k.1.2 (d.getD 0).2) + (← onOracles (ora (.cellPad id i b sd n))))
      | _, _ => pure (none, 0)
    pure ((cm, padWith 0 fun n => (r n).2), { s with seed := update s.seed (id, b) sd },
      { t with drawn := fun x => if h : ∃ n : Fin B.K, x = (id, B.number b n) then (r h.choose).1 else t.drawn x })
  | .score id _ _ n c, (s, t) => do
    match ← onOracles (ask (.share id n)), t.listed (id, n), t.drawn (id, n) with
    | some E, some _, some _ => (fun x : Option ℤ => (E + x.getD 0, s, t)) <$> use i id n (.score c)
    | _, _, _ => pure (0, s, t)
  | .prove id n ct c o, (s, t) => (·, s, t) <$> onOracles (ask (.prove id n ct c o ((t.drawn (id, n)).elim 0 (·.1))))
  | .respond id S n ct c _, (s, t) => do
    let r ← onOracles (masks (fun l => ora (.mask (s.pair l) ct n)) S i)
    pure (modq ((t.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c (s.key.share S i) + r, s, t)
  | x, (s, t) => (fun r => (r.1, r.2, t)) <$> onOracles (operate k i x s)

/-! ## Steps and moves -/
variable (run : ℕ)
def inside (y : Inner Γ) (t : Seen × Low Γ) : Over (Slot Γ) Γ.R ((Said Γ × State₂ Γ) × Seen × Low Γ) :=
  let s := y.2.2
  (fun r => ((r.1.1.1, (s.1.1, r.1.1.2, r.1.2.1), r.2.1), r.1.2.2, r.2.2)) <$>
    ((control s.1.1 i run y.2.1 s.1.2.1).serve (operating i s.1.1) (s.1.2.2, t.1)).serve (drawing (mid bad i os s.1.2.2.pair y.1)) (s.2, t.2)
def outside : (y : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ) → Seen × Low Γ → Over (Slot Γ) Γ.R (Steps.Ans Γ y × Seen × Low Γ)
  | .inl y, t => (fun r => (r.1, t.1, r.2)) <$> sample (low bad i os y t.2)
  | .inr y, t => inside bad i os run y t
structure Run (Γ : Setting) where
  (log : Log (scheme₃ Γ)) (state : Party Γ.ρ → (scheme₃ Γ).State × Seen) (shared : Ideal Γ) (table : Table Γ)
variable (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
def hosting : (x : Move (scheme₃ Γ)) → Run Γ → Over (Slot Γ) Γ.R (x.Reply × Run Γ)
  | .oracle x, w => (fun r => (r.1, { w with table := r.2 })) <$> sample (hashes x w.table)
  | .corrupt _, w => pure (none, w)
  | .ideal c x, w => if ∀ i ∈ c, w.log.Corrupt i then
      (fun r => (some r.1, { w with shared := r.2 })) <$> sample (ideal₂ w.log.Corrupt c x.1 w.shared) else pure (none, w)
  | .step i run x, w =>
    if ¬ w.log.Corrupt i ∧ (model₃ Γ Qa Qs Qr).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then
      if Empty₃ x then pure (some ((.inner .refused, none), []), { w with log := w.log.add (.step i run x (.inner .refused, none) []) }) else
      (fun r => (some ((r.1.1, r.2.2.1.2), []), ⟨w.log.add (.step i run x (r.1.1, r.2.2.1.2) []),
          update w.state i ((r.1.2, r.2.2.1.1), r.2.1), r.2.2.2.1, r.2.2.2.2⟩)) <$>
        (outer i (x.map id (·.1)) (w.state i).1.1).serve (outside w.log.Corrupt i (x.elim (fun _ _ => none) (·.2)) run)
          ((w.state i).2, ((w.state i).1.2, none), w.shared, w.table)
    else pure (none, w)
def first (a : Rho × Mat) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (i : Party Γ.ρ) : (scheme₃ Γ).State :=
  ((dealt (a, image a.2 d.secret) d K i, fun _ => none), 0, fun _ => none)
def verdict (f : Forgery (types Γ)) (w : Run Γ) : PMF Prop :=
  (lawWith hashes ((model₃ Γ Qa Qs Qr).unapproved 0 f ⟨w.log, fun i => (w.state i).1, w.shared⟩) w.table).map Prod.fst
/-- The moves and the verdict, from the start `w`. -/
def play (p : Prog (Move (scheme₃ Γ)) Move.Reply (Forgery (types Γ))) (w : Run Γ) : Over (Slot Γ) Γ.R Prop := do
  let r ← p.serve (hosting Qa Qs Qr) w
  sample (verdict Qa Qs Qr r.1 r.2)
variable (A : Adversary (scheme₃ Γ) (Forgery (types Γ))) (a : Rho × Mat)
def whole : Over (Slot Γ) Γ.R Prop := do
  let T ← sample (world₃ Γ).env.start; let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let K ← sample (Common.unif _)
  let pub : (types Γ).Pub := ((a, image a.2 d.secret), d.estimate ∅)
  play Qa Qs Qr (A (pub, fun i => if i ∈ C then some (first a d K i) else none))
    ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (first a d K i, {}), {}, T⟩
/-- **The program over units.** -/
def env : Over (Slot Γ) Γ.R Prop := Prod.fst <$> (whole C Qa Qs Qr A a).serve cap (Qa * honest C)

end Glaze.Game.Fixed.Factor
