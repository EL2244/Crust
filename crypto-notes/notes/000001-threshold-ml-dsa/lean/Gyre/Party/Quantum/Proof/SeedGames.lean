import Gyre.Party.Quantum.Statement.Seeds
import Gyre.Party.Proof.SeedTop
import Gyre.Party.Proof.SeedCouple
import Gyre.Party.Proof.SeedLazyTop
/-! # Seeds against quantum queries: the games and the steps

All games share one step, on the draws that a move really uses. They differ in where these draws come from and in what the adversary
reads. The slots of a move have three levels, and the place of a slot depends on slots of lower levels alone. In game `D i` the slots up
to level `i` are draws, and the others are read from the adversary's table `s`. In `W i` the slots of level `i` are read from a second table
`t`. In its world `true` the adversary reads `t` on the set `P`, and in its world `false` it never reads `t`. -/
noncomputable section
namespace Gyre.Party.Seeds.Lifted
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal

def level {n : ℕ} : Slot n → ℕ
  | .link .. | .spare _ | .nonce _ | .batch _ | .hedgeSeed _ => 1 | .hedge _ | .session => 2 | .key _ | .coin _ | .sign _ => 3
/-- `τ` holds the places that honest moves have read, `m` counts the moves, and `dead` tells that a place was not new. -/
structure St (p : Setup) where (st : Drawn.State p) (gh : Ghost) (τ : Set Pt) (m : ℕ) (dead : Prop)
abbrev Tbl := Pt → Seed32
abbrev Fresh (p : Setup) := Seed × Draw p
abbrev Eff (p : Setup) := Move → St p → Fresh p → Fresh p
variable {p : Setup} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids links : Fin p.N → Seed) (a : ℕ)

/-! ## The hidden sets -/
def P₁ : Set Pt := {y | (y.1 = .kem ∨ y.1 = .link ∨ y.1 = .batch ∨ y.1 = .nonce ∨ y.1 = .spare ∨ y.1 = .hedgeSeed) ∧ ∃ i, y.2.1.1.take 64 = List.ofFn (links i)}
def P₂ {a : ℕ} (k : Early p a) : Set Pt :=
  {y | y.1 = .hedge ∧ (∃ m, y.2.1.1.take 64 = List.ofFn (hsd (k m).2)) ∨ y.1 = .session ∧ ∃ m, y.2.1.1.take 64 = bs (k m).2}
def Signed : Set Pt := {y | y.1 = .sign ∧ ∃ i, y.2.1.1.take 32 = List.ofFn (hi (ids i))}
/-- The places of keys and coins in the cell `c`, a name of a batch and a party, under the session seed `A c`. -/
def Keyed (p : Setup) (A : Input → Seed32) (c : Bytes) : Set Pt := {y | (y.1 = .key ∨ y.1 = .coin) ∧ y.2.2 = false ∧ c.length = 68 ∧
  ∃ l : Fin p.N, y.2.1.1 = List.ofFn (A (inp c)) ++ c ++ word (l.val + 1)}
/-- The places of coins of signatures under the fresh bytes or the hedge of one of the first moves. -/
def Hedged {a : ℕ} (k : Early p a) : Set Pt :=
  {y | y.1 = .sign ∧ ∃ m, (y.2.1.1.drop 96).take 64 = List.ofFn (k m).1 ∨ (y.2.1.1.drop 96).take 64 = List.ofFn (hdg (k m).2)}
def P₃ {a : ℕ} (k : Early p a) (A : Input → Seed32) : Set Pt := Hedged k ∪ ⋃ c, Keyed p A c
def cellBy (y : Drawn.Proc p) : Bytes := y.member.batch.sid ++ word y.party
/-- The cell in which this move deals, if it does. -/
def dealing (x : Move) (s : Drawn.State p) : Option Bytes := match x with
  | .deliver n b => if 2 ^ 62 ≤ b.length then none else (s.procs[n]?).bind fun y =>
      (opens (Party.oracles κ g) y.member b).map fun B => B.sid ++ word y.party
  | _ => none
def Used (s : Drawn.State p) : Set Bytes := {c | ∃ y ∈ s.procs, ¬ Waits y.member ∧ cellBy y = c}
/-- The cells in which an honest move has read a session seed: the last 68 bytes of a place of a session seed. -/
def Dealt (τ : Set Pt) : Set Bytes := {c | ∃ y ∈ τ, y.1 = .session ∧ c = y.2.1.1.drop (y.2.1.1.length - 68)}
def Told (s : Drawn.State p) : Set Bytes := {c | ∃ y ∈ s.procs, Shown y.member ∧ cellBy y = c}

/-! ## The step -/
def at' (x : Move) (u : St p) (w : Fresh p) : Slot p.N → Option Pt := place κ g wide ids links x u.st u.gh w.1 w.2
def New (τ : Set Pt) (q : Slot p.N → Option Pt) : Prop := (∀ j, ∀ y ∈ q j, y ∉ τ) ∧ ∀ j j', ∀ y ∈ q j, y ∈ q j' → j = j'
def step (x : Move) (u : St p) (w : Fresh p) : Except Abort Bytes × St p := if a ≤ u.m then (throw .outOfTurn, u) else
  let q := at' κ g wide ids links x u w; let y := apply κ g H E Ends wide ids x u.st w.2
  (y.1, ⟨y.2, ghost u.st y.2 u.gh w.2, u.τ ∪ {z | ∃ j, z ∈ q j}, u.m + 1,
    u.dead ∨ ¬ New u.τ q ∨ (∃ c ∈ dealing κ g x u.st, c ∈ Dealt u.τ) ∨ ∃ j, ∃ z ∈ q (.sign j), z ∉ Signed ids⟩)
def host (rd : St p → (x : Label × Input) → x.1.Out) (eff : Eff p) := both (σ := St p) (fun x u => .pure (rd u x, u)) fun x u =>
  (unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u (eff x u w)
def start (kem : Fin p.N → Seed) : St p := ⟨blank kem, [], kemSet links, 0, ¬ Function.Injective links⟩

/-! ## Where draws come from -/
def only (L : ℕ) (q : Slot p.N → Option Pt) : Slot p.N → Option Pt := fun j => if level j = L then q j else none
/-- The slots of level `L` read from the table `r`. -/
def pull (L : ℕ) (r : Tbl) : Eff p := fun x u w => (w.1, fun j => (only L (at' κ g wide ids links x u w) j).elim (w.2 j) r)
/-- The same, if the places are new. -/
def pullNew (L : ℕ) (r : Tbl) : Eff p := fun x u w => if New u.τ (only L (at' κ g wide ids links x u w)) then pull κ g wide ids links L r x u w else w
/-- All levels above `L` read from `r`. -/
def above (L : ℕ) (r : Tbl) : Eff p := fun x u w =>
  let w := if L < 1 then pull κ g wide ids links 1 r x u w else w
  let w := if L < 2 then pull κ g wide ids links 2 r x u w else w
  if L < 3 then pull κ g wide ids links 3 r x u w else w
/-- The batch seed and the hedge seed of a move from `k`. -/
def early {a : ℕ} (k : Early p a) : Eff p := fun _ u w =>
  (w.1, fun | .batch b => (timed k u.m w).2 (.batch b) | .hedgeSeed b => (timed k u.m w).2 (.hedgeSeed b) | j => w.2 j)
/-- The session seed from the table `A`, in a cell that is new. -/
def celled (A : Input → Seed32) : Eff p := fun x u w =>
  (w.1, fun | .session => ((dealing κ g x u.st).filter (· ∉ Dealt u.τ)).elim (w.2 .session) (A ∘ inp) | j => w.2 j)
/-- The fresh bytes and the hedge of a move from `k`. -/
def late {a : ℕ} (k : Early p a) : Eff p := fun _ u w =>
  ((timed k u.m w).1, fun | .hedge b => (timed k u.m w).2 (.hedge b) | j => w.2 j)
def hedged {a : ℕ} (k : Early p a) (A : Input → Seed32) : Eff p := fun x u w => celled κ g A x u (late k x u w)
theorem hedged_off {a : ℕ} (k : Early p a) (A : Input → Seed32) (x : Move) (u : St p) (w w' : Fresh p) (e : w.1 = w'.1)
    (h : ∀ j, level j ≠ 3 → w.2 j = w'.2 j) : (hedged κ g k A x u w).1 = (hedged κ g k A x u w').1 ∧
      ∀ j, level j ≠ 3 → (hedged κ g k A x u w).2 j = (hedged κ g k A x u w').2 j := by
  refine ⟨by simp only [hedged, celled, late, timed]; split; exacts [rfl, e], fun j hj => ?_⟩
  cases j
  case session => simp only [hedged, celled, late, h _ hj]
  case hedge => simp only [hedged, celled, late, timed]; split; exacts [rfl, h _ hj]
  all_goals exact h _ hj
/-- What the adversary reads: the table, and in the last game the keys and coins of disclosed seeds. -/
def seen (L : ℕ) (s : Tbl) (u : St p) (x : Label × Input) : x.1.Out := if L < 3 then merge g s x else reply (merge g s) u.st x
def D (L : ℕ) (base : Eff p) (s : Tbl) := host κ g H E Ends wide ids links a (seen g L s) fun x u w => above κ g wide ids links L s x u (base x u w)
def seenW (L : ℕ) (P : Set Pt) (s t : Tbl) (b : Bool) (u : St p) (x : Label × Input) : x.1.Out :=
  if b ∧ ¬ u.dead then merge g (P.piecewise t s) x else seen g L s u x
def W (L : ℕ) (base : Eff p) (P : Set Pt) (s t : Tbl) (b : Bool) := host κ g H E Ends wide ids links a (seenW g L P s t b) fun x u w =>
  above κ g wide ids links L s x u (pullNew κ g wide ids links L t x u (base x u w))
/-- The two worlds read the point differently. -/
def Differ (L : ℕ) (P : Set Pt) (s t : Tbl) (u : St p) (x : Label × Input) : Prop := seenW g L P s t true u x ≠ seenW g L P s t false u x
def same : Eff p := fun _ _ w => w
def Over (NG N : ℕ) (r : (Bytes × Bytes × Sig) × St p) : Prop := Won H E NG N r.1 r.2.st ∨ r.2.st.Clash ∨ r.2.dead

/-! ## The steps -/
def All (P : (p : Setup) → Fixed → Table → (Bytes → Out) → (Rho → Mat) → (Rho → Prop) → Bool → (ids links : Fin p.N → Seed) → ℕ → Prop) : Prop :=
  ∀ p κ g H E Ends wide ids links (a : ℕ), p.N ≤ 128 → a < 2 ^ 64 → P p κ g H E Ends wide ids links a
abbrev Run (α : Type) := Prog Move Move.Reply α
/-- The code's game on a whole table is `D 0`. -/
def Begins : Prop := All fun p κ g H E Ends wide ids links a => ∀ s NG N (𝒜 : Run _), Law.Calls (fun y => !(y matches .hash _)) 𝒜 a →
  mean (lawWith (fun x u => Env.closed.law (Party.answer p κ (merge g s) (machine (Party.oracles κ (merge g s)) H E Ends wide) ids links x u))
      𝒜 ⟨[], none, [], [], []⟩) (fun r => ind (Wins (p := p) H E NG N r.1 r.2)) ≤
    mean (lawWith (D κ g H E Ends wide ids links a 0 same s) 𝒜 (start links (kemOf links s))) fun r => ind (Over H E NG N r)
/-- On the mixed table, the game below is world `true` until a place is not new. -/
def Mixes : Prop := All fun p κ g H E Ends wide ids links a => ∀ s t NG N (𝒜 : Run _),
  let F := fun r => ind (Over H E NG N r); let r := (P₁ links).piecewise t s
  (mean (lawWith (D κ g H E Ends wide ids links a 0 same r) 𝒜 (start links (kemOf links r))) F ≤
      mean (lawWith (W κ g H E Ends wide ids links a 1 same (P₁ links) s t true) 𝒜 (start links (kemOf links t))) F) ∧
  (∀ (k : Early p a) kem, mean (lawWith (D κ g H E Ends wide ids links a 1 (early k) ((P₂ k).piecewise t s)) 𝒜 (start links kem)) F ≤
      mean (lawWith (W κ g H E Ends wide ids links a 2 (early k) (P₂ k) s t true) 𝒜 (start links kem)) F) ∧
  ∀ (k : Early p a) A kem, mean (lawWith (D κ g H E Ends wide ids links a 2 (hedged κ g k A) ((P₃ k A).piecewise t s)) 𝒜 (start links kem)) F ≤
      mean (lawWith (W κ g H E Ends wide ids links a 3 (hedged κ g k A) (P₃ k A) s t true) 𝒜 (start links kem)) F
/-- A table that is read once at each place, and never by the adversary, gives fresh draws. `base` passes the slots of level `L` on, and its
other slots do not read them. -/
def Draws : Prop := All fun p κ g H E Ends wide ids links a => ∀ (L : ℕ) (base : Eff p) P s (α : Type) (𝒜 : Run α) (F : α × St p → ℝ≥0∞),
  (∀ x u w w', w.1 = w'.1 → (∀ j, level j ≠ L → w.2 j = w'.2 j) → (base x u w).1 = (base x u w').1 ∧ ∀ j, level j ≠ L → (base x u w).2 j = (base x u w').2 j) →
  (∀ x u w j, level j = L → (base x u w).2 j = w.2 j) →
  (∀ u, mean (unif Tbl) (fun t => mean (lawWith (W κ g H E Ends wide ids links a L base P s t false) 𝒜 u) F) =
    mean (lawWith (D κ g H E Ends wide ids links a L base s) 𝒜 u) F) ∧
  (Function.Injective links → mean (unif Tbl) (fun t => mean (lawWith (W κ g H E Ends wide ids links a L base P s t false) 𝒜 (start links (kemOf links t))) F) =
    mean (unif _) fun kem => mean (lawWith (D κ g H E Ends wide ids links a L base s) 𝒜 (start links kem)) F)
/-- Seeds may be drawn at the start, and session seeds read from a table of cells. -/
def Ahead : Prop := All fun p κ g H E Ends wide ids links a => ∀ (L : ℕ) s (α : Type) (𝒜 : Run α) (F : α × St p → ℝ≥0∞) kem,
  let run (base : Eff p) := mean (lawWith (D κ g H E Ends wide ids links a L base s) 𝒜 (start links kem)) F
  run same = mean (unif (Early p a)) (fun k => run (early k)) ∧ (run same = mean (unif (Input → Seed32)) fun A => run (celled κ g A)) ∧
    ∀ A, run (celled κ g A) = mean (unif (Early p a)) fun k => run (hedged κ g k A)
/-- No program names a point that the two worlds read differently, but with these chances. -/
def Hidden : Prop := ∀ (p : Setup) κ g H E Ends wide (a : ℕ) (𝒩 : Run (Option (Label × Input))), p.N ≤ 128 → a < 2 ^ 64 →
  (∀ ids s, (mean (unif (Fin p.N → Seed)) fun links => mean (unif Tbl) fun t =>
    mean (lawWith (W κ g H E Ends wide ids links a 1 same (P₁ links) s t false) 𝒩 (start links (kemOf links t)))
      fun r => ind (∃ x ∈ r.1, Differ g 1 (P₁ links) s t r.2 x)) ≤ p.N / 2 ^ 512) ∧
  (∀ ids links kem s, (mean (unif (Early p a)) fun k => mean (unif Tbl) fun t =>
    mean (lawWith (W κ g H E Ends wide ids links a 2 (early k) (P₂ k) s t false) 𝒩 (start links kem))
      fun r => ind (∃ x ∈ r.1, Differ g 2 (P₂ k) s t r.2 x)) ≤ 2 * a / 2 ^ 512) ∧
  ∀ ids links kem s, (mean (unif (Early p a)) fun k => mean (unif (Input → Seed32)) fun A => mean (unif Tbl) fun t =>
    mean (lawWith (W κ g H E Ends wide ids links a 3 (hedged κ g k A) (P₃ k A) s t false) 𝒩 (start links kem))
      fun r => ind (∃ x ∈ r.1, Differ g 3 (P₃ k A) s t r.2 x)) ≤ 2 * a / 2 ^ 512 + 1 / 2 ^ 256
/-- In the last game a place is new unless secrets meet or a cell is used twice, and the game is the one with drawn secrets. -/
def Closes : Prop := ∀ (p : Setup) κ g H E Ends wide (a : ℕ) s NG N (𝒜 : List Bytes → Run _) kem, p.N ≤ 128 → a < 2 ^ 64 →
  (∀ k, Law.Calls (fun y => !(y matches .hash _)) (𝒜 k) a) →
  (mean (unif (Fin p.N → Seed)) fun ids => mean (unif (Fin p.N → Seed)) fun links =>
    mean (lawWith (D κ g H E Ends wide ids links a 3 same s) (𝒜 (keysOf κ ids)) (start links kem)) fun r => ind (Over H E NG N r)) ≤
  (mean (unif (Fin p.N → Seed)) fun ids => mean (unif _) fun coins =>
    mean (lawWith (fun x u => Env.closed.law (Drawn.answer κ (merge g s) H E Ends wide ids x u)) (𝒜 (keysOf κ ids)) ⟨[], none, [], [], [], ⟨kem, coins⟩⟩)
      fun r => ind (Won H E NG N r.1 r.2 ∨ r.2.Clash)) + .ofReal (guessed p 0 a)
end Gyre.Party.Seeds.Lifted
