import Gyre.Party.Many.Statement.Counter
import Gyre.Party.Many.Proof.SeedDefs
import Gyre.Party.Quantum.Proof.SeedAll
/-! # Seeds against quantum queries: the games and the steps

All games share one step, on the draws that a move really uses. They differ in where these draws come from and in what the adversary
reads. The slots of a move have three levels, and the place of a slot depends on slots of lower levels alone. In game `D i` the slots up
to level `i` are draws, and the others are read from the adversary's table `s`. In `W i` the slots of level `i` are read from a second table
`t`. In its world `true` the adversary reads `t` on the set `P`, and in its world `false` it never reads `t`. -/
noncomputable section
namespace Gyre.Party.Many.Seeds.Lifted
open Common Classical Finset Function
open Gyre.Party.Seeds hiding Fresh All Dealt
open Gyre.Party.Seeds.Lifted (level Tbl Fresh New only P₂ Hedged)
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open Gyre.Party.Many.Drawn (reply Clash guessed)
open scoped ENNReal

def vaultParts (K : ℕ) : (Fin K → Seed) × (Fin K → Seed → Seed32) ≃ Vault K := ⟨fun y => ⟨y.1, y.2⟩, fun v => (v.kem, v.coins), fun _ => rfl, fun _ => rfl⟩
instance (K : ℕ) : Fintype (Vault K) := .ofEquiv _ (vaultParts K)
instance (K : ℕ) : Nonempty (Vault K) := ⟨⟨0, 0⟩⟩
/-- `v` holds the link keys and the coins of links, `τ` the places that honest moves have read, `m` counts the moves, and `dead` tells that
a place was not new. -/
structure St (p : Setup) (K : ℕ) where (st : Drawn.State p) (v : Vault K) (gh : Ghost) (τ : Set Pt) (m : ℕ) (dead : Prop)
abbrev Eff (p : Setup) (K : ℕ) := Move p → St p K → Fresh p → Fresh p
/-- A name of a batch with the number of a dealer, and the size of the record less one. -/
abbrev Room := Bytes × Fin 128
abbrev Sessions := Input × Fin 128 → Seed32
def Sessions.at (A : Sessions) (c : Room) : Seed32 := A (inp c.1, c.2)
variable {p : Setup} {K : ℕ} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) (wide : Bool)
  (ids : Fin p.N → Seed) (links : Fin K → Seed) (a : ℕ)

/-! ## The hidden sets -/
def P₁ : Set Pt := {y | (y.1 = .kem ∨ y.1 = .link ∨ y.1 = .batch ∨ y.1 = .nonce ∨ y.1 = .spare ∨ y.1 = .hedgeSeed) ∧ ∃ i, y.2.1.1.take 64 = List.ofFn (links i)}
/-- The places of keys and coins in the cell `c`, under its session seed. -/
def Keyed (A : Sessions) (c : Room) : Set Pt := {y | (y.1 = .key ∨ y.1 = .coin) ∧ y.2.2 = false ∧ c.1.length = 68 ∧
  ∃ i ∈ upTo (c.2.val + 1), y.2.1.1 = List.ofFn (A.at c) ++ c.1 ++ word i}
def P₃ {a : ℕ} (k : Early p a) (A : Sessions) : Set Pt := Hedged k ∪ ⋃ c, Keyed A c
def size (c : Committee) : Fin 128 := .ofNat 128 (c.keys.length - 1)
def cellBy (y : Pr p) : Room := (y.member.1.batch.sid ++ word y.member.1.me, size y.record)
/-- The cell in which this move deals, if it does. -/
def dealing (x : Move p) (s : Drawn.State p) : Option Room := match x with
  | .deliver n b => if Shut s b then none else (s.procs[n]?).bind fun y =>
      (opens (Party.oracles κ g) y.member.1 b).map fun B => (B.sid ++ word y.member.1.me, size y.record)
  | _ => none
/-- The cells in which an honest move has read a session seed: the last 68 bytes of a place of a session seed. -/
def Dealt (τ : Set Pt) : Set Bytes := {c | ∃ y ∈ τ, y.1 = .session ∧ c = y.2.1.1.drop (y.2.1.1.length - 68)}
def Told (s : Drawn.State p) : Set Room := {c | ∃ y ∈ s.procs, Shown y.member.1 ∧ cellBy y = c}

/-! ## The step -/
def at' (x : Move p) (u : St p K) (w : Fresh p) : Slot p.N → Option Pt := place κ K g wide ids links x u.st u.gh w.1 w.2
def step (x : Move p) (u : St p K) (w : Fresh p) : Except Abort Bytes × St p K := if a ≤ u.m then (throw .outOfTurn, u) else
  let q := at' κ g wide ids links x u w; let y := apply κ K g H E Ends dec wide ids u.v x u.st w.2
  (y.1, ⟨y.2, u.v, ghost u.st y.2 u.gh w.2, u.τ ∪ {z | ∃ j, z ∈ q j}, u.m + 1,
    u.dead ∨ ¬ New u.τ q ∨ ∃ c ∈ dealing κ g x u.st, c.1 ∈ Dealt u.τ⟩)
def host (rd : St p K → (x : Label × Input) → x.1.Out) (eff : Eff p K) := both (σ := St p K) (fun x u => .pure (rd u x, u)) fun x u =>
  (unif (Fresh p)).map fun w => step κ g H E Ends dec wide ids links a x u (eff x u w)
def start (v : Vault K) : St p K := ⟨blank, v, [], vaultSet links, 0, ¬ Injective links⟩

/-! ## Where draws come from -/
/-- The slots of level `L` read from the table `r`. -/
def pull (L : ℕ) (r : Tbl) : Eff p K := fun x u w => (w.1, fun j => (only L (at' κ g wide ids links x u w) j).elim (w.2 j) r)
/-- The same, if the places are new. -/
def pullNew (L : ℕ) (r : Tbl) : Eff p K := fun x u w => if New u.τ (only L (at' κ g wide ids links x u w)) then pull κ g wide ids links L r x u w else w
/-- All levels above `L` read from `r`. -/
def above (L : ℕ) (r : Tbl) : Eff p K := fun x u w =>
  let w := if L < 1 then pull κ g wide ids links 1 r x u w else w
  let w := if L < 2 then pull κ g wide ids links 2 r x u w else w
  if L < 3 then pull κ g wide ids links 3 r x u w else w
/-- The batch seed and the hedge seed of a move from `k`. -/
def early {a : ℕ} (k : Early p a) : Eff p K := fun _ u w =>
  (w.1, fun | .batch b => (timed k u.m w).2 (.batch b) | .hedgeSeed b => (timed k u.m w).2 (.hedgeSeed b) | j => w.2 j)
/-- The session seed from the table `A`, in a cell that is new. -/
def celled (A : Sessions) : Eff p K := fun x u w =>
  (w.1, fun | .session => ((dealing κ g x u.st).filter (·.1 ∉ Dealt u.τ)).elim (w.2 .session) A.at | j => w.2 j)
/-- The fresh bytes and the hedge of a move from `k`. -/
def late {a : ℕ} (k : Early p a) : Eff p K := fun _ u w =>
  ((timed k u.m w).1, fun | .hedge b => (timed k u.m w).2 (.hedge b) | j => w.2 j)
def hedged {a : ℕ} (k : Early p a) (A : Sessions) : Eff p K := fun x u w => celled κ g A x u (late k x u w)
theorem hedged_off {a : ℕ} (k : Early p a) (A : Sessions) (x : Move p) (u : St p K) (w w' : Fresh p) (e : w.1 = w'.1)
    (h : ∀ j, level j ≠ 3 → w.2 j = w'.2 j) : (hedged κ g k A x u w).1 = (hedged κ g k A x u w').1 ∧
      ∀ j, level j ≠ 3 → (hedged κ g k A x u w).2 j = (hedged κ g k A x u w').2 j := by
  refine ⟨by simp only [hedged, celled, late, timed]; split; exacts [rfl, e], fun j hj => ?_⟩
  cases j
  case session => simp only [hedged, celled, late, h _ hj]
  case hedge => simp only [hedged, celled, late, timed]; split; exacts [rfl, h _ hj]
  all_goals exact h _ hj
/-- What the adversary reads: the table, and in the last game the keys and coins of disclosed seeds. -/
def seen (L : ℕ) (s : Tbl) (u : St p K) (x : Label × Input) : x.1.Out := if L < 3 then merge g s x else reply κ ids (merge g s) u.st x
def D (L : ℕ) (base : Eff p K) (s : Tbl) := host κ g H E Ends dec wide ids links a (seen κ g ids L s) fun x u w => above κ g wide ids links L s x u (base x u w)
def seenW (L : ℕ) (P : Set Pt) (s t : Tbl) (b : Bool) (u : St p K) (x : Label × Input) : x.1.Out :=
  if b ∧ ¬ u.dead then merge g (P.piecewise t s) x else seen κ g ids L s u x
def W (L : ℕ) (base : Eff p K) (P : Set Pt) (s t : Tbl) (b : Bool) := host κ g H E Ends dec wide ids links a (seenW κ g ids L P s t b) fun x u w =>
  above κ g wide ids links L s x u (pullNew κ g wide ids links L t x u (base x u w))
/-- The two worlds read the point differently. -/
def Differ (L : ℕ) (P : Set Pt) (s t : Tbl) (u : St p K) (x : Label × Input) : Prop := seenW κ g ids L P s t true u x ≠ seenW κ g ids L P s t false u x
def same : Eff p K := fun _ _ w => w
def Over (NG N : ℕ) (r : (Bytes × Bytes × Sig) × St p K) : Prop := Won κ g H E ids NG N r.1 r.2.st ∨ Clash r.2.st ∨ r.2.dead

/-! ## The steps -/
def All (P : (p : Setup) → (K : ℕ) → Fixed → Table → (Bytes → Out) → (Rho → Mat) → (Rho → Prop) → Decoder → Bool → (Fin p.N → Seed) →
    (Fin K → Seed) → ℕ → Prop) : Prop :=
  ∀ p K κ g H E Ends dec wide ids links (a : ℕ), p.T ≤ #p.C → P p K κ g H E Ends dec wide ids links a
abbrev Run (p : Setup) (α : Type) := Prog (Move p) Move.Reply α
/-- The code's game on a whole table is `D 0`. -/
def Begins : Prop := All fun p K κ g H E Ends dec wide ids links a => ∀ s NG N (𝒜 : Run p _), Law.Calls (fun y => !(y matches .hash _)) 𝒜 a →
  let M := machine (Party.oracles κ (merge g s)) H E Ends dec
  mean (lawWith (fun x u => Env.closed.law (Many.answer κ K ids (merge g s) M links wide x u)) 𝒜 blank)
      (fun r => ind (Wins κ H E ids (Party.oracles κ (merge g s)) M.sharing M.log NG N r.1 r.2)) ≤
    mean (lawWith (D κ g H E Ends dec wide ids links a 0 same s) 𝒜 (start links (vaultOf links s))) fun r => ind (Over κ g H E ids NG N r)
/-- On the mixed table, the game below is world `true` until a place is not new. -/
def Mixes : Prop := All fun p K κ g H E Ends dec wide ids links a => ∀ s t NG N (𝒜 : Run p _),
  let F := fun r : _ × St p K => ind (Over κ g H E ids NG N r); let r := (P₁ links).piecewise t s
  (mean (lawWith (D κ g H E Ends dec wide ids links a 0 same r) 𝒜 (start links (vaultOf links r))) F ≤
      mean (lawWith (W κ g H E Ends dec wide ids links a 1 same (P₁ links) s t true) 𝒜 (start links (vaultOf links t))) F) ∧
  (∀ (k : Early p a) v, mean (lawWith (D κ g H E Ends dec wide ids links a 1 (early k) ((P₂ k).piecewise t s)) 𝒜 (start links v)) F ≤
      mean (lawWith (W κ g H E Ends dec wide ids links a 2 (early k) (P₂ k) s t true) 𝒜 (start links v)) F) ∧
  ∀ (k : Early p a) A v, mean (lawWith (D κ g H E Ends dec wide ids links a 2 (hedged κ g k A) ((P₃ k A).piecewise t s)) 𝒜 (start links v)) F ≤
      mean (lawWith (W κ g H E Ends dec wide ids links a 3 (hedged κ g k A) (P₃ k A) s t true) 𝒜 (start links v)) F
/-- A table that is read once at each place, and never by the adversary, gives fresh draws. `base` passes the slots of level `L` on, and its
other slots do not read them. -/
def Draws : Prop := All fun p K κ g H E Ends dec wide ids links a => ∀ (L : ℕ) (base : Eff p K) P s (α : Type) (𝒜 : Run p α) (F : α × St p K → ℝ≥0∞),
  (∀ x u w w', w.1 = w'.1 → (∀ j, level j ≠ L → w.2 j = w'.2 j) → (base x u w).1 = (base x u w').1 ∧ ∀ j, level j ≠ L → (base x u w).2 j = (base x u w').2 j) →
  (∀ x u w j, level j = L → (base x u w).2 j = w.2 j) →
  (∀ u, mean (unif Tbl) (fun t => mean (lawWith (W κ g H E Ends dec wide ids links a L base P s t false) 𝒜 u) F) =
    mean (lawWith (D κ g H E Ends dec wide ids links a L base s) 𝒜 u) F) ∧
  (Injective links → mean (unif Tbl) (fun t => mean (lawWith (W κ g H E Ends dec wide ids links a L base P s t false) 𝒜 (start links (vaultOf links t))) F) =
    mean (unif _) fun v => mean (lawWith (D κ g H E Ends dec wide ids links a L base s) 𝒜 (start links v)) F)
/-- Seeds may be drawn at the start, and session seeds read from a table of cells. -/
def Ahead : Prop := All fun p K κ g H E Ends dec wide ids links a => ∀ (L : ℕ) s (α : Type) (𝒜 : Run p α) (F : α × St p K → ℝ≥0∞) v,
  let run (base : Eff p K) := mean (lawWith (D κ g H E Ends dec wide ids links a L base s) 𝒜 (start links v)) F
  run same = mean (unif (Early p a)) (fun k => run (early k)) ∧ (run same = mean (unif Sessions) fun A => run (celled κ g A)) ∧
    ∀ A, run (celled κ g A) = mean (unif (Early p a)) fun k => run (hedged κ g k A)
/-- No program names a point that the two worlds read differently, but with these chances. -/
def Hidden : Prop := ∀ (p : Setup) (K : ℕ) κ g H E Ends dec wide (a : ℕ) (𝒩 : Run p (Option (Label × Input))), p.T ≤ #p.C →
  (∀ ids s, (mean (unif (Fin K → Seed)) fun links => mean (unif Tbl) fun t =>
    mean (lawWith (W κ g H E Ends dec wide ids links a 1 same (P₁ links) s t false) 𝒩 (start links (vaultOf links t)))
      fun r => ind (∃ x ∈ r.1, Differ κ g ids 1 (P₁ links) s t r.2 x)) ≤ K / 2 ^ 512) ∧
  (∀ ids (links : Fin K → Seed) v s, (mean (unif (Early p a)) fun k => mean (unif Tbl) fun t =>
    mean (lawWith (W κ g H E Ends dec wide ids links a 2 (early k) (P₂ k) s t false) 𝒩 (start links v))
      fun r => ind (∃ x ∈ r.1, Differ κ g ids 2 (P₂ k) s t r.2 x)) ≤ 2 * a / 2 ^ 512) ∧
  ∀ ids (links : Fin K → Seed) v s, (mean (unif (Early p a)) fun k => mean (unif Sessions) fun A => mean (unif Tbl) fun t =>
    mean (lawWith (W κ g H E Ends dec wide ids links a 3 (hedged κ g k A) (P₃ k A) s t false) 𝒩 (start links v))
      fun r => ind (∃ x ∈ r.1, Differ κ g ids 3 (P₃ k A) s t r.2 x)) ≤ 2 * a / 2 ^ 512 + 128 / 2 ^ 256
/-- In the last game a place is new unless secrets meet or a cell is used twice, and the game is the one with drawn secrets. -/
def Closes : Prop := ∀ (p : Setup) (K : ℕ) κ g H E Ends dec wide (a : ℕ) s NG N (𝒜 : Adversary p) (v : Vault K), p.T ≤ #p.C →
  (∀ k n, Law.Calls (Move.feeds n) (𝒜 k) (2 ^ 64 - 1)) → (∀ k, Law.Calls (fun y => !(y matches .hash _)) (𝒜 k) a) →
  (mean (unif (Fin p.N → Seed)) fun ids => mean (unif (Fin K → Seed)) fun links =>
    mean (lawWith (D κ g H E Ends dec wide ids links a 3 same s) (𝒜 (keys κ ids)) (start links v)) fun r => ind (Over κ g H E ids NG N r)) ≤
  (mean (unif (Fin p.N → Seed)) fun ids =>
    mean (lawWith (fun x u => Env.closed.law (Drawn.answer κ K ids (merge g s) H E Ends dec wide v x u)) (𝒜 (keys κ ids)) blank)
      fun r => ind (Won κ (merge g s) H E ids NG N r.1 r.2 ∨ Clash r.2)) + .ofReal (guessed p K 0 a)
end Gyre.Party.Many.Seeds.Lifted
