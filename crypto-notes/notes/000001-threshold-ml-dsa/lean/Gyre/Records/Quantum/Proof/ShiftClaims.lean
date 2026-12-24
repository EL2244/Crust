import Gyre.Records.Quantum.Proof.ShiftState
/-! # Claims on one move of honest code in the two runs

From a memory with the invariant and a shift that moves nothing shown, one move of honest code runs alike on the tables and
on the shifted tables: a test, a dealing, and every other move. The shifted run holds the moved keys, and reads the private table
for masks and gifts only where the key comes from a link. A move that discloses a moved key may reply differently; it opens the
address, after which the shift no longer hides anything there. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- The move discloses the keys of a process whose address the shift moves. -/
def Shift.Discloses (δ : Shift p π) (m : Mem p π) (mv : Move p π) (o : Sent p π) : Prop :=
  (∃ n τ, mv = .disclose n τ) ∧ o.keys ≠ [] ∧
    ∃ x b, m.state.procs[mv.proc]? = some x ∧ x.batch = some b ∧ ∃ l, δ.D b.sid (x.num x.party) l ≠ 0
/-- A test by an honest member. -/
def TestSim : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] (δ : Shift p π) (z₀ : Seeds p.N π) (T : Table p π) (u : LinkKeys π)
  (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (m : Mem p π) (l₀ : Log p π)
  (n : ℕ) (x : Proc p π) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
  (w : Party p → Option (Parcel π)) (s : Sigs p π) (a : Party p → Option (π.kem.CT × Key)),
  Fair p π enc → Apart z₀ → Sound T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) enc m l₀ → δ.Live m →
  m.state.procs[n]? = some x → x.batch = some b →
  Sim T ((δ.table z₀ T).blind (Linked z₀ m (.test n D h w s a))) (withU z₀ u) (withU z₀ (δ.uni u)) (nth ω.2) ((1 : Stage) = 3) m (δ.mem m)
    (fun bk l => bk = m.book ∧ l₀ <:+ l)
    (test enc mat (δ.proc x) b D h w s a) (test enc mat x b D h w s a) fun r' r _ _ => r'.1 = r.1 ∧ r'.2 = δ.proc r.2
/-- A step of a process that has dealt. -/
def StepSim : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] (δ : Shift p π) (z₀ : Seeds p.N π) (T : Table p π) (u : LinkKeys π)
  (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out)
  (E : Rho → Mat) (m : Mem p π) (l₀ : Log p π) (mv : Move p π) (x : Proc p π) (b : Batch p π),
  Fair p π enc → Apart z₀ → Sound T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) enc m l₀ → δ.Live m →
  m.state.procs[mv.proc]? = some x → x.batch = some b →
  Sim T ((δ.table z₀ T).blind (Linked z₀ m mv)) (withU z₀ u) (withU z₀ (δ.uni u)) (nth ω.2) ((1 : Stage) = 3) m (δ.mem m)
    (fun bk l => bk = m.book ∧ l₀ <:+ l)
    (step enc mat Γ H E mv.proc (δ.proc x) b mv (δ.state m.state)) (step enc mat Γ H E mv.proc x b mv m.state)
    fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ δ.Discloses m mv r.1)
/-- Every move but a dealing of a process. The code may run in any memories with the same dealers. -/
def DriveSim : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] (δ : Shift p π) (z₀ : Seeds p.N π) (T : Table p π) (u : LinkKeys π)
  (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out)
  (E : Rho → Mat) (m m₁ m₁' : Mem p π) (l₀ : Log p π) (mv : Move p π),
  Fair p π enc → Apart z₀ → Sound T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) enc m l₀ → δ.Live m →
  m₁.dealt = m.dealt → m₁'.dealt = m.dealt → (∀ n M a o, mv = .deal n M a o → m.state.procs[n]? = none) →
  Sim T ((δ.table z₀ T).blind (Linked z₀ m mv)) (withU z₀ u) (withU z₀ (δ.uni u)) (nth ω.2) ((1 : Stage) = 3) m₁ m₁'
    (fun bk l => bk = m.book ∧ l₀ <:+ l)
    (drive enc mat Γ H E z₀.public mv (δ.state m.state)) (drive enc mat Γ H E z₀.public mv m.state)
    fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ δ.Discloses m mv r.1)
/-- A dealing of a process. A dealing at an address where the shift moves a lone key, or a key for a corrupt member, ends the shift. -/
def DealSim : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] (δ : Shift p π) (z₀ : Seeds p.N π) (T : Table p π) (u : LinkKeys π)
  (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (m : Mem p π) (l₀ : Log p π) (n : ℕ) (x : Proc p π)
  (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π),
  Fair p π enc → Apart z₀ → Sound T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) enc m l₀ → δ.Live m → m.state.procs[n]? = some x →
  Coupled (fun y' y => (y'.1 = y.1 ∧ y'.2.1 = δ.mem y.2.1 ∧ y'.2.2 = y.2.2) ∨ Clash y.2.2 ∨ Touch (withU z₀ u) y.2.1.book ∨
    ¬ δ.Live y.2.1) 1 0
    (fixed ((δ.table z₀ T).blind (Linked z₀ m (.deal n M a o))) (dealAt 1 (withU z₀ (δ.uni u)) ω enc n (δ.proc x) M a o (δ.mem m) l₀))
    (fixed T (dealAt 1 (withU z₀ u) ω enc n x M a o m l₀))
end Gyre.Records.Typed.Lifted
