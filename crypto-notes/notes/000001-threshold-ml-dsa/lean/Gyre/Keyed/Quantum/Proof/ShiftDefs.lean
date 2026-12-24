import Gyre.Keyed.Quantum.Proof.HideHost
/-! # Shifts of hidden values on fixed tables

A shift moves one hidden value and relabels the private table around it, so that honest code reads the same values at
the moved places. It moves a dealer's key for one member, the value of a tag key, the value of one half of a pad key, or a
uniform link key. Honest code that holds a dealer's key holds the moved key, so a memory moves with the tables. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- The first honest party whose link to `l` has the ciphertext `ct`, as `uniformKey` finds it. -/
def owner (z : Seeds p.N π) (l : Party p) (ct : π.kem.CT) : Option (Party p) :=
  (List.finRange p.N).find? fun i => i ∉ p.C ∧ True ∧ (z.link i l).1 = ct
/-- Offsets for uniform link keys, for dealers' keys, for tag keys and for halves of pad keys. The last three are indexed by
the dealer's address and the member. -/
structure Shift (p : Setup) where
  (du : Party p → Party p → Key) (dk dt dh : Address p → Party p → Key)
variable (δ : Shift p) (z : Seeds p.N π)
/-- The offset of a link key at a read of a mask. -/
def Shift.U (b : Bool) (l : Party p) (ct : π.kem.CT) : Key := if b = false ∧ l ∉ p.C then (owner z l ct).elim 0 (δ.du · l) else 0
/-- The offset of the key of dealer `i` in the batch `sid` for `l`. -/
def Shift.D (sid : Digest) (i l : Party p) : Key := δ.dk (sid, i) l
/-- The private table of the shifted run, read off the private table `T`. -/
def Shift.priv (T : Table p π) : (x : In p π) → x.Out
  | .mask b K ct sid i l κ => (T (.inr (.inr (.inl (.mask b (K + δ.U z b l ct) ct sid i l κ)))) : Key) + δ.D sid i l
  | .kappa k sid i l => T (.inr (.inr (.inl (.kappa (k + δ.D sid i l) sid i l))))
  | .stream k sid i l => T (.inr (.inr (.inl (.stream (k + δ.D sid i l) sid i l))))
  | .half k sid i l => (T (.inr (.inr (.inl (.half (k + δ.D sid i l) sid i l)))) : Key) + δ.dh (sid, i) l
  | .tagKey k sid i l => (T (.inr (.inr (.inl (.tagKey (k + δ.D sid i l) sid i l)))) : Key) + δ.dt (sid, i) l
  | x => T (.inr (.inr (.inl x)))
/-- The tables of the shifted run. -/
def Shift.table (T : Table p π) : Table p π
  | .inl y => T (.inl y)
  | .inr (.inl x) => T (.inr (.inl x))
  | .inr (.inr (.inl x)) => δ.priv z T x
  | .inr (.inr (.inr a)) => ((T.keys a).1 + δ.dk a, (T.keys a).2)
/-- The uniform link keys of the shifted run. -/
def Shift.uni (u : Party p → Party p → Key) : Party p → Party p → Key := u + δ.du
/-- A process of the shifted run: a dealer holds its moved keys, and a member the moved keys of its dealers. -/
def Shift.proc (x : Proc p π) : Proc p π := match x.batch with
  | some b => { x with out := fun l => x.out l + δ.D b.sid x.party l, keys := fun i => (x.keys i).map (· + δ.D b.sid i x.party) }
  | none => x
/-- The memory of the shifted run. -/
def Shift.mem (m : Mem p π) : Mem p π := { m with state := { m.state with procs := m.state.procs.map δ.proc } }
/-- The state of the Hide host in the shifted run. -/
def Shift.hst (s : HState p π) : HState p π := (δ.uni s.1, δ.mem s.2.1, s.2.2)
/-- The shift moves only values of honest links, and of honest dealers whose address has not disclosed: for an honest
member, or for a corrupt member while no process has dealt there, and then a key or a tag key alone. -/
def Shift.Live (m : Mem p π) : Prop :=
  (∀ a l, (δ.dk a l ≠ 0 ∨ δ.dt a l ≠ 0 ∨ δ.dh a l ≠ 0) → a.2 ∉ p.C ∧ a ∉ m.opened ∧
    (l ∈ p.C → δ.dh a l = 0 ∧ ∀ x ∈ m.state.procs, x.party = a.2 → x.batch.map (·.sid) ≠ some a.1)) ∧
  ∀ i l, δ.du i l ≠ 0 → i ∉ p.C ∧ l ∉ p.C

theorem key_add_self (a : Key) : a + a = 0 := by funext i; exact CharTwo.add_self_eq_zero (a i)
theorem key_add_add (a b : Key) : a + b + b = a := by rw [add_assoc, key_add_self, add_zero]
theorem keys_add_add {ι : Type} (a b : ι → Key) : a + b + b = a := by funext i; exact key_add_add (a i) (b i)
theorem Table.congr_priv (T : Table p π) {x y : In p π} (h : x = y) : HEq (T (.inr (.inr (.inl x)))) (T (.inr (.inr (.inl y)))) := by
  subst h; rfl
theorem Shift.table_keys (T : Table p π) (a : Address p) : (δ.table z T).keys a = ((T.keys a).1 + δ.dk a, (T.keys a).2) := rfl
theorem Shift.table_hash (T : Table p π) : (δ.table z T).hash = T.hash := rfl
theorem Shift.table_inl (T : Table p π) (y) : δ.table z T (.inl y) = T (.inl y) := rfl
theorem Shift.table_pub (T : Table p π) (x) : δ.table z T (.inr (.inl x)) = T (.inr (.inl x)) := rfl
theorem Shift.table_table (T : Table p π) : δ.table z (δ.table z T) = T := by
  funext y
  rcases y with y | x | x | a
  · rfl
  · rfl
  · cases x with
    | mask b K ct sid i l κ =>
      simp only [Shift.table, Shift.priv]; rw [key_add_add]; exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | half k sid i l =>
      simp only [Shift.table, Shift.priv]; rw [key_add_add]; exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | tagKey k sid i l =>
      simp only [Shift.table, Shift.priv]; rw [key_add_add]; exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | kappa k sid i l => exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | stream k sid i l => exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | _ => rfl
  · simp only [Shift.table, Table.keys, keys_add_add]
theorem Shift.uni_uni (u : Party p → Party p → Key) : δ.uni (δ.uni u) = u := by
  funext i; exact keys_add_add (u i) (δ.du i)
theorem uniformKey_withU (u : Party p → Party p → Key) {l : Party p} (hl : l ∉ p.C) (ct : π.kem.CT) :
    uniformKey p.C True (withU z (δ.uni u)) l ct = (uniformKey p.C True (withU z u) l ct).map (· + δ.U z false l ct) := by
  have a (v : Party p → Party p → Key) : uniformKey p.C True (withU z v) l ct = (owner z l ct).map (v · l) := by
    simp only [uniformKey, owner, withU]; congr 2; funext i; exact decide_eq_decide.2 Iff.rfl
  rw [a, a, Shift.U, if_pos ⟨rfl, hl⟩]
  cases owner z l ct <;> rfl
end Gyre.Keyed.Typed.Lifted
