import Gyre.Records.Quantum.Proof.Sound
import Common.Tools.OracleTable
/-! # Lazy runs and fixed tables

A run against random oracles that are drawn as they are read gives only results that a run on fixed tables gives: on any full table
that extends the partial table at its end. So the invariant `Sound`, which holds on every fixed table until a clash, holds along
lazy runs too. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)

section
variable {Z α : Type} {V : Z → Type}
/-- The full table `T` agrees with the partial table `U` wherever `U` holds a value. -/
def Extends (T : (z : Z) → V z) (U : Tab V) : Prop := ∀ z v, U z = some v → T z = v

/-- A lazy run only adds values to its table. -/
theorem lazy_grows (ν : (z : Z) → PMF (V z)) (c : Prog Z V α) (U : Tab V) :
    ∀ r ∈ (lawWith (ro ν) c U).support, ∀ z v, U z = some v → r.2 z = some v := by
  induction c generalizing U with
  | ret a => intro r hr; rw [show Prog.ret a = pure a from rfl, mem_lawWith_pure] at hr; subst hr; exact fun _ _ h => h
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b U r hb
  | ask x k ih =>
    intro r hr z v hz
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e1, e2⟩ := mem_ro ν hy
    refine ih y.1 y.2 r hb z v ?_
    rw [e1]
    by_cases h : z = x
    · subst h; rw [update_self, e2 v hz]
    · rw [update_of_ne h, hz]
theorem Extends.of_grows {T : (z : Z) → V z} {U U' : Tab V} (h : Extends T U') (g : ∀ z v, U z = some v → U' z = some v) :
    Extends T U := fun z v e => h z v (g z v e)
/-- Some full table extends each partial one. -/
theorem exists_extends (ν : (z : Z) → PMF (V z)) (U : Tab V) : ∃ T : (z : Z) → V z, Extends T U :=
  ⟨fun z => (U z).getD (ν z).support_nonempty.some, fun z v e => by simp [e]⟩
/-- Each result of a lazy run is a result of the same program on any full table that extends its last table. -/
theorem lazy_leaves (ν : (z : Z) → PMF (V z)) {P : α → Prop} (c : Prog Z V α) (U : Tab V) :
    ∀ r ∈ (lawWith (ro ν) c U).support, ∀ T : (z : Z) → V z, Extends T r.2 → Leaves P (c.via (Q' := Empty) (R' := Nil) fun x => pure (T x)) → P r.1 := by
  induction c generalizing U with
  | ret a => intro r hr T _ hL; rw [show Prog.ret a = pure a from rfl, mem_lawWith_pure] at hr; subst hr; exact hL
  | draw l k ih => intro r hr T hT hL; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b U r hb T hT (hL b)
  | ask x k ih =>
    intro r hr T hT hL
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hx : T x = y.1 := hT x y.1 (lazy_grows ν (k y.1) y.2 r hb x y.1 (by rw [(mem_ro ν hy).1, update_self]))
    refine ih y.1 y.2 r hb T hT ?_
    rw [← hx]; exact hL
end

variable {p : Setup} {π : Primitives}
theorem Clash.suffix {l l' : Log p π} (h : Clash l) (s : l <:+ l') : Clash l' :=
  let ⟨a, ha, e⟩ := h; ⟨a, s.subset ha, e.imp id fun ⟨b, hb, e⟩ => ⟨b, s.subset hb, e⟩⟩
variable [Inhabited π.kem.EK]
/-- The empty memory and list meet the invariant on every table. -/
theorem sound_empty (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (enc : Use × Digest → Bytes) :
    Sound T z ν inlaid enc .empty [] where
  log := by simp
  signed := by simp [Mem.empty, Book.empty]
  procs := by simp [Mem.empty]
  seeds := by simp [Mem.empty]
  once := .nil
  shown := by simp [Mem.empty, Book.empty]
  disk := by simp [Mem.empty]
  alike := by simp [Mem.empty]
  dealt := by simp [Mem.empty]
  opened := by simp [Mem.empty]
  closed := by simp [Mem.empty]
  noted := by simp [Mem.empty]

/-- A partial table of the games. -/
abbrev Part (p : Setup) (π : Primitives) := Tab (Z := Late.In (kinds p π) ⊕ Side p π) (Two Late.In.Out (Side.Out (p := p) (π := π)))
variable (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Until a clash or a touch, the invariant holds on every full table that extends the drawn part. -/
def Good (s : Mem p π × Log p π) (U : Part p π) : Prop :=
  (Clash s.2 ∨ Touch z s.1.book) ∨ ∀ T : Table p π, Extends T U → Sound T z (nth ω.2) (g = 3) enc s.1 s.2
theorem good_empty : Good g z ω enc (.empty, []) fun _ => none := .inr fun T _ => sound_empty T z _ _ enc
variable {g z ω enc mat Γ H E}
/-- One step of a game keeps the invariant. -/
theorem good_step (kept : Kept) (inj : Injective enc) (hω : Injective ω.2) (hz : Apart z) (x : In p π ⊕ Move p π) {s : Mem p π × Log p π}
    {U : Part p π} (h : Good g z ω enc s U) :
    ∀ r ∈ (lawWith (ro law₂) (host g z ω enc mat Γ H E x s) U).support, Good g z ω enc r.1.2 r.2 := by
  intro r hr
  by_cases hc : Clash r.1.2.2 ∨ Touch z r.1.2.1.book
  · exact .inl hc
  refine .inr fun T hT => ?_
  obtain ⟨-, hs, hk⟩ := lazy_leaves law₂ _ U r hr T hT (kept p π g z ω enc mat Γ H E T x s inj hω hz)
  rcases h with h | h
  · exact absurd (hs h ▸ h) hc
  · exact (or_assoc.2 (hk (h T (hT.of_grows (lazy_grows law₂ _ U r hr))))).resolve_left hc
/-- The same, for the host that the adversary meets. -/
theorem good_under (kept : Kept) (inj : Injective enc) (hω : Injective ω.2) (hz : Apart z) (x : In p π ⊕ Move p π)
    (u : (Mem p π × Log p π) × Part p π) (h : Good g z ω enc u.1 u.2) :
    ∀ r ∈ (under (ro law₂) (host g z ω enc mat Γ H E) x u).support, Good g z ω enc r.2.1 r.2.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact good_step kept inj hω hz x h y hy
end Gyre.Records.Typed.Lifted
