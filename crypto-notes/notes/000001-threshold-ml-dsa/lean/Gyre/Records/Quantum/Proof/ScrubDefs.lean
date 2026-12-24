import Gyre.Records.Quantum.Proof.ScrubWay
import Gyre.Records.Quantum.Proof.ScrubLog
import Gyre.Records.Quantum.Proof.ScrubLook
import Gyre.Records.Quantum.Proof.Facts
/-! # The tags that the table may hold, and the two halves of the step from game 1 to game 2 -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Function Prog
open Finset hiding val
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted.Scrub (val val_seq val_le_one Close close_read close_guess close_each fills)
open scoped ENNReal
variable {p : Setup} {π : Primitives}

/-- The place of a tag of member number `l` for dealer number `i` in the table of honest code. -/
abbrev PT (sid : Digest) (i l : ℕ) (y : Digest) : Late.In (kinds p π) ⊕ Side p π := PV (.tag 0 sid i l y)
/-- The key is shown, the dealer has disclosed, or the member has made the tag. -/
def Permit (m : Mem p π) (sid : Digest) (i l : ℕ) (y : Digest) : Prop := m.Shown sid i l ∨ (sid, i) ∈ m.opened ∨
  ∃ w ∈ m.state.procs, ∃ k, w.num w.party = l ∧ w.num k = i ∧ w.batch.map (·.sid) = some sid ∧ y ∈ w.said ∧ (w.keys k).isSome
def Clean (m : Mem p π) (U : Known p π) : Prop :=
  (∀ x ∈ m.state.procs, Fit x) ∧ ∀ sid i l y, U (PT sid i l y) ≠ none → Permit m sid i l y
/-- What follows reads the list as a set. -/
def Blind {α β : Type} (K : α × Mem p π × Log p π → Tabs p π β) (φ : β → ℝ≥0∞) : Prop :=
  ∀ a m l l' U, LogEq l l' → val law₂ (K (a, m, l)) φ U ≤ val law₂ (K (a, m, l')) φ U
/-- One step of game 1 wins at most `N / 2 ^ 256` more often than one step of game 2, and a read of the oracle no more often. -/
def NearStep : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) enc mat Γ H E
  (x : In p π ⊕ Move p π) (m : Mem p π) (l : Log p π) (U : Known p π), Good 2 z ω enc (m, l) U → Clean m U →
  ∀ (β : Type) (K : Two In.Out (fun _ => Sent p π) x × Mem p π × Log p π → Tabs p π β) (φ : β → ℝ≥0∞), (∀ b, φ b ≤ 1) → Blind K φ →
    val law₂ (host 1 z ω enc mat Γ H E x (m, l) >>= K) φ U ≤
      val law₂ (host 2 z ω enc mat Γ H E x (m, l) >>= K) φ U + x.isRight.toNat * (p.N * (2 ^ 256)⁻¹)
/-- Game 2 keeps the table clean until a clash or a touch. -/
def CleanStep : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) enc mat Γ H E
  (x : In p π ⊕ Move p π) (m : Mem p π) (l : Log p π) (U : Known p π), Good 2 z ω enc (m, l) U → Clean m U →
  ∀ r ∈ (lawWith (ro law₂) (host 2 z ω enc mat Γ H E x (m, l)) U).support, Stop z r.1.2 ∨ Clean r.1.2.1 r.2
/-- A read touches the place of a tag only if it reads that tag, as honest code or at a shown key. -/
theorem look_tags (z : Seeds p.N π) (ν : ℕ → Digest) (honest all inlaid : Prop) (m : Mem p π) (x : In p π) :
    Path (fun a => ∀ sid i l y, a = PT sid i l y → (∃ k, x = .tag k sid i l y) ∧ ((honest ∨ all) ∨ m.Shown sid i l)) (fun _ _ => True) (fun _ => True)
      (look z ν honest all inlaid m x) := (look_priv z ν honest all inlaid m x).mono (fun _ h _ _ _ _ e => h _ e) fun _ => id
/-- The member is corrupt or has made the tag. -/
def Made (s : State p π) (x : Proc p π) (b : Batch p π) (y : Party p → Digest) (i : Party p) : Prop :=
  i ∈ p.C ∨ ∃ w ∈ s.procs, w.party = i ∧ w.batch.map (·.sid) = some b.sid ∧ y i ∈ w.said ∧ (w.keys x.party).isSome
/-- At an address that has not disclosed, the table may hold the tag of a listed member if and only if it is corrupt or has made the tag. -/
theorem permit_iff [Inhabited π.kem.EK] {T : Table p π} {z ν inlaid enc m l} (S : Sound T z ν inlaid enc m l) (hc : ¬ Clash l) {x b y i}
    (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hi : (b.M i).isSome) :
    Permit m b.sid (x.num x.party) (x.num i) (y i) ↔ (b.sid, x.num x.party) ∈ m.opened ∨ Made m.state x b y i := by
  obtain ⟨n, -, F⟩ := S.fine hx
  have sh := S.shown_iff hc hx hb (F.within b hb i hi)
  constructor
  · rintro (h | h | ⟨w, hw, k, e₁, e₂, e₃, e₄, e₅⟩)
    · exact (sh.1 h).symm.imp id .inl
    · exact .inl h
    obtain ⟨wb, t, -, wl⟩ := S.peer hc hx hb ⟨hw, rfl, e₃⟩
    obtain ⟨n', -, F'⟩ := S.fine hw
    rw [t.num] at e₁ e₂
    cases F.num_inj (F.within b hb _ (F'.keyed b wb k e₅).1) F.member e₂
    exact .inr (.inr ⟨w, hw, F.num_inj (F.within b hb _ wl) (F.within b hb i hi) e₁, e₃, e₄, e₅⟩)
  · rintro (h | h | ⟨w, hw, rfl, e₃, e₄, e₅⟩)
    · exact .inr (.inl h)
    · exact .inl (sh.2 (.inl h))
    have t := (S.peer hc hx hb ⟨hw, rfl, e₃⟩).2.1.num
    exact .inr (.inr ⟨w, hw, x.party, by rw [t], by rw [t], e₃, e₄, e₅⟩)
end Gyre.Records.Typed.Lifted.Scrub
