import MoulinUnaided.Proof.Whole.Channels.LateWitBoard
open MoulinUnaided.Box MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.Pairwise.Path (high Run walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N}
  (OK : (z : (W G).K.Z) → (W G).K.V z) (OG : Point (E G) → Val (E G)) (s : Crs (E G)) {X : Board k}

abbrev ρ (k : Kit G) := MoulinUnaided.Whole.Parts.Layouts.rules G k.nb
variable (K dr) in
def pack (z : (W G).K.σ) (X : Board k) : (linked k idle).σ := (dr, X.u, (), (X.b, st s K X.c X.w z), X.v)
abbrev top (k : Kit G) := high (Λ := digests k idle) (T G) k.N (mid (W := W G) OK OG)
variable (K dr) in
def Plays {β : Type} (z : (W G).K.σ) (p : Hub k β) (X : Board k) (a : β) (X' : Board k) : Prop :=
  Under (top OK OG k) (linked k idle).host p (pack K dr s z X) a (pack K dr s z X')
variable {OK OG s}
theorem looks : Looks (W := W G) OK (MoulinUnaided.Whole.BaseLayer.side k.pk) := ⟨⟨_, rfl⟩, fun _ => ⟨_, .ret _⟩⟩
variable {c : ℕ} {j : MoulinUnaided.Box.Party G}
theorem keyed_iff {i} (hj : j ∈ (task (G := G) ρ₀).old) : MoulinUnaided.Whole.Pairwise.Keyed (task ρ₀) j i ↔ i ∈ Others ρ₀ j :=
  ⟨fun h => mem_erase.2 ⟨h.1, h.2.1⟩, fun h => ⟨(mem_erase.1 h).1, (mem_erase.1 h).2, .inr hj⟩⟩

structure Begun (K : ComKeys (E G)) (ρ₀ : ℕ) (X : Board k) (c : ℕ) : Prop where
  len : X.w.runs.length = c ∧ X.c.made.length = c
  passed : X.w.passed = [] ∧ X.c.sent = []
  kept : ∀ x ∈ X.c.kept, x.2 = (0, 0)
  made : ∀ c' < c, ∀ j, (seatsOf ρ₀)[c']? = some j → X.c.made.lookup c' = some (listing (K j) 0)
  book : X.b = { (MoulinUnaided.Whole.DigestLayer.Book.empty : MoulinUnaided.Whole.DigestLayer.Book (E G) (Item G)) with runs := ((seatsOf ρ₀).take c).map (began k ρ₀) }
  keys : X.u.out = [] ∧ X.v.lost = false ∧ (∀ c, X.u.rid c = none) ∧ ∀ w, X.u.rings w = none
  used : ∀ c' ≥ c, ∀ j, (seatsOf ρ₀)[c']? = some j → ∀ i, X.u.used j i = 0
  spare : ∀ j i, j ∉ (task (G := G) ρ₀).old ∨ i ∉ (task (G := G) ρ₀).old → X.u.used j i = 0
  low : ∀ x ∈ X.c.kept, x.1.1 < c

theorem mem_of_lookup {β γ : Type} [BEq β] [LawfulBEq β] {a : β} {b : γ} : ∀ {l : List (β × γ)}, l.lookup a = some b → (a, b) ∈ l
  | (x, y) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · next e => cases h; exact eq_of_beq e ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)
end Moulin.Proof.Late.Wit
