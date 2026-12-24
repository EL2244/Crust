import MoulinUnaided.Proof.Whole.Flat.OnePathLines
open _root_.Common Moulin.Engine MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded.Follow.Even
open Classical Finset MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins)
open MoulinUnaided.Whole.DigestLayer.Lines (Many on chain_on aim_on deed_on note_on wide widen apart apart_old apart_new)
variable {G : Setup} {It Pad Share Long σ₀ Q α : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {Y : Says G It} {nb : ℕ}
  {P : Finset (Party G)}

variable {N : Hosts G} {A : Public N → Codes G It Pad Share Long} {route : ℕ → ℕ → Option (Fin (n + 1))}
  {Λ : Many n R α} {S : ∀ x, Lines.Reach B (Λ.σ x)} {keep : Bool} {O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y}
  {z z₁ : Old (N := N) (It := It) Λ} {z' : New (N := N) (It := It) Λ} {I : ∀ x, Λ.σ x → Prop}
abbrev own (B : Stack G It Pad Share Long σ₀ R) : Lines.Reach B σ₀ := ⟨B.sealed, B.regate, B.pads, B.repad⟩
variable (I) in
abbrev Equal : Old (N := N) (It := It) Λ → New (N := N) (It := It) Λ → Prop := Rel fun x a b => a = b ∧ I x b
variable (S I) in
structure Kept : Prop where
  host : ∀ x q z, I x z → Leaves (I x ·.2) (Λ.host x q z)
  regate : ∀ x z T π, I x z → I x ((S x).regate T π z).2
  repad : ∀ x z g l j π, I x z → I x ((S x).repad g l j π z).2
theorem walk_leaves {Z β : Type} {V : Z → Type} {O : (z : Z) → V z} {p : Prog Z V β} {E a} (h : Leaves E p) (w : Walk O p a) :
    E a := by
  induction w with
  | ret => exact h
  | draw b hb _ ih => exact ih (h b)
  | ask _ ih => exact ih (h _)
variable (K : Kept S I)
include K
omit [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] in
theorem pair_same : Pair (U := own B) S S O O fun x a b => a = b ∧ I x b where
  host x q _ z _ z₁ l w := ⟨z₁, l.1 ▸ w, rfl, walk_leaves (E := (I x ·.2)) (a := (_, z₁)) (K.host x q z l.2) (l.1 ▸ w)⟩
  reads _ _ _ l := l.1 ▸ ⟨rfl, rfl⟩
  regate x _ z T π l := l.1 ▸ ⟨rfl, rfl, l.1 ▸ K.regate x z T π l.2⟩
  repad x _ z g m j π l := l.1 ▸ ⟨rfl, rfl, l.1 ▸ K.repad x z g m j π l.2⟩
theorem free_same (l : Equal I z z') {y r}
    (w : Walk O ((Lines.Stay.game B A nb route Λ).host (.free y) z) (r, z₁)) :
    ∃ z₁', Walk O ((Handed.game B A Y nb route Λ keep).host (.free y) z') (r, z₁') ∧ Equal I z₁ z₁' :=
  free_up (U := own B) (pair_same K) l w
theorem reads_same (O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y) (l : Equal I z z') (m) :
    (Handed.sight B A Y Λ S).logged (m, z') = (Lines.Stay.sight B A Λ S).logged (m, z) ∧
    (Handed.sight B A Y Λ S).sealed z' = (Lines.Stay.sight B A Λ S).sealed z :=
  reads_up (U := own B) (pair_same (O := O) K) l m
theorem carries_same {Z : Type} {V : Z → Type} {ν f h e} {Ω : (y : Empty ⊕ (Lines.Stay.game B A nb route Λ).Z ⊕ Ora N _) → _}
    {Ω' : (y : Empty ⊕ Z ⊕ Ora N _) → _}
    (hc : ∀ c z r, (∀ q, c ≠ .free q) →
      Walk (Carry.down (Λ := Lines.Stay.game B A nb route Λ) Ω) ((Handed.game B A Y nb route Λ keep).host c z) r →
      Walk (Carry.down (Λ := ⟨New (It := It) Λ, Z, V, ν, f, h, e⟩) Ω') (h c z) r)
    (x y) (hy : ∀ j t name, y = .start j t name → t.old ∪ t.new ⊆ P) :
    Pairwise.OnHosts.Carry.Carries (B := Lines.net (n := n) B A) (B' := Handed.net B A Y Λ) (Λ := Lines.Stay.game B A nb route Λ)
      (Λ' := (⟨New (It := It) Λ, Z, V, ν, f, h, e⟩ : Layer _ _ α _ _ _)) (x, y) (x, some (up y)) (fun r => (r.1, r.2.1)) Ω Ω'
      (Lines.Stay.sight B A Λ S) (Handed.sight B A Y Λ S) id (Equal I) (fun _ => Quiet P) fun a => a.task.old ∪ a.task.new ⊆ P :=
  carries (U := own B) (pair_same K) hc x y hy
end MoulinUnaided.Whole.DigestLayer.Seeded.Follow.Even
