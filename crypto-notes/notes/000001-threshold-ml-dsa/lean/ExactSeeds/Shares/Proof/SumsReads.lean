import ExactSeeds.Shares.Proof.Sched
/-! What the forms, rows and checks of one attempt read of a hand. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup
open Classical Finset Function Common Engine
/-- The attempt of a wire of Top. -/
def topName : (c : Rg) → Wire c → Option Name | .two, .top x .. => some x | _, _ => none

namespace Congr
variable {Γ : Profile} {G : Engine Γ} {A : Mat} {s : G.Seen} {p p' : G.Hand} {one : Bool} {c : Rg}

/-- The wire belongs to the key, or to the batch of the attempt or of one of its parts, and is no wire of Top of another attempt. -/
def Near (s : G.Seen) (c : Rg) (w : Wire c) : Prop :=
  (Wire.batch c w = none ∨ ∃ x ∈ [s.name, s.kept, s.fresh], Wire.batch c w = some x.1) ∧ ∀ x, topName c w = some x → x = s.name
/-- Two hands agree on all masks, and on the wires of the key, of the attempt and of its parts. -/
structure Agree (s : G.Seen) (p p' : G.Hand) : Prop where
  mask : p.mask = p'.mask
  wire : ∀ c w, Near s c w → p.wire c w = p'.wire c w
/-- Two hands agree on the gate. -/
def Gate (s : G.Seen) (p p' : G.Hand) : Prop := ∀ k, p.wire .long (.gate s.gate k) = p'.wire .long (.gate s.gate k)
/-- The form of the place reads the gate. -/
def Gated : (c : Rg) → Place Γ.σ c → Prop
  | .long, .low _ | .long, .band _ => True
  | _, _ => False

theorem near_owner (P : Part) {w : Wire c} (h : Wire.batch c w = some (s.owner P).1) (n : topName c w = none) : Near s c w :=
  ⟨.inr ⟨s.owner P, by cases P <;> simp [Seen.owner], h⟩, fun x e => by rw [n] at e; cases e⟩
theorem near_key {w : Wire c} (h : Wire.batch c w = none) (n : topName c w = none) : Near s c w :=
  ⟨.inl h, fun x e => by rw [n] at e; cases e⟩
theorem not_gated (n : c ≠ .long) (x : Place Γ.σ c) : ¬ Gated c x := by
  cases c with
  | two => exact id
  | short => exact id
  | long => exact absurd rfl n

namespace Agree
variable (h : Agree s p p')
include h
theorem top (k i) : p.wire .two (.top s.name k i) = p'.wire .two (.top s.name k i) :=
  h.wire _ _ ⟨.inr ⟨s.name, by simp, rfl⟩, fun _ e => (Option.some.inj e).symm⟩
theorem rows (P j n) : p.wire .two (.rows (s.owner P) P j n) = p'.wire .two (.rows (s.owner P) P j n) :=
  h.wire _ _ (near_owner P rfl rfl)
theorem columns (P j n) : p.wire .two (.columns (s.owner P) P j n) = p'.wire .two (.columns (s.owner P) P j n) :=
  h.wire _ _ (near_owner P rfl rfl)
theorem lam (P j) : p.wire .two (.lam (s.owner P) P j) = p'.wire .two (.lam (s.owner P) P j) := h.wire _ _ (near_owner P rfl rfl)
theorem a (P j n) : p.wire .short (.a (s.owner P) P j n) = p'.wire .short (.a (s.owner P) P j n) := h.wire _ _ (near_owner P rfl rfl)
theorem b (P j n) : p.wire .short (.b (s.owner P) P j n) = p'.wire .short (.b (s.owner P) P j n) := h.wire _ _ (near_owner P rfl rfl)
theorem zeta (P j) : p.wire .short (.zeta (s.owner P) P j) = p'.wire .short (.zeta (s.owner P) P j) :=
  h.wire _ _ (near_owner P rfl rfl)
theorem short₁ (i) : p.wire .short (.key₁ i) = p'.wire .short (.key₁ i) := h.wire _ _ (near_key rfl rfl)
theorem short₂ (i) : p.wire .short (.key₂ i) = p'.wire .short (.key₂ i) := h.wire _ _ (near_key rfl rfl)
theorem long₁ (i) : p.wire .long (.key₁ i) = p'.wire .long (.key₁ i) := h.wire _ _ (near_key rfl rfl)
theorem long₂ (i) : p.wire .long (.key₂ i) = p'.wire .long (.key₂ i) := h.wire _ _ (near_key rfl rfl)
theorem kept (i) : p.wire .long (.kept s.kept i) = p'.wire .long (.kept s.kept i) := h.wire _ _ (near_owner .kept rfl rfl)
theorem fresh (i) : p.wire .long (.fresh s.fresh i) = p'.wire .long (.fresh s.fresh i) := h.wire _ _ (near_owner .fresh rfl rfl)

theorem shifts : s.shifts p = s.shifts p' := by
  funext P; cases P <;> simp only [Seen.shifts, h.short₁, h.short₂]
theorem inner (x n) : s.inner p x n = s.inner p' x n := by simp only [Seen.inner, h.shifts, h.b]
theorem fetched (x n) : s.fetched p x n = s.fetched p' x n := by simp only [Seen.fetched, h.mask]
theorem markPair (x i) : s.markPair p x i = s.markPair p' x i := by simp only [Seen.markPair, h.rows, h.columns]
theorem nonce : s.nonce p = s.nonce p' := by funext i; simp only [Seen.nonce, h.kept, h.fresh]
theorem cross (early : Bool) : ∀ c x, s.cross p early c x = s.cross p' early c x
  | .two, .top .. => rfl
  | .two, .mark x => by simp only [Seen.cross, h.markPair]
  | .short, .fetch .. => h.inner ..
  | .short, .shift x => by simp only [Seen.cross, h.a, h.inner, h.fetched]
  | .long, _ => rfl
theorem masked : ∀ c x, p.masked c x = p'.masked c x
  | .two, _ => rfl
  | .short, .fetch .. => by simp only [Hand.masked, h.mask]
  | .short, .shift _ => rfl
  | .long, _ => rfl
theorem line : ∀ c x, (Gated c x → Gate s p p') → s.line A p c x = s.line A p' c x
  | .two, .top .., _ => h.top ..
  | .two, .mark x, _ => by simp only [Seen.line, h.lam, h.rows]
  | .short, .fetch .., _ => rfl
  | .short, .shift x, _ => h.zeta ..
  | .long, .low k, g => by simp only [Seen.line, h.nonce, h.long₂, g trivial k]
  | .long, .band k, g => by simp only [Seen.line, g trivial k]
  | .long, .release i, _ => by simp only [Seen.line, h.nonce, h.long₁]
theorem rest (c x) (g : Gated c x → Gate s p p') : s.rest A p c x = s.rest A p' c x := by
  simp only [Seen.rest, h.line c x g, h.masked]
theorem row (c x) (g : Gated c x → Gate s p p') : s.row A p c x = s.row A p' c x := by
  simp only [Seen.row, h.rest c x g, h.cross]
theorem factors : ∀ c x, s.factors p c x = s.factors p' c x
  | .two, (x, i) => by simp only [Seen.factors, h.markPair]
  | .short, .inl ⟨_, _⟩ => by simp only [Seen.factors, h.b, h.shifts]
  | .short, .inr ⟨x, n⟩ => by simp only [Seen.factors, h.a, h.fetched]
theorem batch (n : c ≠ .long) : s.batch A p one c = s.batch A p' one c := by
  simp only [Seen.batch, h.mask, h.factors, fun x => h.rest (A := A) c x fun g => absurd g (not_gated n x)]
theorem levelWire (c t) : s.levelWire p c t = s.levelWire p' c t := by funext m; simp only [Seen.levelWire, h.mask]
theorem folded (n : c ≠ .long) : ∀ t, s.folded A p one c t = s.folded A p' one c t
  | 0 => h.batch n
  | t + 1 => by simp only [Seen.folded, folded n t, h.levelWire]
theorem term_plain (x) (g : Gated c x → Gate s p p') : s.term A p one (.plain c x) = s.term A p' one (.plain c x) := by
  simp only [Seen.term, h.cross, h.line c x g, h.masked]
theorem term_level (n : c ≠ .long) (t m) : s.term A p one (.level c t m) = s.term A p' one (.level c t m) := by
  simp only [Seen.term, h.folded n, h.mask]
theorem term_opened (n : c ≠ .long) : s.term A p one (.opened c) = s.term A p' one (.opened c) := by
  simp only [Seen.term, h.folded n]
theorem tested {k : Check} (g : ∀ x : Place Γ.σ c, Covers (Γ.fast && one) k c x → Gated c x → Gate s p p') (w i) :
    s.tested A p one k w c i = s.tested A p' one k w c i := by
  unfold Seen.tested
  by_cases f : Folds Γ k c
  · rw [if_pos f, if_pos f, h.folded f.2.2]
  · rw [if_neg f, if_neg f]
    exact if_congr Iff.rfl (sum_congr rfl fun x hx => by rw [h.row c x (g x (mem_filter.1 hx).2)]) rfl
end Agree
/-- Only the checks after Low and after Band cover a place that reads the gate. -/
theorem gated_check {short : Bool} {k : Check} : ∀ {c : Rg} {x : Place Γ.σ c}, Covers short k c x → Gated c x → k = .second ∨ k = .third
  | .two, _, _, g => g.elim
  | .short, _, _, g => g.elim
  | .long, .release _, _, g => g.elim
  | .long, .low _, w, _ => by cases k <;> simp_all [Covers]
  | .long, .band _, w, _ => by cases k <;> simp_all [Covers]
end Congr
end ExactSeeds.Shares.Proof.Setup
