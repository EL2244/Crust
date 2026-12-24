import Ml87.Glaze.Centred.Proof.Plants.FoldsActs
import Ml87.Glaze.Centred.Proof.Plants.FoldsKeys
-- A copy of `Glaze.Centred.Proof.Plants.FoldsSteps` at the constants of ML-DSA-87.
/-! # One step of a party on both sides -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Folding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ} {m : Mach π D R} {b b' : Safe π Γ R₀} {g : Lab Γ π R} {i : Party Γ.ρ} {run : ℕ} {s : Kept π Γ.ρ}

namespace Does
variable {x : Both π D R R₀} {p : Lead π Γ α} {L : α → Safe π Γ R₀ → Kept π Γ.ρ → Prop} {L' : β → Safe π Γ R₀ → Kept π Γ.ρ → Prop}
theorem pure {a : α} (ok : Ok C x g) (l : L a x.2 s) : Does test C U n Qr z u X i run (pure a) x s g L := Le.pure ⟨ok, rfl, l⟩
theorem bind (h : Does test C U n Qr z u X i run p x s g L) {f : α → Lead π Γ β}
    (h' : ∀ a (m : Mach π D R) b s g, Ok C (m, b) g → L a b s → Does test C U n Qr z u X i run (f a) (m, b) s g L') : Does test C U n Qr z u X i run (p >>= f) x s g L' := by
  rw [Does, serve_seq]
  refine Le.bind h ?_
  rintro a ⟨m, b⟩ ⟨_, s, g⟩ ⟨ok, rfl, l⟩
  exact h' a m b s g ok l
theorem map (h : Does test C U n Qr z u X i run p x s g L) {f : α → β} (h' : ∀ a b s, L a b s → L' (f a) b s) : Does test C U n Qr z u X i run (f <$> p) x s g L' :=
  h.bind (f := fun a => Pure.pure (f a)) fun a _ b s _ ok l => pure ok (h' a b s l)
theorem ite {c : Prop} [Decidable c] {q} (h : c → Does test C U n Qr z u X i run p x s g L) (h' : ¬ c → Does test C U n Qr z u X i run q x s g L) :
    Does test C U n Qr z u X i run (if c then p else q) x s g L := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem each {k : ℕ} {f : Fin k → Lead π Γ α} (ok : Ok C (m, b) g) (h : ∀ j (m : Mach π D R) b' g, Ok C (m, b') g → Still b b' → Does test C U n Qr z u X i run (f j) (m, b') s g (Quiet b' s)) :
    Does test C U n Qr z u X i run (each k f) (m, b) s g (Quiet b s) :=
  (Le.each (P := fun _ => Eq) (I := fun x y => Ok C x y.2 ∧ y.1 = s ∧ Still b x.2) (g := (s, g)) (fun j x y e => by
    obtain ⟨_, g⟩ := y; obtain ⟨ok, rfl, k⟩ := e
    exact Le.mono (h j x.1 x.2 g ok k) fun _ _ _ y => ⟨y.2.1, y.1, y.2.2.1, k.trans y.2.2.2⟩) ⟨ok, rfl, .refl⟩).mono fun _ _ _ y => ⟨y.2.1, funext y.1, y.2.2⟩
end Does
theorem does_read (ok : Ok C (m, b) g) (y) : Does test C U n Qr z u X i run (act (.ora y)) (m, b) s g (Quiet b s) :=
  (does_ora ok y).mono fun _ _ _ x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1.keeps⟩

variable (C z u) in
/-- The safe holds what the run holds. -/
def Held (b : Safe π Γ R₀) (i : Party Γ.ρ) (r : Run π Γ.ρ) : Prop :=
  Cur C z u b.1 i r.cm (.of (some r)) ∧ (r.round ≠ 2 → Rooted b.1 b.2 i r.cm r.sid r.seeds r.roots)
theorem Cur.still {cm} (h : Cur C z u b.1 i cm s) (k : Still b b') : Cur C z u b'.1 i cm s := k.1 ▸ h
theorem Held.still {r} (h : Held C z u b i r) (k : Still b b') : Held C z u b' i r := ⟨h.1.still k, fun c => (h.2 c).still k⟩
theorem Held.moves {r y} (h : Held C z u b i r) (k : Moves y b b') (ne : (i, r.cm) ≠ y) : Held C z u b' i r :=
  ⟨by have := h.1; rwa [Cur, ← k.1 _ ne] at this, fun c => (h.2 c).moves k ne⟩
variable (C z u i) in
/-- After a step only the run `cm` has changed in the safe, and it is the run of the step or a new one. -/
def After (b : Safe π Γ R₀) (r₀ : Option (Run π Γ.ρ)) (y : Said₅ π Γ × Option (Run π Γ.ρ) × Folder) (b' : Safe π Γ R₀) (s : Kept π Γ.ρ) : Prop :=
  (Still b b' ∧ y.2.1.map s.fill = r₀ ∧ y.2.1 = r₀.map blank) ∨ ∃ cm, Moves (i, cm) b b' ∧ ((b.1.sec (i, cm)).stage = 0 ∨ ∃ r ∈ r₀, r.cm = cm) ∧
    ∀ r ∈ y.2.1, r.cm = cm ∧ blank r = r ∧ Held C z u b' i (s.fill r)
theorem forward_does (ok : Ok C (m, b) g) {r} (held : Held C z u b i r) (f y) :
    Does test C U n Qr z u X i run (forward i (blank r) f y) (m, b) (.of (some r)) g (After C z u i b (some r)) := by
  have stop {m : Mach π D R} {b' g s} (ok : Ok C (m, b') g) (k : Moves (i, r.cm) b b') :
      Does test C U n Qr z u X i run (pure (Said₅.quiet, none, f)) (m, b') s g (After C z u i b (some r)) := .pure ok (.inr ⟨_, k, .inr ⟨r, rfl, rfl⟩, nofun⟩)
  have stay := (Still.refl (b := b)).moves (i, r.cm)
  cases y with
  | two cms parcels =>
    refine .ite (fun _ => (does_take ok cms parcels held.1).bind fun a m b₁ s g ok x => .ite (fun c => ?_) fun _ => stop ok x.1) fun _ => stop ok stay
    refine (does_read ok _).bind ?_
    rintro sid m b₂ _ g ok ⟨rfl, k₂⟩
    refine (does_greet ok sid ((x.2 c).1.still k₂) (k₂.1 ▸ (x.2 c).2)).bind fun same m b₃ s g ok y => (does_coin ok rfl y.2.2).bind ?_
    rintro c m b₄ _ g ok ⟨rfl, k₄⟩
    refine .pure ok (.inr ⟨_, (x.1.trans (k₂.moves _)).trans (y.1.trans (k₄.moves _)), .inr ⟨r, rfl, rfl⟩, ?_⟩)
    rintro _ ⟨⟩
    exact ⟨rfl, rfl, y.2.1.still k₄, fun _ => y.2.2.still k₄⟩
  | three coins same =>
    refine .ite (fun c => .bind (.each ok fun j _ _ _ ok _ => by exact does_read ok _) ?_) fun _ => stop ok stay
    rintro d m b₁ _ g ok ⟨rfl, k₁⟩
    have root := held.2 (by rw [show r.round = 3 from c]; decide)
    refine (does_meet (r := blank r) ok same (held.1.still k₁) (root.still k₁)).bind ?_
    rintro a m b₂ _ g ok ⟨rfl, k₂, cur, root⟩
    replace k₂ := (k₁.moves _).trans k₂
    refine .ite (fun _ => (does_ora ok _).bind ?_) fun _ => stop ok k₂
    rintro ⟨rho, salt⟩ m b₃ _ g ok ⟨rfl, e₃, k₃, t₃⟩
    refine (does_ora ok _).bind ?_
    rintro A m b₄ _ g ok ⟨rfl, e₄, k₄, t₄⟩
    have k₄' : Still b₂ b₄ := ⟨e₄.trans e₃, fun _ _ _ h => k₄ _ _ (k₃ _ _ h)⟩
    refine .bind (does_draw (y := (rho, salt)) (A := A) ok (by exact k₄ _ _ t₃) (by exact t₄)) ?_
    rintro a m b₅ _ g ok ⟨rfl, k₅⟩
    replace k₅ := k₄'.trans k₅
    refine .ite (fun _ => (does_commit ok _).bind ?_) fun _ => stop ok (k₂.trans (k₅.moves _))
    rintro com m b₆ _ g ok ⟨rfl, k₆⟩
    replace k₆ := k₅.trans k₆
    refine .bind (.each ok fun j _ _ _ ok k => by exact .ite (fun _ => does_agree ok j (root.still (k₆.trans k))) fun _ => .pure ok ⟨rfl, .refl⟩) ?_
    rintro agree m b₇ _ g ok ⟨rfl, k₇⟩
    replace k₇ := k₆.trans k₇
    refine .pure ok (.inr ⟨_, k₂.trans (k₇.moves _), .inr ⟨r, rfl, rfl⟩, ?_⟩)
    rintro _ ⟨⟩
    exact ⟨rfl, rfl, cur.still k₇, fun _ => root.still k₇⟩
  | four coms agree =>
    refine .ite (fun c => ?_) fun _ => stop ok stay
    have root := held.2 (by rw [show r.round = 4 from c]; decide)
    refine (does_check (r := blank r) ok agree root).bind ?_
    rintro a m b₁ _ g ok ⟨rfl, k₁⟩
    refine .ite (fun _ => (does_open ok _).bind ?_) fun _ => stop ok (k₁.moves _)
    rintro op m b₂ _ g ok ⟨rfl, k₂⟩
    refine .pure ok (.inr ⟨_, (k₁.trans k₂).moves _, .inr ⟨r, rfl, rfl⟩, ?_⟩)
    rintro _ ⟨⟩
    exact ⟨rfl, rfl, held.1.still (k₁.trans k₂), fun _ => root.still (k₁.trans k₂)⟩
  | five ops =>
    refine .ite (fun c => .bind (.each ok fun j _ _ _ ok _ => by exact does_read ok _) ?_) fun _ => stop ok stay
    rintro d m b₁ _ g ok ⟨rfl, k₁⟩
    split
    swap
    · exact stop ok (k₁.moves _)
    refine (does_ora ok _).bind ?_
    rintro lst m b₂ _ g ok ⟨rfl, e₂, k₂, t₂⟩
    refine (does_ora ok _).bind ?_
    rintro kid m b₃ _ g ok ⟨rfl, e₃, k₃, t₃⟩
    refine .bind (does_store ok (by exact k₃ _ _ t₂) (by exact t₃)) ?_
    rintro _ m b₄ _ g ok ⟨rfl, k₄⟩
    refine (does_sign ok _).bind ?_
    rintro σ m b₅ _ g ok ⟨rfl, k₅⟩
    exact .pure ok (.inr ⟨_, ((k₁.trans ⟨e₂, k₂.keeps⟩).trans (.trans ⟨e₃, k₃.keeps⟩ (k₄.trans k₅))).moves _, .inr ⟨r, rfl, rfl⟩, nofun⟩)
  | load | session => exact stop ok stay
theorem lead_does (ok : Ok C (m, b) g) {r : Option (Run π Γ.ρ)} (held : ∀ y ∈ r, Held C z u b i y) (f x) :
    Does test C U n Qr z u X i run (lead i x (r.map blank) f) (m, b) (.of r) g (After C z u i b r) := by
  refine (does_describe ok).bind ?_
  rintro keys m b₁ _ g ok ⟨rfl, k₁⟩
  have same {b' y f} (k : Still b b') : After C z u i b r (y, r.map blank, f) b' (.of r) := .inl ⟨k, by cases r <;> rfl, rfl⟩
  have inner (kid y) : Does test C U n Qr z u X i run (if kid ∈ f.loaded then (fun o => (Said₅.inner o, r.map blank, f)) <$> act (.session kid y)
      else pure (.quiet, r.map blank, f)) (m, b₁) (.of r) g (After C z u i b r) :=
    .ite (fun _ => (does_session ok kid y).map fun _ _ _ x => x.1 ▸ same (k₁.trans x.2)) fun _ => .pure ok (same k₁)
  have ended {s} : Does test C U n Qr z u X i run (pure (Said₅.quiet, none, f)) (m, b₁) s g (After C z u i b r) := .pure ok (by
    rcases r with _ | r
    exacts [.inl ⟨k₁, rfl, rfl⟩, .inr ⟨_, k₁.moves _, .inr ⟨r, rfl, rfl⟩, nofun⟩])
  have next (y) : Does test C U n Qr z u X i run ((r.map blank).elim (pure (.quiet, none, f)) (forward i · f y)) (m, b₁) (.of r) g (After C z u i b r) := by
    rcases r with _ | r
    · exact ended
    refine Le.mono (forward_does ok ((held r rfl).still k₁) f y) fun _ _ _ x => ⟨x.1, x.2.1, x.2.2.imp (fun y => ⟨k₁.trans y.1, y.2⟩) ?_⟩
    exact fun ⟨cm, a, c, d⟩ => ⟨cm, (k₁.moves _).trans a, k₁.1 ▸ c, d⟩
  rcases x with (_ | _ | y | _ | _) | (_ | _ | _ | _ | ⟨kid, sigs⟩ | ⟨kid, y⟩)
  · refine .ite (fun _ => (does_toss ok).bind ?_) fun _ => ended
    rintro cm m b₂ _ g ok ⟨rfl, k₂⟩
    refine (does_deal ok cm _ keys).map fun e b₃ s x => .inr ⟨cm, ((k₁.trans k₂).moves _).trans x.1, .inl ((k₁.trans k₂).1 ▸ x.2.2), ?_⟩
    rintro _ ⟨⟩
    exact ⟨rfl, rfl, x.2.1, fun c => (c rfl).elim⟩
  · exact .pure ok (same k₁)
  · exact inner _ _
  · exact .pure ok (same k₁)
  · exact .pure ok (same k₁)
  iterate 4 exact next _
  · dsimp only
    cases f.stored kid
    · exact .pure ok (same k₁)
    refine .bind (.each ok fun _ _ _ _ ok _ => by exact does_verify ok _ _ _ _) ?_
    rintro v m b₂ _ g ok ⟨rfl, k₂⟩
    refine .ite (fun _ => (does_load ok kid).bind ?_) fun _ => .pure ok (same (k₁.trans k₂))
    rintro _ m b₃ _ g ok ⟨rfl, k₃⟩
    exact .pure ok (same ((k₁.trans k₂).trans k₃))
  · exact inner _ _

end Glaze.Game.Generated.Plants.Folding
