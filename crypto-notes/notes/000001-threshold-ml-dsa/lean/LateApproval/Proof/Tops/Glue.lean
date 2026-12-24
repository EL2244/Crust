import LateApproval.Proof.Tops.Along
import LateApproval.Proof.Games
import LateApproval.Proof.Figures
import MoulinTables.Proof.Wire.Ends.Counts
import MoulinTables.Proof.Two.Wire.Calls

/-! # From the games behind the gate to the games with no gate -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical

namespace Three
open MoulinTables
variable {p : Profile} {C C' : Finset p.Party} {Q : ℕ}
/-- A wider excuse gives a smaller chance. -/
theorem but_le {E E' : Book p → Bytes → Prop} {A : Adversary p (Bytes × Sig)} (h : Leaves (fun r => E' r.2 r.1.1 → E r.2 r.1.1) (around C C' Q A)) :
    Pr (but C C' Q E A) ≤ Pr (but C C' Q E' A) :=
  Along.pr <| .same _ fun key => ((Along.self h).serve (keeper key) {}).bind fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨_, _⟩ ⟨⟨e, e'⟩, _⟩ => by
    cases e'; exact .last _ e
theorem game_le {E : Book p → Bytes → Prop} {ν : Notion} {A : Late p (Bytes × Sig)}
    (h : Leaves (fun r => E r.2 r.1.1.1 → Excused C r.2 r.1.2 r.1.1.1 ν) (around C C' Q (door.gated A))) :
    Pr (game C C' Q ν A) ≤ Pr (but C C' Q E (door.shut A)) := by
  have e : around C C' Q (door.shut A) = (fun r => (r.1.1, r.2)) <$> around C C' Q (door.gated A) := serve_map ..
  rw [game, but, e]
  exact Along.pr <| .same _ fun key => ((Along.image h _).serve (keeper key) {}).bind fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ ⟨_, _⟩ ⟨⟨e, e'⟩, _⟩ => by
    cases e'; exact .last _ e
theorem reads_late : Reads (SignedLate C) := fun B B' e => by
  funext msg; simp only [SignedLate, Book.Agreed, e]
/-- A message that is signed late is excused in each notion but `released`. -/
theorem Kept.excused {B : Book p} {G : Gate p} (h : Kept C B G) {ν : Notion} (hν : ν ≠ .released) {msg} (e : SignedLate C B msg) : Excused C B G msg ν := by
  cases ν; exacts [absurd rfl hν, e, h.2 _ e]
theorem unforgeable_from (orders : Orders) (core : Core) : Unforgeable := fun p C C' Q ν A h m ok hC hf hQ calls => by
  refine within hQ ENNReal.toReal_nonneg (((game_le ?_).trans (core p C C' Q _ h m ok hC hf hQ calls)).trans_eq (zero_add _).symm)
  refine Ends.mono (orders p C C' Q _ A ok hC hf) fun r k e => ?_
  by_cases hν : ν = .released
  · subst hν; exact e
  · exact k.1.excused hν (k.2 _ e)

namespace Wire
open MoulinTables.Wire
variable {R : Rings p}
theorem game_le {E : Book p → Bytes → Prop} {ν : Notion} {A : Late R (Bytes × Sig)}
    (h : ∀ key, Leaves (fun r => E r.2.1.book r.1.1.1 → Excused C r.2.1.book r.1.2 r.1.1.1 ν) (Clerk.played C C' Q key (door.gated A))) :
    Pr (game C C' Q ν A) ≤ Pr (but C C' Q E (door.shut A)) := by
  have e (key) : Clerk.played C C' Q key (door.shut A) = (fun r => (r.1.1, r.2)) <$> Clerk.played C C' Q key (door.gated A) := serve_map ..
  simp only [game, but, e]
  exact Along.pr <| .same _ fun key => ((Along.image (h key) _).aside _).bind fun ⟨⟨⟨_, _⟩, _⟩, _, _⟩ _ ⟨e, e'⟩ => by
    cases e'; exact .last _ e
/-- The bound on messages with no gate, for messages that are signed late. -/
theorem late_le (core : CoreLate) (tr : Translates) {A : Player R (Bytes × Sig)} {h h' m : ℕ} {ε : ℝ} (ok : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C')
    (hf : #C' = p.f) (hQ : Q ≤ 2 ^ 65) (calls : A.Calls h h' m) : Pr (but C C' Q (SignedLate C) A) ≤ 2 * (h' + m) * ε +
      bound .three Q (h + 544 * m) (33 * m) (World.rom.nma65 true (forger C C' Q (33 * m) (translate C C' Q A))) := by
  have a := tr p R C C' Q _ A h h' m ε (reads_late (C := C)) ok hR hC hf calls
  have b := core p C C' Q _ _ _ ok hC hf.le hQ (translatorCalls p R C C' Q _ A h h' m calls)
  linarith
theorem unforgeable_from (holds : Holds) (core : CoreLate) (tr : Translates) : Unforgeable := fun p R C C' Q _ A _ _ _ _ ok hR hC hf hQ hν calls =>
  within hQ ENNReal.toReal_nonneg ((game_le fun key => Ends.mono (holds p R C C' Q key _ A) fun _ k => k.excused hν).trans
    (late_le core tr ok hR hC hf hQ calls))
end Wire
end Three

namespace Two
open MoulinTables.Two
variable {p : Profile} {C C' : Finset p.Party} {Q : ℕ}
theorem but_le {E E' : Book p → Bytes → Prop} {A : Adversary p (Bytes × Sig)} (h : Leaves (fun r => E' r.2 r.1.1 → E r.2 r.1.1) (around C C' Q A)) :
    Pr (but C C' Q E A) ≤ Pr (but C C' Q E' A) :=
  Along.pr <| .same _ fun key => ((Along.self h).serve (keeper key) {}).bind fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨_, _⟩ ⟨⟨e, e'⟩, _⟩ => by
    cases e'; exact .last _ e
theorem game_le {E : Book p → Bytes → Prop} {ν : Notion} {A : Late p (Bytes × Sig)}
    (h : Leaves (fun r => E r.2 r.1.1.1 → Excused C r.2 r.1.2 r.1.1.1 ν) (around C C' Q (door.gated A))) :
    Pr (game C C' Q ν A) ≤ Pr (but C C' Q E (door.shut A)) := by
  have e : around C C' Q (door.shut A) = (fun r => (r.1.1, r.2)) <$> around C C' Q (door.gated A) := serve_map ..
  rw [game, but, e]
  exact Along.pr <| .same _ fun key => ((Along.image h _).serve (keeper key) {}).bind fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ ⟨_, _⟩ ⟨⟨e, e'⟩, _⟩ => by
    cases e'; exact .last _ e
theorem reads_late : Reads (SignedLate C) := fun B B' e => by
  funext msg; simp only [SignedLate, Book.Agreed, e]
theorem Kept.excused {B : Book p} {G : Gate p.toProfile} (h : Kept C B G) {ν : Notion} (hν : ν ≠ .released) {msg} (e : SignedLate C B msg) :
    Excused C B G msg ν := by
  cases ν; exacts [absurd rfl hν, e, h.2 _ e]
theorem unforgeable_from (orders : Orders) (core : Core) : Unforgeable := fun p C C' Q ν A h m ok hC hf hQ calls => by
  refine within hQ ENNReal.toReal_nonneg (((game_le ?_).trans (core p C C' Q _ h m ok hC hf hQ calls)).trans_eq (zero_add _).symm)
  refine Ends.mono (orders p C C' Q _ A ok hC hf) fun r k e => ?_
  by_cases hν : ν = .released
  · subst hν; exact e
  · exact k.1.excused hν (k.2 _ e)

namespace Wire
open MoulinTables.Two.Wire
variable {R : Rings p}
theorem game_le {E : Book p → Bytes → Prop} {ν : Notion} {A : Late R (Bytes × Sig)}
    (h : ∀ key, Leaves (fun r => E r.2.1.book r.1.1.1 → Excused C r.2.1.book r.1.2 r.1.1.1 ν) (Clerk.played C C' Q key (door.gated A))) :
    Pr (game C C' Q ν A) ≤ Pr (but C C' Q E (door.shut A)) := by
  have e (key) : Clerk.played C C' Q key (door.shut A) = (fun r => (r.1.1, r.2)) <$> Clerk.played C C' Q key (door.gated A) := serve_map ..
  simp only [game, but, e]
  exact Along.pr <| .same _ fun key => ((Along.image (h key) _).aside _).bind fun ⟨⟨⟨_, _⟩, _⟩, _, _⟩ _ ⟨e, e'⟩ => by
    cases e'; exact .last _ e
theorem unforgeable_from (holds : Holds) (core : CoreLate) (tr : Translates) : Unforgeable := fun p R C C' Q ν A h h' m ε ok hR hC hf hQ hν calls => by
  have g := game_le (E := SignedLate C) fun key => Ends.mono (holds p R C C' Q key _ A) fun _ k => k.excused hν
  have a := tr p R C C' Q _ _ h h' m ε (reads_late (C := C)) ok hR hC hf calls
  have b := core p C C' Q _ _ _ ok hC hf.le hQ (translatorCalls p R C C' Q _ _ h h' m calls)
  exact within hQ ENNReal.toReal_nonneg (by linarith)
end Wire
end Two

end LateApproval
