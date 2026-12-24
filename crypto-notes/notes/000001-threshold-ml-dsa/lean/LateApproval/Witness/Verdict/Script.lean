import LateApproval.Proof.Hide.Run
import LateApproval.Proof.Figures

/-! # One list of one position in the late game, for any form -/
noncomputable section
namespace LateApproval.Witness
open Common Common.KeyOnly Finset Function Classical MoulinTables Hide
open MoulinCores (Chal)
open scoped ENNReal
variable {F : Form} {p : Profile} {α : Type}

/-- A Commit that meets the rules. -/
def broad (r : Row) : Moves := ⟨0, (fun _ => √(r.smooth₁ + 32 * 1183 ^ 2), fun _ => √(r.smooth₂ + 1200 ^ 2)), True⟩
theorem broad_wide (r : Row) : (broad r).Wide r := by
  have a : 0 ≤ r.smooth₁ := by cases r <;> simp only [Row.smooth₁] <;> positivity
  have b : 0 ≤ r.smooth₂ := by cases r <;> simp only [Row.smooth₂] <;> positivity
  exact ⟨fun _ => ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).ge⟩, fun _ => ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).ge⟩⟩
/-- The position with the attempt 0 and the kit 0. -/
def place : Position := ⟨0, 0, 0⟩
/-- The list on the empty message with this position alone. -/
def single (p : Profile) : Listing p := ⟨∅, [], 0, [place]⟩

/-- A nonce, a kit, a coin, Commit and the complete list, and then `K` on the replies. -/
def opening (v₁ : F.Named₁) (v₂ : F.Named₂) (K : F.Cover × Writes → F.Face × Writes → Unit × Writes → (Vec 5 Fq × Vec 6 Fq) × Writes → Toss × Writes →
    Prog (Use F p) Use.Shown α) : Prog (Use F p) Use.Shown α :=
  .ask (.nonce 0 v₁) fun r => .ask (.kit 0 v₂) fun φ => .ask (.coin 0) fun u => .ask (.commit 0 (broad F.row)) fun e => .ask (.complete (single p)) fun w =>
    K r φ u e w
/-- Mask and the verdict at the position, and then the result `E` of the replies. -/
def closing (c : Chal) (E : F.M × Writes → Option (Vec 5 Fq) × Writes → α) : Prog (Use F p) Use.Shown α :=
  .ask (.mask 0 0 c) fun D => .ask (.verdict 0 0 c D.1) fun z => .ret (E D z)

variable (N : Counts) (ball : Seed → Out) (k : Public) (test : Test F) (v₁ : F.Named₁) (v₂ : F.Named₂)
/-- The record before the list is complete. -/
def before (r : F.Cover) (φ : F.Face) (e : Vec 5 Fq × Vec 6 Fq) : Seen F p :=
  (((({} : Seen F p).note (.nonce 0 v₁) r).note (.kit 0 v₂) φ).note (.coin 0) ()).note (.commit 0 (broad F.row)) e
/-- The record after it. -/
def ready (r : F.Cover) (φ : F.Face) (e : Vec 5 Fq × Vec 6 Fq) (κ : Toss) (d : Plus × Option Chal) : Seen F p :=
  (before v₁ v₂ r φ e).note (.complete (single p)) κ [d]
/-- The chance of the result on a run of the late game that is not lost. -/
abbrev chance (D : Prog (Use F p) Use.Shown Prop) (s : Seen F p) : ℝ≥0∞ :=
  worth (fun x (s : Seen F p) => s.Allows N x) (lateAnswer ball k test) (fun a _ => ind a) D s
theorem odds_eq (D : Prog (Use F p) Use.Shown Prop) : (kept (late N ball k test) {}).odds D = (chance N ball k test D {}).toReal := by
  rw [Run.odds, ← mean_ind]
  simp only [ind_kept]
  exact congrArg _ (mean_guarded (ok := fun x (s : Seen F p) => s.Allows N x) (h := lateAnswer ball k test) (fun x => (x.refuse, []))
    (fun a _ => ind a) D (some {}))

variable {N}
theorem chance_opening (tries : 1 ≤ N.tries) (calls : 5 ≤ N.calls) (K) : chance N ball k test (opening (p := p) v₁ v₂ K) {} =
    mean (F.coverLaw v₁) fun r => mean (F.faceLaw v₂) fun φ => mean (unif (Vec 5 Fq)) fun e => mean (unif (Vec 6 Fq)) fun Ω => mean (unif Toss) fun κ =>
      mean (unif Plus) fun y => mean (unif (Fin 16 → Out)) fun o =>
        chance N ball k test (K (r, []) (φ, []) ((), []) ((e, Ω - k.1.2.app e), []) (κ, [opened k.1.2 (single p) place y o]))
          (ready v₁ v₂ r φ (e, Ω - k.1.2.app e) κ (y, pickOf ball o)) := by
  have a₁ : ({} : Seen F p).Allows N (.nonce 0 v₁) := ⟨rfl, by show 0 < _; omega⟩
  have a₂ (r) : (({} : Seen F p).note (.nonce 0 v₁) r).Allows N (.kit 0 v₂) := ⟨rfl, by show 1 < _; omega⟩
  have a₃ (r φ) : ((({} : Seen F p).note (.nonce 0 v₁) r).note (.kit 0 v₂) φ).Allows N (.coin 0) := ⟨id, by show 2 < _; omega⟩
  have a₄ (r φ) : (((({} : Seen F p).note (.nonce 0 v₁) r).note (.kit 0 v₂) φ).note (.coin 0) ()).Allows N (.commit 0 (broad F.row)) :=
    ⟨⟨by simp [Seen.note, Seen.after], rfl, tries, trivial, broad_wide _⟩, by show 3 < _; omega⟩
  have a₅ (r φ e) : (before (p := p) v₁ v₂ r φ e).Allows N (.complete (single p)) :=
    ⟨by simp [before, Seen.Rules, Seen.note, Seen.after, single, place, Listing.items], by show 4 < _; omega⟩
  have g (r φ e κ) : ¬ (before (p := p) v₁ v₂ r φ e).Guessed κ (single p) := fun ⟨_, h⟩ => h rfl
  simp only [chance, opening, worth, if_pos a₁, lateAnswer, Common.mean_map', Option.elim_some, if_pos (a₂ _), if_pos (a₃ _ _), mean_pure', if_pos (a₄ _ _),
    mean_bind']
  refine mean_congr _ fun r _ => mean_congr _ fun φ _ => mean_congr _ fun e _ => mean_congr _ fun Ω _ => ?_
  refine (if_pos (a₅ r φ _)).trans (mean_congr _ fun κ _ => ?_)
  erw [if_neg (g r φ _ κ)]
  simp only [single, openAll, Common.mean_map', mean_bind', mean_pure', Option.elim_some]
  rfl
theorem chance_closing (calls : 7 ≤ N.calls) {c : Chal} (hc : Fit c) (E) (r φ e κ y) :
    chance N ball k test (closing (p := p) c E) (ready v₁ v₂ r φ e κ (y, some c)) = mean (unif F.M) fun D => mean (test r φ c D (broad F.row)) fun z =>
      mean ((ready (p := p) v₁ v₂ r φ e κ (y, some c)).finish k 0 c z) fun z => ind (E (D, []) (z, [])) := by
  have w : (ready (p := p) v₁ v₂ r φ e κ (y, some c)).At 0 0 ⟨single p, [some c], 0, none⟩ 0 :=
    ⟨by simp [ready, Seen.note, Seen.after, single, place, List.idxOf?], by simp [ready, Seen.note, Seen.after, single], place, rfl, rfl, rfl⟩
  have a₆ : (ready (p := p) v₁ v₂ r φ e κ (y, some c)).Allows N (.mask 0 0 c) := ⟨⟨hc, rfl, _, _, w⟩, by show 5 < _; omega⟩
  have a₇ (D) : ((ready (p := p) v₁ v₂ r φ e κ (y, some c)).note (.mask 0 0 c) D).Allows N (.verdict 0 0 c D) :=
    ⟨⟨by simp [Seen.note, Seen.after], _, w, rfl, rfl⟩, by show 6 < _; omega⟩
  simp only [chance, closing, worth, if_pos a₆, lateAnswer, Common.mean_map', Option.elim_some, if_pos (a₇ _), mean_bind']
  rfl

end LateApproval.Witness
