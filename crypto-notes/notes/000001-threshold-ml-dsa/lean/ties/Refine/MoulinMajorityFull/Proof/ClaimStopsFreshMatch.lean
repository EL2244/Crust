import Common.OracleGames.Proof.WholeTop
import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshOld
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

def TB (g : Tables) (x : Move G) (_ : Fin 3 → Sixty) (_ l : List Point) : Prop :=
  x.isOra = false ∧ ∃ y, (.inr (.g (label "source") y) : Point) ∈ l ∧ Blank (g.fn (.g (label "source") y))
def noteOf (d : Drawn) (l : List Point) : Bool := decide (∃ y, (.inr (.g (label "source") y) : Point) ∈ l ∧
  Blank (d (.inr (.g (label "source") y))))

theorem toP_bind (p : Prog FAll FAns β) (f : β → Prog FAll FAns γ) : toP (p.bind f) = (toP p).bind fun b => toP (f b) := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask c k ih => rcases c with (y | p) | z <;> exact congrArg _ (funext ih)
theorem toP_map (f : β → γ) (p : Prog FAll FAns β) : toP (f <$> p) = f <$> toP p := toP_bind p _

theorem fixed_toP_readF (d : Drawn) (q : Prog Point Point.Ans β) : fixed d (toP (readF q)) = (tracedAt d q).map Prod.fst := by
  induction q with
  | ret b => simp only [readF, toP, fixed, tracedAt, PMF.pure_map]
  | draw p f ih => simp only [readF, toP, fixed, tracedAt, ih, PMF.map_bind]
  | ask z f ih =>
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · simp only [readF, toP, fixed, tracedAt, ih, PMF.map_comp]; rfl
    · simp only [readF, toP, fixed, tracedAt, ih, PMF.map_comp]; rfl
    · simp only [readF]
      split
      · rename_i hl; subst hl; simp only [toP, fixed, tracedAt, ih, PMF.map_comp]; rfl
      · simp only [toP, fixed, tracedAt, ih, PMF.map_comp]; rfl
    · simp only [readF, toP, fixed, tracedAt, ih, PMF.map_comp]; rfl

theorem fixed_mapM {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : β → γ) (p : Prog Z V β) :
    fixed g (f <$> p) = (fixed g p).map f := by
  rw [Law.map_eq, fixed_bind']
  rfl
theorem noteOf_nil (d : Drawn) : noteOf d [] = false := by simp [noteOf]
theorem noteOf_src (d : Drawn) (y : Bytes) (l : List Point) :
    noteOf d (.inr (.g (label "source") y) :: l) = (decide (Blank (d (.inr (.g (label "source") y)))) || noteOf d l) := by
  simp only [noteOf, List.mem_cons, Sum.inr.injEq, Fun.g.injEq, true_and]
  by_cases hb : Blank (d (.inr (.g (label "source") y)))
  · simp only [hb, decide_true, Bool.true_or, decide_eq_true_eq]; exact ⟨y, Or.inl rfl, hb⟩
  · simp only [hb, decide_false, Bool.false_or]
    congr 1
    apply propext
    constructor
    · rintro ⟨x, hx | hx, hbx⟩
      · subst hx; exact absurd hbx hb
      · exact ⟨x, hx, hbx⟩
    · rintro ⟨x, hx, hbx⟩; exact ⟨x, Or.inr hx, hbx⟩
theorem noteOf_side (d : Drawn) (z : Point) (hz : isSource z = false) (l : List Point) : noteOf d (z :: l) = noteOf d l := by
  simp only [noteOf, List.mem_cons]
  congr 1
  apply propext
  constructor
  · rintro ⟨x, hx | hx, hbx⟩
    · subst hx; simp [isSource] at hz
    · exact ⟨x, hx, hbx⟩
  · rintro ⟨x, hx, hbx⟩; exact ⟨x, Or.inr hx, hbx⟩

theorem fixed_toP_readFlag (d : Drawn) (q : Prog Point Point.Ans β) :
    fixed d (toP (readFlag q)) = (tracedAt d q).map fun r => (r.1, noteOf d r.2) := by
  induction q with
  | ret b => simp only [readFlag, toP, fixed, tracedAt, PMF.pure_map, noteOf_nil]
  | draw p f ih => simp only [readFlag, toP, fixed, tracedAt, ih, PMF.map_bind]
  | ask z f ih =>
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · simp only [readFlag, toP, fixed, tracedAt, ih, PMF.map_comp]
      congr 1; funext r; simp [noteOf_side d (.inl z) (by simp [isSource])]
    · simp only [readFlag, toP, fixed, tracedAt, ih, PMF.map_comp]
      congr 1; funext r; simp [noteOf_side d (.inr (.hash y)) (by simp [isSource])]
    · simp only [readFlag]
      split
      · rename_i hl; subst hl
        simp only [toP, toP_map, fixed, tracedAt]
        rw [fixed_mapM, ih, PMF.map_comp, PMF.map_comp]
        congr 1; funext r; simp [noteOf_src]
      · rename_i hl
        simp only [toP, fixed, tracedAt, ih, PMF.map_comp]
        congr 1; funext r; simp [noteOf_side d (.inr (.g l y)) (by simp [isSource, hl])]
    · simp only [readFlag, toP, fixed, tracedAt, ih, PMF.map_comp]
      congr 1; funext r; simp [noteOf_side d (.inr (.prf key l y)) (by simp [isSource])]
end Refine.MoulinMajorityFull
