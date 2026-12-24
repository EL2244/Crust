import RobustTables.Proof.Chain.Over.Basic
import RobustTables.Proof.Batches.Over

/-! # The moves of batches, and the look at what a party has sent -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ : Type} {ε : ℝ}
  {X : Rules F C C'} {N : ℕ} {code : F.Dg → Bytes} {g : Fns Y E} {sd : Side R C σ} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}

/-- The two sides agree on all moves of batches. -/
theorem agree_all (J : Joined Y E X ε) (S : Shared g) (x : Batch.Turn Y E) : Agree X N g key c υ ω x := by
  cases x
  case read | start => exact simTouch p F Y C C' E X N ε J g key c υ ω _ S trivial
  case collect => exact simCollect_of valuesOut p F Y C C' E X N ε J g key c υ ω _ S trivial
  case cover => exact simCover p F Y C C' E X N ε J g key c υ ω _ S trivial
  case move x =>
    cases x
    case pass => exact simCover p F Y C C' E X N ε J g key c υ ω _ S trivial
    case late => exact simLate p F Y C C' E X N ε J g key c υ ω _ S trivial
    all_goals exact simFront p F Y C C' E X N ε J g key c υ ω _ S trivial
  all_goals exact simSmall_of (engineStep_of valuesShown) p F Y C C' E X N ε J g key c υ ω _ S trivial
theorem marked_eq {x : Act E R} {l : HallL E R σ} (h : ∀ r, ¬ Fails g key x l r) : marked X N code g sd key υ x l = actL X N code g sd key υ x l := by
  rw [marked]
  conv_rhs => rw [← PMF.map_id (actL X N code g sd key υ x l)]
  exact congrArg (PMF.map · _) (funext fun a => by simp only [h, or_false, id])
theorem actL_batch {x : Batch.Turn Y E} (h : Rides x) (l : HallL E R σ) : actL X N code g sd key υ (.batch x) l =
    (left X N g key υ x (l.1.home, l.2.1)).map fun a => (a.1, { l.1 with home := a.2.1, said := telling l.1.home.front l.1.said x a.1 }, a.2.2, l.2.2) := by
  have e : act X N true ports code key υ (.batch x) l.1 = (fun r => (r.1, { l.1 with home := r.2, said := telling l.1.home.front l.1.said x r.1 })) <$>
      below (turn X N true ports key υ x l.1.home) := by
    cases x
    case cover => exact h.elim
    case move y => cases y <;> first | rfl | exact h.elim
    all_goals rfl
  rw [actL, e, lawWith_map, beside_below, Batch.Over.left, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem formBy_batch {x : Batch.Turn Y E} (h : Rides x) (k) (r : HallR E R σ) :
    formBy code g sd key k (.batch x) r = (k x r.1).map fun a => (a.1, a.2, r.2) := by
  cases x
  case cover => exact h.elim
  case move y => cases y <;> first | rfl | exact h.elim
  all_goals rfl
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem telling_congr {G G' : Y.firm.Front} (h : G.chosen = G'.chosen) (said) (x : Batch.Turn Y E) (r : x.Reply) : telling G said x r = telling G' said x r := by
  unfold telling
  split <;> simp only [h]

theorem onBatch_of (kl : KeepsL) (kr : KeepsR) : OnBatch := by
  intro p F Y C C' E R _ _ X code N ε T g σ sd key c υ ω x S h l r t
  rcases x with x | x | ⟨j, y⟩
  rotate_left
  · exact h.elim
  · rw [marked_eq fun _ => id]
    refine (show Coupled _ 1 0 (PMF.map _ (PMF.pure _)) _ from ?_)
    rw [PMF.pure_map]
    refine Coupled.pure (.inr (.inr ⟨?_, t⟩))
    have e : r.1.2.2.1.told = l.1.home.held.told := congrArg (·.told) t.base.desks.held
    simp only [t.said, e]
  rw [marked_eq fun _ => id]
  by_cases d : Rides x
  swap
  · have : (∃ a, x = .cover a) ∨ ∃ j b K, x = .move (.pass j b K) := by
      cases x
      case cover => exact .inl ⟨_, rfl⟩
      case move y => cases y <;> first | exact (d trivial).elim | exact .inr ⟨_, _, _, rfl⟩
      all_goals exact (d trivial).elim
    rcases this with ⟨a, rfl⟩ | ⟨j, b, K, rfl⟩
    all_goals
      refine (show Coupled _ 1 0 (PMF.map _ (PMF.pure _)) _ from ?_)
      rw [PMF.pure_map]
      exact Coupled.pure (.inr (.inr ⟨rfl, t⟩))
  rw [actL_batch d, formBy_batch d]
  refine Coupled.map ((coupled_support (agree_all T.joined S x _ _ t.base)).mono ?_ le_rfl le_rfl)
  rintro a b ⟨dead | ⟨e, base⟩, ha, hb⟩
  · exact .inl dead
  obtain ⟨fx, un, tk, rc⟩ := kl p F Y C C' E R X code N ε T g key c υ ω x _ _ d t.base a ha
  obtain ⟨td, st, nm, en⟩ := kr p F Y C C' E R X code N ε T g key c υ ω x _ _ d t.base b hb
  refine .inr (.inr ⟨e, base, t.side, t.known, t.runs, fun n => ?_, fun n h => ?_, fun n y h => ?_, un t.under, st t.staged, fun n ⟨i, hi⟩ y hy => ?_,
    en t.ends, t.sets, ?_, t.whole, t.unbroken, fun n K h => ?_⟩)
  · refine (t.offers n).trans ?_
    by_cases u : l.1.track.offers n = none
    · simp only [u, Option.map_none]
    · simp only [offerOn, fx (t.offered n u).1]
  · exact ⟨(fx (t.offered n h).1).symm ▸ (t.offered n h).1, (t.offered n h).2⟩
  · obtain ⟨rid, o, B, z, w, ⟨B', s, r₁, r₂, r₃⟩, lot, hB, first, rfl⟩ := t.string n y h
    obtain ⟨B₁, h₁, x₁, f₁⟩ := rc rid B hB
    obtain rfl := Option.some.inj (hB.symm.trans r₁)
    exact ⟨rid, o, B₁, z, w, ⟨B₁, s, h₁, x₁.trans r₂, r₃⟩, lot, h₁, (f₁ (first ▸ nofun)).trans first, rfl⟩
  · rcases tk n i hi with old | ready
    · exact nm _ (t.named n ⟨i, old⟩ y hy)
    · have := (base.fronts.stage i n).2.1.2 ready
      rcases st t.staged i n with u | u | u
      · cases this.symm.trans u
      · cases this.symm.trans u
      · exact u y hy
  · show b.2.2.1.told = telling l.1.home.front l.1.said x a.1
    rw [td, t.said, e]
    exact telling_congr t.base.fronts.chosen ..
  · obtain ⟨rid, o, ⟨B, s, r₁, r₂, r₃⟩, rest⟩ := t.cuts n K h
    obtain ⟨B₁, h₁, x₁, -⟩ := rc rid B r₁
    exact ⟨rid, o, ⟨B₁, s, h₁, x₁.trans r₂, r₃⟩, rest⟩

end RobustTables.Chain.Onto
