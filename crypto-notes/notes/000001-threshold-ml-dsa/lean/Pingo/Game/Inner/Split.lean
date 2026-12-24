import Pingo.Game.Inner.Split.Merge
import Pingo.Game.Inner.Split.Reads

/-! # Pingo: from the true inner game to stage 1

Both games are one host over tapes that it never changes. The true game reads the tapes as they are, and stage 1 reads each cell
under the layout of its name. A name is registered once and before any read, and for each ledger these tapes are uniform. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
open scoped ENNReal
variable {Γ : Family} (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ)

namespace Splitting
/-- The ledger, the flag for a foul and the state of the true game. -/
abbrev Plain (Γ : Family) := Ledger Γ × Prop × Truth Γ
/-- The true game on the tapes `T`, which it does not keep in its state. -/
def core (T : Tapes Γ) : (x : Bytes ⊕ Inner Γ) → Plain Γ → Common.P (Reply Γ x × Plain Γ)
  | .inl y, r => (·, r) <$> call y
  | .inr x, r => if r.1.Allows C T r.2.2.pick x then
      (fun a => (a.1, ⟨x, a.1⟩ :: r.1, r.2.1, a.2.on fun _ _ => default)) <$> truth C key part r.1 x (r.2.2.on T)
    else pure (Classical.arbitrary _, r.1, True, r.2.2)
def Plain.on (r : Plain Γ) (T : Tapes Γ) : Plain Γ := (r.1, r.2.1, r.2.2.on T)
def Plain.lift (r : Plain Γ) (z : Tapes Γ × Hid Γ) : Ledger Γ × Prop × St Γ := (r.1, r.2.1, { toTruth := r.2.2.on z.1, hid := z.2 })
/-- The tapes agree on groups with a corrupt member and on cells with a registered name. -/
def Known (l : Ledger Γ) (T T' : Tapes Γ) : Prop := Meets C T T' ∧ ∀ L, Agree l L T T'

variable {C key part}
theorem core_truth {r : Plain Γ} (n : Named r.1) (T x) :
    guarded C call (fun s => (s.tapes, s.pick)) (truth C key part) x (r.on T) = (fun y => (y.1, y.2.on T)) <$> core C key part T x r := by
  rcases x with y | x
  · simp only [guarded, core, Functor.map_map]
  by_cases hx : r.1.Allows C T r.2.2.pick x
  · rw [core, if_pos hx, Functor.map_map]
    refine (if_pos hx).trans ?_
    refine (congrArg _ (blind (s := r.2.2.on T) (T := T) n (fun _ _ _ => rfl) hx fun _ _ _ _ _ => rfl)).trans ?_
    rw [Functor.map_map]; rfl
  · rw [core, if_neg hx]; exact if_neg hx
theorem stage_one (l : Ledger Γ) (x s) : stage C key part 1 l x s = base C key part l x s := by
  cases x <;> simp only [stage, Nat.reduceLT, if_true]
theorem core_stage {r : Plain Γ} (n : Named r.1) (z x) :
    guarded C call (fun s => (s.tapes, s.pick)) (stage C key part 1) x (r.lift z) =
      (fun y => (y.1, y.2.lift z)) <$> core C key part (sight C r.1 z) x r := by
  rcases x with y | x
  · simp only [guarded, core, Functor.map_map]
  have m : Meets C (sight C r.1 z) z.1 := fun _ _ h => sight_meets C _ _ h _
  by_cases hx : r.1.Allows C (sight C r.1 z) r.2.2.pick x
  · rw [core, if_pos hx, Functor.map_map]
    refine (if_pos ((m.allows _ _).1 hx)).trans ?_
    rw [stage_one, base, Functor.map_map]
    refine (congrArg _ (blind (s := r.2.2.on (sight C r.1 z)) (T := (layoutFor r.1 x).elim z.1 (merge C · z.1 z.2)) n
      (fun G c h => ?_) hx fun L e G c h => ?_)).trans ?_
    · refine (m G c h).trans ?_
      cases layoutFor r.1 x
      · rfl
      · exact (merge_meets C _ _ _ h c).symm
    · rw [e]; exact sight_home C z G h
    · rw [Functor.map_map]; rfl
  · rw [core, if_neg hx]; exact if_neg fun h => hx ((m.allows _ _).2 h)
theorem core_reads {r : Plain Γ} (n : Named r.1) {T T'} (k : Known C r.1 T T') (x) : core C key part T x r = core C key part T' x r := by
  rcases x with y | x
  · rfl
  by_cases hx : r.1.Allows C T r.2.2.pick x
  · rw [core, core, if_pos hx, if_pos ((k.1.allows _ _).1 hx)]
    refine Eq.symm ((congrArg _ (blind (s := r.2.2.on T) (T := T') n k.1 hx fun L _ => k.2 L)).trans ?_)
    rw [Functor.map_map]; rfl
  · rw [core, core, if_neg hx, if_neg fun h => hx ((k.1.allows _ _).2 h)]
theorem core_keeps {r : Plain Γ × Fips} (n : Named r.1.1) {T x y}
    (hy : y ∈ (under (ro fun _ => unif Out) (core C key part T) x r).support) :
    Named y.2.1.1 ∧ ∀ c L, home r.1.1 c = some L → home y.2.1.1 c = some L := by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  rcases x with y | x
  · obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hw
    exact ⟨n, fun _ _ => id⟩
  by_cases hx : r.1.1.Allows C T r.1.2.2.pick x
  · rw [core, if_pos hx] at hw
    obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hw
    exact ⟨n.stays hx _, fun _ _ => home_stays hx _⟩
  · rw [core, if_neg hx] at hw
    rw [mem_lawWith_pure.1 hw]
    exact ⟨n, fun _ _ => id⟩

/-- The chance of a win from the result and the last state. -/
def outcome (key : KeyOnly.Public) (r : (Bytes × Sig) × Plain Γ × Fips) : ℝ≥0∞ :=
  mean (lawWith (ro fun _ => unif Out) (accepts call 55 key.pk r.1.1 r.1.2) r.2.2) fun v =>
    ind (v.1 ∧ r.1.1 ∉ r.2.1.2.2.msgs ∨ r.2.1.2.2.bad)
theorem split_at (D : Outer Γ (Bytes × Sig)) (E : Fair Γ) :
    (mean (Common.unif (Tapes Γ)) fun T => mean (lawWith (under (ro fun _ => unif Out) (guarded C call (fun s => (s.tapes, s.pick))
      (truth C key part))) D (([], False, { tapes := T, fair := E }), fun _ => none)) (outcome key)) =
    mean (Common.unif (Tapes Γ)) fun T => mean (Common.unif (Hid Γ)) fun H =>
      mean (lawWith (hostAt 1 C key part) D (first T E H)) (verdict 1 key) := by
  have := run_view (h := under (ro fun _ => unif Out) (guarded C call (fun s => (s.tapes, s.pick)) (truth C key part)))
    (h' := hostAt 1 C key part) (fun x r T => under (ro fun _ => unif Out) (core C key part T) x r)
    (fun r T => (r.1.on T, r.2)) (fun r z => (r.1.lift z, r.2)) (fun r => sight C r.1.1) (fun r => Known C r.1.1)
    (Inv := fun r => Named r.1.1)
    (fun x r T n => by simp only [under, core_truth n, lawWith_map, PMF.map_comp]; rfl)
    (fun x r z n => by simp only [hostAt, under, core_stage n, lawWith_map, PMF.map_comp]; rfl)
    (fun x r T T' n k => by simp only [under, core_reads n k])
    (fun x r T n y hy => ⟨(core_keeps n hy).1, fun _ _ k => ⟨k.1, fun L G c h => k.2 L G c ((core_keeps n hy).2 c L h)⟩, fun z =>
      ⟨fun G c h => (sight_meets C _ z h c).trans (sight_meets C _ z h c).symm,
        fun L G c h => (sight_home C z G h).trans (sight_home C z G ((core_keeps n hy).2 c L h)).symm⟩⟩)
    (fun r _ => sight_unif C r.1.1) (φ := outcome key) (φ' := verdict 1 key) (fun v r => outcome key (v, r)) (fun _ _ _ => rfl)
    (fun v r z => by simp only [verdict, outcome, Plain.lift, Truth.on, Nat.reduceLeDiff, false_imp_iff, not_false_eq_true, and_true])
    D (r := (([], False, { tapes := fun _ _ => default, fair := E }), fun _ => none)) (fun _ _ h => by cases h) (fun _ => 1)
    fun _ _ _ => rfl
  simp only [one_mul, mean_unif_prod] at this
  exact this
end Splitting

theorem split : Split := fun Γ C h _ D _ _ _ _ => by
  show wins C h D ≤ winsAt 1 C h D
  rw [winsAt_eq, wins, pr_eq]
  simp only [play, bind_assoc, mean_lawWith_sample_seq, pure_bind]
  simp only [mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_pure]
  refine le_of_eq (congrArg _ (mean_congr _ fun a _ => mean_congr _ fun d _ => ?_))
  rw [runAt, mean_comm, mean_comm (Common.unif (Tapes Γ))]
  exact mean_congr _ fun E _ => Splitting.split_at _ E
end Pingo.Game
