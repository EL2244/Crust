import Graupel.Keygen.Links.Proof.Sim.Moves
/-! # The whole run on the last store and in the ideal game -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Common.Channels (win)
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) {loads : Table → Prop} {E : Evaluator} (F : Primitives E) (v : Early)

/-- The first states of the two hosts. -/
def firstLeft : Left (Λ := Λ) T N F := ((false, Seat.blank, firstConfig T N C F, []), fun _ => none, .init v)
def firstRight : Right (Λ := Λ) T N F :=
  (((false, Seat.blank, (Mid.init v).t), false, firstRun v, firstConfig T N C F, []), fun _ => none)
theorem core_first : World.Core T N C v ⟨fun _ => none, Seat.blank, (.init v : Mid Λ), firstRun v, fun _ _ => none⟩ :=
  ⟨nofun, fun _ => ⟨rfl, .inr ⟨le_rfl, show 21 ≤ 32 by omega⟩, rfl, nofun, rfl, fun _ => rfl, fun q => absurd q (show ¬ 23 ≤ 21 by omega),
    fun _ q => absurd q (show ¬ 23 ≤ 21 by omega), fun _ _ => rfl, fun _ => ⟨fun _ => rfl, nofun⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
    fun _ q => absurd q (show ¬ 6 ≤ 0 by omega)⟩, nofun, ⟨rfl, rfl, rfl, rfl⟩, fun _ e => (e rfl).elim, nofun, fun _ e => (e rfl).elim, nofun, fun _ _ => nofun, nofun, id⟩
variable {T N C F v}
/-- The runs of an adversary are coupled: two fingerprints have met, or the results are equal and the relation holds. The property
Within lets the last test of signing read the state with no key outside the committee. -/
theorem run_of (R : Rounds) (h : Spare) (le : T ≤ N) : ∃ Within : Config (scheme F T N) → Prop,
    (∀ g, Within g → ∀ l f, Graupel.Release.goal F T N l f (trim T N F g) = Graupel.Release.goal F T N l f g) ∧
    ∀ {α : Type} (A : Prog (Call Λ T N F ⊕ Names) (Tamper.Named (Call.Ans Λ T N F) Names) α),
      Coupled (fun r r' => r.2.2.2.lost ∨ r.1 = r'.1 ∧ Tie T N C F v Within r.2 r'.2) 1 0
        (lawWith (left T N C loads F v) A (firstLeft T N C F v)) (lawWith (right T N C loads F) A (firstRight T N C F v)) := by
  obtain ⟨Within, w₀, t₀, store, sign⟩ := h T N C E F
  refine ⟨Within, fun g w => (sign g w).2, fun A => Exact.run (Bad := fun s : Left T N F => s.2.2.lost) (fun x s l r hr => ?_)
    (fun x => ?_) A ⟨rfl, rfl, rfl, rfl, t₀.symm, w₀, ?_, fun _ _ => rfl, fun _ => ⟨rfl, rfl, fun _ => rfl⟩, _, core_first T N C v⟩⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lost_stays _ l y hy
  · rcases x with (x | z | x | ⟨i, y⟩) | σ
    exacts [keeps_move (fun g w => (sign g w).1) x, keeps_stream z, keeps_hash R.hashes x, keeps_order R le store i y, keeps_name σ]
  · exact congrArg (fun s => ({ (Mid.init v).t with said := s } : Tables Λ)) (update_eq_self 31 _).symm
theorem simulates_of (R : Rounds) (h : Spare) : Simulates := by
  intro Λ T N C loads E F v A le _
  obtain ⟨Within, goal, run⟩ := run_of (Λ := Λ) (C := C) (loads := loads) (F := F) (v := v) R h le
  have a : lastStore N C v (atop A) = mean (lawWith (left T N C loads F v) (A ()) (firstLeft T N C F v)) fun r =>
      mean (lawWith (lower N C v) (closing Λ T N F r.1 r.2.1.2) r.2.2) fun y => ind (y.1 ∧ ¬ y.2.2.lost) := by
    rw [lastStore, atop, mean_lawWith_seq]; exact mean_lawWith_serve ..
  have b : win (ro dist) (beyond v A) (fun _ => none) = mean (lawWith (right T N C loads F) (A ()) (firstRight T N C F v)) fun r =>
      mean (lawWith (ro dist) ((r.2.1.2.2.1.stored.isSome ∧ ·) <$> onOracle (Graupel.Release.goal F T N r.2.1.2.2.2.2 r.1 r.2.1.2.2.2.1))
        r.2.2) fun y => ind y.1 := by
    refine (mean_lawWith_seq ..).trans ?_
    erw [serve_map, serve_serve_pair, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve]
    rfl
  rw [a, b]
  refine (run (A ()) _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
  rintro ⟨f, ⟨n, s, _, l⟩, o, m⟩ ⟨_, ⟨⟨_, b, _⟩, _, u, g, _⟩, _⟩ (lost | ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, -, -, log, c⟩)
  · exact (mean_le _ fun y hy => (ind_neg fun q => q.2 (lost_stays _ lost y hy)).le).trans zero_le
  dsimp only
  rw [closing, goal g w, mean_lawWith_map, mean_lawWith_map, lower_signing, mean_map]
  refine mean_mono _ fun y _ => ind_mono fun ⟨⟨⟨i, e⟩, p⟩, _⟩ => ⟨?_, p⟩
  by_contra q
  exact c.empty (Option.not_isSome_iff_eq_none.1 q) i e
end Graupel.Keygen.Links
