import Graupel.Adaptive.Keygen.Proof.ManyRounds.GuessSteps
/-! # Many key generations on real messages: one session counts -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Links.Many (Match asks_all)
open Graupel.Keygen.Program (every everyChance)
open Net (Seat rivals)
open Rounds (Joint Nonces)
open scoped ENNReal
namespace Guessing
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {Q g : ℕ} {h : Seat N}
  (B : (after T J loads F c Q h).Adversary)

def runLeft := lawWith (under oracles (every (after T J loads F c Q h) N (rivals N h))) (B ()) ((default, [], []), fun _ => none)
variable (g) in
def runRight := lawWith (under (game loads c h) (guessing T J loads F Q h g)) (B ())
  (((default, [], []), fun _ => none), (false, fresh T J F []), fun _ => none)
variable (g) in
theorem run_tied (hN : N ≤ 128) : Match (fun _ => True) (Rel Q g h) (runLeft B) (runRight g B) := by
  refine (asks_all _).run (fun x a b _ e => Coupled.map ?_) ⟨rfl, rfl, rfl, nofun, fun _ => rfl, iff_of_true rfl rfl, fallen_fresh [], nofun, nofun,
    Nat.zero_le _, fun _ _ => rfl, nofun, fun _ _ => rfl, fun _ u => absurd rfl u⟩
  obtain ⟨⟨a, L, l⟩, t⟩ := a
  obtain ⟨⟨⟨_, _, l'⟩, s⟩, ⟨b, y⟩, t'⟩ := b
  obtain ⟨rfl, rfl, e⟩ := e
  rcases x with (⟨n, x⟩ | i | n | ⟨n, j, x⟩) | σ
  exacts [step_within e n x, step_fall e i, step_name e n, step_seat e n j x, step_names e hN σ]
theorem left_eq : everyChance (after T J loads F c Q h) N (rivals N h) B = (mean (runLeft B) fun r =>
    Keygen.Links.Many.worth (Wire.Cell.law J.late) ((after T J loads F c Q h).last r.1 r.2.1) r.2.2).toReal :=
  (Env.pr_eq_mean ..).trans (congrArg _ ((mean_pure ..).trans ((mean_lawWith_seq ..).trans ((mean_pure ..).trans
    ((mean_lawWith_seq ..).trans (mean_lawWith_serve ..))))))
theorem right_eq : (Wire.cellHost J.late T N h.party loads F c).chance N (rivals N h) (atRun T J loads F c Q h g B) = (mean (runRight g B) fun r =>
    Keygen.Links.Many.worth (Wire.Cell.law J.late) ((Wire.cellHost J.late T N h.party loads F c).last r.1.2 r.2.2.1.2) r.2.2.2).toReal :=
  (Env.pr_eq_mean ..).trans (congrArg _ ((mean_pure ..).trans ((mean_lawWith_seq ..).trans ((mean_pure ..).trans
    ((mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))))))))
omit B in
theorem last_le {a : Left T J F} {b : Right T J F} (e : Rel Q g h a b) (f : Nonces N × Forgery types) :
    ind ((a.1.2.2.map (·.1))[g]? = some f.1) * Keygen.Links.Many.worth (Wire.Cell.law J.late) ((after T J loads F c Q h).last f a.1) a.2 ≤
      Keygen.Links.Many.worth (Wire.Cell.law J.late) ((Wire.cellHost J.late T N h.party loads F c).last f.2 b.2.1.2) b.2.2 := by
  obtain ⟨⟨a, L, l⟩, t⟩ := a
  obtain ⟨⟨⟨_, _, l'⟩, s⟩, ⟨b, y⟩, t'⟩ := b
  obtain ⟨-, -, e⟩ := e
  dsimp only at e ⊢
  by_cases o : (l.map (·.1))[g]? = some f.1
  swap; · rw [ind_neg o, zero_mul]; exact zero_le
  have o' : (l'.map (·.1))[g]? = some f.1 := by rw [e.list, List.map_map] at o; exact o
  have look : l.lookup f.1 = some (false, y.2) := e.look.trans (congrArg (Option.map _) (e.target.2 o'))
  have run := (open_ask (Λ := J.late) (onQuery ((model F T N).forged 4 (c.new T N F y.2.2.2.2) f.2 y.2.2.2.1))).run
    (h := oracles) (h' := oracles) (I := (Tabs (Λ := J.late) _ _ _ · s ·)) (fun z _ _ u k => k.both z (.inl u)) e.tabs
  rw [ind_pos o, one_mul]
  simp only [Keygen.Links.Many.worth, won, look, Option.elim_some, Wire.cellHost, Wire.verdict, Wire.onAsk, via_map, mean_lawWith_map, e.fell]
  exact (run _ _ (fun _ => ind_le_one _) fun r r' k => by rw [k.1]).trans_eq ((add_zero _).trans (one_mul _))
end Guessing
open Guessing in
theorem guess : Guess := fun T N J loads E F c Q h B hN => by
  have le_one (p t) : Keygen.Links.Many.worth (Wire.Cell.law J.late) p t ≤ 1 := mean_ind_le_one ..
  have fin (g : ℕ) := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one (runRight g B)
    fun r => le_one ((Wire.cellHost J.late T N h.party loads F c).last r.1.2 r.2.2.1.2) r.2.2.2)
  simp only [left_eq, right_eq]
  rw [← ENNReal.toReal_sum fun g _ => fin g]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun g _ => fin g) ?_
  have long : mean (runLeft B) (fun r => ind (Q < r.2.1.2.2.length)) ≤ 0 := by
    simpa using run_tied 0 B hN _ (fun _ => 0) (fun _ => ind_le_one _) fun _ _ r =>
      (ind_neg (by rw [r.2.2.2.2.list, List.length_map]; exact r.2.2.2.2.size.not_gt)).le
  refine (mean_mono _ (g' := fun r => (∑ g ∈ range Q, ind ((r.2.1.2.2.map (·.1))[g]? = some r.1.1) *
    Keygen.Links.Many.worth (Wire.Cell.law J.late) ((after T J loads F c Q h).last r.1 r.2.1) r.2.2) + ind (Q < r.2.1.2.2.length)) fun r _ => ?_).trans ?_
  · by_cases l : Q < r.2.1.2.2.length
    · rw [ind_pos l]; exact (le_one ..).trans le_add_self
    refine le_trans ?_ le_self_add
    rcases look : r.2.1.2.2.lookup r.1.1 with _ | v
    · simp [Keygen.Links.Many.worth, won, look]
    obtain ⟨g, u⟩ := List.mem_iff_getElem?.1 (List.mem_map_of_mem (f := (·.1)) (lookup_mem look))
    have lt : g < Q := ((List.getElem?_eq_some_iff.1 u).1.trans_eq (List.length_map _)).trans_le (not_lt.1 l)
    refine le_trans ?_ (single_le_sum (f := fun g => ind ((r.2.1.2.2.map (·.1))[g]? = some r.1.1) *
      Keygen.Links.Many.worth (Wire.Cell.law J.late) ((after T J loads F c Q h).last r.1 r.2.1) r.2.2) (fun _ _ => zero_le) (mem_range.2 lt))
    rw [ind_pos u, one_mul]
  rw [mean_add, mean_sum, nonpos_iff_eq_zero.1 long, add_zero]
  refine sum_le_sum fun g _ => ?_
  simpa only [one_mul, add_zero] using run_tied g B hN _ _ (fun r => mul_le_one' (ind_le_one _) (le_one ..))
    fun r r' u => u.1 ▸ last_le u.2.2 r.1
end Graupel.Adaptive.Keygen.ManyRounds
