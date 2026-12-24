import LargeTables.Proof.Engine.Swap.Whole
import LargeTables.Proof.Engine.Move.Widen

/-! First passes, and StepSwap. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common LargeTables.Setting Program Tests
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {z : Pub G} {τ : Log G}

theorem output_fits {P : G.Program} (g : P.Good) {S : Finset G.H} {y : G.H → G.Pts} {w} (h : P.FitsOn S y) (h' : Fit P.Checked S y w) {ρ} {x : G.Wire ρ}
    (o : P.output ρ x) : (G.kind ρ).Fits S ((P.shape ρ x).deg G.f) (y · ρ (.prog x)) := by
  have k := (g.wires ρ x).2.2
  by_cases s : P.slice (.prog x) = 0
  · have u : (P.shape ρ x).used = univ := by
      simp only [Program.slice] at s
      split at k <;> simp_all <;> omega
    have := (h' ρ (.prog x) ⟨g.round_le x, nofun⟩).fits
    rwa [Ring.Shape.deg, u, card_univ]
  · exact h ρ (.prog x) s nofun
namespace Ctx
variable (c : Ctx C C' X η z τ) (r : G.Dg → G.Vals) {ω : Omega G} (sound : Sound C C' false ω τ) (ans : Move.Answered C C' false ω τ)
include c sound ans
theorem first_eq {Pr S y m} (h : ⟨.first Pr S y, m⟩ ∈ τ) : (S.Fits C C' true (c.map r ω) Pr ∧ Pr.RowsHold (S.values C C' true (c.map r ω).1)) ∧
    (fixed C C' r).f (c.map r ω) (.first Pr S y) = answer C C' false true ω (.first Pr S y) := by
  obtain ⟨j, p, own, rfl, -, B, -⟩ := c.F.firsts Pr S y m h
  obtain ⟨p', hp', le, e, -⟩ := B j p own
  replace hp' : z.past p.L.rid j = some p' := hp'
  have pr : p.L.prog = p'.L.prog := by rw [e]; rfl
  obtain ⟨fit, rows, done⟩ := sound _ h
  have ky := key_first c.F h own
  have yy := c.giv.first _ _ _ _ h
  subst yy
  rw [pr] at fit rows ky ⊢
  have run (l) (hl : l ∉ C) : ∃ q q', S.runs l = some q ∧ z.past p.L.rid l = some q' ∧ q.L.priv = q'.L.priv ∧ p'.L.prog.depth ≤ q.L.taken := by
    obtain ⟨q, hq, k⟩ := done l hl
    obtain ⟨q', hq', -, eq, -⟩ := B l q hq
    have : q.L.prog = p'.L.prog := (by rw [eq]; rfl : q.L.prog = q'.L.prog).trans (c.F.one _ l j q' p' hq' hp')
    exact ⟨q, q', hq, hq', by rw [eq]; rfl, by rw [Live.levels, this] at k; omega⟩
  have fs : Full C S p'.L.prog.depth := fun l hl => let ⟨q, _, a, _, _, b⟩ := run l hl; ⟨q, a, b⟩
  obtain ⟨all, fits, fit'⟩ := c.settled r sound ans hp' B fs fit
  have g := good_of c.g c.F hp'
  have sh := c.shifted r ω.1 hp'
  have pts (a t l) (hl : l ∉ C) : S.points C C' a t l = (z.last p.L.rid p'.L.prog).points C C' a t l := by
    rw [points_eq c.g c.F hp' B fs a t hl, c.last_eq hp']
  have val (a t) : S.values C C' a t = (z.last p.L.rid p'.L.prog).values C C' a t := by rw [values_eq c.g c.F hp' B fs, c.last_eq hp']
  rw [val] at rows
  refine ⟨⟨fit', fun ρ hρ => g.hold fun x nf => by rw [val]; exact (c.rows_eq r ω.1 hp' all fits hρ x nf).trans (rows ρ hρ x)⟩, ?_⟩
  have new (l) (hl : l ∉ C) : p'.L.prog.Same (S.points C C' true (c.map r ω).1 l) (c.fresh r ω.1 p.L.rid p'.L.prog l) := by
    obtain ⟨-, q', -, hq', -⟩ := run l hl
    rw [pts _ _ l hl]; exact c.points r ω.1 hp' hq'
  obtain ⟨within, vals⟩ := run_values (c.data r hp') (c.beside r ω.1 hp') fits rows (priv := S.priv) (given := z.given p'.L.prog)
    (fun l hl => by
      obtain ⟨-, q', -, hq', -⟩ := run l hl
      simp only [Snap.points, Pub.last, hq', Option.map_some, Option.getD_some, ← c.F.one _ l j q' p' hq' hp']
      exact built q'.L.prog l _ _ _) new
    (fun ρ x role => ⟨c.fits _ ρ x, fun l hl => by
      obtain ⟨-, q', -, hq', -⟩ := run l hl
      have one := c.F.one _ l j q' p' hq' hp'
      simp only [Snap.points, Pub.last, hq', Option.map_some, Option.getD_some, Past.as, Bool.false_eq_true, if_false, Live.points, Program.points, one]
      rcases role with ⟨_, e⟩ | ⟨_, _, _, _, e⟩ <;> simp only [e, c.giv.given _ l q' hq', one]⟩)
    (fun l hl => by
      obtain ⟨q, q', a, b, d, -⟩ := run l fun h => hl (c.g.sub h)
      simp [drop, hl, b, Snap.priv, a, d])
  have sf : S.shift C C' (c.map r ω).1 p'.L.prog = named C p'.L.prog (S.points C C' true (c.map r ω).1) := rfl
  simp only [fixed, ky, Option.elim_some, ansAt, answer, Bool.false_eq_true, if_false, sf, within, if_true]
  congr 2; funext l ρ x
  simp only [outs]; split_ifs with o
  swap; · rfl
  congr 2
  have hd : (p'.L.prog.shape ρ x).deg G.f < #Cᶜ := (Ring.Shape.deg_le _ _).trans_lt (honest_lt c.g)
  have fx := (output_fits g fit (w := (z.last p.L.rid p'.L.prog).values C C' false ω.1)
    (fun ρ x u => (fits ρ x u).congr (fun l hl => by rw [pts _ _ l (mem_compl.1 hl)]) fun _ => rfl) o).has hd
  have ne := (g.wires ρ x).1
  refine Eq.trans (congrFun (Ring.fill_congr (fun s hs => ?_) fun l' hl' => ?_) l)
    ((fx.extended hd univ).eq_fill (subset_univ C') ne (by rw [c.g.card]; exact le_rfl) (mem_univ l)).symm
  · rw [vals ρ x o s hs]; exact Ring.extend_congr (fun l hl => by rw [pts _ _ l (mem_compl.1 hl)]) _
  · have mv := sh.fit.1 ρ (.prog x) (g.round_le x)
    have z0 := (mv.extend_point (subset_univ Cᶜ) (honest_lt c.g) (mem_univ l')).trans (congrFun (congrFun (sh.fit.2 l' hl') ρ) _)
    calc _ = (G.kind ρ).extend Cᶜ (fun l => c.fresh r ω.1 p.L.rid p'.L.prog l ρ (.prog x)) _ :=
          Ring.extend_congr (fun l hl => new l (mem_compl.1 hl) ρ (.prog x) trivial) _
      _ = _ := by
          simp only [fresh, Pi.add_apply, Ring.extend_add, z0, Pi.zero_apply, add_zero]
          exact Ring.extend_congr (fun l hl => by rw [pts _ _ l (mem_compl.1 hl)]) _
theorem sound_map : Sound C C' true (c.map r ω) τ := by
  rintro ⟨q, a⟩ h
  cases q with
  | send j p S =>
    intro cp
    obtain ⟨own, B, -⟩ := c.F.peeks _ h j p S rfl
    obtain ⟨p', hp', -, e, -⟩ := B j p own
    have pr : p.L.prog = p'.L.prog := by rw [e]; rfl
    rw [pr]
    exact (c.settled r sound ans hp' B (pr ▸ c.full_of h cp) (pr ▸ sound _ h cp)).2.2
  | first Pr S y => exact ⟨(c.first_eq r sound ans h).1.1, (c.first_eq r sound ans h).1.2, (sound _ h).2.2⟩
  | _ => trivial
theorem weight_map : (fixed C C' r).weight (c.map r ω) τ = (wide C C' false).weight ω τ := by
  refine Peeks.World.weight_congr _ _ _ _ fun ⟨q, a⟩ h => ?_
  cases q with
  | send j p S => simp only [fixed, ansAt, wide, wideAnswer, answer, c.send_eq r sound ans h]
  | test j p S e => simp only [fixed, ansAt, wide, wideAnswer, answer, c.test_eq r h]
  | first Pr S y => rw [(c.first_eq r sound ans h).2]; rfl
  | result j p S made =>
    have e₁ := c.giv.results j p S made a h
    have e₂ := pure_ne (ans _ h)
    simp only [Bool.false_eq_true, if_false] at e₂
    simp only [fixed, ansAt, wide, wideAnswer, answer, if_true, Bool.false_eq_true, if_false, ← e₁, ← e₂]
end Ctx

theorem stepSwap (hF : StepFacts) : StepSwap := by
  intro G C C' X η g z τ reach good
  by_cases ex : ∃ ω, (wide C C' false).weight ω τ ≠ 0 ∧ Sound C C' false ω τ
  swap
  · refine (mean_le _ fun ω _ => ?_).trans zero_le
    by_cases w : (wide C C' false).weight ω τ = 0
    · simp [w]
    · simp [ind_neg fun s => ex ⟨ω, w, s⟩]
  obtain ⟨ω₀, w₀, s₀⟩ := ex
  have a₀ := Move.answered_wide w₀
  have F := hF G C C' X η g z τ reach good.1
  have c : Ctx C C' X η z τ := ⟨g, hF, reach, good, F, stepKept hF G C C' X η g z τ reach good, Move.prior hF g reach good,
    Move.givens hF g reach good a₀, Move.given_fits hF g reach good s₀ a₀⟩
  calc _ ≤ mean (unif (G.Dg → G.Vals)) fun r => mean (unif (Omega G)) fun ω => (fixed C C' r).weight ω τ * ind (Sound C C' true ω τ) := by
        refine le_mean _ fun r _ => ?_
        rw [← mean_inj (c.map_inj r)]
        refine mean_mono _ fun ω _ => ?_
        by_cases w : (wide C C' false).weight ω τ = 0
        · simp [w]
        by_cases s : Sound C C' false ω τ
        · have a := Move.answered_wide w
          simp only [c.weight_map r s a, ind_pos s, ind_pos (c.sound_map r s a), le_refl]
        · simp [ind_neg s]
    _ = _ := by
        rw [mean_comm]
        simp only [mean_mul_const, mean_fixed F]
        rfl
end LargeTables.Engine.Swap
