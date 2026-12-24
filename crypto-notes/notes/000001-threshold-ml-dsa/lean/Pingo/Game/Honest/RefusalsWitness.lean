import Pingo.Game.Honest.Refusals
import Pingo.Game.Honest.ExactWitness

/-! # Pingo, an honest run: the premises of the bounds on refusals can be met, and they are needed -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
open Pingo.Coin (Row rows)
open Pingo.Witness
open Relation (Fits kappaSize)
open scoped ENNReal
variable {Γ : Family} {J : Job Γ} {C : Finset (Party Γ)} {g : Table Γ}

/-! ## A masked `κ` that does not fit stops the pool -/
theorem toss_tests {bad i n m y q z z'} {s : State Γ} (h : Can (codeRel g bad i) (s.step i n (.inr (.toss m))) z (some (.point y), q) z') :
    ∀ p n, ∀ v ∈ (m p).kappa n, ∀ t, Fits (kappaSize + Γ.row.extra) (v t) := by
  rw [State.step, Desk.step] at h
  rcases e : s.desk.pool n with _ | ⟨L, j, u⟩ <;> rw [e] at h
  · cases (can_pure.1 h).1
  obtain ⟨_, h, e⟩ := can_map.1 h
  by_contra k
  have : u.step s.pub.key s.desk.approved L j (.toss m) = pure (none, .ended) := by
    cases u <;> first | rfl | exact if_neg fun t => k fun p n => ((t.2 p).1 n).2
  rw [this] at h
  cases (can_pure.1 h).1; cases e
theorem ready_fits {w w' x} (h : Can (netRel g C) J.pool w (.ready x) w') :
    ∀ p n, ∀ v ∈ (x.m p).kappa n, ∀ t, Fits (kappaSize + Γ.row.extra) (v t) := by
  rw [Job.pool] at h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain ⟨⟨⟩⟩ | ⟨_, h⟩ := can_needs h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain ⟨⟨⟩⟩ | ⟨_, h⟩ := can_needs h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain ⟨d, _, -, h⟩ := can_bind.1 h
  rcases e : d.bind id with _ | d <;> rw [e] at h
  · cases (can_pure.1 h).1
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain ⟨⟨⟩⟩ | ⟨m, h⟩ := can_needs h
  obtain ⟨v, _, r, h⟩ := can_bind.1 h
  obtain ⟨o, e, k⟩ := (can_round injective_id (I := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (Step := fun _ o _ _ => ∀ y, o = some (.point y) → ∀ p n, ∀ v ∈ (m p).kappa n, ∀ t, Fits (kappaSize + Γ.row.extra) (v t))
    (fun _ _ _ _ _ _ => id) (fun h => Bool.noConfusion h) (fun _ _ _ _ _ _ c => ⟨trivial, fun _ e => toss_tests (e ▸ c)⟩) r).2.2.2 J.j
  have all : ∀ p n, ∀ v ∈ (m p).kappa n, ∀ t, Fits (kappaSize + Γ.row.extra) (v t) := by
    rcases o with _ | o
    · rw [needs_none e] at h; cases (can_pure.1 h).1
    cases o <;> first | exact k _ rfl | (rw [needs_none e] at h; cases (can_pure.1 h).1)
  obtain ⟨⟨⟩⟩ | ⟨_, h⟩ := can_needs h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain ⟨⟨⟩⟩ | ⟨_, h⟩ := can_needs h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  cases (can_pure.1 h).1
  exact all
abbrev keptOf {ι σ : Type} (C : Finset ι) (s : ι → σ) (i : ι) : Option σ := if i ∈ C then some (s i) else none
/-- The run after the set-up. -/
abbrev Job.after (J : Job Γ) (C : Finset (Party Γ)) (a : Rho × Mat) (d : Pair × Γ.X × (Party Γ → Finset (Party Γ) → Part))
    (T : Tapes Γ) (E : Fair Γ) :=
  let p : Public Γ.X := ⟨(a, image a.2 d.1), d.2.1⟩
  let s i : State Γ := ⟨p, d.2.2 i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩
  (J.network (p, keptOf C s)).serve (static Γ).answer
    ⟨⟨p, C.toList.map .corrupt⟩, s, ⟨T, E, fun _ _ _ => False, fun _ _ _ => none⟩⟩
theorem unfit_of_long (fit : J.Fit C) {a d T E r} (h : Can (fix g) (J.after C a d T E) () r ()) (i : Slot Γ)
    (long : ∀ pid n, ¬ Fits (kappaSize + Γ.row.extra) (kappaOf T J.L (d.2.2 (J.party 0 i) (J.L.team (0 : Serial))) pid n (J.seat 0 i) 0)) :
    ∃ pid m, r.1.1.made = .unfit pid m := by
  obtain ⟨⟨rep, K⟩, c⟩ := r
  let Y : Crew Γ := ⟨g, C, J, ⟨(a, image a.2 d.1), d.2.1⟩, d.2.2⟩
  obtain ⟨w, h, -⟩ := (can_serve.1 (can_serve.1 h)).follow (H' := fun x w r w' => netRel g C x w r w' ∧ w'.z.tapes = w.z.tapes)
    (S := Shows C Y.p) (fun x y r y' w s k => by
      obtain ⟨w', n, s'⟩ := follows Y.p x y r y' w s k
      exact ⟨w', ⟨n, by rw [s.z, s'.z]; exact tapes_stay (r := (_, y'.2.1)) (can_serve.2 k)⟩, s'⟩)
    (u := ⟨fun i => ⟨_, d.2.2 i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩, _, fun _ _ => False⟩)
    ⟨fun i => by dsimp only [keptOf]; split_ifs <;> rfl, rfl, fun i => by dsimp only [keptOf]; split_ifs with k <;> simp [k],
      by funext i; simp [Log.Corrupt], rfl, fun i n t ⟨o, l, k⟩ => by simp at k⟩
  obtain ⟨y, w₁, c₁, h⟩ := can_bind.1 h
  have same : w₁.z.tapes = T := c₁.keeps (I := fun w => w.z.tapes = T) (fun _ _ _ _ e k => k.2.trans e) rfl
  replace c₁ := c₁.mono fun _ _ _ _ k => k.1
  have made := (Crew.can_pool (Y := Y) fit (fun _ => ⟨rfl, rfl⟩) (fun _ _ => id) (fun _ _ => rfl) c₁).2
  cases y with
  | fault => exact made.elim
  | unfit pid m => exact ⟨pid, m, by rw [(can_pure.1 h).1]⟩
  | ready x =>
    have pos : (0 : Serial) < J.L.blocks := Nat.pos_of_mul_pos_right fit.2.2.2.1
    refine (long x.pid (turnOf J.j 0) ?_).elim
    have := ready_fits c₁ (J.seat 0 i) (turnOf J.j 0)
    rw [(made.2 _).1, Ctx.kappas, if_pos ⟨uses_turnOf _ _ pos, (active_turnOf _ _ _).2 (active_seat J.j _ i)⟩, team_turnOf, same] at this
    exact this _ rfl 0
theorem mem_run {r} : r ∈ (lawWith (rom Γ).answer (J.run C) fun _ => none).support ↔ ∃ a, ∃ d ∈ Γ.deal.support, ∃ T E,
    r ∈ (lawWith (rom Γ).answer (J.after C a d T E) fun _ => none).support :=
  (PMF.mem_support_bind_iff ..).trans <| exists_congr fun _ => (and_iff_right (PMF.mem_support_uniformOfFintype _)).trans <|
    (PMF.mem_support_bind_iff ..).trans <| exists_congr fun _ => and_congr_right fun _ =>
    (PMF.mem_support_bind_iff ..).trans <| exists_congr fun _ => (and_iff_right (PMF.mem_support_uniformOfFintype _)).trans <|
    (PMF.mem_support_bind_iff ..).trans <| exists_congr fun _ => (and_iff_right (PMF.mem_support_uniformOfFintype _)).trans Iff.rfl
theorem stuck_of_long (fit : J.Fit C) {a d T E r} (h : r ∈ (lawWith (rom Γ).answer (J.after C a d T E) fun _ => none).support) (i : Slot Γ)
    (long : ∀ pid n, ¬ Fits (kappaSize + Γ.row.extra) (kappaOf T J.L (d.2.2 (J.party 0 i) (J.L.team (0 : Serial))) pid n (J.seat 0 i) 0)) :
    ∃ g, (∀ z v, r.2 z = some v → g z = v) ∧ (End.of g r.1 0).Stuck J r.1.1.1 := by
  let g : Table Γ := fun z => (r.2 z).getD (Folding.answers (unif Dig) (unif F) Other.law z).support_nonempty.some
  have ext z v (e : r.2 z = some v) : g z = v := by simp [g, e]
  exact ⟨g, ext, .inl (unfit_of_long fit (mem_fixed.1 (of_random h ext)) i long)⟩

/-! ## The witnesses -/
/-- Tapes whose pieces are as large as they can be. -/
def full : Tapes Γ := fun _ => fun | .piece _ => fun _ => true | _ => default
theorem mask_full (L : Layout Γ) (j : Place Γ) (pid n i t) :
    value (without j (piecesAt full L (.kappa pid n i t))) = (Γ.row.T - 1).choose Γ.row.f * (17 * 2 ^ 57 - 1) := by
  have e : piecesAt full L (.kappa pid n i t) = fun _ => 17 * 2 ^ 57 - 1 := funext fun _ =>
    show Masks.read 57 (Masks.fill fun _ : Fin 256 => true) 0 = _ by decide +kernel
  rw [e, Relation.value_without, sum_const, Relation.card_without, nsmul_eq_mul]
/-- **The event can happen.** Under the premises of `Overlong`, a run is stuck with a chance above zero. -/
theorem can_stick (hr : Γ.row ∈ rows) (fit : J.Fit C) (pass : ∀ d ∈ Γ.deal.support, AllPass Γ.row d.swap) :
    0 < J.chance C (End.Stuck J) := by
  obtain ⟨d, hd⟩ := Γ.deal.support_nonempty
  obtain ⟨r, h⟩ := (lawWith (rom Γ).answer (J.after C (0, 0) d full default) fun _ => none).support_nonempty
  have size := (Coin.Proof.rowSizes.2 _ hr).active
  let i : Slot Γ := ⟨0, by omega⟩
  refine pos_iff_ne_zero.2 fun z => Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 z) (mem_run.2 ⟨_, d, hd, _, _, h⟩)
    (stuck_of_long fit h i fun pid n f => ?_)
  have k := (Squares.room _ _ (pass d hd _ (card_team fit.1.2.1 J (0 : Serial)) _
    (mem_map_of_mem _ (mem_actives.2 (active_seat J.j _ i))))).2.2.2.1 (Relation.allTuned _ hr).deviation 0
  have big : ∀ ρ ∈ rows, (2 : ℤ) ^ (kappaSize + ρ.extra - 1) + 2 ^ (kappaSize + 4) ≤ (ρ.T - 1).choose ρ.f * (17 * 2 ^ 57 - 1) := by
    decide +kernel
  have := big _ hr
  have f := f.2
  rw [kappaOf, mask_full] at f
  have k : _ < (d.2.2 (J.party 0 i) (J.L.team (0 : Serial))).kappa 0 := (abs_lt.1 k).1
  linarith
/-- One block of one attempt, for the first `T` parties. -/
def single (hr : Γ.row ∈ rows) : Job Γ :=
  have s := (Coin.Proof.rowSizes.2 _ hr).corrupt
  ⟨⟨Fin.castLEOrderEmb s.2.2.1, 1, 1⟩, ⟨0, by omega⟩, 0, ([], []), 0⟩
/-- **The premises can be met.** On each row the design with stock pieces and one string meets the premises of the three bounds, with
each set of at most `f` corrupt parties. For one block of one attempt, the chance to be stuck is above zero and at most `2⁻³⁸`. -/
theorem refusals_met {ρ : Row} (row : ρ ∈ rows) :
    let Γ := design ρ (few_signers row) still Unit ((given (allSets ρ.N ρ.f flat).deal (AllPass ρ)).map Prod.swap)
    Exactly Γ ∧ Usable (Γ := Γ) empty () (fun _ => Glaze.Witness.challenge) ∧ (∀ d ∈ Γ.deal.support, AllPass ρ d.swap) ∧
    ∃ J : Job Γ, J.Deals ∧ ∀ C, #C ≤ ρ.f → J.Fit C ∧ 0 < J.chance C (End.Stuck J) ∧ J.chance C (End.Stuck J) ≤ 2⁻¹ ^ 38 := by
  intro Γ
  have E : Exactly Γ := ⟨row, rfl, still_fit⟩
  obtain ⟨-, ro, sg, deals⟩ := deals_met row
  have pass : ∀ d ∈ Γ.deal.support, AllPass ρ d.swap := fun d hd => by
    obtain ⟨d, hd', rfl⟩ := (PMF.mem_support_map_iff ..).1 hd
    exact given_passes (x := d) (event_ne_zero_iff.2 ((deal_passes row).imp fun _ h => h.symm)) hd'
  refine ⟨E, ⟨empty_passes row, id, fun _ => JointTest.Witness.fit_challenge⟩, pass, single row, deals _ rfl, fun C few => ?_⟩
  have s := (Coin.Proof.rowSizes.2 _ row).corrupt
  have fit : (single (Γ := Γ) row).Fit C := ⟨ro, sg, show #C < ρ.T by omega, show 0 < 1 * 1 by decide, show 1 * 1 ≤ 2 ^ 16 by decide,
    show 0 < 256 by decide⟩
  refine ⟨fit, can_stick row fit pass, (overlong Γ _ C E fit (deals _ rfl) pass).trans ?_⟩
  have n : (ρ.T + 1) * ρ.T * (ρ.T + 1 + 1 * 1) ≤ 2 ^ 13 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (show _ ≤ 18 by omega) s.2.2.2) (show _ ≤ 19 by omega)).trans (by norm_num)
  refine (mul_le_mul_left (Nat.cast_le.2 n) _).trans_eq ?_
  rw [show 51 = 13 + 38 from rfl, pow_add, ← mul_assoc, Nat.cast_pow, ← mul_pow, Nat.cast_ofNat,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

/-! ## The controls -/
/-- The constant coefficient of `κ` is too large for its length under each mask. -/
def Huge (ρ : Row) (x : Part) : Prop := 2 ^ (kappaSize + ρ.extra - 1) + (ρ.T - 1).choose ρ.f * (17 * 2 ^ 57) ≤ x.kappa 0
theorem Huge.unfit {x : Part} (h : Huge Γ.row x) (T : Tapes Γ) (L : Layout Γ) (j pid n i) :
    ¬ Fits (kappaSize + Γ.row.extra) (x.kappa 0 + value (without j (piecesAt T L (.kappa pid n i 0)))) := fun f => by
  have := (abs_le.1 (Relation.abs_mask_le (i := j) (p := piecesAt T L (.kappa pid n i 0)) fun U _ => (Masks.range 57 _ 0).le)).1
  exact absurd f.2 (not_lt.2 (by unfold Huge at h; linarith))
/-- **Without the key check** the vault refuses each time, in each family. -/
theorem huge_refused (g bad z part) (L : Layout Γ) (j) (b : Serial) (A w c salt name) (h : Huge Γ.row (part (L.team b))) :
    refusing g bad z part L j b A w c salt name True = 1 := by
  rw [← mean_ind_true]
  simp only [refusing, mean_bind', mean_pure']
  refine (mean_congr _ fun T _ => (mean_congr _ fun a _ => ?_).trans (mean_const _ 1)).trans (mean_const _ 1)
  rw [← mean_map _ (fun r : Option Proof × Ideal Γ => r.1 = none) ind, refuses_proof, mean_map]
  exact (mean_congr _ fun ϱ _ => ind_pos (.inr fun l => h.unfit _ _ _ _ _ _ (l.kappa 0))).trans (mean_const _ 1)
/-- **Without the key check** each job that fits is stuck with chance one, in each family with an active signer. -/
theorem huge_stuck (fit : J.Fit C) (pos : 0 < Γ.row.active) (h : ∀ d ∈ Γ.deal.support, ∀ i A, Huge Γ.row (d.2.2 i A)) :
    J.chance C (End.Stuck J) = 1 := (PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun _ m =>
  let ⟨_, d, hd, _, _, m⟩ := mem_run.1 m
  stuck_of_long fit m ⟨0, pos⟩ fun _ _ => (h d hd _ _).unfit _ _ _ _ _ _
/-- The design with a dealer of the zero key, where each draw is zero. -/
def blunt {ρ : Row} (row : ρ ∈ rows) : Family :=
  { zeroKey row with draws := ⟨Unit, pure (0, ()), fun _ _ _ _ _ => pure (0, ()), fun _ _ _ => pure (0, ()), fun _ => pure 0⟩ }
/-- **Without exact draws** Entries can fail each time, while the other premises of `EntriesFail` hold. -/
theorem blunt_fails {ρ : Row} (row : ρ ∈ rows) (A salt o) : (blunt row).row ∈ rows ∧ (blunt row).tw.Fit ∧
    Usable (Γ := blunt row) empty () (fun _ => Glaze.Witness.challenge) ∧
    failing (Γ := blunt row) A empty () (fun _ => Glaze.Witness.challenge) salt o (fun _ _ _ _ => True) True = 1 := by
  refine ⟨row, still_fit, ⟨empty_passes row, id, fun _ => JointTest.Witness.fit_challenge⟩, ?_⟩
  rw [← mean_ind_true]
  simp only [failing, attempt, blunt, mean_bind', mean_pure', true_and]
  exact ind_pos fun p => by simpa [Squares.Secrets.slack] using p.2.1
end Pingo.Honest
