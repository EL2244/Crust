import Pingo.Programs.Statement
import Pingo.Game.Programs
import Pingo.Ramp.Main

/-! # Pingo: the claims under the integer programs, at complete contents -/
noncomputable section
namespace Pingo.Programs.Proof
open Classical Finset Function Real
open Common Common.Threshold Coin JointTest Pingo.Looped Game Game.Programs

theorem calls : Calls := fun Γ C h some A N L k n hr hN o key =>
  ⟨JointTest.forgerCalls _ ⟨N.a, N.r, L⟩ _ _ _ (exact_calls some A hr hN) o key,
    JointTest.forgerCalls _ ⟨N.a, N.r, L⟩ _ _ _ ((recast _ (forms (Γ := Γ.exactly) C h.exactly some k n) _).1 _ _
      (exact_calls some A hr hN)) o key⟩

section Honest
open Relation Scores
theorem programs_honest {r places} {tw : Twists} {X deal rules} (D : ℤ) (vec : tw.W → Squares.Vectors) (hr : r ∈ rows) (fit : tw.Fit)
    (void : ∀ w, (vec w).Void → tw.void w) (A : Mat) (x : Part) (hx : x.Passes r) :
    Honest.Draws (Γ := ⟨r, places, tw, programs r D tw vec, X, deal, rules⟩) A x := by
  intro w c nv hc a ha y hy n hn ϱ hϱ sums z
  obtain ⟨h, hh, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨dir, hd, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨u, hu, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
  obtain ⟨rad, hrad, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨y', -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  obtain ⟨n', hn', rfl⟩ := (PMF.mem_support_map_iff ..).1 hn
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hϱ
  obtain ⟨coins, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hd
  have hu' : 0 ≤ u ∧ u < 2 ^ 32 := mem_bits.1 hu
  obtain ⟨w₀, rfl, sorted, ring⟩ := mem_hatLaw hh
  obtain ⟨⟨_, coin⟩, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hrad
  obtain ⟨word, hw, hz⟩ := (PMF.mem_support_bind_iff ..).1 (mem_given hz)
  obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨rfl, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 hz)
  obtain ⟨⟨u₁, u₂, u₃⟩, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hn'
  obtain ⟨_, h₁, hz⟩ := (PMF.mem_support_bind_iff ..).1 (mem_given hz)
  obtain ⟨_, h₂, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨rfl, hz'⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 hz)
  obtain ⟨rfl, -⟩ := Prod.mk.inj hz'
  let P : Relation.Public := ⟨c, tw.matrix w, tw.shift w, shown z.n z.mask⟩
  let W : Squares.Words := ⟨w₀.s, w₀.x, w₀.y, u, word, u₁, u₂, u₃, x.kappa, sums⟩
  have kept : W.Kept := ⟨sorted, ring, hu', mem_bits.1 hw, mem_bits.1 h₁, mem_bits.1 h₂⟩
  have room : ∑ k, W.kc P k ^ 2 ≤ r.Bt ^ 2 := (Squares.room r x hx).2.1 c hc
  exact (Squares.rounds.1 r P (W.draws r P (vec w) (reach 257)) _ _ Relation.quantiles.1
    (Squares.accurate r P (vec w) _ W Relation.quantiles.1 (fun v => nv (void w v)) kept room)
    ⟨room, hu', (fit w).1, kept.dither, rfl⟩ coins).1
end Honest

theorem honestDraws : HonestDraws := fun Γ D vec A x hr e fit _ void hx => by
  have := programs_honest (places := Γ.places) (deal := Γ.deal) (rules := Γ.rules) D vec hr fit void A x hx
  rwa [← e] at this

theorem signs : Signs := by
  intro _ ρ X h D deal pass row all some J sum
  have ro := honestRowsRoomy ρ row
  have deals : J.Deals := fun d hd n => by
    obtain ⟨d, hd', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
    have ok := all d (support_given_subset hd') (given_passes (event_ne_zero_iff.2 (some.imp fun _ h => h.symm)) hd')
    have card := Honest.card_team ro.2.1 J n
    exact ⟨(Honest.sum_team J.L n fun i => (d.1.2 i (J.L.team n)).share).trans (sum d (support_given_subset hd') _ card),
      fun M j hj => honestDraws (coded ρ h D X ((given deal pass).map Prod.swap)) D (fun w => Scores.vectors w.2) M _ row rfl Scores.printedHolds.2.1
        (fun w => (Scores.printedTurns w).1) (fun _ => id) (ok _ card _ (mem_map_of_mem _ hj))⟩
  have : 2 * ρ.f + 1 ≤ ρ.T := ro.1
  exact ⟨deals, fun C few a b m => honestUnbroken _ J C ⟨ro, rfl, show #C < ρ.T by omega, a, b, m⟩ deals⟩

theorem whole' : Whole :=
  fixedWholeAt (middleDrawnAt_of Game.Contents.wireHop Game.wireCounts Game.innerHops) Game.Contents.withEngine

theorem onRamp : OnRamp := by
  intro _ ρ h shape C U pass some R N k n K D ample ramp hC hU all rate Γ κ A fit hN B
  have row := Written.row_of ample
  have pos : (K.deal ρ shape).toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at rate
  have room := Ramp.embeds.2 ρ row ramp Ramp.premise (le_sqrt_of_sq_le (by norm_num)) (sqrt_le_iff.2 (by norm_num))
    (le_sqrt_of_sq_le (by norm_num)) (sqrt_le_iff.2 (by norm_num))
  have hp := Ramp.Proof.proper_of (h := h) row room.1 hC hU Scores.printedHolds.2.1 all
    ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have s0 : 0 < Ramp.scale ρ := lcm_pos _
  have D0 : 0 < D := by positivity
  exact whole' Γ D _ κ C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (K.deal ρ shape) pass R A N k n
    ⟨hp, rfl, ⟨D0, fun d hd T i hi j t => on_scale D0 (ramp_scale (mem_given hd) T.2 hi j t)⟩, Scores.printedTurns, fun _ => id⟩
    Scores.printedHolds.2.2 fit rate hN ample _ ((Ramp.decides' ρ K shape U Ramp.premise row room hU).2.1 B)

theorem ratedRamp : RatedRamp := by
  intro _ ρ h C U some N k n K D shape ample ramp hC hU Γ κ A fit cover B
  have row := Written.row_of ample
  have := (Rate.rampRate ρ row ramp).1
  rw [← Ramp.Proof.same_rate row (Game.Ramp.checks ρ row ramp).2.2.1.1] at this
  exact Rate.figures_of_rate ENNReal.toReal_nonneg this fun R rate => onRamp ρ h shape C U _ some R N k n ample ramp hC hU
    (Ramp.Proof.spreads row ((rampRows.1 ρ row ramp).2.2.1 (7.2, 1.475) (by norm_num) le_rfl (by norm_num) le_rfl)) rate κ A fit cover

theorem onStock : OnStock := by
  intro _ ρ h K C x some R N k n D ample few meet apart rate Γ κ A fit hN B
  have pos : K.deal.toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨hp, same⟩ := stockKey.1 ρ h Scores.printed K C x (Written.row_of ample) few Scores.printedHolds.2.1 meet apart
    ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have D0 : 0 < D := Int.natCast_pos.2 (lcm_pos _)
  refine Eq.mp (congrArg _ ?_) (whole' Γ D _ κ C (ownParts Γ C ()) some K.deal (AllPass ρ) R A N k n
    ⟨hp, rfl, ⟨D0, fun d hd T i hi j t => on_scale D0 ?_⟩, Scores.printedTurns, fun _ => id⟩ Scores.printedHolds.2.2 fit rate hN ample _
    ((JointTest.ends _ B).1 _))
  · exact congrArg₂ _ (same _) (congrArg (World.rom.stmsis65 <| solving · B) (PMF.map_comp _ _ _))
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (mem_given hd)
  exact sum_int _ fun u hu => scaled_div (card_pos.2 (meet u _ T.2)) ((card_le_card inter_subset_left).trans T.2.le) _

theorem onStockAny : OnStockAny := by
  intro _ ρ h K C x pass some R N k n D ample few meet apart all rate Γ κ A fit hN B
  have pos : K.deal.toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨d0, p0, s0⟩ := event_ne_zero_iff.1 pos
  obtain ⟨hp, same⟩ := Game.stockKey.1 ρ h Scores.printed K C x (Written.row_of ample) few Scores.printedHolds.2.1 meet apart
    ⟨d0, s0, all d0 s0 p0⟩
  have pos' : K.deal.toOuterMeasure {d | AllPass ρ d} ≠ 0 := event_ne_zero_iff.2 ⟨d0, all d0 s0 p0, s0⟩
  have D0 : 0 < D := Int.natCast_pos.2 (lcm_pos _)
  refine Eq.mp (congrArg _ ?_) (whole' Γ D _ κ C (ownParts Γ C ()) some K.deal pass R A N k n
    ⟨⟨hp.row, hp.few, rfl, hp.twists, rfl, fun d hd => ?_⟩, rfl, ⟨D0, fun d hd T i hi j t => on_scale D0 ?_⟩, Scores.printedTurns, fun _ => id⟩
    Scores.printedHolds.2.2 fit rate hN ample _ ((JointTest.ends _ B).1 _))
  · exact congrArg₂ _ (same _) (congrArg (World.rom.stmsis65 <| solving · B) (PMF.map_comp _ _ _))
  · obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff ..).1 hd
    have f := hp.fits e.swap ((PMF.mem_support_map_iff ..).2 ⟨e, by
      have a := support_given_subset he
      have b := all e a (given_passes pos he)
      rw [PMF.mem_support_iff, given_apply pos']
      have t : K.deal.toOuterMeasure {x | AllPass ρ x} ≠ ⊤ := mean_ind _ _ ▸ mean_ind_ne_top _ _
      simp [b, (PMF.mem_support_iff _ _).1 a, t], rfl⟩)
    exact ⟨f.more, f.part, f.rests, f.shares, f.passes⟩
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (mem_given hd)
  exact sum_int _ fun u hu => scaled_div (card_pos.2 (meet u _ T.2)) ((card_le_card inter_subset_left).trans T.2.le) _

theorem onCover : OnCover := by
  intro _ ρ h turn shape C pass some R N k n K D ample cover few x hx all rate Γ κ A fit hN B
  have row := Written.row_of ample
  have pos : K.deal.toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨-, size, cov', -⟩ := Ramp.listed ρ row cover turn
  have cov : K.Covers ρ.active ρ.f := ⟨fun u => cov'.1 u, fun C hC => cov'.2 C hC⟩
  have key := Ramp.Proof.cover_key (h := h) (tw := Scores.printed) pass row few cov hx B
  have D0 : 0 < D := Int.natCast_pos.2 (lcm_pos _)
  refine whole' Γ D _ κ C (ownParts Γ C ()) some K.deal pass R A N k n
    ⟨((Ramp.coverKey ρ h Scores.printed K C row few cov).2 pass).1 Scores.printedHolds.2.1 all
      ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm), rfl, ⟨D0, fun d hd T i hi j t => on_scale D0 ?_⟩, Scores.printedTurns,
      fun _ => id⟩ Scores.printedHolds.2.2 fit rate hN ample _ key
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (mem_given hd)
  simp only [Ramp.Cover.store, if_pos hi]
  refine sum_int _ fun u hu => scaled_div (card_pos.2 ⟨i, mem_sdiff.2 ⟨hi, (mem_filter.1 hu).2⟩⟩)
    (le_min ((card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)).trans ?_) ((card_le_card sdiff_subset).trans T.2.le)) _
  have e : #(K.lack u (finProdFinEquiv (j, t))) = ρ.active - 1 := (card_map _).trans (size u)
  rw [card_univ_diff, e, Fintype.card_fin, Ramp.holders]
  show ρ.N - (ρ.active - 1) ≤ _
  omega
end Pingo.Programs.Proof
