import RobustTables.Proof.Joined.Whole.WiresLie

/-! # The points of corrupt holders are known -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn.Fitting (hand_mem)
open Holding'
namespace Wiring'
variable {X : Rules F C C'} {l : p.Party}

/-- The outputs at a holder read the streams of the sets without it. -/
theorem result_congr (d : Told F) {t t' : F.Streams} (h : ∀ U, l ∉ U.1 → t U = t' U) : d.result X t l = d.result X t' l := by
  simp only [Told.result]
  congr 1
  funext s o
  cases z : (d.order.program (X.layout d.order)).out s o with
  | none => rfl
  | some u =>
    obtain ⟨a, b⟩ := Wiring.placed_out s o u z
    have one : (F.kind s).pts.at ((F.kind s).slot u.wire.slot) (some l) (fun U => u.wire.piece U (t U) (fun _ c => c.elim) (d.values X)) =
        (F.kind s).pts.at ((F.kind s).slot u.wire.slot) (some l) fun U => u.wire.piece U (t' U) (fun _ c => c.elim) (d.values X) :=
      (F.kind s).pts.point_congr _ fun U hU => by rw [h U hU]
    have two (k : l ∈ u.knows) : (F.kind s).pts.at ((F.kind s).slot u.wire.slot) none (fun U => u.wire.piece U (t U) (fun _ c => c.elim) (d.values X)) =
        (F.kind s).pts.at ((F.kind s).slot u.wire.slot) none fun U => u.wire.piece U (t' U) (fun _ c => c.elim) (d.values X) := by
      refine sum_congr rfl fun U _ => ?_
      by_cases c : l ∈ U.1
      · exact ((b l k).1 U _ _ _ c).trans ((b l k).1 U _ _ _ c).symm
      · dsimp only; rw [h U c]
    simp only [Option.map_some, Describing.wire_plain a, Program.mine, one]
    split_ifs with k
    · rw [two k]
    · rfl
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem lifted_congr {r r' : Sets p.Party p.f → Fin 256 → Short} (h : ∀ U, l ∉ U.1 → r U = r' U) (e c) : lifted (F := F) r e c l = lifted r' e c l :=
  congrArg (· + _) (F.R.ptsL.point_congr _ fun U hU => by rw [h U hU])
/-- Two worlds give one hand to a holder if they agree on the sets without it. -/
theorem hand_congr (src : Sources Y) {W W' : World J.toJoint C} (streams : ∀ n U, l ∉ U.1 → W.streams n U = W'.streams n U)
    (pieces : ∀ n U, l ∉ U.1 → W.pieces n U = W'.pieces n U) (rest : Joint.hand C' W.rest l = Joint.hand C' W'.rest l) : hand X src W l = hand X src W' l := by
  have e : holdings X src W l = holdings X src W' l := by
    simp only [holdings, fun d n => result_congr (X := X) d (streams n), fun n => lifted_congr (F := F) (pieces n)]
  have old (c : Ring) (y : Y.firm.WireOf c) : hand X src W l c (.inl (J.old c y)) = hand X src W' l c (.inl (J.old c y)) := by
    simp only [hand_old, oldHand, e, rest]
  funext c y
  rcases y with y | y
  swap
  · rw [hand_seeded, hand_seeded]
    exact (J.Y.points c).point_congr _ fun U hU => by rw [streams _ U hU]
  cases c with
  | word =>
    rcases y with y | y
    · exact old .word y
    by_cases h : ∀ n i, y ≠ .cover n i
    · rw [hand_run src W _ h, hand_run src W' _ h, rest]
    · push Not at h
      obtain ⟨n, i, rfl⟩ := h
      exact congrArg (fun x => J.ι (J.R.emb x)) (F.R.pts₁.point_congr _ fun U hU => by rw [pieces n U hU])
  | key => exact old .key y
  | wide => exact old .wide y
  | lane => exact old .lane y
variable {Z : Setup E J} {ε : ℝ} {a : Under E J} {s : Inside E J.toJoint} {L : Book' C C' J}
/-- Off the chosen set, honest parties read the known streams with the pieces under the name. -/
theorem streams_known (k : Engine Z L.fixed L.salts L.runs s.2) (h : L.fixed ≠ none) (d : Told F) {U} (hU : U ≠ C') :
    streamsOf Z s.2 d U = withRounds ((L.fixed.map (·.1.src d.rid)).getD fun _ => (default, 0)) (Z.υ d.rid d.order.crew) U := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h
  have known := k.known
  rw [e] at known ⊢
  obtain ⟨z, hz, w⟩ := Option.map_eq_some_iff.1 known
  simp only [streamsOf, RobustTools.Extra.Held.table, hz, Option.map_some, Option.getD_some, w, Table.mix, Setting.pick]
  exact if_neg hU
end Wiring'
open Wiring'

theorem wires : Wires := fun p F Y C C' E J _ _ Z ε G => by
  refine ⟨lies_all G, fun a t s L src side k stands l hl => ?_⟩
  have fine := G.tied.joined.fine
  have off {U : Sets p.Party p.f} (h : l ∉ U.1) : U ≠ C' := fun e => h (e ▸ fine.sub hl)
  refine hand_congr src (fun n U hU => ?_) (fun n U hU => ?_) ?_
  · simp only [worldOf, falseOf, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases src.batches[n]? with
    | none => rfl
    | some d => exact streams_known k.engine stands.2.1 d (off hU)
  · simp only [worldOf, falseOf]
    split_ifs
    exacts [update_of_ne (off hU) .., rfl]
  have e : Sworn.handOf J.Y C'.1 (worldOf Z a t s L src side).rest.1 l = Sworn.handOf J.Y C'.1 (falseOf Z a t L src side).rest.1 l := by
    refine hand_mem fine G.ok.ledger (by rfl) (by rfl) (by rfl) (fun d e h => ?_) hl
    simp only [worldOf, falseOf]
    split_ifs
    exacts [(if_pos h).symm, rfl]
  funext c y
  cases c with
  | word =>
    rcases y with y | y
    · exact congrFun (congrFun e .word) y
    · refine congrArg J.ι (Both.Wiring.point_mem fine.sub k.ties.known.symm (fun b => ?_) hl y)
      simp only [worldOf, falseOf, k.ties.offers]
      split_ifs
      · cases s.1.1.track.offers b <;> rfl
      · rfl
  | key => exact congrFun (congrFun e .key) y
  | wide => exact congrFun (congrFun e .wide) y
  | lane => exact congrFun (congrFun e .lane) y

end RobustTables.Whole.Knit.Hop
