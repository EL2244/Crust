import RobustTables.Proof.Joined.Whole.RanStays
import RobustTables.Proof.Joined.Whole.Holdings
import RobustTables.Proof.Joined.Whole.Wider
import RobustTables.Proof.Both.Rows
import RobustTables.Proof.Chain.Over.Own

/-! # The account of a run is zero on the true points of its party -/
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
open RobustTools (Claim Quad)
open Widening (flat_wider)
namespace Running

/-- Named points on a set that is not empty reach each point of a holder, at the value zero. -/
theorem exists_fill {H R : Type} [CommRing R] (π : Points H R) {a : R} (ha : π.Slot a) {B : Finset H} (hB : B.Nonempty) (j : H) (z : R) :
    ∃ y : H → R, π.fill a B 0 y j = z := by
  by_cases hj : j ∈ B
  · exact ⟨fun _ => z, Points.fill_mem ha _ _ hj⟩
  obtain ⟨l, hl⟩ := hB
  have inv {x : R} (h : IsUnit x) : IsUnit (Ring.inverse x) := isUnit_ringInverse.2 h
  have neg (i) : IsUnit (π.x i - a) := by rw [← neg_sub]; exact (ha i).neg
  have unit : IsUnit ((π.x j - a) * Ring.inverse (π.x l - a) * π.phi (π.x l) (B.erase l) (π.x j)) :=
    ((neg j).mul (inv (neg l))).mul (IsUnit.prod_iff.2 fun u hu =>
      (π.apart j u fun e => hj (e ▸ mem_of_mem_erase hu)).mul (inv (π.apart l u (ne_of_mem_erase hu).symm)))
  refine ⟨fun i => if i = l then z * Ring.inverse ((π.x j - a) * Ring.inverse (π.x l - a) * π.phi (π.x l) (B.erase l) (π.x j)) else 0, ?_⟩
  rw [Points.fill, zero_mul, zero_add, sum_eq_single_of_mem l hl fun i _ hi => by rw [if_neg hi, zero_mul], if_pos rfl, mul_assoc, Ring.inverse_mul_cancel _ unit, mul_one]
/-- A statement on the larger hand reads the old part. -/
theorem holds_wider (S : J.toJoint.Statement) (c : Ring) (u : WireOf J.toJoint c → J.Y.carrier c) (z : ℕ → J.Y.carrier c) :
    (Whole.wider S c).Holds (u, z) ↔ (S c).Holds (u ∘ Sum.inl, z) := by
  rw [Rowing.holds_iff, Rowing.holds_iff]
  simp only [Whole.wider, List.length_map, List.getElem_map, List.forall_mem_map, Quad.eval, List.map_map, comp_def]
/-- The old part of a hand. -/
def narrow (h : (accounting J.toJoint C).Hand) : (J.accounting C).Hand := fun c => ((h c).1 ∘ Sum.inl, (h c).2)
theorem sound_narrow (T : J.toJoint.Statement) (h : (accounting J.toJoint C).Hand) :
    Checks.Sound (G := (accounting J.toJoint C).toChecks) (Whole.wider T) h (Checks.part (G := (accounting J.toJoint C).toChecks) (Whole.wider T) [] h) ↔
      Checks.Sound (G := (J.accounting C).toChecks) T (narrow h) (Checks.part (G := (J.accounting C).toChecks) T [] (narrow h)) := forall_congr' fun c => by
  refine (holds_wider T c _ _).trans (iff_of_eq (congrArg (fun z => (T c).Holds ((h c).1 ∘ Sum.inl, z)) (funext fun i => ?_)))
  simp only [Checks.part, Checks.Used, List.length_nil, if_true, Whole.wider, List.length_map, List.getElem?_map, Option.map_map, narrow, comp_def, Quad.eval,
    List.map_map]
variable {Z : Setup E J} {a : Under E J} {s : Inside E J.toJoint} {L : Book' C C' J} {j : p.Party} {b : Name} {ε : ℝ}
/-- Named points on the set of the proof that give the own points of the nonces. -/
theorem exists_named (good : Good Z ε) (m : Mine F) (j : p.Party) : ∃ named : Name → Named F.R, ∀ n i,
    F.R.pts₁.fill (F.R.slot₁ (J.R.slotOf n)) C'.1 0 ((named n).x₁ i.1) j = (m (some (.attempt n))).x₁ i.1 j ∧
    F.R.pts₂.fill (F.R.slot₂ (J.R.slotOf n)) C'.1 0 ((named n).x₂ (i : Fin (5 * 256) × Fin (6 * 256)).2) j = (m (some (.attempt n))).x₂ i.2 j := by
  have ne : C'.1.Nonempty := card_pos.1 (C'.2.symm ▸ good.tied.joined.one)
  have ok : F.R.Ok ε := good.tied.joined.fine.ok.rings
  choose y₁ h₁ using fun n i => exists_fill F.R.pts₁ (ok.slots (J.R.slotOf n)).2.1 ne j ((m (some (.attempt n))).x₁ i j)
  choose y₂ h₂ using fun n i => exists_fill F.R.pts₂ (ok.slots (J.R.slotOf n)).2.2 ne j ((m (some (.attempt n))).x₂ i j)
  exact ⟨fun n => { x₁ := y₁ n, x₂ := y₂ n }, fun n i => ⟨h₁ n i.1, h₂ n i.2⟩⟩
end Running
open Running

theorem trueRuns : TrueRuns := by
  rintro p F Y C C' E J _ _ Z ε good ⟨b, r⟩ a t s L j S kept - - e side h hh
  simp only [statedOf] at e
  split_ifs at e with held
  obtain rfl := Option.some.inj e
  obtain ⟨-, G, ground, said, entry⟩ := kept.ran.records j b r held
  obtain ⟨k, o, d, hk, ho, hd, rfl⟩ := mem_ground.1 ground
  have fine := good.tied.joined.fine
  have ok := good.ok.toOk
  have rings : F.R.Ok ε := fine.ok.rings
  have me := mem_singleton_self j
  set ρ : Name → Sets p.Party p.f → Fin 256 → Short := fun n => if n ∈ Y.firm.attempts b ∧ d.order.Makes Y d.rid (.attempt n) then pieceOf a L n else 0 with hρ
  obtain ⟨named, hn⟩ := exists_named good (heldOf Z s.2 d j) j
  let G : J.R.Ground := ⟨⟨0, Z.key.2, fun n => ∑ U, ρ n U⟩, k, { o.1 with r := Chain.coverAt J.R ρ }, o.2, named⟩
  have nonce (n) : G.nonce C'.1 j n = (fun i => (heldOf Z s.2 d j (some (.attempt n))).x₁ i j, fun i => J.R.twice ((heldOf Z s.2 d j (some (.attempt n))).x₂ i j)) := by
    refine Prod.ext (funext fun i => .trans ?_ (hn n (i, 0)).1) (funext fun i => congrArg J.R.twice (.trans ?_ (hn n (0, i)).2)) <;>
      simp only [G, Course.Ground.nonce, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
  have same (u : J.R.Sight) := Chain.ownForms p F Y C C' E J.R Z.X Z.code Z.N ε good.tied Z.key k o ρ (heldOf Z s.2 d j) 0 named b j u fun n _ => by
    refine .trans ?_ (nonce n).symm
    exact Prod.ext (funext fun i => Points.fill_mem (rings.slots _).2.1 _ _ me) (funext fun i => congrArg J.R.twice (Points.fill_mem (rings.slots _).2.2 _ _ me))
  set src := L.sources j (.inr (b, r)) with hsrc
  set W := worldOf Z a t s L src side with hW
  have item {n} (hn : n ∈ Y.firm.attempts b) : Item.attempt n ∈ (Joint.sourcesOf (J := J.toJoint) (.inr (b, r))).1.items := List.mem_map_of_mem hn
  have own {n} (hn : n ∈ Y.firm.attempts b) : bare (holdings Z.X src W j (some (.attempt n))) = heldOf Z s.2 d j (some (.attempt n)) :=
    Holding'.bare_held_eq good kept.own _ (item hn) (by rw [show Y.batch (.attempt n) = b from Rowing.batch_of fine.ok hn]; exact hd) t side j
  have known : W.rest.2.known = some k := hk
  have offers : W.rest.2.offers b = some o := (if_pos (List.mem_singleton_self b)).trans ho
  have reads : Rowing.Reads C' Z.w Z.t G b j (hand Z.X src W j .word ∘ Sum.inl) := by
    refine ⟨fun n hn => funext fun i => ?_, fun n hn => funext fun i => ?_, fun u i => ?_, fun u i => ?_, fun n hn c => ?_, fun n m => ?_, fun u => ?_,
      fun g i u => ?_, fun g x u => ?_, fun g x u => ?_, fun g P => ?_⟩
    · rw [nonce, ok.rings.1, ← own hn]
      refine (if_pos trivial).trans (congrArg J.Y.in₁ (Points.fill_mem (rings.slots _).2.1 _ _ me))
    · rw [nonce, ok.rings.1, ← ok.rings.2.1, ← own hn]
      refine (if_pos trivial).trans (congrArg J.Y.in₂ (Points.fill_mem (rings.slots _).2.2 _ _ me))
    · simp only [comp_apply, hand, Joint.hand, Joint.Stage.point, known, Option.elim_some]; rfl
    · simp only [comp_apply, hand, Joint.hand, Joint.Stage.point, known, Option.elim_some]; rfl
    · refine congrArg (fun y => J.ι (J.R.emb y)) ?_
      have : W.pieces n = ρ n := if_congr ((Holding'.mem_attempts _ n).trans (by
        simp only [item hn, hn, Log.Reads, show Y.batch (.attempt n) = b from Rowing.batch_of fine.ok hn, hd, Sum.isLeft_inr, Bool.false_eq_true, false_or, Option.mem_def,
          Option.some.injEq, exists_eq_left'])) rfl rfl
      refine .trans (b := Chain.coverAt J.R ρ n c j) (by simp only [Chain.coverAt, this]) ((Points.point_eq_fill (J.R.isSlot _) C' _ j).trans ?_)
      simp only [G, Course.Ground.cover, Finset.sum_apply, map_sum]
      rfl
    · simp only [comp_apply, hand, Joint.hand, Joint.Stage.point, known, Option.elim_some, offers]; rfl
    · simp only [comp_apply, hand, Joint.hand, Joint.Stage.point, known, Option.elim_some, offers]; rfl
    · simp only [comp_apply, hand, Joint.hand, Joint.Stage.point, known, Option.elim_some, offers]; rfl
    · simp only [comp_apply, hand, Joint.hand, Joint.Stage.point, known, Option.elim_some, Joint.lifted, Rowing.mixed_eq]
      exact congrArg J.ι (congrArg J.R.emb (Rowing.wordPoint_self J.R.slots₁ u.P u.σ (Rowing.mixed (holding p.f C) (Z.w g (.inl x)) (k.words g (.inl x))) j))
    · simp only [comp_apply, hand, Joint.hand, Joint.Stage.point, known, Option.elim_some, Joint.lifted, Rowing.mixed_eq]
      exact congrArg J.ι (Rowing.wordPoint_self J.R.slotsΛ u.P u.σ (Rowing.mixed (holding p.f C) (Z.w g (.inr x)) (k.words g (.inr x))) j)
    · simp only [comp_apply, hand, Joint.hand, Joint.Stage.point, known, Option.elim_some, Rowing.mixed_eq]
      exact congrArg J.ι (Rowing.wordPoint_self J.R.slotsΛ P {default} (Rowing.mixed (holding p.f C) (Z.t.1 g ()) (k.tally g)) j)
  rw [flat_wider, (Groups.firstPart (accounting J.toJoint C).toChecks).1, ← flat, flat_wider]
  refine (sound_narrow _ h).2 (good.ok.follows b j r _ ((sound_narrow _ h).1 fun c => ?_))
  cases c with
  | word =>
    refine (holds_wider _ .word _ _).2 ?_
    rw [← hh .word] at reads
    refine (Rowing.holds_run reads ok fine.ok r _).2 ⟨fun i hi => ?_, fun y hy x _ => ?_, fun e he => ?_⟩
    · have hi' : i < (Whole.wider (Joint.onRun b j r) .word).inner.length := by simpa only [Whole.wider, List.length_map] using hi
      simp only [Checks.part, Checks.Used, List.length_nil, if_true, if_pos hi', List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some, add_sub_cancel]
      simp only [Whole.wider, List.getElem_map, Quad.eval, List.map_map, comp_def]
    · rw [said y hy, (same y.1).1]
    · rw [entry e he, entryOf, (same r.now).2]
  | _ => exact nofun

end RobustTables.Whole.Knit.Hop
