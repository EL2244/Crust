import RobustTables.Witness.BothAccount
import RobustTables.Witness.BothMet
import RobustTables.Proof.Both.Fits

/-! # Controls: the signatures in step 4 and in (D3) are needed beside the run

Let the test of the scheme for claims accept all texts and signatures. Then anyone can hand a summary to the holders under the name of an honest party. The veil is zero at the
named prover, so the answers give its point on each wire that the summary reads. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Checks Accounting Veiling)
open RobustTables.Both (Fns Hid Records more keysIn boardOf worldOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
open Joined
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Unsigned

/-- A summary under the name of `j`. Its one row is the wire `y` in the ring of words, with the weight 1. -/
def onWire (j : p.Party) (y : J.WireOf .word) : J.Summary C :=
  ⟨j, ⟨[], []⟩, [], Classical.arbitrary _,
    fun | .word => ⟨[], 0, [⟨[], fun v => v.1 y⟩], []⟩ | .key => ⟨[], 0, [], []⟩ | .wide => ⟨[], 0, [], []⟩ | .lane => ⟨[], 0, [], []⟩,
    [(0, 1), (0, 0)], fun _ => [], fun _ => (0, 0)⟩
/-- Zeros for the named points of the key, and for the known streams of words. -/
def zeros : J.R.Player C Unit := do Run.mv (.name none {} 0); Run.turn (.fix (Run.blankKnown J.R))
/-- The adversary names zeros, hands the summary with any signature to the holders in `S`, and reads their answers at the place of `j`. -/
def reading (j : p.Party) (y : J.WireOf .word) (S : Finset p.Party) : J.Player C J.Y.Λ := do
  let _ ← lifted zeros
  call' (.fix {} 0)
  let a ← gather (β := Option ((c : Ring) → J.Y.carrier c)) (fun l => call' (.answer l (onWire j y) default)) S.toList fun _ => none
  pure (∑ l ∈ S, J.Y.pts.weight (J.Y.pts.x j) S l * (a l).getD 0 .word)
/-- The public factor of a value in the point of `j`, when the named points are zero. -/
def factor (U : Sets p.Party p.f) (s : X.R.Slot) (j : p.Party) : J.Y.Λ := J.Y.in₁ (X.R.pts₁.phi (X.R.slot₁ s) U.1 (X.R.pts₁.x j))
/-- The adversary names zero points, hands two sketches with any signature to holder `v`, and reads the pair key from the point that comes back. -/
def opener (U : Sets p.Party p.f) (v j l : p.Party) (d : X.Dispute) : J.Player C (Option X.R.K) := do
  call' (.fix {} 0)
  let r : Option (X.R.K × X.Both) ← call' (.point v j l d 0 1 default default)
  pure (r.map fun y => y.1 * Ring.inverse (X.R.ptsK.phi 0 U.1 (X.R.ptsK.x v)))

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y} {ε : ℝ}
  {j : p.Party} {y : J.WireOf .word}
theorem valid (ok : J.Ok C) : Checks.Valid (G := (J.accounting C).toChecks) (onWire (C := C) j y).claim := fun c => by
  have room : 1 ≤ J.Y.cap := le_trans (by norm_num) ok.ledger.room.1
  cases c <;> simp [onWire, RobustTools.Claim.Ok, RobustTools.Claim.Plain, RobustTools.Claim.products, RobustTools.Claim.all, room]
theorem straight : Checks.Straight (G := (J.accounting C).toChecks) (onWire (C := C) j y).claim := fun c => by
  cases c <;> simp only [onWire, RobustTools.Claim.all, List.mapIdx_nil, List.nil_append, List.zipIdx_nil, List.not_mem_nil, false_imp_iff, implies_true,
    List.zipIdx_singleton, List.forall_mem_singleton]
  exact ⟨nofun, fun u => u y, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨y, rfl⟩), 0, fun _ _ => (add_zero _).symm⟩
theorem flat : Checks.depth (G := (J.accounting C).toChecks) (onWire (C := C) j y).claim = 0 :=
  Nat.le_zero.1 (Finset.sup_le fun c _ => by cases c <;> exact le_rfl)
/-- At the named prover the points of the summary are its point on the wire. -/
theorem points_self (k W sm v) : (onWire (C := C) j y).points U k W sm v j .word = hand U W j .word y := by
  rw [Summary.points, show (onWire (C := C) j y).prover = j from rfl, RobustTools.Proof.veil_self]
  simp [onWire, Checks.delta, Checks.folded, Checks.omega, RobustTools.Claim.Plain, RobustTools.Claim.products, RobustTools.Claim.all,
    RobustTools.Claim.start, RobustTools.Claim.wires, Points.fill, Accounting.masked, withKnown]
/-- More than `f` answers give the points of a summary at the named prover. -/
theorem read_off (fine : X.Fine C U.1 ε) (ok : J.Ok C) {S : Finset p.Party} (big : p.f < #S) {z : J.Summary C}
    (line : Checks.Straight (G := (J.accounting C).toChecks) z.claim) (k W sm v ω c) :
    ∑ l ∈ S, (J.Y.points c).weight ((J.Y.points c).x z.prover) S l * Veiling.answer (G := (J.accounting C).veils) ω z.prover sm l (z.points U k W sm v l) c =
      z.points U k W sm v z.prover c := by
  have lies := (((Both.fits p X J C U ε k fine ok).2.1 z W sm v line).1 c).add
    (RobustTools.Proof.lies_veil (J.Y.points c) (J.Y.base c) z.prover (RobustTools.only (RobustTools.holding p.f C) (ω z.prover sm c)) Set.univ)
  refine ((lies.sharesAt (Set.mem_univ z.prover)).interpolate (Set.subset_univ _) big).trans ?_
  rw [RobustTools.Proof.veil_self, add_zero]
/-- Step 4, with the values that the holder sends. -/
theorem answer_gives {l k σ} {z : J.Summary C} (hl : l ∉ C) (fix : O.fixed = some k) (stands : (boardOf s K).Stands z.sources z.runs)
    (valid : Checks.Valid (G := (J.accounting C).toChecks) z.claim) (line : Checks.Straight (G := (J.accounting C).toChecks) z.claim)
    (len : z.talk.length = Checks.depth (G := (J.accounting C).toChecks) z.claim + 2) (all : ∀ k m σ, J.Y.Γ.checks k m σ) :
    let sm := more g (.summary z); let W := worldOf w key (routes g).low (keysIn g) s z.sources z.runs k.1
    Ends U w Q key g t (fun r u b' => r = some (Veiling.answer (G := (J.accounting C).veils) t.2 z.prover sm l (z.points U k.2 W sm t.1 l)) ∧ u = (s, K, O) ∧ b' = b)
      (call' (.answer l z σ)) (s, K, O) b := ends_call (.answer l z σ) fun y hy => by
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
  rw [← boardOf] at hv
  simp only [answering, fix, Option.elim_some] at hv
  rw [if_pos ⟨hl, stands, valid, line, len⟩, port_seq g t (v := more g (.summary z)) rfl, lawWith_seq, bench_check, PMF.pure_bind] at hv
  dsimp only at hv
  rw [if_pos ⟨all .., fun e => e.1⟩, port_seq g t (fixed_world ..)] at hv
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hv
  rw [act, own, lawWith_call] at ha
  rw [mem_lawWith_pure.1 ha]
  exact ⟨rfl, rfl, rfl⟩
/-- The script gives the point of `j` on the wire, in a world whose named points of the key are zero. -/
theorem reading_ends (fine : X.Fine C U.1 ε) (ok : J.Ok C) (all : ∀ k m σ, J.Y.Γ.checks k m σ) {S : Finset p.Party} (big : p.f < #S) (honest : ∀ l ∈ S, l ∉ C) :
    Ends U w Q key g t (fun r _ _ => ∃ W : J.World C, W.2.known = some (Run.blankKnown J.R) ∧ W.2.under.s = key.2 ∧ W.2.words = w.1 ∧ W.2.tally = w.2 ∧
      r = hand U W j .word y) (reading j y S) (State.first J C) b := by
  refine ends_then (T := fun _ u b' => (u.1.1.1.1.names none ≠ none ∧ u.1.1.2.1.known = some (Run.blankKnown J.R)) ∧ u.2 = (fun _ _ => none, {}) ∧ b' = b)
    (ends_lifted ((plain_name none).bind fun _ => plain_turn (x := .fix _) trivial)
      (Run.ends_seq (Run.on_name (by simp) fun m n _ => Run.on_fix ⟨⟨by simp, rfl⟩, rfl, rfl⟩))) ?_
  rintro _ ⟨s, _⟩ b ⟨⟨named, known⟩, rfl, rfl⟩
  refine ends_seq (A := call' (.fix {} 0)) (on_fix ?_)
  let O : J.Oath C := { fixed := some ({}, 0) }
  let z : J.Summary C := onWire j y
  let W := worldOf w key (routes g).low (keysIn g) s z.sources z.runs {}
  let a (l) := Veiling.answer (G := (J.accounting C).veils) t.2 j (more g (.summary z)) l (z.points U 0 W (more g (.summary z)) t.1 l)
  have stands : (boardOf s fun _ _ => none).Stands z.sources z.runs := ⟨⟨named, nofun, Nat.zero_le _⟩, known.trans_ne nofun, nofun⟩
  refine ends_then (ends_all (Inv := fun D m u b' => u = (s, fun _ _ => none, O) ∧ b' = b ∧ ∀ l ∈ D, m l = some (a l)) ?_ ⟨rfl, rfl, by simp⟩) ?_
  · rintro D m _ _ l hl - ⟨rfl, rfl, h⟩
    refine (answer_gives (z := z) (k := ({}, 0)) (honest l hl) rfl stands (valid ok) straight (by rw [flat]; rfl) all).mono ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    by_cases e : i = l
    · subst e; exact update_self ..
    · rw [update_of_ne e]; exact h i ((mem_insert.1 hi).resolve_left e)
  rintro m _ _ ⟨rfl, rfl, h⟩
  refine ends_pure ⟨W, known, rfl, rfl, rfl, ?_⟩
  rw [sum_congr rfl fun l hl => by rw [h l hl, Option.getD_some]]
  exact (read_off fine ok big (z := z) straight 0 W _ t.1 t.2 .word).trans (points_self ..)
end Unsigned
open Unsigned

variable {U : Sets p.Party p.f} {ε : ℝ}
/-- **The signature in step 4 is needed, on the wires of the run.** Let the test of the scheme for claims accept all texts and signatures. From the first state, under all fixed
oracles, streams and keys, and with the veil in place, the adversary hands a summary under the name of a holder `j` outside `C⁺` to more than `f` honest holders, with or without `j`.
Their answers give any coefficient of the secret key in the ring of words, times a public unit. This ring keeps integers apart modulo `2^17`. -/
theorem both_signature_needed (fine : X.Fine C U.1 ε) (ok : J.Ok C) (all : ∀ k m σ, J.Y.Γ.checks k m σ) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C)
    (t : J.Streams C) (b : Keys J.Y) {j : p.Party} (hj : j ∉ U.1) {S : Finset p.Party} (big : p.f < #S) (honest : ∀ l ∈ S, l ∉ C) (s : X.R.Slot) :
    IsUnit (factor (J := J) U s j) ∧ (∀ m n : ℤ, (m : J.Y.Λ) = n ↔ (m : Short) = n) ∧
    (∀ i, ∀ z ∈ (run U w Q key g t (reading j (.inr (.key₁ s i)) S) (State.first J C) b).support, z.1.1 = (key.2.1 i : J.Y.Λ) * factor (J := J) U s j) ∧
    ∀ i, ∀ z ∈ (run U w Q key g t (reading j (.inr (.key₂ s i)) S) (State.first J C) b).support, z.1.1 = (key.2.2 i : J.Y.Λ) * factor (J := J) U s j := by
  refine ⟨(Points.isUnit_phi (J.R.isSlot s) hj).map _, fun m n => ?_, fun i z hz => ?_, fun i z hz => ?_⟩
  · have := (ok.rings.2.2.comp ok.course.ring.1).eq_iff (a := (m : Short)) (b := n)
    simpa only [comp_apply, map_intCast] using this
  all_goals
    obtain ⟨W, known, under, -, -, e⟩ := reading_ends fine ok all big honest z hz
    rw [e]
    simp [hand, Stage.point, known, under, Run.blankKnown, Points.fill, ok.rings.1, factor]
/-- **The signature in (D3) is needed beside the run.** Under the same scheme, for each pair of two holders, also with both ends honest, an adversary with two moves reads the true key
of the pair from the point of one holder outside `C⁺`. -/
theorem both_pair_opened (fine : X.Fine C U.1 ε) (all : ∀ k m σ, J.Y.Γ.checks k m σ) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y)
    {v j l : p.Party} (hv : v ∉ U.1) (ne : j ≠ l) (d : X.Dispute) :
    ∀ z ∈ (run U w Q key g t (opener U v j l d) (State.first J C) b).support, z.1.1 = some (keysIn g s(j, l)) := by
  show Ends U w Q key g t (fun r _ _ => r = some (keysIn g s(j, l))) (opener U v j l d) (Both.first J C, fun _ _ => none, {}) b
  refine ends_seq (A := call' (.fix {} 0)) (on_fix (ends_seq (ends_call (.point v j l d 0 1 default default) fun y hy => ?_)))
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hu
  simp only [pointing, Option.elim_some, Option.getD_none] at hx
  rw [if_pos ⟨fun h => hv (fine.sub h), ne, zero_ne_one⟩, port_seq g t (v := more g (.sketch s(j, l) d)) rfl, lawWith_seq, bench_check, PMF.pure_bind] at hx
  dsimp only at hx
  rw [lawWith_seq, bench_check, PMF.pure_bind] at hx
  dsimp only at hx
  rw [if_pos ⟨⟨all .., fun e => e.1⟩, ⟨all .., fun e => e.1⟩, False.elim⟩] at hx
  obtain ⟨W, hW, rfl⟩ := mem_lawWith_map.1 hx
  rw [bench_port, fixed_world, PMF.pure_map, PMF.mem_support_pure_iff] at hW
  rw [hW]
  refine ends_pure (congrArg some ?_)
  simp only [hand, World.hand, worldOf, Sworn.worldOf, Ledger.named, Points.fill, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  exact Ring.mul_inverse_cancel_right _ _ (Points.isUnit_phi fine.ok.rings.zero.1 hv)
/-- **The premises of both controls are met** among 4 honest holders, with a scheme that accepts all and a set `S` without `j`. -/
theorem both_unsigned_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (J : X.Joint) (U : Sets p.Party p.f) (j : p.Party) (S : Finset p.Party),
    p.N = 4 ∧ p.f = 1 ∧ X.Fine ∅ U.1 (MoulinCores.bits 256) ∧ J.Ok ∅ ∧ (∀ k m σ, J.Y.Γ.checks k m σ) ∧ j ∉ U.1 ∧ j ∉ S ∧ p.f < #S := by
  obtain ⟨p, X, _, _, -, hN, hf, -, -, all⟩ := joint_flat_met
  obtain ⟨-, -, U, J, -, -, fits, -⟩ := all ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => True⟩ 64
  have whole : #(univ : Finset p.Party) = 4 := by simp [hN]
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := U.1) (t := univ) (by rw [U.2]; omega)
  refine ⟨p, X, ‹_›, ‹_›, J, U, j, univ.erase j, hN, hf, fits.fine, fits.ok, ?_, hj, notMem_erase j _, by rw [card_erase_of_mem (mem_univ j)]; omega⟩
  rw [fits.scheme]
  exact fun _ _ _ => trivial

end RobustTables.Witness
