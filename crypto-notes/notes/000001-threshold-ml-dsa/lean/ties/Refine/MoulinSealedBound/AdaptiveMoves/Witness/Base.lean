import Refine.MoulinSealedBound.AdaptiveMoves.Witness
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Bounds
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Still
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Step
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Alone
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Started
import MoulinMajority.Sealed.Adaptive.Moves.Same.Main
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Controls
/-! # The code beside the game on bytes -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Net Ready twin born handed bornParts handedParts hashAt Apart Chosen Unfailing making moving keysOf trueKey spoiling outright)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table)
open MoulinMajority.Adaptive.Sessions (types pairOf)
open Refine.Moulin (Tables Rest upper)
open Moulin.Proof.Box (Ora Finds)
open MeasureTheory
open scoped ENNReal
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {X : Tables} {e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x}

theorem steps_kept : StepPart := stepPart_of MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same.sameStep alonePart startPart stillPart
variable (T X e) in
/-- The world of the code stands beside the state of the game on bytes. -/
def Beside (w : World X.K G) (c : Config (onBytes T X.K G)) : Prop := ∃ seeds hedge spare St, Kept T X e seeds hedge spare St ∧ Rel T X e seeds hedge spare St w c
theorem begins (hT : Suits T G X.K) (S h x) : Beside T X e (opening X.K S h x) (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.opening T X.K S h x) := by
  choose St h₀ h₁ h₂ using fun i => steps_kept G (frame T X e x h S i) hT
  exact ⟨x, h, S, St, fun i => ⟨h₁ i, h₂ i⟩, rfl, rfl, rfl, fun _ => rfl, h₀, fun _ => rfl⟩
section
variable {w : World X.K G} {c : Config (onBytes T X.K G)} (h : Beside T X e w c)
include h
theorem Beside.log : w.log = (asRead c).log := let ⟨_, _, _, _, _, r⟩ := h; r.log
theorem Beside.sound : w.broke = false := let ⟨_, _, _, _, _, r⟩ := h; r.sound
theorem Beside.holds (i) : Holds T X e i (w.bench i) (c.state i) := let ⟨_, _, _, _, t, r⟩ := h; (t i).1 _ _ (r.desks i)
theorem Beside.bad (i) : w.log.Corrupt i ↔ c.log.Corrupt i := h.log ▸ read_bad c i
theorem Beside.fallen : w.fallen = MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.fallen c := by simp only [World.fallen, MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.fallen, h.bad]
theorem Beside.records (i) : (w.read.state i).2.records.map (fun y => (y.1, y.2.1)) = ((asRead c).state i).2.records.map fun y => (y.1, y.2.1) := by
  simp only [World.read, asRead, Desk.records, (h.holds i).2.1, recorded, List.map_map]; rfl
theorem Beside.busy {i p t n} (u : MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Inside p t (n + 1) (c.state i)) : Busy w i p n := by
  obtain ⟨a, ha, -, live, d⟩ := u
  have := (h.holds i).2.2.2 p
  rw [show (c.state i).2.procs p = some a from ha] at this
  generalize hs : (w.bench i).procs p = s at this
  cases this with
  | some v =>
    refine ⟨_, hs, by_contra fun q => ?_, ?_⟩
    · rw [v.2.2 (by simpa using q)] at live; cases live
    · rw [v.1, ← Nat.add_right_cancel d.1]; split_ifs with q <;> simp [q]
theorem Beside.bare (i) : (w.bench i).shares = [] ↔ (c.state i).2.named = [] := by
  have := congrArg List.length (h.holds i).2.1
  simp only [kept, recorded, List.length_map] at this
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, this]
theorem Beside.asked (x : Call G) (k : x.Reply → Calls G α) (n : ¬ Twice (asRead (next T X e x c).2)) : ∃ w', Beside T X e w' (next T X e x c).2 ∧
    fixed e ((Prog.ask x k).serve (World.move T X) w) = fixed e ((k (next T X e x c).1).serve (World.move T X) w') :=
  let ⟨a, b, d, St, t, r⟩ := h; let ⟨w', e₀, r'⟩ := moved stillPart t x r n
  ⟨w', ⟨a, b, d, St, t, r'⟩, (Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) e₀).trans (PMF.pure_bind ..))⟩
end
theorem twice_stays (p : Calls G α) : ∀ c, Twice (asRead c) → ∀ z ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes (spared X e) (p.via (passed T X.K)) c, Twice (asRead z.2) := by
  induction p with
  | ret a => intro c t z m; cases (PMF.mem_support_pure_iff ..).1 m; exact t
  | draw q k ih => intro c t z m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b c t z m
  | ask x k ih => intro c t z m; unfold MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes at m; rw [fixed_ask stillPart] at m; exact ih _ _ (next_twice stillPart x t) z m
/-- Each end of a play on bytes with no ciphertext with two secrets is an end of the play on the code. -/
theorem follows (p : Calls G α) : ∀ (w : World X.K G) c, Beside T X e w c → ∀ z ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes (spared X e) (p.via (passed T X.K)) c, ¬ Twice (asRead z.2) →
    ∃ w', (z.1, w') ∈ outcomes T X e p w ∧ Beside T X e w' z.2 := by
  induction p with
  | ret a => intro w c h z m _; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨w, (PMF.mem_support_pure_iff ..).2 rfl, h⟩
  | draw q k ih =>
    intro w c h z m n
    obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨w', u, v⟩ := ih b w c h z m n
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨b, mb, u⟩, v⟩
  | ask x k ih =>
    intro w c h z m n
    unfold MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes at m; rw [fixed_ask stillPart] at m
    obtain ⟨w', h', e₀⟩ := h.asked x k fun t => n (twice_stays _ _ t z m)
    unfold outcomes; rw [e₀]; exact ih _ _ _ h' z m n
theorem mean_back (p : Calls G α) {φ ψ} (hψ : ∀ a c, Twice (asRead c) → ψ (a, c) = 0) (hφ : ∀ a w c, Beside T X e w c → ψ (a, c) ≤ φ (a, w)) : ∀ (w : World X.K G) c, Beside T X e w c →
    avg (fixed (spared X e) ((p.via (passed T X.K)).serve (modelOnBytes T X.K G).answer c)) ψ ≤ avg (fixed e (p.serve (World.move T X) w)) φ := by
  induction p with
  | ret a => exact fun w c h => (avg_pure ..).trans_le ((hφ a w c h).trans_eq (avg_pure ..).symm)
  | draw q k ih => exact fun w c h => (avg_bind ..).trans_le ((Hop.avg_le_avg fun b _ => ih b w c h).trans_eq (avg_bind ..).symm)
  | ask x k ih =>
    intro w c h
    rw [fixed_ask stillPart]
    by_cases n : Twice (asRead (next T X e x c).2)
    · refine (Hop.avg_le_avg (F' := fun _ => 0) fun z m => (hψ z.1 z.2 (twice_stays _ _ n z m)).le).trans ?_
      simp [avg]
    obtain ⟨w', h', e₀⟩ := h.asked x k n
    rw [e₀]; exact ih _ _ _ h'

/-! ## The chance -/
theorem whole_one : ∫⁻ _, (1 : ℝ≥0∞) ∂(Refine.Moulin.Drawn.dist) ≤ 1 := by
  rw [lintegral_one]; unfold Refine.Moulin.Drawn.dist; exact prob_le_one
theorem upper_mono {f g : Refine.Moulin.Drawn → ℝ≥0∞} (h : ∀ d, f d ≤ g d) (one : ∀ d, g d ≤ 1) : upper f ≤ upper g := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le one whole_one)))) ?_
  exact le_iInf fun u => le_iInf fun m => le_iInf fun hu => iInf_le_of_le u (iInf_le_of_le m (iInf_le_of_le (fun d => (h d).trans (hu d)) le_rfl))
theorem lazy_mono {p q : Spare G Prop} (h : ∀ e, fixed e p True ≤ fixed e q True) :
    lazy (laws Spot.law More.law) p (fun _ => none) True ≤ lazy (laws Spot.law More.law) q (fun _ => none) True := by
  have := countable_spare (G := G)
  let _ : ∀ z : Spot G ⊕ More G, MeasurableSpace (Two Spot.Ans More.Ans z) := fun _ => ⊤
  have _ : ∀ z : Spot G ⊕ More G, DiscreteMeasurableSpace (Two Spot.Ans More.Ans z) := fun _ => ⟨fun _ => trivial⟩
  rw [← avg_true, ← avg_true, lazy_eq_integral, lazy_eq_integral]
  refine lintegral_mono fun e => ?_
  rw [avg_true, avg_true]; exact h _
theorem le_upper (K r) (p : Octets G Prop) (f : Refine.Moulin.Drawn → Spare G Prop) (h : ∀ d e, fixed (spared (tablesOf K r d) e) p True ≤ fixed e (f d) True) :
    (Env.random (Octet.law G)).Pr p ≤ upper (fun d => lazy (laws Spot.law More.law) (f d) (fun _ => none) True) := by
  have := countable_spare (G := G); have := countable_drawn
  have _ : ∀ z : Refine.Moulin.Point, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  let q := p.via fun z => ungroup z <$> call (R := Two Refine.Moulin.Point.Ans (Two Spot.Ans More.Ans)) (regroup z)
  have e₁ : lazy (laws Refine.Moulin.Point.dist (laws Spot.law More.law)) q (fun _ => none) = lazy (Octet.law G) p fun _ => none :=
    Hop.tables.1 _ _ _ _ _ _ _ regroup ungroup p (by rintro (_ | _ | _) (_ | _ | _) u <;> cases u <;> rfl)
      (by rintro (_ | _ | _) <;> exact PMF.map_id _)
  have e₂ (d) : (avg (fixed d (aside (laws Spot.law More.law) q)) fun b => if b then 1 else 0) ≤ lazy (laws Spot.law More.law) (f d) (fun _ => none) True := by
    let _ : ∀ z : Spot G ⊕ More G, MeasurableSpace (Two Spot.Ans More.Ans z) := fun _ => ⊤
    have _ : ∀ z : Spot G ⊕ More G, DiscreteMeasurableSpace (Two Spot.Ans More.Ans z) := fun _ => ⟨fun _ => trivial⟩
    rw [aside, fixed_keeps, ← avg_true, lazy_eq_integral, lazy_eq_integral]
    refine lintegral_mono fun e => ?_
    rw [avg_true, avg_true, fixed_half]; exact (congrArg (· True) (fixed_regroup K r d _ p)).trans_le (h d _)
  rw [Env.Pr, Common.Ladder.law_random, ← e₁, ← ExpandA.Swap.lazy_aside, ← avg_true, lazy_eq_integral, Refine.Moulin.upper]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le (fun _ => PMF.coe_le_one ..) whole_one))))
    (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => lintegral_mono fun d => (e₂ d).trans (hu d))
/-- A win on bytes that meets P, with no ciphertext with two secrets, is a win on the code that meets Q. -/
theorem outright_le (hT : Suits T G K) (r) {win : Goal (layered (gear K G)) α} (hw : Reads win) {P : Config (onBytes T K G) → Prop} {Q : World K G → Prop} (once : ∀ c, P c → ¬ Twice (asRead c))
    (hQ : ∀ d e w c, Beside T (tablesOf K r d) e w c → P c → Q w) (A : Adversary G α) : outright T K win P (lifted T K A) ≤ clean T K r win Q A := by
  refine le_upper K r _ _ fun d e => ?_
  have bind' {β γ : Type} (p : PMF β) (f : β → PMF γ) (φ) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
  rw [← avg_true, ← avg_true, Model.game, Model.play, Hop.fixed_bind, Hop.fixed_bind, Hop.fixed_bind, fixed_reading, PMF.bind_bind, bind', bind']
  refine Hop.avg_le_avg fun y m => ?_
  obtain ⟨x, h, S, rfl⟩ := setup_form (X := tablesOf K r d) m
  dsimp only
  rw [lifted_eq, Finset.toList_empty, Hop.fixed_bind, bind', bind']
  refine mean_back (X := tablesOf K r d) _ (fun a c u => ?_) (fun a w c u => ?_) _ _ (begins hT S h x)
  · dsimp only
    rw [Hop.fixed_map, Hop.avg_map]
    exact le_antisymm ((Hop.avg_le_avg (F' := fun _ => 0) fun b _ => by simp [mt (once c) (not_not.2 u)]).trans (by simp [avg])) zero_le
  · dsimp only
    rw [Hop.fixed_bind, Hop.fixed_map, fixed_reading, hw a w.read (asRead c) u.log u.records, bind', Hop.avg_map]
    refine Hop.avg_le_avg fun b _ => le_of_le_of_eq ?_ (avg_pure ..).symm
    dsimp only [Function.comp]
    split_ifs with v v'
    · exact le_rfl
    · exact (v' ⟨by simp [u.sound], v.1, hQ d e w c u v.2⟩).elim
    all_goals exact zero_le
theorem clean_le (r) (win : Goal (layered (gear K G)) α) (P) (A : Adversary G α) : clean T K r win P A ≤ chance T K r win A := by
  refine upper_mono (fun d => lazy_mono fun e => ?_) fun _ => PMF.coe_le_one ..
  have bind' {β γ : Type} (p : PMF β) (f : β → PMF γ) (φ) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
  unfold AdaptiveMoves.play
  rw [← avg_true, ← avg_true, Hop.fixed_bind, Hop.fixed_bind, bind', bind']
  refine Hop.avg_le_avg fun y _ => ?_
  rw [Hop.fixed_bind, Hop.fixed_bind, bind', bind']
  refine Hop.avg_le_avg fun ⟨a, w⟩ _ => ?_
  dsimp only
  rw [Hop.fixed_bind, Hop.fixed_bind, bind', bind']
  refine Hop.avg_le_avg fun b _ => (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
  split_ifs with v v'
  · exact le_rfl
  · exact (v' (.inr v.2.1)).elim
  all_goals exact zero_le
theorem reads_forged : Reads (K := K) (G := G) forged := reads_log fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Budget w ∧ Capped w
theorem reads_exposed : Reads (K := K) (G := G) exposed := reads_found fun w => Budget w ∧ Capped w
theorem back_holds : Back := by
  intro G T K r hT
  refine ⟨fun A => ⟨?_, fun P => clean_le r _ P A⟩, fun A => ⟨?_, fun P => clean_le r _ P A⟩⟩
  · exact outright_le hT r reads_forged (fun _ u => u) (by intros; trivial) A
  · exact outright_le hT r reads_exposed (fun _ u => u) (by intros; trivial) A
end Refine.MoulinSealedBound.AdaptiveMoves
