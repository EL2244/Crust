import MoulinHelped.Adaptive.Proof.PlainBase
import MoulinHelped.Adaptive.Static.Proof.Packed.SumSeats
import MoulinHelped.Adaptive.Static.Proof.Redraw.Moved
/-! # The stages of the patch of one session

The move of the deals differs between plain and packed runs. All later stages are the same for both. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} (D : Finset (Party G)) (j : Party G) (S : SessionView G) (d : Transcript G) (κ : PrepResult G) (h : Party G)
  (δ : Bool → Vals)

/-- The parties whose pads cancel in the sum of round n. -/
def side (t : Task G) (n : ℕ) : Finset (Party G) := if t.slots = 0 ∨ n = 7 then t.dealers.toFinset else t.parties
/-- The streams after the move of the deals and of the covers. -/
def mid (T : Table G) : Table G := letI := Bad.of D; let t := d.task; let T₁ := T + shift D j d δ
  if t.slots = 0 then T₁ else T₁ + within D d (Packed.veilP t (carriers D j d) (Scene.veilMove ⟨d, t.plan, S.own, h, κ⟩ T T₁))
/-- By how much the sum that party i sends in round n differs between two tables. -/
def gap (T T' : Table G) (e : Party G → Fin 64 → Pair) (n : ℕ) (i : Party G) : Vals := (speech D S d T e i n).sum - (speech D S d T' e i n).sum
/-- The dithers after the roles have passed. -/
def turned (e : Party G → Fin 64 → Pair) (i : Party G) (c : Fin 64) : Pair := if Live d c then e (source D j d i) c else e i c
/-- The party whose additive share party i takes at place n. -/
def origin (n : ℕ) (i : Party G) : Party G := if Live d (n / 2816) then source D j d i else i
variable (T : Table G) (e : Party G → Fin 64 → Pair)
def third : Table G := letI := Bad.of D
  mid D j S d κ h δ T + ∑ n : Fin 32, movePads (side d.task n) (.opening n) h (gap D S d T (mid D j S d κ h δ T) e n)
def fourth : Table G := letI := Bad.of D; let t := d.task; let X (T : Table G) (i : Party G) := t.plan.additiveShare t i (holds D S d T e i)
  third D j S d κ h δ T e + movePads t.rounders .rounding h fun i => cut (2816 * t.candidates, 0)
    (ofP fun n => X T (origin D j d n i) n - X (third D j S d κ h δ T e) i n)
def fifth : Table G := letI := Bad.of D; let t := d.task
  fourth D j S d κ h δ T e + movePads t.rounders .rounding h fun i =>
    t.plan.roundingMessage t i (holds D S d T e i) - t.plan.roundingMessage t i (holds D S d (fourth D j S d κ h δ T e) (turned D j d e) i)
/-- Party j holds the wide masks that stand for the ideal signer's replies. -/
abbrev Role : Prop := letI := Bad.of D; d.task.attempts = 0 ∧ d.task.IsLeader j
variable (y : Moved G) (ω ω' : Coins G)
/-- The move of the pads after the commit point. -/
def late : Table G := letI := Bad.of D; let t := d.task
  (fun a b => if a ∈ t.holders \ D ∧ b ∈ t.holders \ D ∧ (a = j ∨ b = j) then lateOf ω.π a b else 0) +
    if Role D j d then movePads t.holders .online h (Pi.single j (((1, -1) : Twin) • (wideOf (ω.wide h) - y.own))) else 0
/-- The patch for the move δ and the least party h that stays. -/
def patched : Coins G := { ω with
  T := fifth D j S d κ h δ ω.T ω.dith + late D j d h y ω, dith := turned D j d ω.dith
  wide := if Role D j d then ω.wide ∘ Equiv.swap j h else ω.wide }
variable {D j S d κ h} in
theorem coins_eq (hh : (d.task.holders \ insert j D).min = h) :
    coins D j S d κ y ω = patched D j S d κ h (delta d y.total) y ω := by
  unfold coins
  simp only [hh]
  unfold patched late
  dsimp only
  rw [← add_assoc]
  rfl

variable (X : Scene G)
/-- What the later stages need of the move of the deals. -/
structure Base : Prop where
  mask : ∃ μ : Vals, ∀ T e, ∀ i ∈ X.d.task.rounders \ D,
    X.d.task.plan.nonceMask X.d.task i (holds D X.crew X.d (mid D j X.crew X.d X.κ h δ T) e i) =
      X.d.task.plan.nonceMask X.d.task i (holds D X.crew X.d T e i) + (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) • μ
  blind : ∀ T T' e, (∀ b, SameAt (.point b) T T' ∧ SameAt (.deal b) T T') → ∀ n : Fin 32, ∀ i ∈ side X.d.task n \ D,
    gap D X.crew X.d T (mid D j X.crew X.d X.κ h δ T) e n i = gap D X.crew X.d T' (mid D j X.crew X.d X.κ h δ T') e n i
/-- What the later stages give, beside the clauses of Kept that read no message. -/
structure Tail : Prop where
  deal : ∀ b, SameAt (.point b) (mid D j X.crew X.d X.κ h δ ω.T) ω'.T ∧ SameAt (.deal b) (mid D j X.crew X.d X.κ h δ ω.T) ω'.T
  sums : ∀ n : Fin 32, ∑ i ∈ side X.d.task n \ D, gap D X.crew X.d ω.T (mid D j X.crew X.d X.κ h δ ω.T) ω.dith n i = 0 →
    ∀ i ∈ side X.d.task n \ D, padOver i (side X.d.task n) (holds D X.crew X.d ω'.T ω'.dith i).streams (.opening n) =
      padOver i (side X.d.task n) (holds D X.crew X.d (mid D j X.crew X.d X.κ h δ ω.T) ω.dith i).streams (.opening n) +
        cut (2 ^ 21, 2 ^ 21) (gap D X.crew X.d ω.T (mid D j X.crew X.d X.κ h δ ω.T) ω.dith n i)
  round : ∀ i ∈ X.d.task.parties \ D, X.d.task.plan.roundingMessage X.d.task i (holds D X.crew X.d ω'.T ω'.dith i) =
    X.d.task.plan.roundingMessage X.d.task i (holds D X.crew X.d ω.T ω.dith i)
  seeds : ∀ i, ∀ c ∈ (X.d.reply 3).audited, (holds D X.crew X.d ω'.T ω'.dith i).dither c = (holds D X.crew X.d ω.T ω.dith i).dither c
  kept : (∀ i ∈ X.d.task.parties \ D, ∀ n, speech D X.crew X.d ω'.T ω'.dith i n = speech D X.crew X.d ω.T ω.dith i n) →
    (∀ i ∈ X.d.task.holders \ D, X.κ.out i (holds D X.crew X.d ω'.T ω'.dith i) = X.κ.out i (holds D X.crew X.d ω.T ω.dith i) +
      (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) • y.total) → Kept D j X y ω ω'

variable {D j X h}
theorem Due.ok (H : Due D j X) : X.d.task.Ok := letI := Bad.of D; H.ended.elim (·.ok) (·.ok.task)
theorem Due.keyed (H : Due D j X) : letI := Bad.of D; X.crew.Keyed X.d.task.parties X.d.task.parties :=
  letI := Bad.of D; H.ended.elim (·.keyed) (·.keyed)
theorem Due.lead (H : Due D j X) : ∃ h : Party G, (X.d.task.holders \ insert j D).min = h := by
  have := @honest_holder (Bad.of (insert j D)) G _ H.okE H.ok
  rw [corrupt_of] at this
  exact Finset.min_of_nonempty this
/-- The least party that stays deals and rounds. -/
theorem Due.lead_mem (H : Due D j X) (hh : (X.d.task.holders \ insert j D).min = h) :
    h ∈ X.d.task.parties \ D ∧ h ∈ X.d.task.rounders \ D ∧ h ≠ j ∧ ∀ n, h ∈ side X.d.task n \ D := by
  have l := @leads_mem (Bad.of (insert j D)) G _ H.okE H.ok h (by unfold Task.IsLeader; rw [corrupt_of]; exact hh)
  rw [corrupt_of] at l
  have m := mem_sdiff.1 l.1
  have hD : h ∉ D := fun x => m.2 (mem_insert_of_mem x)
  refine ⟨mem_sdiff.2 ⟨m.1, hD⟩, mem_sdiff.2 ⟨l.2.1, hD⟩, fun x => m.2 (x ▸ mem_insert_self _ _), fun n => mem_sdiff.2 ⟨?_, hD⟩⟩
  unfold side; split_ifs
  exacts [List.mem_toFinset.2 l.2.2, m.1]
theorem side_subset (t : Task G) (n : ℕ) : side t n ⊆ t.parties := by
  unfold side; split_ifs
  exacts [@dealers_subset (Bad.of (G := G) ∅) G t, subset_rfl]
theorem shift_off (a b : Party G) {u : Use} (h1 : ∀ b, u ≠ .point b) (h2 : ∀ b, u ≠ .deal b) : shift D j d δ a b u = 0 := by
  have one (E : Finset (Party G)) : shiftAt D j d E δ a b u = 0 := by
    unfold shiftAt
    split_ifs
    · simp only [Pi.add_apply, @shift_other (Bad.of E) G _ _ _ _ _ _ u (h1 _) (h2 _), add_zero]
    · rcases u with _ | _ | _ | _ | _
      · exact absurd rfl (h1 _)
      all_goals rfl
  unfold shift within
  split_ifs
  · simp only [Pi.sub_apply, one, sub_zero]
  · rfl
theorem veil_off [Bad] (K : Finset (Party G)) (V : ℕ → Vals) (a b : Party G) {u : Use} (h : u ≠ .deal false) :
    within D d (Packed.veilP d.task K V) a b u = 0 := by
  unfold within
  split_ifs
  · rcases u with _ | (_ | _) | _ | _ | _
    all_goals first | rfl | exact absurd rfl h
  · rfl
/-- The move of the deals and covers leaves all other streams, and all rows with a party outside the session or in D. -/
theorem mid_off (u : Use) (h1 : ∀ b, u ≠ .point b) (h2 : ∀ b, u ≠ .deal b) : SameAt u T (mid D j S d κ h δ T) := by
  intro a b
  letI := Bad.of D
  unfold mid
  split_ifs <;> simp only [Pi.add_apply, shift_off d δ a b h1 h2, veil_off d _ _ a b (h2 _), add_zero]
theorem mid_rows {a b : Party G} (hab : a ∉ d.task.parties \ D ∨ b ∉ d.task.parties \ D) : mid D j S d κ h δ T a b = T a b := by
  have w (Z : Table G) : within D d Z a b = 0 := if_neg (by tauto)
  unfold mid shift
  split_ifs <;> simp only [Pi.add_apply, w, add_zero]
end MoulinHelped.Adaptive.Patch
