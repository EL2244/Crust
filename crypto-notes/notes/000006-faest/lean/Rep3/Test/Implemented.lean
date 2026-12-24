import Rep3.All
import Rep3.EndToEnd.EarlyChecks
import Faest.Spec.Tables.All
/-! Closed instances of `Secure`, `PresignRarelyStops` and `KeyGenRarelyStops`: SHAKE128, the arithmetic of the implemented check,
any sound order of layers of at most 2^28 products and any rule for early checks within `Paces`. -/
namespace Faest.Rep3.Implemented
open Three E2E

abbrev settings : Settings := recordedSettings

theorem short : settings.Short := fun before => by
  have := single_blocks (unchecked before)
  have := shortPlans.2.1 _ _ (records_single (unchecked before)).1
  have : (single (unchecked before)).large.length ≤ (unchecked before).length :=
    Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  show (single _).plan.vars ≤ _
  omega

/-- The protocol realises the box, and an honest run stops with probability at most `p`. -/
def Works (L : Listing) (P : Program) (p : Rat) : Prop := ∃ B, let c (_ : Bits) : Choice := ⟨L, settings⟩
  Realises (protocol P.inputs c) P (simulator P.inputs c) B (170 / 2 ^ 128) ∧
  ∀ ident, ∃ n, ∀ input h, Fair ident input n h → ∀ (E : Setting) i, E.corrupt = none →
    Prog.prob ((Prog.bits B).bind fun σ => .pure ((E.real (protocol P.inputs c) σ.getLsbD h).status i matches .stopped)) ≤ p

theorem works {L P w p} (h : Listing.Valid L P) (s : StopsAtMost L P w) (l : (w : Rat) / 2 ^ 128 ≤ p) : Works L P p :=
  (readsBounded ⟨L, settings⟩ P.inputs).imp fun B hB =>
    have v : Choice.Valid ⟨L, settings⟩ P B := ⟨h, fun _ _ _ => single_valid _, fun _ _ _ _ => keeps_plain _ _, hB⟩
    ⟨secure _ _ B fun _ => v, fun ident => (s _ B ident short v).imp fun _ k input h f E i c => Rat.le_trans (k input h f E i c) l⟩

/-- Any sound order of the products, in layers of at most `2^28`. -/
structure Cuts (cut : Scheduler) : Prop where
  sound : cut.Sound
  same N : (products (cut N)).Perm (products (byRound N))
  small N : ∀ i ∈ cut N, i ≠ .check ∧ i.products.length ≤ 2 ^ 28

/-- The order and the rule can be those of `paced`. -/
theorem cuts : Cuts fun N => (byRound N).flatMap turns :=
  ⟨fun _ => Paced.arranges_cut, fun _ => .of_eq (Paced.products_cut _), Paced.turns_small⟩
theorem paces : Paces (2 ^ 30 < packedSize ·) := fun _ => by simp only [decide_eq_true_eq]; omega

variable {s : ParamSet} (hl : s.params.lam = 128) (T : Tables s.params) (sk : Bool) {full : List Product → Bool} (hf : Paces full)
  {cut : Scheduler} (hc : Cuts cut)

/-- From the root, `n` pairs of layers, `k` more layers with masks, and the other layers without. -/
def plan (s : ParamSet) (n k : Nat) : List Stretch :=
  .masked (.replicate n true ++ .replicate k false) :: .replicate (forestDepth s - (2 * n + k)) .direct

/-- A bound on the early checks for each presignature. -/
def early : ParamSet → Nat | .em128f => 2 | .f128f => 4 | .em128s => 16 | _ => 32

include hl in
theorem sizes : ∀ n, n ≤ 35 → let p := List.replicate n true ++ .replicate (forestDepth s - 2 * n) false
    maskedCost (sessionBoxes s.params) p 0 + (624 * 54410 + 2 ^ 20) + 2688 < 2 ^ 27 * early s ∧ maskedCost keyBoxes p 0 ≤ 2 ^ 18 := by
  revert hl; cases s <;> decide +kernel

include hc in
theorem sound : Scheduler.Sound fun N => checkWhen full [] (cut N) := checksAnywhere _ _ hc.sound fun _ => Paced.strip ..

include hf hc in
theorem fewEarly {N : Netlist} {c} (h : N.bits < 2 ^ 27 * (c + 1)) : Early (fun N => checkWhen full [] (cut N)) N c :=
  Paced.early (fun ps => (hf ps).1) (fun i m => (hc.small N i m).1) (hc.same N) h

include hl hf hc

/-- A batch of 1024 presignatures with any options. No check has more than the `2^20` blocks that the code admits. -/
theorem presign (pk b maskedH5) (n k : (Nat → Bits) → Nat) (size : b.size = 1024) (pairs : ∀ iv, n iv ≤ 35)
    (layers : ∀ iv, 2 * n iv + k iv ≤ forestDepth s) :
    let P : Presigner (faest s T sk) := ⟨shakeHash _, pk, b, fun iv => plan s (n iv) (k iv), maskedH5, fun N => checkWhen full [] (cut N)⟩
    Works P.listing (presignProgram _ P.H pk b) (1.002 * early s / 2 ^ 54) ∧
    ∀ before after, P.listing.Branch (before ++ .check :: after) → (single (unchecked before)).blocks ≤ 2 ^ 20 := by
  intro P
  have shake : IsShake P.H := by dsimp only [P]; exact isShake_shakeHash _
  have depth (iv) : ((P.plan iv).map Stretch.depth).sum = forestDepth s := by
    have := layers iv
    simp [P, plan, Stretch.depth, List.count_replicate]; omega
  have cost (w iv) : planCost w (P.plan iv) 0 ≤ maskedCost w (.replicate (n iv) true ++ .replicate (forestDepth s - 2 * n iv) false) 0 := by
    have := layers iv
    refine Nat.le_trans (Paced.partly_le ..) (Nat.le_of_eq ?_)
    rw [List.append_assoc, List.replicate_append_replicate, show k iv + _ = _ from ?_]; omega
  refine ⟨works (presignListingValid s T sk hl P shake depth (sound hc)) (presignRarelyStops s T sk hl P shake depth (1024 * early s) 0
    (fun iv => fewEarly hf hc (Nat.lt_of_le_of_lt (Paced.circuit_le hl P iv 0 0) ?_))
    fun _ => fewEarly hf hc (Nat.lt_of_le_of_lt (Few.timesKeys 1 0) ?_)) ?_, fun before after k => ?_⟩
  · have ⟨a, c⟩ := sizes hl _ (pairs iv)
    rw [show P.batch.size = 1024 from size]
    exact Paced.batch_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (cost _ iv) _) _) a) (Nat.le_trans (cost _ iv) c)
  · rw [show P.batch.size = 1024 from size]; decide
  · rw [show P.batch.size = 1024 from size]
    generalize P.batch.early = e
    clear_value P
    cases s <;> cases e <;> decide +kernel
  · exact Spend.Admitted.at before [] after (Paced.Admits.presign hf hc.small P rfl _ k)

/-- Up to 128 candidates. -/
theorem keyGen : Works (keyGenListing s T sk (fun N => checkWhen full [] (cut N)) (.replicate 10 .direct) 127)
    (keyGenProgram (faest s T sk) 127) (131 / 2 ^ 64) :=
  works (keyGenListingValid s T sk _ _ 127 hl (sound hc) rfl) (keyGenRarelyStops s T sk _ _ 127 hl rfl
    (fun _ h => fewEarly hf hc (Nat.lt_of_le_of_lt (Paced.bits_le h) (by decide)))
    fun _ _ _ => fewEarly hf hc (Nat.lt_of_le_of_lt (Few.owfDirect hl _ 0) (by decide))) (by decide +kernel)

#print axioms presign
#print axioms keyGen

end Faest.Rep3.Implemented
