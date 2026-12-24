import ExactSeeds.Robust.Witness.PointsAdmitsBase
import ExactSeeds.Robust.Witness.EngineRows
/-! # Control: the signature on the summary

The veil of a prover comes from the sets that hold the prover. If `f` holders are corrupt, none of these sets is hidden for an honest prover.
So an answer on a forged summary of an honest prover shows the point of its holder, and this point and those of the corrupt holders give the value
of a wire. The parties answer only on a summary that the honest prover has signed. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open RobustTools (Affine Lies veil holding only)
open Shares (Rg Seat Place Product Wire)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}

section Values
variable (full : G.corrupt = G.plus.1) (d : Dealt G) (hid known : G.Streams) {j l : G.H} (st sm : G.Dg) (c : Rg) (w : Wire c) (n : G.Sl)
/-- What the coordinator computes from the answer `z` of `l`, the known streams and the named points of the corrupt holders. -/
def unveiled (named : G.H → G.Wires) (known : G.Streams) (j l : G.H) (sm : G.Dg) (c : Rg) (w : Wire c) (n : G.Sl) (z : G.K c) : G.K c :=
  ∑ i ∈ insert l G.corrupt, (G.ptsK c).weight ((G.slotsK c).a n) (insert l G.corrupt) i *
    if i = l then z - veilPoint known j sm l c else G.emb c (named i c w n)
include full
/-- **Control.** Let `f` holders be corrupt. One answer of an honest holder on a summary of an honest prover, whose form reads a wire, gives the
value of this wire beside known streams and named points, whatever the hidden streams are. -/
theorem unsigned_shows (hj : j ∉ G.corrupt) (hl : l ∉ G.corrupt) :
    unveiled d.named known j l sm c w n (answerOf d (hid.mix known) (onStore j st c (reads c w n)) sm l c) = G.emb c (G.up c (d.val c w)) := by
  rw [← (shares_reads d (hid.mix known) c w n).interpolate (P := insert l G.corrupt) (Set.subset_univ _)
    (by rw [card_insert_of_notMem hl, full, G.plus.2]; omega)]
  refine sum_congr rfl fun i hi => congrArg _ ?_
  split_ifs with e
  · rw [answerOf, veil_full full, show (onStore j st c (reads c w n)).j = j from rfl, if_neg hj, zero_mul, add_zero, add_sub_cancel_right,
      formPoint, onStore_at, e]
  · rw [reads, show (d.own _ i).wire = d.named i from wires_mem _ _ (full ▸ (mem_insert.1 hi).resolve_left e)]
end Values

/-- The streams that hold the pieces `p` in the veil of `j` under `sm`, and zeros elsewhere. -/
def veilOnly (j : G.H) (sm : G.Dg) (p : (c : Rg) → Sets G.H Γ.f → G.K c) : G.Streams := ⟨0, 0, 0, 0, 0, Pi.single j (Pi.single sm p)⟩
/-- **Contrast.** Let the prover and the corrupt holders number at most `f` together, as they do if the prover is corrupt. Then the answer of one
honest holder other than the prover is uniform over the hidden streams, on any summary and whatever the values are. -/
theorem veiled_uniform (V : Γ.Valid) (d : Dealt G) (known : G.Streams) (y : G.Summary) (sm : G.Dg) {l : G.H} (hl : l ∉ insert y.j G.corrupt)
    (few : #(insert y.j G.corrupt) ≤ Γ.f) :
    (unif G.Streams).map (fun hid => answerOf d (hid.mix known) y sm l) = unif ((c : Rg) → G.K c) := by
  have all := RobustTools.Proof.allHide G.H Γ.f G.corrupt ((card_le_card (subset_insert ..)).trans few)
    (by have := V.holders; rw [Fintype.card_fin]; omega)
  have one (c : Rg) (δ : G.K c) := RobustTools.Proof.Veil.move (π := G.ptsK c) (E := ∅) (j := y.j) ((G.slotsK c).slot 0) all
    (by simpa using hl) (by convert few using 2; ext; simp) δ
  choose p hp using one
  refine unif_of_shift _ (fun δ => shift (veilOnly y.j sm fun c => p c (δ c))) fun δ hid => funext fun c => ?_
  have e (t : G.Streams) : shift (veilOnly y.j sm fun c => p c (δ c)) t = { t with veil := t.veil + (veilOnly y.j sm fun c => p c (δ c)).veil } := by
    simp [shift, veilOnly]
  rw [e, Pi.add_apply, answerOf, answerOf, add_assoc, ← (hp c (δ c)).1, veilPoint, veilPoint, ← RobustTools.Proof.Veil.veil_add]
  refine congrArg₂ (· + ·) rfl (congrArg (veil _ _ _ · l) (funext fun U => ?_))
  simp only [Streams.mix, veilOnly, Pi.add_apply, Pi.single_eq_same, only, holding, mem_filter, mem_univ, true_and]
  split_ifs
  exacts [rfl, (add_zero _).symm]
/-- **Contrast.** The parties refuse an answer on a summary of an honest prover that has signed no digest. -/
theorem unsigned_refused {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle hash pk)
    (side : G.Side ρ Q R τ) (m : G.Mem ρ) (x : τ) (l : G.H) (y : G.Summary) (hj : y.j ∉ G.corrupt) (none : ∀ sm, ¬ m.signed y.j sm) :
    Leaves (· = (.refused, m, x)) (front up oracle hash pk side (.inr (.answer l y)) (m, x)) := by
  simp only [front]
  split_ifs
  · simp only [if_neg (not_or.2 ⟨hj, none _⟩)]
    exact leaves_bind (leaves_all (fun _ => trivial) _) fun _ _ => rfl
  · rfl

/-! ## The whole game -/

section Game
variable (W : World) (cap : ℕ) (a : Rho × Mat) (s : Pair) (j l : G.H) (st : G.Dg) (i : Fin (5 * 256))
variable (ρ) in
/-- The program names zeros for all known streams and points, asks `l` on a summary of `j` that reads coefficient `i` of `s₁`, and divides the
answer by a public factor. -/
def forges : G.Caller ρ W (Option (G.K .long)) :=
  asks W (.fix quiet 0) >>= fun _ => asks W (.answer l (onStore j st .long (reads .long (.key₁ i) 0))) >>= fun o =>
  pure ((valueOf .long o).map (· / rise .long 0 l))
theorem forges_counts : Counts.Bound (G := G) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ (forges ρ W j l st i) := by
  constructor <;> simp [forges, asks, call, bind, Prog.bind, pure, Prog.Calls]
variable {j l}
/-- **Control.** Let `f` holders be corrupt, and let holders answer with no test on the signature. A program of two asks gets a coefficient of the
key `s₁` from one answer for an honest prover, while no message is signed. -/
theorem forges_shows (full : G.corrupt = G.plus.1) (hj : j ∉ G.corrupt) (hl : l ∉ G.corrupt) :
    Leaves (fun r => r.1 = some (G.embQ (s.1 i)) ∧ r.2.1 = [])
      (onLoose Mem.Admits (fun _ _ _ => True) W cap a s (forges ρ W j l st i)) := by
  refine onLoose_leaves (P := (· = some (G.embQ (s.1 i)))) W cap a s fun hid => ?_
  refine .plain (loose_fix W cap a s hid _) ?_
  refine .step (loose_answer W cap a s hid _ (by simp [zeroed]) hl (admits_onStore _ _ (reads_mem (by simp [Mem.Out, Shares.Wire.batch]) _))
    (fun _ => trivial) _) ?_
  rintro ⟨_, T⟩ ⟨sm, -, -, rfl⟩
  refine ⟨congrArg some ?_, rfl⟩
  rw [div_eq_iff (rise_ne _ _ (full ▸ hl)), answerOf, veil_full full, show (onStore j st .long (reads .long (.key₁ i) 0)).j = j from rfl,
    if_neg hj, zero_mul, add_zero, show (zeroed ρ : G.Mem ρ).streams = quiet from rfl, veil_quiet, add_zero, formPoint, onStore_at,
    reads_rise _ _ fun _ _ => by rw [zeroed_named]; rfl]
  rfl
/-- **Contrast.** In the game of the statement the same program gets no answer. -/
theorem forges_refused (hj : j ∉ G.corrupt) : Leaves (fun r => r.1 = none ∧ r.2.1 = []) (G.onPoints ρ W cap a s (forges ρ W j l st i)) := by
  rw [← onLoose_standard]
  refine onLoose_leaves (P := (· = none)) W cap a s fun hid => ?_
  refine .plain (loose_fix W cap a s hid _) ?_
  refine .step (leaves_served (loose_refuses W cap a s hid _ (.inr fun _ => not_or.2 ⟨hj, id⟩)) _ _) ?_
  rintro ⟨_, T⟩ rfl
  exact ⟨rfl, rfl⟩
end Game
/-- Among four holders with holder 0 corrupt, an engine at the sizes of the design meets all premises. -/
theorem four_full (cap span : ℕ) : ∃ G : Engine (holders 1), G.Fits ∧ G.Sized ∧ G.corrupt = {0} ∧ G.corrupt = G.plus.1 ∧
    ∀ (ρ : Rule) A t (m : G.Mem ρ) j l,
      (∀ c, (m.claim A t j l c).all.length ≤ cap ∧ (m.claim A t j l c).products.length ≤ span) → Capped (m.claim A t j l) := by
  let X : Recipe (holders 1) := { m := 4, deg := by decide, fit := by decide, most := 1, deep := 5, cap, span, blocks, levels }
  have good : X.Good := fun mode c hc => by
    dsimp only [X]
    cases c
    · rw [Shares.Witness.products_two]; cases mode <;> decide
    · rw [Shares.Witness.products_short]; cases mode <;> decide
    · exact absurd rfl hc
  obtain ⟨U, fits⟩ := X.fits {0} (holders_valid (by decide)) good (by simp)
  exact ⟨_, fits, X.sized _ _ (by simp [X]), rfl, eq_of_subset_of_card_le fits.corrupt (U.2.trans_le (card_singleton _).ge),
    fun _ => X.capped _ _⟩
/-- **The premises can be met.** Among four holders with holder 0 corrupt there is an engine at the sizes of the design that meets all premises. On
it the program with prover 1 and holder 2 asks for one answer. It gets the coefficient if the signature is not tested, and nothing in the game of the
statement. -/
theorem forges_met : ∃ G : Engine (holders 1), G.Fits ∧ G.Sized ∧ ∀ (ρ : Rule) (W : World) cap a s st i,
    Counts.Bound (G := G) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ (forges ρ W 1 2 st i) ∧
    Leaves (fun r => r.1 = some (G.embQ (s.1 i)) ∧ r.2.1 = []) (onLoose Mem.Admits (fun _ _ _ => True) W cap a s (forges ρ W 1 2 st i)) ∧
    Leaves (fun r => r.1 = none ∧ r.2.1 = []) (G.onPoints ρ W cap a s (forges ρ W 1 2 st i)) := by
  obtain ⟨G, fits, z, c, full, -⟩ := four_full 0 0
  exact ⟨G, fits, z, fun _ W cap a s st i => ⟨forges_counts .., forges_shows W cap a s st i full (by simp [c]) (by simp [c]),
    forges_refused W cap a s st i (by simp [c])⟩⟩
end ExactSeeds.Robust.Witness.Controls
