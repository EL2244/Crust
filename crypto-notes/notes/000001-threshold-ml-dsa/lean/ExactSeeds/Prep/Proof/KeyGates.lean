import ExactSeeds.Prep.Statement.KeySized
import ExactSeeds.Prep.Proof.GatesExtract
import ExactSeeds.Prep.Proof.KeyExists
import ExactSeeds.Prep.Proof.KeyComputedDecode
/-! # From gates to a straight-line program of key generation -/
noncomputable section
namespace ExactSeeds.Prep.Key.Gated
open Classical Finset KeyBatch Lines Gates
open Common hiding shown
open Table (Entered)
open scoped BigOperators

variable (D : Design)
/-- A run whose bits out of use are 0. -/
structure Case where
  ξ : Residues D.c D.g
  v : In D.n D.ι → Bit
  clean : ∀ a, ¬ Entered D a → v a = 0
variable {D} in
def Case.x (ω : Case D) : Run D.c D.g := ⟨D.expandA, ω.ξ, D.entries ω.v⟩
/-- After a round, the openings of this round and earlier ones are public. -/
@[reducible] def world : Gates.World where
  Ω := Case D
  V := Early D.c D.g
  A := In D.n D.ι
  view τ ω := D.before ω.x.opened (τ + 1)
  input a ω := ω.v a
  enters a := D.times.enter a.1.1
variable {D}
theorem public_kept (i : Fin (D.g * 5)) : (world D).Public D.times.high fun ω => ω.x.early.top i ≠ none := fun _ ht ω ω' h =>
  propext ((Values.seen_kept ω.x (Nat.lt_succ_of_le ht) i).symm.trans
    ((iff_of_eq (congrArg (fun o : Early D.c D.g => o.top i ≠ none) h)).trans (Values.seen_kept ω'.x (Nat.lt_succ_of_le ht) i)))
/-- The gates give the bits that open, one round before they open. -/
def Opens (T : Finset (Gates.Gate (world D))) (y : Opening D.g) : Prop :=
  Known T (D.times.opens y - 1) fun ω => D.read ω.x.opened (.opens y)

variable (U : Finset (Gates.Gate (world D)))
/-- The value of a sum after round `τ`, on the signals of inputs and gates. -/
def value (τ : ℕ) (x : Lin D.c D.g (In D.n D.ι ⊕ U)) (ω : Case D) : Bit :=
  let o := D.before ω.x.opened (τ + 1)
  ∑ y with level U y ≤ τ, x.coef o y * signal U y ω + x.const o
instance {c g : ℕ} {α : Type} : Nonempty (Lin c g α) := ⟨⟨0, 0⟩⟩
/-- A sum that gives the signal. -/
def sumFor (τ : ℕ) (g : Case D → Bit) : Lin D.c D.g (In D.n D.ι ⊕ U) := epsilon fun x => ∀ ω, g ω = value U τ x ω
variable {U}
theorem value_sumFor {τ g} (h : Known U τ g) (ω : Case D) : value U τ (sumFor U τ g) ω = g ω := by
  obtain ⟨c, k, e⟩ := h.normal
  exact (epsilon_spec (p := fun x => ∀ ω, g ω = value U τ x ω) ⟨⟨c, k⟩, e⟩ ω).symm
variable (l : U → List ((Case D → Bit) × (Case D → Bit)))
/-- The design whose nodes are the gates, with the products `l`. -/
@[reducible] def gated : Design :=
  { D with
    Node := U, nodes := inferInstance, round := fun p => p.1.round
    prods := fun p => (l p).map fun t => (sumFor U (p.1.round - 1) t.1, sumFor U (p.1.round - 1) t.2)
    lin := fun _ => ⟨0, 0⟩
    opens := fun y => sumFor U (D.times.opens y - 1) fun ω => D.read ω.x.opened (.opens y) }
theorem gated_before (o ρ) : (gated l).before o ρ = D.before o ρ := rfl
variable (ω : Case D) {v : In D.n D.ι → Bit} (hv : ∀ a, Entered D a → ω.v a = v a)
include hv in
theorem eval_eq {τ : ℕ} {w : In D.n D.ι ⊕ U → Bit} (h₁ : ∀ a, w (.inl a) = v a) (h₂ : ∀ p : U, p.1.round ≤ τ → w (.inr p) = p.1.val ω)
    (x : Lin D.c D.g (In D.n D.ι ⊕ U)) : (gated l).eval ω.x.opened (τ + 1) w x = value U τ x ω := by
  unfold Design.eval value
  dsimp only
  rw [gated_before, sum_filter, sum_filter]
  refine congrArg (· + _) (sum_congr rfl fun y _ => ?_)
  rcases y with a | p
  · by_cases e : Entered D a
    · have : (gated l).since (.inl a) = some (D.times.enter a.1.1) := if_pos e
      rw [this, h₁, ← hv a e]
      exact if_congr (by simp [level]) rfl rfl
    · have : (gated l).since (.inl a) = none := if_neg e
      have z : signal U (.inl a) ω = 0 := ω.clean a e
      simp [this, z]
  · have : (gated l).since (.inr p) = some p.1.round := rfl
    rw [this]
    by_cases e : p.1.round ≤ τ
    · rw [if_pos ⟨_, rfl, Nat.lt_succ_of_le e⟩, h₂ p e]
      exact (if_pos e).symm
    · rw [if_neg (by simpa [Nat.lt_succ_iff] using e)]
      exact (if_neg e).symm
theorem through_input (o ρ) (a : In D.n D.ι) : (gated l).through o v ρ (.inl a) = v a := by cases ρ <;> rfl
variable (good : ∀ p : U, ∃ τ, p.1.round = τ + 1 ∧ (∀ t ∈ l p, Known U τ t.1 ∧ Known U τ t.2) ∧
  ∀ ω, p.1.val ω = ((l p).map fun t => t.1 ω * t.2 ω).sum)
include hv good in
/-- From its round on, a node holds the signal of its gate. -/
theorem through_gate (ρ : ℕ) (p : U) (h : p.1.round ≤ ρ) : (gated l).through ω.x.opened v ρ (.inr p) = p.1.val ω := by
  induction ρ generalizing p with
  | zero =>
    obtain ⟨τ, e, -⟩ := good p
    omega
  | succ ρ ih =>
    rw [Design.through, Sum.elim_inr]
    split_ifs with e
    swap
    · exact ih p (by change ¬ p.1.round = _ at e; omega)
    obtain ⟨τ, e', known, val⟩ := good p
    obtain rfl : τ = ρ := Nat.succ_injective (e'.symm.trans e)
    have lin : (gated l).eval ω.x.opened (τ + 1) ((gated l).through ω.x.opened v τ) ⟨0, 0⟩ = 0 := by
      simp [Design.eval]
    change (((l p).map _).map _).sum + (gated l).eval _ _ _ ⟨0, 0⟩ = _
    rw [lin, add_zero, val, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp, e', Nat.add_sub_cancel]
    rw [eval_eq l ω hv (through_input l _ _) ih, eval_eq l ω hv (through_input l _ _) ih, value_sumFor (known t ht).1,
      value_sumFor (known t ht).2]
include good in
theorem gated_computes (pos : ∀ y : Opening D.g, 1 ≤ D.times.opens y) (opens : ∀ y, Opens U y) :
    (gated l).Computes := fun ξ v y => by
  let ω : Case D := ⟨ξ, Table.kept v, fun _ h => if_neg h⟩
  have hv (a) (e : Entered D a) : ω.v a = v a := if_pos e
  have o : ω.x = ⟨D.expandA, ξ, D.entries v⟩ := congrArg (Run.mk _ _) (Table.entries_congr hv)
  have := (eval_eq l ω hv (through_input l _ _) (through_gate l ω hv good _) _).trans (value_sumFor (opens y) ω)
  rw [Nat.sub_add_cancel (pos y), o] at this
  obtain ⟨i, k | k⟩ := y <;> exact this

omit ω in
/-- Gates that give all openings are the nodes of a program that computes the folds. -/
theorem extract (ok : D.times.Ok) (late : D.times.tied + 4 ≤ D.times.depth) {m : ℕ}
    (h : Builds (W := world D) ∅ (m, m) fun T => ∀ y, Opens T y) : D.Built D.times m := by
  obtain ⟨T, -, size, closed, out⟩ := h
  let U := T.filter (·.round ≤ D.times.depth)
  have good (p : U) : Good U p.1 := (closed (fun _ h => absurd h (notMem_empty _)) p.1 (mem_filter.1 p.2).1).lift
    fun q hq h => mem_filter.2 ⟨hq, h.le.trans (mem_filter.1 p.2).2⟩
  choose τ round l short known val using good
  have times (y : Opening D.g) : 1 ≤ D.times.opens y ∧ D.times.opens y ≤ D.times.depth := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ok
    have a := h1 .wide
    obtain ⟨i, k | k⟩ := y <;> simp only [Times.opens, Sum.elim_inl, Sum.elim_inr] <;> omega
  have small : cost U ≤ (m, m) := ((cost_mono (filter_subset ..)).trans size).trans_eq (zero_add _)
  refine ⟨U, inferInstance, _, _, _, _, ok, late, fun p => ⟨(round p).ge.trans' (Nat.le_add_left ..), (mem_filter.1 p.2).2⟩,
    gated_computes l (fun p => ⟨τ p, round p, known p, val p⟩) (fun y => (times y).1) fun y => (out T Subset.rfl y).lift
      (fun p hp h => mem_filter.2 ⟨hp, h.trans ((Nat.sub_le ..).trans (times y).2)⟩) le_rfl, ?_, ?_⟩
  · refine le_trans ?_ small.1
    simp [cost, Prod.fst_sum]
  · refine le_trans ?_ small.2
    rw [cost, Prod.snd_sum, ← sum_coe_sort U]
    exact sum_le_sum fun p _ => (List.length_map _).trans_le (short p)
end ExactSeeds.Prep.Key.Gated
