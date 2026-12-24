import ExactSeeds.Prep.Proof.GatesWorld
/-! # From gates to a straight-line program -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Batch Lines
open Common hiding shown
open scoped BigOperators

section Normal
variable {W : World} [Fintype W.A] {S : Finset (Gate W)} {τ : ℕ}
/-- The round and the signal of an input or a gate. -/
def level (S : Finset (Gate W)) : W.A ⊕ S → ℕ := Sum.elim W.enters (·.1.round)
def signal (S : Finset (Gate W)) : W.A ⊕ S → W.Ω → Bit := Sum.elim W.input (·.1.val)
omit [Fintype W.A] in
theorem World.Public.factors {c : W.Ω → Bit} (h : W.Public τ c) : ∃ k : W.V → Bit, ∀ ω, c ω = k (W.view τ ω) :=
  ⟨fun y => if e : ∃ ω, W.view τ ω = y then c e.choose else 0, fun ω => by
    have e : ∃ ω', W.view τ ω' = W.view τ ω := ⟨ω, rfl⟩
    simp only [dif_pos e]
    exact (h τ le_rfl _ _ e.choose_spec).symm⟩
/-- A known signal is a sum with coefficients that read the view. -/
theorem Known.normal {g} (h : Known S τ g) : ∃ (c : W.V → W.A ⊕ S → Bit) (k : W.V → Bit), ∀ ω,
    g ω = ∑ y with level S y ≤ τ, c (W.view τ ω) y * signal S y ω + k (W.view τ ω) := by
  have one (y : W.A ⊕ S) (hy : level S y ≤ τ) : ∃ (c : W.V → W.A ⊕ S → Bit) (k : W.V → Bit), ∀ ω,
      signal S y ω = ∑ y with level S y ≤ τ, c (W.view τ ω) y * signal S y ω + k (W.view τ ω) :=
    ⟨fun _ z => if z = y then 1 else 0, 0, fun ω => by simp [hy]⟩
  induction h with
  | input a h => exact one (.inl a) h
  | gate p hp h => exact one (.inr ⟨p, hp⟩) h
  | pub h =>
    obtain ⟨k, hk⟩ := h.factors
    exact ⟨0, k, fun ω => by simp [hk ω]⟩
  | add _ _ ha hb =>
    obtain ⟨c, k, e⟩ := ha
    obtain ⟨c', k', e'⟩ := hb
    refine ⟨c + c', k + k', fun ω => ?_⟩
    simp only [e ω, e' ω, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  | smul h _ ha =>
    obtain ⟨c, k, e⟩ := ha
    obtain ⟨d, hd⟩ := h.factors
    refine ⟨fun y z => d y * c y z, d * k, fun ω => ?_⟩
    simp only [e ω, hd ω, Pi.mul_apply, mul_add, mul_sum, mul_assoc]
end Normal

variable {N : ℕ} {D : Design N} (U : Finset (Gate (world D)))
/-- The value of a sum after round `τ`, on the signals of inputs and gates. -/
def value (τ : ℕ) (x : BatchReq N → Lin (In D.n D.ι ⊕ U)) (ω : Case D) : Bit :=
  let o := D.before ω.s.r ω.x.opened (τ + 1)
  ∑ y with level U y ≤ τ, (x ω.s.r).coef o y * signal U y ω + (x ω.s.r).const o
instance {α : Type} : Nonempty (Lin α) := ⟨⟨0, 0⟩⟩
/-- A sum that gives the signal. -/
def sumFor (τ : ℕ) (g : Case D → Bit) : BatchReq N → Lin (In D.n D.ι ⊕ U) := epsilon fun x => ∀ ω, g ω = value U τ x ω
variable {U}
theorem value_sumFor {τ g} (h : Known U τ g) (ω : Case D) : value U τ (sumFor U τ g) ω = g ω := by
  obtain ⟨c, k, e⟩ := h.normal
  exact (epsilon_spec (p := fun x => ∀ ω, g ω = value U τ x ω) ⟨fun r => ⟨fun o => c (r, o), fun o => k (r, o)⟩, e⟩ ω).symm
variable (l : U → List ((Case D → Bit) × (Case D → Bit)))
/-- The design whose nodes are the gates, with the products `l`. -/
@[reducible] def gated : Design N :=
  { D with
    Node := U, nodes := inferInstance, round := fun p => p.1.round
    prods := fun r p => (l p).map fun t => (sumFor U (p.1.round - 1) t.1 r, sumFor U (p.1.round - 1) t.2 r)
    lin := fun _ _ => ⟨0, 0⟩
    opens := fun r y => sumFor U (D.times.opens y - 1) (fun ω => D.opened ω.x.opened y) r
    gives := fun r y => sumFor U D.times.depth
      (fun ω => D.value ((computed ω.x).cut D.batch ω.s.r (ω.x.opened.Gives D.batch 0 ω.s.r)) .bit y) r }
theorem gated_before (r o ρ) : (gated l).before r o ρ = D.before r o ρ := rfl
variable (ω : Case D) {v : In D.n D.ι → Bit} (hv : ∀ a, Proof.Table.Entered D ω.s.r a → ω.v a = v a)
include hv in
theorem eval_eq {τ : ℕ} {w : In D.n D.ι ⊕ U → Bit} (h₁ : ∀ a, w (.inl a) = v a) (h₂ : ∀ p : U, p.1.round ≤ τ → w (.inr p) = p.1.val ω)
    (x : BatchReq N → Lin (In D.n D.ι ⊕ U)) : (gated l).eval ω.s.r ω.x.opened (τ + 1) w (x ω.s.r) = value U τ x ω := by
  unfold Design.eval value
  dsimp only
  rw [gated_before, sum_filter, sum_filter]
  refine congrArg (· + _) (sum_congr rfl fun y _ => ?_)
  rcases y with a | p
  · by_cases e : Proof.Table.Entered D ω.s.r a
    · have : (gated l).since ω.s.r (.inl a) = some (D.times.enter a.1.1.family) := if_pos e
      rw [this, h₁, ← hv a e]
      exact if_congr (by simp [level]) rfl rfl
    · have : (gated l).since ω.s.r (.inl a) = none := if_neg e
      have z : signal U (.inl a) ω = 0 := ω.clean a e
      simp [this, z]
  · have : (gated l).since ω.s.r (.inr p) = some p.1.round := rfl
    rw [this]
    by_cases e : p.1.round ≤ τ
    · rw [if_pos ⟨_, rfl, Nat.lt_succ_of_le e⟩, h₂ p e]
      exact (if_pos e).symm
    · rw [if_neg (by simpa [Nat.lt_succ_iff] using e)]
      exact (if_neg e).symm
theorem through_input (r o ρ) (a : In D.n D.ι) : (gated l).through r o v ρ (.inl a) = v a := by cases ρ <;> rfl
variable (good : ∀ p : U, ∃ τ, p.1.round = τ + 1 ∧ (∀ t ∈ l p, Known U τ t.1 ∧ Known U τ t.2) ∧
  ∀ ω, p.1.val ω = ((l p).map fun t => t.1 ω * t.2 ω).sum)
include hv good in
/-- From its round on, a node holds the signal of its gate. -/
theorem through_gate (ρ : ℕ) (p : U) (h : p.1.round ≤ ρ) : (gated l).through ω.s.r ω.x.opened v ρ (.inr p) = p.1.val ω := by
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
    have lin : (gated l).eval ω.s.r ω.x.opened (τ + 1) ((gated l).through ω.s.r ω.x.opened v τ) ⟨0, 0⟩ = 0 := by
      simp [Design.eval]
    change (((l p).map _).map _).sum + (gated l).eval _ _ _ _ ⟨0, 0⟩ = _
    rw [lin, add_zero, val, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp, e', Nat.add_sub_cancel]
    rw [eval_eq l ω hv (through_input l _ _ _) ih, eval_eq l ω hv (through_input l _ _ _) ih, value_sumFor (known t ht).1,
      value_sumFor (known t ht).2]
omit ω in
theorem opened_eq {s : Start D.batch} {ξ : Residues} {T T' : Entries D.batch}
    (h : Proof.Table.Late (⟨s, ξ, T⟩ : Run D.batch) ⟨s, ξ, T'⟩) :
    (⟨s, ξ, T'⟩ : Run D.batch).opened = (⟨s, ξ, T⟩ : Run D.batch).opened := by
  have diff : (⟨s, ξ, T'⟩ : Run D.batch).diff = (⟨s, ξ, T⟩ : Run D.batch).diff := by
    unfold Run.diff Run.wires Run.whole Run.part Run.wire
    rw [h.top]
  have theta := h.theta
  unfold Run.opened at theta ⊢
  rw [Opened.mk.injEq]
  exact ⟨h.top, diff, h.shown, theta, rfl⟩
theorem gated_opened (o y) : (gated l).opened o y = D.opened o y := by cases y <;> rfl
theorem gated_entries (v) : (gated l).entries v = D.entries v := rfl
theorem gated_value (z y) : (gated l).value z .bit y = D.value z .bit y := by cases y <;> rfl
include good in
theorem gated_computes (pos : ∀ y : Opening D.n, 1 ≤ D.times.opens y) (opens : ∀ y, Opens U y) (gives : ∀ y, Gives U y) :
    (gated l).Computes := fun (s : Start D.batch) ξ v zero fits => by
  let ω : Case D := ⟨s, ξ, fun a => if Proof.Table.Entered D s.r a then v a else 0, zero, fun c => by
    have := fits c
    cases c <;> exact this, fun _ h => if_neg h⟩
  have hv (a) (e : Proof.Table.Entered D ω.s.r a) : ω.v a = v a := if_pos e
  have L : Proof.Table.Late (⟨s, ξ, D.entries v⟩ : Run D.batch) ω.x := Proof.Table.late rfl hv
  have o : ω.x.opened = (⟨s, ξ, D.entries v⟩ : Run D.batch).opened := opened_eq L
  simp only [gated_opened, gated_entries, gated_value]
  refine ⟨fun y => ?_, fun y => ?_⟩
  · have := (eval_eq l ω hv (through_input l _ _ _) (through_gate l ω hv good _) _).trans (value_sumFor (opens y) ω)
    rw [Nat.sub_add_cancel (pos y), o] at this
    exact this
  · have := ((eval_eq l ω hv (through_input l _ _ _) (through_gate l ω hv good _) _).trans (value_sumFor (gives y) ω)).trans
      (L.value y)
    rw [o] at this
    exact this

omit ω in
/-- Gates that give all openings and outputs are the nodes of a program that computes the forms. -/
theorem extract (ok : D.times.Ok) (late : D.times.tied + 4 ≤ D.times.depth) {c : ℕ × ℕ}
    (h : Builds (W := world D) ∅ c fun T => (∀ y, Opens T y) ∧ ∀ y, Gives T y) : D.Built D.times c := by
  obtain ⟨T, -, size, closed, out⟩ := h
  obtain ⟨opens, gives⟩ := out T Subset.rfl
  let U := T.filter (·.round ≤ D.times.depth)
  have cut {τ g} (k : Known T τ g) (le : τ ≤ D.times.depth) : Known U τ g :=
    k.lift (fun p hp h => mem_filter.2 ⟨hp, h.trans le⟩) le_rfl
  have good (p : U) : Good U p.1 := (closed (fun _ h => absurd h (notMem_empty _)) p.1 (mem_filter.1 p.2).1).lift
    fun q hq h => mem_filter.2 ⟨hq, h.le.trans (mem_filter.1 p.2).2⟩
  choose τ round l short known val using good
  have times (y : Opening D.n) : 1 ≤ D.times.opens y ∧ D.times.opens y ≤ D.times.depth := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ok
    have a := h1 .round
    cases y <;> simp only [Times.opens] <;> omega
  have small : cost U ≤ c := ((cost_mono (filter_subset ..)).trans size).trans_eq (zero_add c)
  refine ⟨U, inferInstance, _, _, _, _, _, ok, late, fun p => ⟨(round p).ge.trans' (Nat.le_add_left ..), (mem_filter.1 p.2).2⟩,
    gated_computes l (fun p => ⟨τ p, round p, known p, val p⟩) (fun y => (times y).1)
      (fun y => cut (opens y) ((Nat.sub_le ..).trans (times y).2)) (fun y => cut (gives y) le_rfl), ?_, fun r => ?_⟩
  · refine le_trans ?_ small.1
    simp [cost, Prod.fst_sum]
  · refine le_trans ?_ small.2
    rw [cost, Prod.snd_sum, ← sum_coe_sort U]
    exact sum_le_sum fun p _ => (List.length_map _).trans_le (short p)
end ExactSeeds.Prep.Gates
