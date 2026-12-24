import ExactSeeds.SlotBatch.Proof.Prep.GatesWorld
import ExactSeeds.Prep.Proof.GatesExtract
/-! # From the gates of all slots to one straight-line program -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Gates
open Classical Finset Batch Lines
open Common hiding shown
open ExactSeeds.Prep.Gates (cost cost_mono)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {group : Stock → ℕ → D.base.σ}
/-- A set of gates for each slot. -/
abbrev Family (group : Stock → ℕ → D.base.σ) := (s : D.base.σ) → Finset (Gate (world ⟨group, s⟩))
variable (U : Family group)
/-- The gates of all slots. -/
abbrev Nodes := (s : D.base.σ) × U s
/-- The round, the signal and the slot of an input or a gate. -/
def level : In D.n D.ι ⊕ Nodes U → ℕ := Sum.elim (fun a => D.times.enter a.1.1.family) (·.2.1.round)
def signal : In D.n D.ι ⊕ Nodes U → Case D → Bit := Sum.elim (fun a ω => ω.v a) (·.2.1.val)
def home : In D.n D.ι ⊕ Nodes U → D.base.σ := Sum.elim (fun a => group a.1.1 a.1.2.1) (·.1)
/-- A sum for each request. -/
abbrev Sums := BatchReq N → Lin (In D.n D.ι ⊕ Nodes U)
variable {U}
/-- The value of a sum after round `τ`, on the signals of inputs and gates. -/
def value (τ : ℕ) (x : Sums U) (ω : Case D) : Bit :=
  let o := D.before ω.s.r ω.x.opened (τ + 1)
  ∑ y with level U y ≤ τ, (x ω.s.r).coef o y * signal U y ω + (x ω.s.r).const o
/-- The sum gives the signal after round `τ`, and it reads slot `s` only. -/
structure Serves (s : D.base.σ) (τ : ℕ) (g : Case D → Bit) (x : Sums U) : Prop where
  value : ∀ ω, value τ x ω = g ω
  only : ∀ r o a, (x r).coef o a ≠ 0 → home U a = s
variable {s : D.base.σ} {τ : ℕ}
/-- One input or gate times a public bit. -/
theorem serves_one (y : In D.n D.ι ⊕ Nodes U) (hy : level U y ≤ τ) (hs : home U y = s) {c : Case D → Bit}
    (hc : (world ⟨group, s⟩).Public τ c) : ∃ x : Sums U, Serves s τ (fun ω => c ω * signal U y ω) x ∧
      ∀ r o a, (x r).coef o a ≠ 0 → a = y := by
  obtain ⟨k, hk⟩ := hc.factors
  have one (r o a) (h : (if a = y then k (r, o) else 0) ≠ 0) : a = y := by_contra fun e => h (if_neg e)
  exact ⟨fun r => ⟨fun o a => if a = y then k (r, o) else 0, 0⟩,
    ⟨fun ω => by simp [value, hy, hk ω], fun r o a h => one r o a h ▸ hs⟩, one⟩
/-- A signal that a slot knows is a sum on this slot, with coefficients that read the view. -/
theorem serves_known {g} (h : Known (U s) τ g) : ∃ x : Sums U, Serves s τ g x := by
  have one (y) (hy : level U y ≤ τ) (hs : home U y = s) : ∃ x : Sums U, Serves s τ (signal U y) x :=
    let ⟨x, h, _⟩ := serves_one y hy hs (.const 1)
    ⟨x, fun ω => (h.value ω).trans (one_mul _), h.only⟩
  induction h with
  | input a h => exact one (.inl a) h a.2
  | gate p hp h => exact one (.inr ⟨s, p, hp⟩) h rfl
  | pub h =>
    obtain ⟨k, hk⟩ := h.factors
    exact ⟨fun r => ⟨0, fun o => k (r, o)⟩, fun ω => by simp [value, hk ω], fun _ _ _ h => absurd rfl h⟩
  | add _ _ ha hb =>
    obtain ⟨x, e, o⟩ := ha
    obtain ⟨x', e', o'⟩ := hb
    refine ⟨fun r => ⟨(x r).coef + (x' r).coef, (x r).const + (x' r).const⟩, fun ω => ?_, fun r v a h => ?_⟩
    · simp only [← e ω, ← e' ω, value, Pi.add_apply, add_mul, sum_add_distrib]
      ring
    · by_cases c : (x r).coef v a = 0
      exacts [o' r v a fun c' => h (by simp [c, c']), o r v a c]
  | smul h _ ha =>
    obtain ⟨x, e, o⟩ := ha
    obtain ⟨d, hd⟩ := h.factors
    refine ⟨fun r => ⟨fun v a => d (r, v) * (x r).coef v a, fun v => d (r, v) * (x r).const v⟩, fun ω => ?_,
      fun r v a h => o r v a (right_ne_zero_of_mul h)⟩
    simp only [← e ω, hd ω, value, mul_add, mul_sum, mul_assoc]

variable (l : Nodes U → List (Sums U × Sums U)) (opens : Opening D.n → Sums U) (gives : Out D.n → Sums U)
/-- The design whose nodes are the gates. -/
@[reducible] def gated : Design N :=
  { D with
    Node := Nodes U, nodes := inferInstance, round := fun p => p.2.1.round, keeps := fun _ _ => True
    prods := fun r p => (l p).map fun t => (t.1 r, t.2 r), lin := fun _ _ => ⟨0, 0⟩
    opens := fun r y => opens y r, gives := fun r y => gives y r }
theorem gated_before (r o ρ) : (gated l opens gives).before r o ρ = D.before r o ρ := rfl
variable (ω : Case D) {v : In D.n D.ι → Bit} (hv : ∀ a, Proof.Table.Entered D ω.s.r a → ω.v a = v a)
include hv in
theorem eval_eq {τ : ℕ} {w : In D.n D.ι ⊕ Nodes U → Bit} (h₁ : ∀ a, w (.inl a) = v a)
    (h₂ : ∀ p : Nodes U, p.2.1.round ≤ τ → w (.inr p) = p.2.1.val ω) (x : Sums U) :
    (gated l opens gives).eval ω.s.r ω.x.opened (τ + 1) w (x ω.s.r) = value τ x ω := by
  unfold Design.eval value
  dsimp only
  rw [gated_before, sum_filter, sum_filter]
  refine congrArg (· + _) (sum_congr rfl fun y _ => ?_)
  rcases y with a | p
  · by_cases e : Proof.Table.Entered D ω.s.r a
    · have : (gated l opens gives).since ω.s.r (.inl a) = some (D.times.enter a.1.1.family) := if_pos e
      rw [this, h₁, ← hv a e]
      exact if_congr (by simp [level]) rfl rfl
    · have : (gated l opens gives).since ω.s.r (.inl a) = none := if_neg e
      have z : signal U (.inl a) ω = 0 := ω.clean a e
      simp [this, z]
  · have : (gated l opens gives).since ω.s.r (.inr p) = some p.2.1.round := if_pos trivial
    rw [this]
    by_cases e : p.2.1.round ≤ τ
    · rw [if_pos ⟨_, rfl, Nat.lt_succ_of_le e⟩, h₂ p e]
      exact (if_pos e).symm
    · rw [if_neg (by simpa [Nat.lt_succ_iff] using e)]
      exact (if_neg e).symm
theorem through_input (r o ρ) (a : In D.n D.ι) : (gated l opens gives).through r o v ρ (.inl a) = v a := by cases ρ <;> rfl
variable (good : ∀ p : Nodes U, ∃ τ, p.2.1.round = τ + 1 ∧
  ∀ ω, p.2.1.val ω = ((l p).map fun t => value τ t.1 ω * value τ t.2 ω).sum)
include hv good in
/-- From its round on, a node holds the signal of its gate. -/
theorem through_gate (ρ : ℕ) (p : Nodes U) (h : p.2.1.round ≤ ρ) :
    (gated l opens gives).through ω.s.r ω.x.opened v ρ (.inr p) = p.2.1.val ω := by
  induction ρ generalizing p with
  | zero =>
    obtain ⟨τ, e, -⟩ := good p
    omega
  | succ ρ ih =>
    rw [Design.through, Sum.elim_inr]
    split_ifs with e
    swap
    · exact ih p (by change ¬ p.2.1.round = _ at e; omega)
    obtain ⟨τ, e', val⟩ := good p
    obtain rfl : τ = ρ := Nat.succ_injective (e'.symm.trans e)
    have lin : (gated l opens gives).eval ω.s.r ω.x.opened (τ + 1) ((gated l opens gives).through ω.s.r ω.x.opened v τ) ⟨0, 0⟩ = 0 := by
      simp [Design.eval]
    change (((l p).map _).map _).sum + (gated l opens gives).eval _ _ _ _ ⟨0, 0⟩ = _
    rw [lin, add_zero, val, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp]
    rw [eval_eq l opens gives ω hv (through_input l opens gives _ _ _) ih, eval_eq l opens gives ω hv (through_input l opens gives _ _ _) ih]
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
theorem gated_opened (r o y) : (gated l opens gives).opened r o y = D.opened r o y := by cases y <;> rfl
theorem gated_entries (r v) : (gated l opens gives).entries r v = D.entries r v := rfl
theorem gated_value (z y) : (gated l opens gives).value z .bit y = D.value z .bit y := by cases y <;> rfl
include good in
theorem gated_computes (pos : ∀ y : Opening D.n, 1 ≤ D.times.opens y)
    (ho : ∀ y ω, value (D.times.opens y - 1) (opens y) ω = D.opened ω.s.r ω.x.opened y)
    (hg : ∀ y ω, value D.times.depth (gives y) ω = output y ω) :
    (gated l opens gives).Computes := fun (s : Start D.batch) ξ v zero fits => by
  let ω : Case D := ⟨s, ξ, fun a => if Proof.Table.Entered D s.r a then v a else 0, zero, fits, fun _ h => if_neg h⟩
  have hv (a) (e : Proof.Table.Entered D ω.s.r a) : ω.v a = v a := if_pos e
  have L : Proof.Table.Late (⟨s, ξ, D.entries s.r v⟩ : Run D.batch) ω.x := Proof.Table.late hv
  have o : ω.x.opened = (⟨s, ξ, D.entries s.r v⟩ : Run D.batch).opened := opened_eq L
  simp only [gated_opened, gated_entries, gated_value]
  refine ⟨fun y _ => ?_, fun y => ?_⟩
  · have := (eval_eq l opens gives ω hv (through_input l opens gives _ _ _) (through_gate l opens gives ω hv good _) _).trans (ho y ω)
    rw [Nat.sub_add_cancel (pos y), o] at this
    exact this
  · have := ((eval_eq l opens gives ω hv (through_input l opens gives _ _ _) (through_gate l opens gives ω hv good _) _).trans
      (hg y ω)).trans (L.value y)
    rw [o] at this
    exact this

omit ω in
theorem sum_slot (f : Nodes U → ℕ) (s : D.base.σ) {_ : DecidablePred fun x : Nodes U => x.1 = s} :
    ∑ x with x.1 = s, f x = ∑ p : U s, f ⟨s, p⟩ := by
  rw [sum_filter, Fintype.sum_sigma]
  exact (sum_eq_single s (fun t _ e => sum_eq_zero fun _ _ => if_neg e) fun h => absurd (mem_univ _) h).trans
    (sum_congr rfl fun _ _ => if_pos rfl)
omit ω in
/-- Gates that give all openings and outputs in their slots are the nodes of a program that computes the forms and keeps to the rule. -/
theorem extract (Λ : D.Pattern) (steady : Λ.Steady) (r : BatchReq N) (ok : D.times.Ok) (late : D.times.tied + 4 ≤ D.times.depth)
    {c : D.base.σ → ℕ × ℕ} (h : ∀ s, Builds (W := world ⟨Λ.group r, s⟩) ∅ (c s) fun T =>
      (∀ y, Λ.opening r y = s → Opens T y) ∧ (∀ y, Λ.output r y = s → Gives T y) ∧
        ∀ l e, Λ.output r (.w1 l e) = s → Once T (.w1 l e)) : Λ.Built D.times c := by
  choose T _ size closed out using h
  let U : Family (Λ.group r) := fun s => (T s).filter (·.round ≤ D.times.depth)
  have cut {s τ g} (k : Known (T s) τ g) (le : τ ≤ D.times.depth) : ∃ x : Sums U, Serves s τ g x :=
    serves_known (k.lift (fun p hp h => mem_filter.2 ⟨hp, h.trans le⟩) le_rfl)
  have good (p : Nodes U) : ∃ τ, p.2.1.round = τ + 1 ∧ ∃ l : List (Sums U × Sums U), l.length ≤ p.2.1.prods ∧
      (∀ t ∈ l, (∀ r o a, (t.1 r).coef o a ≠ 0 → home U a = p.1) ∧ ∀ r o a, (t.2 r).coef o a ≠ 0 → home U a = p.1) ∧
      ∀ ω, p.2.1.val ω = (l.map fun t => value τ t.1 ω * value τ t.2 ω).sum := by
    obtain ⟨τ, e, l, short, known, val⟩ := closed p.1 (fun _ h => absurd h (notMem_empty _)) p.2.1 (mem_filter.1 p.2.2).1
    have le : τ ≤ D.times.depth := by have := (mem_filter.1 p.2.2).2; omega
    choose x hx using fun t : {t // t ∈ l} => cut (known t.1 t.2).1 le
    choose x' hx' using fun t : {t // t ∈ l} => cut (known t.1 t.2).2 le
    refine ⟨τ, e, l.attach.map fun t => (x t, x' t), by simpa using short, fun t ht => ?_, fun ω => ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
      exact ⟨(hx t).only, (hx' t).only⟩
    · rw [val, List.map_map, ← List.attach_map_val]
      exact congrArg List.sum (List.map_congr_left fun t _ => by simp only [Function.comp, (hx t).value, (hx' t).value])
  choose τ round l short only val using good
  have times (y : Opening D.n) : 1 ≤ D.times.opens y ∧ D.times.opens y ≤ D.times.depth := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ok
    have a := h1 .round
    cases y <;> simp only [Times.opens] <;> omega
  choose opens ho using fun y => cut ((out _ _ Subset.rfl).1 y rfl) ((Nat.sub_le ..).trans (times y).2)
  have outs (y : Out D.n) : ∃ x : Sums U, Serves (Λ.output r y) D.times.depth (output y) x ∧ ∀ l e, y = .w1 l e →
      ∀ r o r' o' a a', (x r).coef o a ≠ 0 → (x r').coef o' a' ≠ 0 → a = a' ∧ a.isRight := by
    by_cases w : ∃ l e, y = .w1 l e
    · obtain ⟨i, e, rfl⟩ := w
      rcases (out _ _ Subset.rfl).2.2 i e rfl with z | ⟨a, k, ⟨p, hp, le, rfl⟩, pub, eq⟩
      · exact ⟨fun _ => ⟨0, 0⟩, ⟨fun ω => by simp [value, z ω], fun _ _ _ h => absurd rfl h⟩, fun _ _ _ _ _ _ _ _ _ h => absurd rfl h⟩
      · obtain ⟨x, hx, one⟩ := serves_one (U := U) (.inr ⟨_, p, mem_filter.2 ⟨hp, le⟩⟩) le rfl pub
        exact ⟨x, ⟨fun ω => (hx.value ω).trans (eq ω).symm, hx.only⟩, fun _ _ _ _ _ _ _ _ _ h h' =>
          ⟨(one _ _ _ h).trans (one _ _ _ h').symm, by rw [one _ _ _ h]; rfl⟩⟩
    · obtain ⟨x, hx⟩ := cut ((out _ _ Subset.rfl).2.1 y rfl) le_rfl
      exact ⟨x, hx, fun l e h => absurd ⟨l, e, h⟩ w⟩
  choose gives hg once using outs
  have small (s) : cost (U s) ≤ c s := ((cost_mono (filter_subset ..)).trans (size s)).trans_eq (zero_add _)
  have group (r') : Λ.group r' = Λ.group r := (steady r' r).2.1
  refine ⟨Nodes U, inferInstance, _, _, _, _, _, (·.1), ok, late,
    fun p => ⟨(round p).ge.trans' (Nat.le_add_left ..), (mem_filter.1 p.2.2).2⟩,
    gated_computes l opens gives (fun p => ⟨τ p, round p, val p⟩) (fun y => (times y).1) (fun y => (ho y).value) fun y => (hg y).value,
    ⟨fun r' x => ⟨fun t ht => ?_, fun _ _ h => absurd rfl h⟩, fun r' y o a h => ?_, fun r' y o a h => ?_,
      fun r' i e o o' a a' => once _ i e rfl r' o r' o' a a'⟩, fun s => ⟨?_, fun r' => ?_⟩⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    simp only [Design.Pattern.Only, group r']
    exact ⟨(only x t' ht').1 r', (only x t' ht').2 r'⟩
  · simp only [group r']
    refine ((ho y).only r' o a h).trans ?_
    cases y <;> simp only [Design.Pattern.opening, Design.Pattern.line, group r', (steady r' r).1, (steady r' r).2.2]
  · simp only [group r']
    refine ((hg y).only r' o a h).trans ?_
    cases y <;> simp only [Design.Pattern.output, (steady r' r).1]
  · rw [card_eq_sum_ones, sum_slot]
    refine le_trans ?_ (small s).1
    simp [cost, Prod.fst_sum]
  · rw [sum_slot]
    refine le_trans ?_ (small s).2
    rw [cost, Prod.snd_sum, ← sum_coe_sort (U s)]
    exact sum_le_sum fun p _ => (List.length_map _).trans_le (short ⟨s, p⟩)
end ExactSeeds.SlotBatch.Prep.Gates
