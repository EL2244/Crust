import Rep3.Circuit.Size
import Rep3.Circuit.Schedule
import Rep3.Protocol.Plain
/-! Close upper bounds on the size of the circuits, their rounds, and where they have no masks. -/
namespace Faest.Rep3
open List (range)
variable {α β ι : Type} {m n t R : Nat}

/-! ## What holds for every gate -/

def Gates (P : Gate → Prop) (b : Build α) : Prop := ∀ stage i, ∀ g ∈ (b.run stage i).2, P g.2

namespace Gates
variable {P : Gate → Prop} {b : Build α}

theorem pure {a : α} : Gates P (Pure.pure a : Build α) := fun _ _ => nofun
theorem imp {Q : Gate → Prop} (h : Gates P b) (l : ∀ g, P g → Q g) : Gates Q b := fun s i g k => l _ (h s i g k)

theorem bind {f : α → Build β} (h : Gates P b) (k : ∀ a, Gates P (f a)) : Gates P (b >>= f) := fun stage i => by
  replace h := h stage i
  induction b generalizing i with
  | pure a => exact k a stage i
  | gate g c ih => exact List.forall_mem_cons.2 ⟨h _ (.head _), ih [stage, i] (i + 1) fun g m => h g (.tail _ m)⟩

theorem map {f : α → β} (h : Gates P b) : Gates P (b >>= fun a => Pure.pure (f a)) := h.bind fun _ => pure

theorem each [DecidableEq ι] {other} {f : ι → Build α} (h : ∀ i, Gates P (f i)) : ∀ l, Gates P (Build.each other f l)
  | [] => pure
  | i :: l => (h i).bind fun _ => (each h l).map
end Gates

/-- No product of `b` is masked, and all lie in rounds below `R`. -/
abbrev Plain (b : Build α) (R : Nat) : Prop := Gates (fun g => g.masked = false ∧ g.round < R) b
/-- All products of `b` lie in rounds below `R`. -/
abbrev Before (b : Build α) (R : Nat) : Prop := Gates (·.round < R) b

theorem Before.rounds {b : Build α} (h : Before b R) (stage i) : (b.run stage i).2.rounds ≤ R := Sched.rounds_le.2 (h stage i)

namespace Plain
variable {b : Build α}

theorem mono {R'} (h : Plain b R) (l : R ≤ R') : Plain b R' := h.imp fun _ x => ⟨x.1, Nat.lt_of_lt_of_le x.2 l⟩
theorem before (h : Plain b R) : Before b R := h.imp fun _ x => x.2
theorem mulField {x y : Sec (GF n)} (l : t < R) : Plain (mulField t x y) R := fun _ _ => List.forall_mem_singleton.2 ⟨rfl, l⟩
theorem mulBits {x y a} (l : t < R) : Plain (mulBits t x y a) R := fun _ _ => List.forall_mem_singleton.2 ⟨rfl, l⟩

theorem direct {x} (l : t + 4 ≤ R) : Plain (Sbox.direct t x) R := fun s i g h => by
  have m : (g.2.round, g.2.field, g.2.masked) ∈ Sbox.shape _ := List.mem_map_of_mem h
  rw [(Sbox.directCost t x s i).1] at m
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  rcases m with m | m | m | m | m | m <;> exact ⟨m.2.2, by omega⟩

theorem stretches {κ : Type} [DecidableEq κ] {c : Nat → Layer κ} : ∀ (d k t x), t + 4 * d ≤ R → Plain (Sbox.stretches c (.replicate d .direct) k t x) R
  | 0, _, _, _, _ => .pure
  | d + 1, _, _, _, l => .bind (Gates.each (fun _ => direct (by omega)) _).map fun _ => stretches d _ _ _ (by simp only [Stretch.rounds]; omega)

variable {s : ParamSet} {T : Tables s.params} {sk : Bool}

theorem owfCircuit {d x k} (l : t + 4 * d ≤ R) : Plain (owfCircuit s T sk (.replicate d .direct) t x k) R := (stretches _ _ _ _ l).map
theorem forestCircuit {d size iv uh x k root} (l : t + 4 * d ≤ R) :
    Plain (forestCircuit s T sk (.replicate d .direct) t size iv uh x k root) R := (stretches _ _ _ _ l).map

section
open Keccak
attribute [local irreducible] everywhere firstAnds lateAnds iterate plainRound heldRound in
theorem h5 {C iv e lab} (l : t + 24 ≤ R) : Plain (h5Circuit C false t iv e lab) R := fun s i g h => by
  refine (Costs.run (P := fun r m => m = false ∧ r < R) (c := 1059 + (1600 * 21 + 313) + 10) ?_ s i).2 g h
  simp only [h5Circuit, h5Rounds, Bool.false_eq_true, ite_false, directRounds]
  refine (((costs_held ?_).bind fun _ => (Costs.iterate 21 fun j _ hj => costs_plain ?_).bind fun _ => costs_plain ?_).bind
      fun _ => (costs_plain ?_).map).cast ?_
  iterate 4 exact ⟨rfl, by omega⟩
  rw [length_firstAnds, length_everywhere, length_lateAnds, List.length_range]
end

section
open Constraint
variable {z : ZK n (Poly n)} {p : OWF}

theorem times {d p q} (l : t < R) : Plain (times (n := n) t d p q) R := (Gates.each (fun _ => mulField l) _).map

theorem sideBySide {f : ι → Build α} (h : ∀ i, Plain (f i) R) : ∀ l : List ι, Plain (sideBySide (l.map f)) R
  | [] => .pure
  | i :: l => (h i).bind fun _ => (sideBySide h l).map

theorem joined {f : Nat → Build (List α)} (h : ∀ i, Plain (f i) R) (k) : Plain (joined (tab k f)) R := (sideBySide h _).map

theorem oneWay {w x y} (l : t + 3 ≤ R) : Plain (oneWay z p t w x y) R := by
  have a {d p q} := times (n := n) (t := t) (R := R) (d := d) (p := p) (q := q) (by omega)
  have b {d p q} := times (n := n) (t := t + 1) (R := R) (d := d) (p := p) (q := q) (by omega)
  have c {d p q} := times (n := n) (t := t + 2) (R := R) (d := d) (p := p) (q := q) (by omega)
  have half {a' b' c' d' ζa ζb ζc ζd} : Plain (half z t a' b' c' d' ζa ζb ζc ζd) R :=
    a.bind fun _ => a.bind fun _ => b.bind fun _ => b.bind fun _ => b.map
  have enc {i o w k} : Plain (encryption z p t i o w k) R := joined (fun _ =>
    (sideBySide (fun _ => half.bind fun _ => half.bind fun _ => c.bind fun _ => c.map) _).bind fun _ =>
    (sideBySide (fun _ => a.bind fun _ => a.bind fun _ => a.bind fun _ => b.bind fun _ => b.bind fun _ => c) _).map) _
  refine a.bind fun _ => ?_
  dsimp only
  split
  · exact enc.map
  · exact Gates.bind (joined (fun _ => joined (fun _ => a.bind fun _ => a.map) 4) _) fun _ => enc.map
end

theorem session (P : Presigner (faest s T sk)) (h : P.maskedH5 = false) {iv F j} (l : t + 27 ≤ R) : Plain (P.session t iv F j) R := by
  have hashes {Y o} : Plain (P.gateHashes t iv Y o) R := (Gates.each (fun _ => by rw [h]; exact h5 (by omega)) _).map
  exact hashes.bind fun _ => hashes.bind fun _ => (oneWay (by rw [h]; exact l)).map.map.map

end Plain

/-! ## The bits of a plan, if layer `k` has `w k` S-boxes -/

def maskedCost (w : Nat → Nat) : List Bool → Nat → Nat
  | [], _ => 0
  | false :: p, k => 38 * w k + maskedCost w p (k + 1)
  | true :: p, k => 270 * w k + 1248 * w (k + 1) + maskedCost w p (k + 2)

def planCost (w : Nat → Nat) : List Stretch → Nat → Nat
  | [], _ => 0
  | .direct :: plan, k => 18 * w k + planCost w plan (k + 1)
  | .masked p :: plan, k => maskedCost w p k + planCost w plan (k + (p.length + p.count true))

theorem maskedCost_linear (a : Nat) (f g : Nat → Nat) : ∀ p k, maskedCost (fun k => a * f k + g k) p k = a * maskedCost f p k + maskedCost g p k
  | [], _ => rfl
  | false :: p, k => by simp only [maskedCost, maskedCost_linear a f g p]; grind
  | true :: p, k => by simp only [maskedCost, maskedCost_linear a f g p]; grind

theorem planCost_linear (a : Nat) (f g : Nat → Nat) : ∀ p k, planCost (fun k => a * f k + g k) p k = a * planCost f p k + planCost g p k
  | [], _ => rfl
  | .direct :: p, k => by simp only [planCost, planCost_linear a f g p]; grind
  | .masked _ :: p, k => by simp only [planCost, planCost_linear a f g p, maskedCost_linear]; grind

/-- S-boxes in layer `k` for each session: inner nodes, the extra block of the root, leaves and seeds. -/
def sessionBoxes (P : Params) (k : Nat) : Nat :=
  36 * (min (2 ^ (k / 10 + 1)) P.L - 2 ^ (k / 10)) + (if k / 10 = 0 then 16 else 0) +
    ((if k / 10 = Trees.height P then (if P.em then 132 else 68) else 0) + if k / 10 = Trees.height P + 1 ∧ P.em = false then 148 else 0) * P.L

/-- Those of the one-way function. -/
def keyBoxes (k : Nat) : Nat := if k / 10 = 0 then 20 else 0

namespace Few
section
open Sbox
variable {κ : Type} [DecidableEq κ] {c : Nat → Layer κ} {w : Nat → Nat} (hc : ∀ k, (c k).boxes.length ≤ w k)
include hc

theorem maskedLayers' {t₀} : ∀ (p : List Bool) (k t h), Few (Sbox.maskedLayers c t₀ p k t h) (maskedCost w p k)
  | [], _, _, _ => pure
  | false :: p, k, _, _ =>
    ((each (n := 38) (fun _ s i => Nat.le_of_eq (oneRoundCost _ _ _ s i).2) _).mono (Nat.mul_le_mul_left _ (hc k))).bind (maskedLayers' p _ _)
  | true :: p, k, _, _ =>
    bind (fun s i => Nat.le_trans (Nat.le_of_eq (twoLayersCost _ _ _ _ _ _ s i).1)
      (Nat.add_le_add (Nat.mul_le_mul_left _ (hc k)) (Nat.mul_le_mul_left _ (hc (k + 1))))) (maskedLayers' p _ _)

theorem stretches' : ∀ (plan : List Stretch) (k t x), Few (Sbox.stretches c plan k t x) (planCost w plan k)
  | [], _, _, _ => pure
  | .direct :: plan, k, _, _ =>
    ((each (n := 18) (fun _ s i => Nat.le_of_eq (directCost _ _ s i).2) _).map.mono (Nat.mul_le_mul_left _ (hc k))).bind (stretches' plan _ _)
  | .masked p :: plan, _, _, _ => (maskedLayers' hc p _ _ _).map.bind (stretches' plan _ _)
end

open Trees

theorem cells_le' {s r} {blocks : List (List B8 × Nat)} (h : ∀ b ∈ blocks, b.2 ≤ 16) : (cells s blocks r).length ≤ 16 * blocks.length + 4 := by
  have a := flatMap_le (l := blocks) (f := fun b => (needed b.2 (9 - r)).map (cell r · b.1)) fun b m => by
    rw [List.length_map]; exact needed_le _ (h b m) _ (by omega)
  have b := eraseDups_le (blocks.flatMap fun b => (needed b.2 (9 - r)).map (cell r · b.1))
  rw [cells, List.length_append]
  split <;> simp only [tab, List.length_map, List.length_range, List.length_nil] <;> omega

theorem filter_flatMap_le {l : List α} {p : α → Bool} {f : α → List β} {c : α → Nat} (h : ∀ a, p a → (f a).length ≤ c a) :
    ((l.filter p).flatMap f).length ≤ (l.map c).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    next e => have := h a e; rw [List.flatMap_cons, List.length_append]; omega
    · omega

theorem sum_flatMap_le {l : List α} {f : α → List β} {c : β → Nat} {u : α → Nat} (h : ∀ a, ((f a).map c).sum ≤ u a) :
    ((l.flatMap f).map c).sum ≤ (l.map u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega

theorem sum_scaled (l : List α) (f : α → Nat) (c : Nat) : (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l <;> grind

/-- The nodes of a level. -/
theorem level_sum (ℓ m : Nat) : ((range m).map fun α => if (α + 1).log2 = ℓ then (if α = 0 then 52 else 36) else 0).sum ≤
    36 * (min (2 ^ (ℓ + 1)) (m + 1) - 2 ^ ℓ) + if ℓ = 0 ∧ 0 < m then 16 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map, List.sum_cons, List.sum_nil]
    split
    next e =>
      have a : 2 ^ ℓ ≤ m + 1 := e ▸ Nat.log2_self_le (by omega)
      have b : m + 1 < 2 ^ (ℓ + 1) := e ▸ Nat.lt_log2_self
      by_cases z : m = 0
      · subst z; have : ℓ = 0 := e.symm
        subst this; decide
      · rw [ite_eq_right z]; split at ih <;> split <;> omega
    · split at ih <;> split <;> omega

theorem small' (s : ParamSet) (hl : s.params.lam = 128) : ((range s.params.tau).map s.params.N).sum = s.params.L ∧ 2 ≤ s.params.L := by
  revert hl; cases s <;> decide +kernel

variable {s : ParamSet} {T : Tables s.params} {sk : Bool} (hl : s.params.lam = 128)
include hl

theorem boxes' (W : Wiring (faest s T sk)) (k) : (W.layer k).boxes.length ≤ W.size * sessionBoxes s.params k + keyBoxes k := by
  obtain ⟨w, lhat, -⟩ := small s hl
  obtain ⟨N, L⟩ := small' s hl
  have P : (faest s T sk).P = s.params := rfl
  let leaf := if k / 10 = height s.params then (if s.params.em then 132 else 68) else 0
  let seed := if k / 10 = height s.params + 1 ∧ s.params.em = false then 148 else 0
  let c : Job → Nat
    | .owf => keyBoxes k
    | .node _ α => if (α + 1).log2 = k / 10 then (if α = 0 then 52 else 36) else 0
    | .leaf .. => leaf
    | .seed .. => if k / 10 = height s.params + 1 then 148 else 0
  refine Nat.le_trans (filter_flatMap_le (c := c) fun job e => ?_) ?_
  · replace e := of_decide_eq_true e
    rw [List.length_map]
    cases job <;> simp only [Wiring.blocks, P, Job.level] at e ⊢ <;> simp only [c, leaf, keyBoxes, ← e, ite_true]
    · exact cells_le' (by simp)
    · refine Nat.le_trans (cells_le' (List.forall_mem_append.2 ⟨prg_le, by split; exact prg_le; nofun⟩)) ?_
      split <;> simp only [List.length_append, prg_length, List.length_nil] <;> omega
    · split
      next em =>
        rw [ite_eq_left em] at lhat
        refine Nat.le_trans (cells_le' (List.forall_mem_append.2 ⟨prg_le, prg_le⟩)) ?_
        simp only [List.length_append, prg_length, Params.ncom, em, ite_true]; omega
      next => exact Nat.le_trans (cells_le' prg_le) (by rw [prg_length]; omega)
    · exact Nat.le_trans (cells_le' prg_le) (by rw [prg_length]; split at lhat <;> omega)
  · rw [Wiring.jobs, List.map_cons, List.sum_cons, Nat.add_comm]
    refine Nat.add_le_add_right (Nat.le_trans (sum_flatMap_le (u := fun _ => sessionBoxes s.params k) fun j => ?_)
      (by rw [Three.Plans.sum_const, List.length_range]; exact Nat.le_refl _)) _
    rw [List.map_append, List.sum_append, sessionBoxes]
    refine Nat.add_le_add ?_ (Nat.le_trans (sum_flatMap_le (u := fun i => (leaf + seed) * s.params.N i) fun i => ?_)
      (by rw [sum_scaled, P, N]; exact Nat.le_refl _))
    · have := level_sum (k / 10) (s.params.L - 1)
      rw [show s.params.L - 1 + 1 = s.params.L by omega] at this
      simp only [tab, List.map_map, Function.comp_def, c, P]
      refine Nat.le_trans this (Nat.add_le_add_left ?_ _)
      split <;> split <;> omega
    · rw [List.map_append, List.sum_append, Nat.add_mul]
      refine Nat.add_le_add (by simp only [tab, List.map_map, Function.comp_def, c, Three.Plans.sum_const, List.length_range, P, Nat.mul_comm]; exact Nat.le_refl _) ?_
      rw [P]; split
      · exact Nat.zero_le _
      next em => simp [tab, Function.comp_def, c, seed, Three.Plans.sum_const, Nat.mul_comm, em]

theorem owfCircuit' {plan t x k} : Few (Rep3.owfCircuit s T sk plan t x k) (planCost keyBoxes plan 0) :=
  (stretches' (w := keyBoxes) (fun k => by simpa using boxes' hl ⟨0, fun _ => 0, x⟩ k) plan _ _ _).map

theorem forestCircuit' {plan t size iv uh x k root} : Few (Rep3.forestCircuit s T sk plan t size iv uh x k root)
    (size * planCost (sessionBoxes s.params) plan 0 + planCost keyBoxes plan 0) :=
  planCost_linear .. ▸ (stretches' (boxes' hl ⟨size, iv, x⟩) plan _ _ _).map

/-- The hashes of the gate labels and the constraints. -/
theorem session' (P : Presigner (faest s T sk)) {iv F j} :
    Few (P.session t iv F j) (624 * (if P.maskedH5 then 54410 else 34982) + 2 ^ 20) := by
  have hashes {Y o} : Few (P.gateHashes t iv Y o) ((if P.maskedH5 then 54410 else 34982) * 312) :=
    (each (fun _ s i => Nat.le_of_eq (keccakCosts.2 _ _ _ _ _ _ s i).1) _).map.mono
      (by rw [List.length_range, show (faest s T sk).P.nmult = 312 from (small s hl).2.2.2.2.1]; exact Nat.le_refl _)
  exact (hashes.bind fun _ => hashes.bind fun _ => (oneWay (p := s.owf) hl).map.map.map).mono (by omega)

/-! ## Without masks -/

/-- The bits of the trees of one session, with S-boxes in four rounds. -/
def forestBits (s : ParamSet) : Nat := 180 * (if s.params.em then 168 else 252) * s.params.L

theorem owfDirect {t x k} : Few (Rep3.owfCircuit s T sk (.replicate 10 .direct) t x k) 3600 := (owfCircuit' hl).mono (by decide +kernel)

theorem forestDirect {t size iv uh x k root} :
    Few (Rep3.forestCircuit s T sk (.replicate (forestDepth s) .direct) t size iv uh x k root) (size * forestBits s + 3600) :=
  (forestCircuit' hl).mono (Nat.add_le_add (Nat.mul_le_mul_left _ (by revert hl; cases s <;> decide +kernel))
    (by revert hl; cases s <;> decide +kernel))

end Few
end Faest.Rep3
