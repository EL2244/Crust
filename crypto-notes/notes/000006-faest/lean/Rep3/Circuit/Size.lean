import Rep3.Spec.ListingStatement
import Rep3.Spec.KeyGenListing
import Rep3.Circuit.SboxAlgebra
import Rep3.Circuit.TwoLayersCost
import Rep3.Circuit.KeccakCost
/-! Upper bounds on the size of the circuits for presigning and key generation. -/
namespace Faest.Rep3
variable {α β ι : Type} {m n t : Nat}

/-- The products of `b` take at most `n` bits. -/
def Few (b : Build α) (n : Nat) : Prop := ∀ stage i, (b.run stage i).2.bits ≤ n

namespace Few
variable {b : Build α}

theorem length (h : Few b n) (stage i) : (b.run stage i).2.length ≤ n := by
  refine Nat.le_trans ?_ (h stage i)
  induction (b.run stage i).2 with
  | nil => exact Nat.le_refl _
  | cons g N ih =>
    have : 1 ≤ g.2.bits := by unfold Gate.bits; cases g.2.field <;> split <;> decide
    simp only [Netlist.bits, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem pure {a : α} : Few (Pure.pure a : Build α) n := fun _ _ => Nat.zero_le _
theorem mono (h : Few b m) (l : m ≤ n) : Few b n := fun s i => Nat.le_trans (h s i) l

theorem bind {f : α → Build β} (h : Few b m) (k : ∀ a, Few (f a) n) : Few (b >>= f) (m + n) := fun stage i => by
  refine Nat.le_trans ?_ (Nat.add_le_add_right (h stage i) n)
  clear h
  induction b generalizing i with
  | pure a => exact Nat.le_trans (k a stage i) (Nat.le_add_left ..)
  | gate g c ih => exact Nat.le_trans (Nat.add_le_add_left (ih [stage, i] (i + 1)) g.bits) (Nat.le_of_eq (Nat.add_assoc ..).symm)

theorem map {f : α → β} (h : Few b n) : Few (b >>= fun a => Pure.pure (f a)) n := h.bind (n := 0) fun _ => pure

theorem each [DecidableEq ι] {other} {f : ι → Build α} (h : ∀ i, Few (f i) n) : ∀ l, Few (Build.each other f l) (n * l.length)
  | [] => pure
  | i :: l => ((h i).bind fun _ => (each h l).map).mono (by simp [Nat.mul_succ, Nat.add_comm])

theorem mulField {x y : Sec (GF n)} : Few (mulField t x y) 128 := fun _ _ => Nat.le_refl _
theorem mulBits {x y a} : Few (mulBits t x y a) 1 := fun _ _ => Nat.le_refl _

/-! ## S-boxes -/

section
open Sbox
variable {κ : Type} [DecidableEq κ] {c : Nat → Layer κ} (hc : ∀ k, (c k).boxes.length ≤ m)
include hc

theorem maskedLayers {t₀} : ∀ (p : List Bool) (k t h), Few (maskedLayers c t₀ p k t h) (1248 * m * (p.length + p.count true))
  | [], _, _, _ => pure
  | false :: p, k, t, h => by
    have := hc k
    refine ((each (n := 38) (fun _ s i => Nat.le_of_eq (oneRoundCost _ _ _ s i).2) _).bind (maskedLayers p _ _)).mono ?_
    simp only [List.length_cons, List.count_cons, Nat.mul_add]; simp; omega
  | true :: p, k, t, h => by
    have := hc k; have := hc (k + 1)
    refine (bind (fun s i => Nat.le_of_eq (twoLayersCost _ _ _ _ _ _ s i).1) (maskedLayers p _ _)).mono ?_
    simp only [List.length_cons, List.count_cons, Nat.mul_add]; simp; omega

theorem stretches : ∀ (plan : List Stretch) (k t x), Few (stretches c plan k t x) (1248 * m * (plan.map Stretch.depth).sum)
  | [], _, _, _ => pure
  | p :: plan, k, t, x => by
    rw [List.map_cons, List.sum_cons, Nat.mul_add]
    refine bind ?_ (stretches plan _ _)
    cases p with
    | direct =>
      have := hc k
      exact (each (n := 18) (fun _ s i => Nat.le_of_eq (directCost _ _ s i).2) _).map.mono (by simp only [Stretch.depth]; omega)
    | masked p => exact (maskedLayers hc p _ _ _).map
end

/-! ## The trees -/

section
open Trees

theorem eraseDups_le [BEq α] (l : List α) : l.eraseDups.length ≤ l.length := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      have := List.length_filter_le (fun b => !b == a) l
      have := ih _ (by rw [← h]; exact Nat.lt_succ_of_le this) _ rfl
      rw [List.eraseDups_cons, ← h, List.length_cons, List.length_cons]; omega

theorem flatMap_le {l : List α} {f : α → List β} (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ⟨x, y⟩ := List.forall_mem_cons.1 h
    have := ih y
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega

theorem needed_le : ∀ n, n ≤ 16 → ∀ d, d ≤ 9 → (needed n d).length ≤ 16 := by decide +kernel

theorem cells_le {s r} {blocks : List (List B8 × Nat)} (h : ∀ b ∈ blocks, b.2 ≤ 16) (l : blocks.length ≤ 9) : (cells s blocks r).length ≤ 148 := by
  have a := flatMap_le (l := blocks) (f := fun b => (needed b.2 (9 - r)).map (cell r · b.1)) fun b m => by
    rw [List.length_map]; exact needed_le _ (h b m) _ (by omega)
  have b := eraseDups_le (blocks.flatMap fun b => (needed b.2 (9 - r)).map (cell r · b.1))
  rw [cells, List.length_append]
  split <;> simp only [tab, List.length_map, List.length_range, List.length_nil] <;> omega

theorem prg_le {iv t m} : ∀ b ∈ prgBlocks iv t m, b.2 ≤ 16 := List.forall_mem_map.2 fun _ _ => Nat.min_le_left ..
theorem prg_length (iv t m) : (prgBlocks iv t m).length = (m + 127) / 128 := by simp [prgBlocks, tab]

/-- What is used of the four sets. -/
theorem small (s : ParamSet) (hl : s.params.lam = 128) : s.params.w ≤ 8 ∧ s.params.lhat ≤ (if s.params.em then 768 else 1152) ∧
    s.params.L ≤ 22528 ∧ ((List.range s.params.tau).map s.params.N).sum ≤ 22528 ∧ s.params.nmult = 312 ∧ forestDepth s ≤ 170 := by
  revert hl; cases s <;> decide +kernel

variable {s : ParamSet} {T : Tables s.params} {sk : Bool} (hl : s.params.lam = 128)
include hl

theorem boxes (W : Wiring (faest s T sk)) (k) : (W.layer k).boxes.length ≤ 148 * (1 + 67584 * W.size) := by
  obtain ⟨w, lhat, L, N, -⟩ := small s hl
  have P : (faest s T sk).P = s.params := rfl
  refine Nat.le_trans (flatMap_le fun job _ => ?_) (Nat.mul_le_mul_left _ (Nat.le_trans (List.length_filter_le ..) ?_))
  · rw [List.length_map]
    cases job <;> simp only [Wiring.blocks, P]
    · exact cells_le (by simp) (by simp)
    · refine cells_le (List.forall_mem_append.2 ⟨prg_le, by split; exact prg_le; nofun⟩) ?_
      split <;> simp only [List.length_append, prg_length, List.length_nil] <;> omega
    · split
      next em =>
        rw [ite_eq_left em] at lhat
        exact cells_le (List.forall_mem_append.2 ⟨prg_le, prg_le⟩) (by simp only [List.length_append, prg_length, Params.ncom, em, ite_true]; omega)
      next => exact cells_le prg_le (by rw [prg_length]; omega)
    · exact cells_le prg_le (by rw [prg_length]; split at lhat <;> omega)
  · rw [Wiring.jobs, List.length_cons, Nat.add_comm]
    refine Nat.add_le_add_left (Nat.le_trans (flatMap_le fun j _ => ?_) (by rw [List.length_range]; exact Nat.le_refl _)) 1
    have : ∀ l : List Nat, (l.flatMap fun i => tab (s.params.N i) (Job.leaf j i) ++ if s.params.em then [] else tab (s.params.N i) (Job.seed j i)).length ≤
        2 * (l.map s.params.N).sum := fun l => by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatMap_cons, List.length_append, List.length_append, List.map_cons, List.sum_cons]
        refine Nat.le_trans (Nat.add_le_add_left ih _) ?_
        split <;> simp only [tab, List.length_map, List.length_range, List.length_nil] <;> omega
    have := this (List.range s.params.tau)
    simp only [P, List.length_append, tab, List.length_map, List.length_range] at this ⊢
    omega

theorem owfCircuit {plan t x k} (hd : (plan.map Stretch.depth).sum = 10) : Few (owfCircuit s T sk plan t x k) (2 ^ 21) :=
  (stretches (boxes hl ⟨0, fun _ => 0, x⟩) plan _ _ _).map.mono (by rw [hd]; dsimp only; decide)

theorem forestCircuit {plan t size iv uh x k root} (hd : (plan.map Stretch.depth).sum = forestDepth s) :
    Few (forestCircuit s T sk plan t size iv uh x k root) (2 ^ 41 * (size + 1)) :=
  (stretches (boxes hl ⟨size, iv, x⟩) plan _ _ _).map.mono <| by
    rw [hd]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (small s hl).2.2.2.2.2) ?_
    dsimp only; omega
end

/-! ## The constraints -/

section
open Constraint
variable {z : ZK n (Poly n)} {p : OWF}

theorem times {d p q} : Few (times (n := n) t d p q) (128 * (d + 1)) := ((each fun _ => mulField) _).map.mono (by simp)

theorem sideBySide {f : ι → Build α} (h : ∀ i, Few (f i) n) : ∀ l : List ι, Few (sideBySide (l.map f)) (n * l.length)
  | [] => pure
  | i :: l => ((h i).bind fun _ => (sideBySide h l).map).mono (by simp [Nat.mul_succ, Nat.add_comm])

theorem joined {f : Nat → Build (List α)} (h : ∀ i, Few (f i) n) (k) : Few (joined (tab k f)) (n * k) :=
  (sideBySide h _).map.mono (by simp)

theorem backwards {x} : Few (backwards z t x) (128 * 26) :=
  times.bind fun _ => times.bind fun _ => times.bind fun _ => times.bind fun _ => times.bind fun _ => times
theorem half {a b c d ζa ζb ζc ζd} : Few (half z t a b c d ζa ζb ζc ζd) (128 * 19) :=
  times.bind fun _ => times.bind fun _ => times.bind fun _ => times.bind fun _ => times.map
theorem forwards {x} : Few (forwards z t x) (128 * 54) := half.bind fun _ => half.bind fun _ => times.bind fun _ => times.map

theorem encryption {i o w k} : Few (encryption z p t i o w k) (128 * 80 * (4 * p.Nst) * (p.R / 2)) := by
  refine joined (fun r => ((sideBySide (fun _ => forwards) _).bind fun _ => (sideBySide (fun _ => backwards) _).map).mono ?_) _
  have : (z.encState p i o w k r).length ≤ 4 * p.Nst := by
    cases r <;> simp only [ZK.encState, ZK.addBits, roundKey, List.length_zipWith, List.length_take] <;> omega
  simp only [ZK.inverseShiftRows, tab, List.length_map, List.length_range]
  omega

theorem keySchedule {w} : Few (keySchedule z p t w) (128 * 6 * 4 * (p.Ske / 4)) :=
  joined (fun _ => joined (fun _ => times.bind fun _ => times.map) 4) _

theorem oneWay (hp : p.lam = 128) {w x y} : Few (oneWay z p t w x y) (2 ^ 20) := by
  have : p.Nst = 4 ∧ p.R = 10 ∧ p.Ske ≤ 40 := by simp only [OWF.R, OWF.Nst, OWF.Nk, OWF.Ske, hp]; split <;> decide
  refine (times.bind (n := 128 * 6 * 4 * (p.Ske / 4) + 128 * 80 * (4 * p.Nst) * (p.R / 2)) fun _ => ?_).mono (by rw [this.1, this.2.1]; omega)
  dsimp only
  split
  · exact encryption.map.mono (by omega)
  · exact keySchedule.bind fun _ => encryption.map
end

/-! ## Presigning -/

open Presigner

theorem timesKeys {C} {P : Presigner C} {v} : Few (P.timesKeys v) (128 * 7 * 3 * P.batch.size) := by
  have : P.batch.signers.length ≤ 3 := List.length_filter_le ..
  exact (each (fun _ => (each (fun _ => ((each fun _ => mulField) _).map) _).mono (Nat.mul_le_mul_left _ this)) _).mono (by simp)

theorem gateHashes {C} {P : Presigner C} {iv Y o} : Few (P.gateHashes t iv Y o) (54410 * C.P.nmult) :=
  (each (n := 54410) (fun _ s i => Nat.le_trans (Nat.le_of_eq (keccakCosts.2 _ _ _ _ _ _ s i).1) (by split <;> decide)) _).map.mono (by simp)

theorem circuit {s T sk} (hl : s.params.lam = 128) (P : Presigner (faest s T sk)) (ivpre)
    (hd : ((P.plan ivpre).map Stretch.depth).sum = forestDepth s) : Few (P.circuit ivpre) (2 ^ 42 * (P.batch.size + 1)) := by
  have session {t iv F j} : Few (P.session t iv F j) (2 ^ 26) :=
    (gateHashes.bind fun _ => gateHashes.bind fun _ => (oneWay (p := s.owf) hl).map.map.map).mono
      (by rw [show (faest s T sk).P.nmult = 312 from (small s hl).2.2.2.2.1]; decide)
  refine (bind (m := 128 * 7 * 3 * P.batch.size) (by split; exact timesKeys; exact pure) fun _ => (forestCircuit hl hd).bind fun _ =>
    (each (fun _ => session) _).bind fun _ => (mulField.bind fun _ => mulField).map).mono ?_
  rw [List.length_range]; omega

end Few
end Faest.Rep3
