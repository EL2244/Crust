import Gyre.Records.Witness.TypedSteps
import Gyre.Keyed.Proof.FollowParts
/-! # The parts of a group add up to the opened values -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party View Plan Suite)
open Gyre.Keyed (Key Digest Long start blocks find_block)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {w : Scene p π} {b : Book p.N π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π}
  {s : State p π} {n : ℕ} {j : Party p} {U : View p} {sd : Party p → List Digest} {G : Finset (Party p)}

theorem Gives.foldlM {γ : Type} {f : List Fq → γ → Code p π (List Fq)} {y : γ → ℕ → Fq}
    (h : ∀ a l, Gives w b (f a l) (a.mapIdx fun c v => v + y l c)) (L : List γ) (a : List Fq) :
    Gives w b (L.foldlM f a) (a.mapIdx fun c v => v + (L.map (y · c)).sum) := by
  induction L generalizing a with
  | nil => exact Gives.pure (List.ext_getElem (by simp) fun _ _ _ => by simp)
  | cons l L ih =>
    rw [List.foldlM_cons]
    exact (h a l).bind ((ih _).imp fun _ _ _ e => e.trans (List.ext_getElem (by simp) fun _ _ _ => by simp [add_assoc]))
variable (w B) in
def Bat.half (j l : Party p) : Key := w.g (.half 0 (B.sid w) (B.no j) (B.no l))
variable (w B) in
/-- The pad of a pair for one block, and the value that member `j` adds for the pair. -/
def Bat.pad (d : Digest) (k : ℕ) (j l : Party p) : Long :=
  w.g (.pad (B.half w j l + B.half w l j) (B.sid w) (min (B.no l) (B.no j)) (max (B.no l) (B.no j)) d k)
variable (w B) in
def Bat.shift (d : Digest) (k : ℕ) (j l : Party p) (c : ℕ) : Fq := if B.no j < B.no l then nth (B.pad w d k j l) c else - nth (B.pad w d k j l) c
theorem pad_comm (d k) (j l : Party p) : B.pad w d k j l = B.pad w d k l j := by unfold Bat.pad; rw [add_comm, min_comm, max_comm]
theorem pads_cancel (ok : B.com.Ok) (hG : G ⊆ B.com.members) (d k c) : ∑ j ∈ G, ∑ l ∈ G.erase j, B.shift w d k j l c = 0 := by
  let y (j l : Party p) : Fq := if B.no j < B.no l then nth (B.pad w d k j l) c else 0
  have e (j) (hj : j ∈ G) : ∑ l ∈ G.erase j, B.shift w d k j l c = ∑ l ∈ G, (y j l - y l j) := by
    rw [← sum_erase (f := fun l => y j l - y l j) (a := j) G (sub_self _)]
    refine sum_congr rfl fun l hl => ?_
    have ne : B.no j ≠ B.no l := fun e => (mem_erase.1 hl).1 (num_same ok (hG (mem_of_mem_erase hl)) (hG hj) e.symm)
    rcases lt_or_gt_of_ne ne with h | h <;> simp [y, Bat.shift, h, h.not_gt, pad_comm d k j l]
  simp only [sum_congr rfl e, sum_sub_distrib]
  rw [sum_comm (f := fun j l => y l j), sub_self]
theorem gives_part (d k a) : Gives w b (part (B.proc w U sd j) (B.sid w) d G k a)
    (a.mapIdx fun c v => B.com.weight G j * v + ∑ l ∈ G.erase j, B.shift w d k j l c) := by
  refine (Gives.foldlM (y := B.shift w d k j) (fun a l => ?_) _ _).imp fun _ _ _ e => e.trans
    (List.ext_getElem (by simp) fun _ _ _ => by simp only [List.getElem_mapIdx, List.getElem_map, sum_map_toList]; rfl)
  rw [show ((B.proc w U sd j).keys l).getD 0 = 0 by unfold Bat.proc; dsimp only; split <;> rfl]
  refine (gives_ask (.half ..)).bind ((gives_ask (.half ..)).bind ((gives_ask (.pad ..)).bind (Gives.pure (congrArg a.mapIdx (funext₂ fun c v => ?_)))))
  show (if B.no j < B.no l then _ else _) = v + if _ then _ else _
  split
  exacts [rfl, sub_eq_add_neg ..]
/-- The block of place `x`. -/
def block (n m x : ℕ) : ℕ := ((List.range m).find? fun k => x < start n m (k + 1)).getD 0
variable (w B U G) in
/-- The part of member `j` at place `x`, when the group `G` serves all blocks. -/
def Bat.part (j : Party p) (v : List Fq) (x : ℕ) : Fq := let k := block v.length #B.D x
  B.com.weight G j * v.getD x 0 + ∑ l ∈ G.erase j, B.shift w (w.hash (.group (B.view w U) (numbers B.com G))) k j l (x - start v.length #B.D k)
theorem step_parts (h : s.procs[n]? = some (B.proc w U sd j)) {v k l} (hp : place Γ H E (B.proc w U sd j) = (.sum v k, l)) (hv : v.length ≤ 2 ^ 24)
    (hG : G ⊆ B.D) (card : #G = 2 * B.com.f + 1) : Ends w b (fun r _ => Moved (B.marks w) s n (B.proc w U sd j) [] r.2 ∧
      (j ∈ G → r.1.values = (List.range v.length).map (B.part w U G j v))) (drive w.enc w.mat Γ H E w.z.public (.parts n fun _ => some G) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  let d := w.hash (.group (B.view w U) (numbers B.com G))
  let a (k : ℕ) := (v.take (start v.length #B.D (k + 1))).drop (start v.length #B.D k)
  refine Gives.bind (a := (List.range #B.D).map fun _ => d) (Gives.mapM (fun _ => gives_hash _) _) ?_
  beta_reduce
  rw [if_neg (not_not.2 ⟨hv, fun _ _ _ e => by cases e; exact ⟨hG, card⟩⟩)]
  refine (Gives.mapM (v := fun k => if j ∈ G then (a k).mapIdx fun c u => B.com.weight G j * u + ∑ l ∈ G.erase j,
    B.shift w (((List.range #B.D).map fun _ => d).getD k 0) k j l c else (a k).map fun _ => 0) (fun k => ?_) _).bind (Ends.pure fun _ _ => ⟨?_, fun hj => ?_⟩)
  · by_cases c : j ∈ G <;> simp only [c, show (B.proc w U sd j).party ∈ G ↔ j ∈ G from .rfl, if_true, if_false]
    exacts [gives_part (B := B) (U := U) (sd := sd) (j := j) .., Gives.pure rfl]
  · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
    exact ⟨by rw [← e, List.set_getElem_self], by simp, rfl, fun _ h => h, fun _ h => .inl h, fun _ => rfl, fun _ h => h⟩
  refine blocks (card_pos.2 ⟨j, hG hj⟩) fun k hk => ?_
  rw [if_pos hj, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  refine List.ext_getElem (by simp [a]) fun c h₁ _ => ?_
  simp only [a, List.length_mapIdx, List.length_drop, List.length_take] at h₁
  simp only [a, List.getElem_mapIdx, Bat.part, block, find_block (n := v.length) hk (Nat.le_add_right _ c) (by omega), Option.getD_some, Nat.add_sub_cancel_left,
    List.getElem_drop, List.getElem_take]
  rw [List.getD_eq_getElem _ _ (by omega)]
/-- A group of `2f + 1` members of `D` has sent parts that add up to the values `o`. Member `j` runs the process `num j`. -/
def Parted (num : Party p → ℕ) (D : Finset (Party p)) (f : ℕ) (log : List (Move p π × Sent p π)) (o : List Fq) : Prop :=
  ∃ G ⊆ D, ∃ val : Party p → List Fq, #G = 2 * f + 1 ∧ (∀ j ∈ G, ∃ y, (.parts (num j) fun _ => some G, y) ∈ log ∧ y.values = val j) ∧
    o = (List.range o.length).map fun x => ∑ j ∈ G, (val j).getD x 0
theorem Parted.mono {c c' : Cfg w Γ H E} {num D f o T} (h : Parted num D f c.log o) (a : After n T c c') : Parted num D f c'.log o :=
  let ⟨G, h1, val, h2, h3, h4⟩ := h; ⟨G, h1, val, h2, fun j hj => let ⟨y, u, v⟩ := h3 j hj; ⟨y, a.logged u, v⟩, h4⟩
theorem all_parts (good : Γ.Good) {c : Cfg w Γ H E} (ok : B.Ok w c.b) (a : B.At (B.proc w U sd) c.s) {v d} (hd : (B.plan w Γ H E U).1 = .sum v d)
    (hv : v.length ≤ 2 ^ 24) : ∃ c', Went B #B.D c c' (B.proc w U sd) ∧ c'.s.disk = c.s.disk ∧ Parted B.num B.D B.com.f c'.log (v.map (eval 0)) := by
  obtain ⟨G, hG, card⟩ := exists_subset_card_eq (ok.listed.ok.2.1.trans ok.quorum)
  have sub : G ⊆ B.com.members := fun j hj => ok.members j (by simp [ok.dealers j (hG hj)])
  have low : ∀ x ∈ v, x.natDegree ≤ 2 * B.com.f := (hd ▸ plan_low good ok U : (Plan.sum v d).Low _).1
  obtain ⟨c', y, z, q⟩ := group (fun _ => rfl) (fun j => .parts (B.num j) fun _ => some G) (fun _ => [])
    (fun j y _ _ => j ∈ G → y.values = (List.range v.length).map (B.part w U G j (v.map (eval (B.com.point j))))) (fun _ _ _ _ _ _ z => z) a
    fun j hj _ _ _ _ e => by simpa only [List.length_map] using step_parts e (place_is good j hd _) (by simpa using hv) hG card
  refine ⟨c', y, by rw [z, Keyed.Witness.flat_nil, List.append_nil], G, hG, _, card, fun j hj => (q j (hG hj)).imp fun _ x => ⟨x.1, x.2 hj⟩,
    List.ext_getElem (by simp) fun x h₁ _ => ?_⟩
  rw [List.length_map] at h₁
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h₁, List.getElem?_eq_getElem h₁,
    Option.map_some, Option.getD_some, Bat.part, List.length_map, sum_add_distrib, pads_cancel ok.listed.ok sub, add_zero]
  exact (Reshare.Committee.sum_weight_eval ok.listed.ok sub ((low _ (List.getElem_mem h₁)).trans_lt (card ▸ Nat.lt_succ_self _))).symm
end Gyre.Records.Typed.Witness
