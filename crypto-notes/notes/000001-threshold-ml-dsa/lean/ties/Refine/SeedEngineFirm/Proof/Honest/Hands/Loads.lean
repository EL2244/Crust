import Refine.SeedEngineFirm.Proof.Honest.Hands.Make
import Refine.SeedEngineFirm.Proof.Sheet.Run.Bits
/-! # The rows of vectors on bits and modulo 2^17 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof Refine.SeedEngineFirm.Proof.Sheet
open Run (Online Staged Carries Kind)
variable {ι α β R : Type} [CommRing R] {A : ℕ} {B : Plan} {x : ℕ → Mem} {word : ℕ → ℕ → ℕ → Vec} {j : ℕ} {views : Slice (Array U8 64#usize)}
  {msg : ℕ → ℕ → Bytes} {check : Option ℕ} {ld : Load} {st : store.Store} {a : ℕ}

/-- The scene of holder l, and one with no points. -/
abbrev scene (B : Plan) (x : ℕ → Mem) (j : ℕ) (views : Slice (Array U8 64#usize)) (msg : ℕ → ℕ → Bytes) (word : ℕ → ℕ → ℕ → Vec) (check : Option ℕ)
    (l : ℕ) : Scene := ⟨B, x l, j, views, msg l, some (word l), check⟩
def bare (B : Plan) (j : ℕ) (views : Slice (Array U8 64#usize)) (check : Option ℕ) : Scene :=
  ⟨B, ⟨noVecs, noVecs, noVecs, noVecs, []⟩, j, views, fun _ => [], none, check⟩
theorem scene_eq (y m u) : let c : Scene := ⟨B, y, j, views, m, some u, check⟩; let b := bare B j views check
    c.factor = b.factor ∧ c.Shared = b.Shared ∧ c.whole = b.whole ∧ c.tests = b.tests ∧ c.commit = b.commit ∧ c.taken = b.taken ∧ c.wanted = b.wanted :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem each_filterMap {P : (ι → β) → Prop} (L : List α) {f : ι → α → Option β}
    (h : ∀ a ∈ L, (∀ l, f l a = none) ∨ ∃ b : ι → β, P b ∧ ∀ l, f l a = some (b l)) : Each P fun l => L.filterMap (f l) := by
  simp only [List.filterMap_eq_flatMap_toList]
  refine Each.flatMap_const _ fun a m => ?_
  rcases h a m with e | ⟨b, hb, e⟩ <;> simp only [e]
  exacts [.nil, .cons hb .nil]

section
variable (T : Cast A B x word) (car : Carries (scene B x j views msg word check a) st ld)
include T car
theorem bit_rows (hr : ld.ring = .Bit) {lin : In A → List K} (hl : Each (At B A (pointE (deg B))) lin) {r : In A → Rows K}
    (h : RowsIn (At B A (pointE (deg B))) r) : RowsIn (At B A (pointE (deg B))) fun l => (scene B x j views msg word check l).bitRows ld (lin l) (r l) := by
  have L := lin_curve (pointE (deg B)) B.terms.f.val A
  simp only [Run.bitRows_eq]
  refine (Each.const _).foldl (T := RowsIn _) ?_ h
  rintro u _ hu ⟨i, -, rfl⟩
  refine rows_append hu ⟨Each.flatMap_const _ fun e he => ?_, hl.getD L.zero i⟩
  simp only [Run.placePairs, (scene_eq ..).1]
  refine Each.flatMap_const _ fun d hd => Each.flatMap_const _ fun b _ => ?_
  obtain ⟨lt, r, -⟩ := car.places e he
  have hd : d ∈ (step B e.1).dot := by simpa using hd
  have left := ((T.plan.place lt).rules.2.2.2.2.2.2.2.2.1 d hd).1.2.2.2.2
  have right := (T.plan.ruled lt).2.right d hd
  have y := T.ks left.1 (.inl (left.2.1.trans (r.trans hr)))
  have z := T.ks right.1 (.inl (right.2.trans (r.trans hr)))
  split
  swap; · exact .nil
  refine each_filterMap _ fun t _ => ?_
  simp only [Run.pairAt, Run.sideAt]
  cases Batch.entryOf d.left .. with
  | none => exact .inl fun _ => rfl
  | some p =>
    cases Batch.entryOf d.right .. with
    | none => exact .inl fun _ => rfl
    | some p' => exact .inr ⟨_, ⟨L.mul _ (y.getD L.zero _), z.getD L.zero _⟩, fun _ => rfl⟩
omit T in
theorem star_wires {n} (hr : ld.ring = .Z n) {y} (hy : y ∈ (ld.places B).filterMap fun a => ((step B a.1).form.bind (·.star)).map (a, ·)) :
    y.1 ∈ ld.places B ∧ (∀ w ∈ [y.2.1.val, y.2.2.val], w ∈ dotWires (step B y.1.1) ++ (step B y.1.1).form.toList.flatMap reads) ∧
    ∃ p, IsWire B y.2.2.val (.Z n) (256 * p) ∧ 256 ∣ (step B y.1.1).count.val ∧ IsWire B y.2.1.val (.Z n) (p * (step B y.1.1).count.val) := by
  obtain ⟨e, he, k⟩ := List.mem_filterMap.1 hy
  obtain ⟨s, k', rfl⟩ := Option.map_eq_some_iff.1 k
  obtain ⟨f, hf, k⟩ := Option.bind_eq_some_iff.1 k'
  obtain ⟨lt, r, -⟩ := car.places e he
  obtain ⟨p, a1, ⟨-, a2⟩ | ⟨a2, -⟩⟩ := ((car.plan.place lt).rules.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f hf).1.1 s k <;> rw [r.trans hr] at *
  · exact ⟨he, by simp [show (step B e.1).form = some f from hf, reads, starWires, k], p, a1, a2⟩
  · simp at a2
theorem star_in {n} (hr : ld.ring = .Z n) (n17 : n.val = 17) {lin : In A → List (Lam 17)} (hl : Each (At B A (pointZ (deg B) 17)) lin) :
    StarIn (At B A (pointZ (deg B) 17)) fun l => (scene B x j views msg word check l).star ld (lin l) := by
  have L := lin_curve (pointZ (deg B) 17) B.terms.f.val A
  have wire {w c} (h : IsWire B w (.Z n) c) := T.ls h.1 (.inl h.2.1) n17
  simp only [StarIn, Scene.star, (scene_eq ..).1]
  refine ⟨⟨_, fun _ => rfl⟩, Each.map_const _ fun i _ => L.add (hl.getD L.zero i) ((Each.const _).sum L ?_), Each.flatMap_const _ fun y hy =>
    Each.map_const _ fun k _ => ⟨⟨_, _, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩, Each.map_const _ fun w hw => ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    dsimp only
    cases c : (step B e.1).form.bind (·.linear) with
    | none => exact L.zero
    | some w =>
      obtain ⟨f, hf, k⟩ := Option.bind_eq_some_iff.1 c
      obtain ⟨lt, r, -⟩ := car.places e he
      have := ((T.plan.place lt).rules.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f hf).1.2.2 w.val (by simp [formWires, k])
      exact L.sum _ fun _ _ => L.mul _ (L.mul _ ((wire (hr ▸ r ▸ this)).getD L.zero _))
  · obtain ⟨-, -, p, -, -, k⟩ := star_wires car hr hy
    exact (((wire k).drop _).take _).map fun _ => L.mul _
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hw)
    obtain ⟨-, -, p, k, -⟩ := star_wires car hr hy
    exact wire k
theorem star_good (ha : a ∈ members A) {n} (hr : ld.ring = .Z n) (lin : List (Lam 17)) : let s := (scene B x j views msg word check a).star ld lin
    Degree s.m ∧ 0 < s.lin.length ∧ (∀ r ∈ s.rights, 0 < r.length ∧ 256 ∣ r.length) ∧
    ∀ a ∈ s.lefts, a.1 + 256 ≤ s.m * s.lin.length ∧ a.2.1 < s.rights.length ∧ a.2.2.length = (s.rights.getD a.2.1 []).length := by
  have long {y} (hy : y ∈ (ld.places B).filterMap fun a => ((step B a.1).form.bind (·.star)).map (a, ·)) : ∃ p, 0 < p ∧
      (((x a).points y.2.2.val).ls 17).length = 256 * p ∧ (node B y.2.2.val).count.val = 256 * p ∧ 256 ∣ (step B y.1.1).count.val ∧
      (((x a).points y.2.1.val).ls 17).length = p * (step B y.1.1).count.val ∧ (node B y.2.1.val).count.val = p * (step B y.1.1).count.val := by
    obtain ⟨m, t, p, k1, k2, k3⟩ := star_wires car hr hy
    have := (T.plan.laid.toFramed.nodes _ k1.1).2.1
    exact ⟨p, by rw [k1.2.2] at this; omega, (T.long k1.1 k1.2.1 ha (car.there _ m _ (t _ (by simp)))).trans k1.2.2, k1.2.2, k2,
      (T.long k3.1 k3.2.1 ha (car.there _ m _ (t _ (by simp)))).trans k3.2.2, k3.2.2⟩
  simp only [Scene.star, List.length_map, List.length_range]
  refine ⟨(degree_of T.plan.laid.terms).1, car.count.1, fun r m => ?_, fun b m => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 m
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hw)
    obtain ⟨p, p0, k, -⟩ := long hy
    rw [k]; exact ⟨by omega, Dvd.intro _ rfl⟩
  obtain ⟨y, hy, m⟩ := List.mem_flatMap.1 m
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
  obtain ⟨p, p0, k1, k2, ⟨c, k3⟩, k4, k5⟩ := long hy
  have room := (car.places _ (star_wires car hr hy).1).2.2.2
  rw [if_pos (.inr ⟨n, hr⟩)] at room
  have hk : k < c := by
    have := List.mem_range.1 hk
    rwa [k5, k2, k3, show p * (256 * c) = 256 * p * c by ring, Nat.mul_div_cancel_left _ (by omega)] at this
  have at' := List.idxOf_lt_length_iff.2 (List.mem_eraseDups.2 (List.mem_map_of_mem (f := (·.2.2)) hy))
  refine ⟨by dsimp only at room ⊢; omega, at', ?_⟩
  have := Nat.mul_le_mul_right (256 * p) hk
  rw [List.getD_eq_getElem _ _ (by simpa using at'), List.getElem_map, List.getElem_idxOf, k1, List.length_map, List.length_take, List.length_drop,
    k2, k4, k3, show p * (256 * c) = c * (256 * p) by ring]
  rw [Nat.succ_mul] at this; omega
end

end Refine.SeedEngineFirm.Honest.Hold
