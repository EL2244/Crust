import Refine.SeedEngineFirm.Proof.SearchEnds.Desk
import Refine.SeedEngineFirm.Proof.HonestSearch.Row
import Refine.SeedEngineFirm.Proof.HonestSearch.Bundles
import Refine.SeedEngineFirm.Proof.Dispute.Bounds.Answers
/-! # Elements of bundles, covers and pads -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
open SeedEngineFirm.Proof.Vectors (IsBundle)
variable {P : Plan} {l : Load} {S : List (ℕ × ℕ × ℕ)} {most e : ℕ}

theorem mem_entries (B : IsBundle P l S most) {x} : x ∈ entries P l e ↔ ∃ a ∈ S, ∃ b < eachOf P l.ring,
    (a.2.2 ≤ b * l.count + e ∧ b * l.count + e < a.2.2 + (step P a.1).count.val) ∧ (a.2.1, b, a.1, b * l.count + e - a.2.2) = x := by
  simp only [entries, B.carry, List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some, Option.some.injEq, eachOf]
/-- The places in one element differ in their slot or their coordinate. -/
theorem entries_apart (B : IsBundle P l S most) : (entries P l e).Pairwise fun x y => ¬ (x.1 = y.1 ∧ x.2.1 = y.2.1) := by
  simp only [entries, B.carry]
  refine List.pairwise_flatMap.2 ⟨fun a _ => List.pairwise_filterMap.2 (List.pairwise_lt_range.imp fun lt x hx y hy => ?_), ?_⟩
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
    rw [← hx.2, ← hy.2]
    exact fun k => lt.ne k.2
  refine List.pairwise_iff_getElem.2 fun j k hj hk lt x hx y hy => ?_
  simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
  obtain ⟨b, -, h1, rfl⟩ := hx
  obtain ⟨b', -, h2, rfl⟩ := hy
  rintro ⟨e1, rfl⟩
  have := before_le (S.take k) (fun a => (step P a.1).count.val) (p := (·.2.1 = S[j].2.1)) (q := (·.2.1 = S[k].2.1)) (i := j)
    (fun a h => by rwa [← show S[j].2.1 = S[k].2.1 from e1]) (by simp; omega) (by simpa [hj, lt] using e1)
  rw [List.take_take, min_eq_left lt.le, getElem!_pos (S.take k) j (by simp; omega), List.getElem_take] at this
  have a1 := B.lanes j hj
  have a2 := B.lanes k hk
  unfold SeedEngineFirm.Proof.Vectors.lanesOf at a1 a2
  dsimp only at h2
  omega
theorem mapIdx_idx {α : Type} (U : ℕ) (F : ℕ → ℕ → α) : (listed U).mapIdx F = (listed U).map fun a => F ((listed U).idxOf a) a :=
  List.ext_getElem (by simp) fun k h _ => by simp [(listed_nodup U).idxOf_getElem]
theorem zip_sum {α : Type} [Inhabited α] (f : α → R) {a : List α} {b : List R} (h : b.length = a.length) :
    (List.zipWith (f · * ·) a b).sum = ∑ k ∈ range a.length, f a[k]! * b.getD k 0 := by
  rw [← range_sum']
  exact congrArg _ (List.ext_getElem (by simp [h]) fun k hk _ => by
    simp only [List.length_zipWith, lt_min_iff] at hk; simp [hk.1, hk.2])
theorem tagged {α β γ : Type} {f : α → β → Option γ} : ∀ {l : List α} {m : List β} {r}, m.length = l.length →
    (l.zip m).mapM (fun a => (f a.1 a.2).map fun y => (a.1, a.2, y)) = some r → r.map (·.1) = l ∧ ∀ a ∈ r, f a.1 a.2.1 = some a.2.2
  | [], _, _, _, e => by obtain rfl := Option.some.inj e; simp
  | a :: l, b :: m, r, h, e => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨y, e1, rfl⟩, u, e, rfl⟩ := e
    obtain ⟨k1, k2⟩ := tagged (by simpa using h) e
    exact ⟨by simp [k1], by simpa [e1] using k2⟩
theorem take_small {x y} (h : C.take False x = some y) : Small C y := by
  simp only [Dead.take, if_false] at h
  split at h <;> cases h
  exact ⟨_, by simp, ‹_ ∧ _›.2, rfl⟩
/-- An answer on pads that reads. -/
theorem said_facts {α : Type} {all : List α} {own : List ℕ} {size : ℕ → ℕ} {value : ℕ → Bytes → Option R} {x u}
    (h : ((pieces (all.map (fun _ => C.size False) ++ own.map size) x).bind fun b => ((b.take all.length).mapM (C.take False)).bind fun parts =>
      ((own.zip (b.drop all.length)).mapM fun a => (value a.1 a.2).map fun y => (a.1, a.2, y)).map (parts, ·)) = some u) :
    u.1.length = all.length ∧ (∀ y ∈ u.1, Small C y) ∧ u.2.map (·.1) = own ∧ ∀ a ∈ u.2, value a.1 a.2.1 = some a.2.2 := by
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨b, e1, parts, e2, r, e3, rfl⟩ := h
  have := pieces_length e1
  simp only [List.length_append, List.length_map] at this
  obtain ⟨k1, k2⟩ := mapM_some e2
  exact ⟨by rw [k1, List.length_take]; omega, fun y m => let ⟨_, e⟩ := k2 y m; take_small e, tagged (by rw [List.length_drop]; omega) e3⟩
theorem key_mem (E : Tame C P) (K : Known P C) {r p c i B rid g b y} (hr : C.narrow r) (e : (Carrier.load c).ring = r)
    (h : keyValue C r (siteOf P rid g p c i B) b = some y) : y ∈ E.J := by
  have one : r = .Residue ∨ r = .Short → (siteOf P rid g p c i B).count = 1 := by rintro (rfl | rfl) <;> simp [siteOf, offsets, e, classOf]
  cases K <;> first | obtain rfl : r = _ := hr | obtain ⟨_, rfl, -⟩ := hr
  all_goals
    simp only [keyValue, one, true_or, or_true, lt_self_iff_false, if_false, Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h
    exact E.coords _
/-- The two members of a pair add their pad with opposite signs. -/
theorem pair_signs {B : ℕ} (hB : B < 2 ^ 32) (two : (members B).card = 2) : ∑ j ∈ members B, (if B % 2 ^ j ≠ 0 then -1 else 1 : R) = 0 := by
  obtain ⟨a, b, ne, e⟩ := card_eq_two.1 two
  obtain ⟨k, hk, rfl⟩ := pair_of_two hB two (j := a) (by simp [e])
  have : k ∈ SeedEngine.members (2 ^ a + 2 ^ k) := mem_members.2 ⟨(Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.le_add_left ..).trans_lt hB), pair_bit hk⟩
  obtain rfl : k = b := by simpa [e, hk] using this
  rw [e, sum_pair ne]
  simp only [pair_low hk, add_comm (2 ^ k) _ ▸ pair_low hk.symm]
  rcases lt_or_gt_of_ne ne with c | c <;> simp [c, c.le]

variable (h : Setting C I v len log A) (E : Tame C v.P) {σ : ℕ × ℕ} (hσ : 1 ≤ σ.2 ∧ σ.1 + σ.2 ≤ v.P.terms.slots.val ∧ σ.2 ≤ span v.P) {s : ℕ}
  (hs : s ∈ Ico σ.1 (σ.1 + σ.2))
include h E hσ hs
/-- The weights at slot s read a curve under the indicator of slot u. -/
theorem spill {u g γ} (hu : u ∈ Ico σ.1 (σ.1 + σ.2)) (k : On C v.P u (2 * v.P.terms.f.val) g γ) : ∑ j ∈ members (preparers v.P),
    C.weight v.P.terms (preparers v.P) j s * (C.pick (indicatorAt v.P.terms σ j u) * g j) = if u = s then γ else 0 := by
  have ind := E.L.indicator (U := preparers v.P) hσ.2.1 hu hs
  rw [E.pt h.alg, E.sl h.alg, E.pick] at ind
  have cd : span v.P + 2 * v.P.terms.f.val = (members (preparers v.P)).card := h.firm.senders.2.2.2.2.1
  split
  · subst u
    simpa using interp h.alg h.staffed (Subset.refl _) (ind.mul k) (by omega)
  · obtain ⟨_, k⟩ := k.elsewhere (C.slot v.P.terms s)
    simpa [*] using interp h.alg h.staffed (Subset.refl _) (ind.mul k) (by omega)
/-- The weights of a key for covers vanish at the slots of its bundle. -/
theorem cover_zero {B} (hB : B ∈ crewSets v.P.terms (preparers v.P)) : ∑ j ∈ members (preparers v.P), C.weight v.P.terms (preparers v.P) j s *
    (if B.testBit j then C.pick (zerosAt v.P.terms σ none ((preparers v.P).ldiff B) (holderAt (deg v.P) j)) else 0) = 0 := by
  have cd : span v.P + 2 * v.P.terms.f.val = (members (preparers v.P)).card := h.firm.senders.2.2.2.2.1
  have c := (Honest.Round.crew_set h.all_lt hB).2
  have a1 := Batch.OnCurve.prod ((Ico σ.1 (σ.1 + σ.2)).filter (some · ≠ none)) fun u _ =>
    Batch.OnCurve.line C.point (C.slot v.P.terms s) (preparers v.P) (C.slot v.P.terms u) 1
  have a2 := Batch.OnCurve.prod (members ((preparers v.P).ldiff B)) fun u _ =>
    Batch.OnCurve.line C.point (C.slot v.P.terms s) (preparers v.P) (C.point u) 1
  have := card_filter_le (Ico σ.1 (σ.1 + σ.2)) (some · ≠ none)
  rw [Nat.card_Ico] at this
  have k := interp h.alg h.staffed (Subset.refl _) (a1.mul a2) (by omega)
  rw [prod_eq_zero (mem_filter.2 ⟨hs, nofun⟩) (by rw [sub_self, zero_mul]), zero_mul] at k
  refine (sum_congr rfl fun j hj => congrArg _ ?_).trans k
  simp only [E.zeros h.alg, h.alg.picks.1, mul_one]
  split
  · rfl
  · next c => rw [prod_eq_zero (s := members _) (i := j) (by simpa [mem_members, Nat.testBit_ldiff, c] using hj) (sub_self _), mul_zero]

end Refine.SeedEngineFirm.Dispute.Ends
