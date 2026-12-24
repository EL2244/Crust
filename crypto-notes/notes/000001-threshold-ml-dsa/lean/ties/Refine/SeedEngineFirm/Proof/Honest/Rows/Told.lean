import Refine.SeedEngineFirm.Proof.Honest.Rows.Adds
import Refine.SeedEngineFirm.Proof.Honest.Track.Levels
/-! # The rows of the levels, of Open and of the tally in one ring -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Account (Each Adds Tri PartsIn linAdds)
open Track (Sited small_facts whole_facts entry_eq ring_small ring_whole lanes_small)
open Slots (TestOk LineOk)
open Refine.SeedEngine.Batch.Check.Proof (dot_getD dot_append error_eq dotPlain)
open Prove (Rows at')
open Finset (range)
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P : Plan} {t : Test} {y : Tri → Mem} {j : ℕ} {a b : Rows R} {sp : List (ℕ × R)}

theorem prods_each {f : Tri → List (R × R)} (h : Each (Hold.PairIn Adds) f) : Prods (f .one) (f .two) ((f .sum).map fun p => p.1 * p.2).sum := by
  obtain ⟨L, hL, rfl⟩ := h
  refine ⟨by simp, congrArg _ ?_⟩
  rw [List.zipWith_map, List.zipWith_self, List.map_map, List.map_map]
  exact List.map_congr_left fun u hu => by
    obtain ⟨h1, h2⟩ := hL u hu
    simp only [Function.comp, show (u .sum).1 = _ from h1, show (u .sum).2 = _ from h2]
/-- The rows of one level. -/
theorem level_good {k} {cs : Tri → List (Check.Parts R)} (hc : Each (PartsIn Adds) cs) {σ : Tri → ℕ → Claims R} (hσ : ∀ l, σ l k = still (cs l))
    (wide : P.parties.wide = P.parties.preparers) (unit : IsUnit (at' C P j 0)) {rest : Tri → ℕ → List R}
    (mask : ∀ n, Adds fun l => ((step P (nats t.levels.val)[k]!).mask.elim [] fun a => C.values ((y l).points a.val)).getD n 0)
    (h : ∀ n < 2 * blocks t k - 2, (rest .one k).getD n 0 + (rest .two k).getD n 0 = -(at' C P j 0 * ((Slots.values C P t (still (cs .sum)) (y .sum) k j).getD n 0 -
      ((step P (nats t.levels.val)[k]!).mask.elim [] fun a => C.values ((y .sum).points a.val)).getD n 0))) (g : Good a b sp) :
    Good ((Prove.level C P t (y .one) j (σ .one) (rest .one) k).foldl Rows.append a) ((Prove.level C P t (y .two) j (σ .two) (rest .two) k).foldl Rows.append b) sp := by
  let F (m : ℕ) (l : Tri) := ((cs l).mapIdx fun s p => (List.range (p.size C.toChecks (blocks t k))).map fun i =>
    (at' C P j s * SeedEngine.fold C.nodes (blocks t k) (p.size C.toChecks (blocks t k)) ((p.laid C.toChecks (blocks t k)).X ()) (C.nodes m) i,
      SeedEngine.fold C.nodes (blocks t k) (p.size C.toChecks (blocks t k)) ((p.laid C.toChecks (blocks t k)).Y ()) (C.nodes m) i)).flatten
  simp only [Prove.level, hσ, mapIdx_still]
  refine good_map g _ (φ := fun m => ((F m .sum).map fun p => p.1 * p.2).sum) fun m hm => ⟨prods_each (f := F m) ?_, ?_⟩
  · refine Hold.each_flatten (Hold.each_mapIdx hc fun s p hp => ?_)
    obtain ⟨⟨n, hn⟩, X, Y⟩ := Hold.parts_laid hp linAdds C.toChecks (blocks t k)
    simp only [hn]
    refine Each.map_const _ fun _ _ => ⟨?_, ?_⟩ <;> simp only [SeedEngine.fold]
    exacts [linAdds.mul _ (linAdds.sum _ fun _ _ => linAdds.mul _ (X _)), linAdds.sum _ fun _ _ => linAdds.mul _ (Y _)]
  have hm := List.mem_range'_1.1 hm
  have v : at' C P j 0 * (Slots.values C P t (still (cs .sum)) (y .sum) k j).getD (m - 1) 0 = ((F m .sum).map fun p => p.1 * p.2).sum := by
    simp only [Slots.values, mapIdx_still, F, List.map_flatten, List.sum_flatten, List.getD_eq_getElem?_getD (l := List.map _ (List.range _)), List.getElem?_map,
      List.getElem?_range (show m - 1 < 2 * blocks t k - 2 by omega), Option.map_some, Option.getD_some, wide]
    rw [← List.map_id (List.mapIdx ..), ← List.sum_map_mul_left]
    refine congrArg List.sum (List.ext_getElem (by simp) fun s _ _ => ?_)
    simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, ← Finset.sum_range_list, Function.comp, id]
    rw [Track.values_getD _ _ (Finset.mem_Ico.2 ⟨hm.1, by omega⟩), SeedEngine.Triple.part, SeedEngine.inner, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Ring.mul_inverse_cancel _ unit
    unfold at' preparers at this ⊢
    exact (fun w i u x y h => by linear_combination u * x * y * h : ∀ w i u x y : R, w * i = 1 → w * (x * y * (u * i)) = u * x * y) _ _ _ _ _ this
  have := h (m - 1) (by omega)
  have m' := mask (m - 1)
  unfold Adds at m'
  dsimp only at m' ⊢
  rw [← v]
  linear_combination this + at' C P j 0 * m'
theorem levels_good {n} {σ : Tri → ℕ → Claims R} {rest : Tri → ℕ → List R} (h : ∀ k < n, ∀ a b : Rows R, Good a b sp → Good
    ((Prove.level C P t (y .one) j (σ .one) (rest .one) k).foldl Rows.append a) ((Prove.level C P t (y .two) j (σ .two) (rest .two) k).foldl Rows.append b) sp)
    (g : Good a b sp) : Good (Prove.levels C P t (y .one) j (σ .one) (rest .one) n a) (Prove.levels C P t (y .two) j (σ .two) (rest .two) n b) sp := by
  unfold Prove.levels
  induction n with
  | zero => exact g
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append]
    exact h n (by omega) _ _ (ih fun k hk => h k (by omega))
omit [CommRing R] in
theorem mem_inputs {cs : List (Check.Parts R)} {n} {B : List (Wire × ℕ)} {u} : u ∈ inputsIn t cs n B ↔ ∃ k, ∃ h : k < B.length, u.2 = n + k ∧
    (formedIn t cs).findIdx? (·.2 = B[k].2) = some u.1 := by
  simp only [inputsIn, List.mem_filterMap, Option.map_eq_some_iff]
  refine ⟨fun ⟨⟨b, i⟩, hb, m, e, q⟩ => ?_, fun ⟨k, hk, e, q⟩ => ⟨(B[k], n + k), List.mem_zipIdx_iff_le_and_getElem?_sub.2 (by simp [hk]), u.1, q, by rw [← e]⟩⟩
  obtain ⟨le, z⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.1 hb
  obtain ⟨lt, z⟩ := List.getElem?_eq_some_iff.1 z
  subst q
  exact ⟨i - n, lt, by dsimp only at *; omega, by rwa [z]⟩
theorem blinds_facts (l : List (Option Wire)) : ((blindsIn l.zipIdx).map (·.2)).Nodup ∧ (∀ b ∈ blindsIn l.zipIdx, l[b.2]? = some (some b.1)) ∧
    ∀ s a, l[s]? = some (some a) → (a, s) ∈ blindsIn l.zipIdx := by
  refine ⟨List.Nodup.sublist ?_ (List.zipIdx_map_snd 0 l ▸ List.nodup_range'), fun b hb => ?_, fun s a e => List.mem_filterMap.2
    ⟨(some a, s), List.mem_zipIdx_iff_getElem?.2 e, rfl⟩⟩
  · unfold blindsIn
    generalize l.zipIdx = L
    induction L with
    | nil => simp
    | cons c L ih => obtain ⟨_ | w, s⟩ := c; exacts [ih.cons _, ih.cons_cons _]
  · obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hb
    obtain ⟨w, q, rfl⟩ := Option.map_eq_some_iff.1 e
    exact q ▸ List.mem_zipIdx_iff_getElem?.1 hc
theorem blinded_eq (x : Mem) (l : List (Option Wire)) (part : ℕ → R) :
    Slots.blinded C P x j l part = ((blindsIn l.zipIdx).map fun b => at' C P j b.2 * head C x b.1 * part b.2).sum := by
  rw [Slots.blinded, List.mapIdx_eq_zipIdx_map, blindsIn]
  generalize l.zipIdx = L
  induction L with
  | nil => rfl
  | cons c L ih => obtain ⟨_ | w, s⟩ := c <;> simp [ih, at', mul_assoc]
/-- The rows after the levels. E s is the part of slot s in the sum of the rows. -/
theorem tally_good {cs : Tri → List (Check.Parts R)} (hc : Each (PartsIn Adds) cs) {rest : Tri → ℕ → List R} {o E : ℕ → R}
    (bl : (∀ a ∈ t.lasts.val, Adds fun l => head C (y l) a.blind) ∧ ∀ a, some a ∈ t.rows.val → Adds fun l => head C (y l) a)
    (hE : ∀ s, E s = if t.lasts.val = [] then (cs .sum)[s]?.elim 0 fun p => dot p.xw p.yw - p.z else partIn t (cs .sum) o s)
    (has : t.lasts.val = [] → ∀ s : ℕ, ∀ p : Check.Parts R, p ∈ (cs .sum)[s]? → p.xw ≠ [] → ∃ a, t.rows.val[s]? = some (some a))
    (h1 : ∀ a ∈ t.lasts.val.zipIdx, (rest .one (t.levels.val.length + a.2)).getD 0 0 + (rest .two (t.levels.val.length + a.2)).getD 0 0 =
      -(at' C P j a.1.slot.val * firstIn (cs .sum) (·.xw) a.1.slot.val))
    (h2 : (rest .one (t.levels.val.length + t.lasts.val.length)).getD 0 0 + (rest .two (t.levels.val.length + t.lasts.val.length)).getD 0 0 =
      -((t.lasts.val.zipIdx.map fun a => at' C P j a.1.slot.val * (head C (y .sum) a.1.blind * (firstIn (cs .sum) (·.xw) a.1.slot.val - o a.2))).sum +
        Slots.blinded C P (y .sum) j t.rows.val E)) (g : Good a b sp) :
    Good (Prove.tally C P t (y .one) j (rest .one) (cs .one) o false a) (Prove.tally C P t (y .two) j (rest .two) (cs .two) o true b) sp := by
  have X (s : ℕ) : Adds fun l => firstIn (cs l) (·.xw) s := Hold.each_elim hc linAdds.zero (fun _ h => h.2.1.getD linAdds.zero 0) s
  have Y (s : ℕ) : Adds fun l => firstIn (cs l) (·.yw) s := Hold.each_elim hc linAdds.zero (fun _ h => h.2.2.1.getD linAdds.zero 0) s
  have Z (s : ℕ) : Adds fun l => (cs l)[s]?.elim 0 (·.z) := Hold.each_elim hc linAdds.zero (fun _ h => h.2.2.2) s
  have pt (s : ℕ) : Adds fun l => partIn t (cs l) o s := linAdds.sub ((Each.const (t.lasts.val.zipIdx.filter (·.1.slot.val = s))).sum linAdds
    (f := fun l a => o a.2 * firstIn (cs l) (·.yw) s) (by rintro _ ⟨_, -, rfl⟩; exact linAdds.mul _ (Y s))) (Z s)
  obtain ⟨Φ, hΦ, eΦ⟩ : Each (fun a => PartsIn Adds (fun l => (a l).1) ∧ ∃ n, ∀ l, (a l).2 = n) fun l => formedIn t (cs l) := by
    unfold formedIn
    split
    · refine Hold.each_filter hc.zipIdx fun a h => ?_
      obtain ⟨n, hn⟩ := h.1.2.1.length
      exact ⟨decide (n ≠ 0), fun l => by rw [← hn l]; simp⟩
    · exact .nil
  replace eΦ (l) : formedIn t (cs l) = Φ.map (· l) := congrFun eΦ l
  have inp (l n B) : inputsIn t (cs l) n B = inputsIn t (cs .sum) n B := by
    have (s : ℕ) : (formedIn t (cs l)).findIdx? (·.2 = s) = (formedIn t (cs .sum)).findIdx? (·.2 = s) := by
      rw [eΦ, eΦ, List.findIdx?_map, List.findIdx?_map]
      clear eΦ
      induction Φ with
      | nil => rfl
      | cons u Φ ih =>
        obtain ⟨-, n, hn⟩ := hΦ u (by simp)
        simp only [List.findIdx?_cons, Function.comp, hn, ih fun v hv => hΦ v (by simp [hv])]
    simp only [inputsIn, this]
  have row (u) (hu : u ∈ Φ) : ((u .one).1.xw.zip (u .one).1.yw).length = ((u .two).1.xw.zip (u .two).1.yw).length ∧ plus ((u .one).1.xw.zip (u .one).1.yw, -(u .one).1.z)
      ((u .two).1.xw.zip (u .two).1.yw, -(u .two).1.z) = ((u .sum).1.xw.zip (u .sum).1.yw, -(u .sum).1.z) := by
    obtain ⟨⟨-, a1, a2, a3⟩, -⟩ := hΦ u hu
    obtain ⟨K, hK, e⟩ := a1.zipWith a2 (T := Hold.PairIn Adds) (f := Prod.mk) fun _ _ p q => ⟨p, q⟩
    replace e (l) : (u l).1.xw.zip (u l).1.yw = K.map (· l) := congrFun e l
    simp only [e, plus, List.length_map, List.zipWith_map, List.zipWith_self, true_and, show (u .sum).1.z = _ from a3, neg_add]
    exact congrArg (·, _) (List.map_congr_left fun v hv => Prod.ext (hK v hv).1.symm (hK v hv).2.symm)
  have early : List.Forall₂ (fun y z => y.1.length = z.1.length) (earlyRows C P t j (rest .one) (cs .one)) (earlyRows C P t j (rest .two) (cs .two)) := by
    simp only [earlyRows, eΦ, List.map_map]
    refine List.rel_append ?_ ?_ <;> rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exacts [fun u hu => (row u hu).1, fun _ _ => rfl]
  have sum : List.zipWith plus (earlyRows C P t j (rest .one) (cs .one)) (earlyRows C P t j (rest .two) (cs .two)) =
      (formedIn t (cs .sum)).map (fun p => (p.1.xw.zip p.1.yw, -p.1.z)) ++ t.lasts.val.zipIdx.map fun _ => ([], 0) := by
    simp only [earlyRows, eΦ, List.map_map]
    rw [List.zipWith_append (by simp), List.zipWith_map, List.zipWith_map, List.zipWith_self, List.zipWith_self]
    refine congrArg₂ _ (List.map_congr_left fun u hu => (row u hu).2) (List.map_congr_left fun u hu => Prod.ext rfl ?_)
    have := X u.1.slot.val
    unfold Adds at this
    dsimp only [plus] at this ⊢
    linear_combination h1 u hu - at' C P j u.1.slot.val * this
  have off (r : List (List (R × R) × R)) : (r.flatMap (·.1)).length = (r.map (·.1.length)).sum := List.length_flatMap
  have off1 := map_of_rel early fun _ _ c => c
  obtain ⟨B1, B2, B3⟩ := blinds_facts t.rows.val
  generalize hB : blindsIn t.rows.val.zipIdx = B at *
  have last : plus (lastRow C P t (y .one) j (rest .one) (cs .one) o false) (lastRow C P t (y .two) j (rest .two) (cs .two) o true) =
      (t.lasts.val.zipIdx.map (fun a => (at' C P j a.1.slot.val * head C (y .sum) a.1.blind, firstIn (cs .sum) (·.xw) a.1.slot.val - o a.2)) ++
        B.map fun b => (at' C P j b.2 * head C (y .sum) b.1, partIn t (cs .sum) o b.2),
      (rest .one (t.levels.val.length + t.lasts.val.length)).getD 0 0 + (rest .two (t.levels.val.length + t.lasts.val.length)).getD 0 0) := by
    simp only [plus, lastRow, hB]
    rw [List.zipWith_append (by simp), List.zipWith_map, List.zipWith_map, List.zipWith_self, List.zipWith_self]
    refine congrArg (·, _) (congrArg₂ _ (List.map_congr_left fun u hu => ?_) (List.map_congr_left fun u hu => ?_))
    · rw [show head C (y .sum) _ = _ from bl.1 u.1 (List.fst_mem_of_mem_zipIdx hu), show firstIn (cs .sum) _ _ = _ from X _]
      simp [mul_add, add_sub_assoc]
    · rw [show head C (y .sum) _ = _ from bl.2 u.1 (List.mem_of_getElem? (B2 u hu)), show partIn t (cs .sum) _ _ = _ from pt _, mul_add]
  have fm {n s} (e : (formedIn t (cs .sum)).findIdx? (·.2 = s) = some n) : ∃ h : n < (formedIn t (cs .sum)).length, (formedIn t (cs .sum))[n].2 = s := by
    obtain ⟨h, q, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    exact ⟨h, by simpa using q⟩
  have at' {p} (hp : p ∈ formedIn t (cs .sum)) : t.lasts.val = [] ∧ (cs .sum)[p.2]? = some p.1 ∧ p.1.xw ≠ [] := by
    unfold formedIn at hp
    split at hp
    exacts [⟨‹_›, List.mem_zipIdx_iff_getElem?.1 (List.mem_of_mem_filter hp), by simpa using (List.mem_filter.1 hp).2⟩, absurd hp List.not_mem_nil]
  have nd : ((formedIn t (cs .sum)).map (·.2)).Nodup := by
    unfold formedIn
    split
    exacts [(List.zipIdx_map_snd 0 (cs .sum) ▸ List.nodup_range').sublist (List.filter_sublist.map _), .nil]
  have find {n} (h : n < (formedIn t (cs .sum)).length) : (formedIn t (cs .sum)).findIdx? (·.2 = (formedIn t (cs .sum))[n].2) = some n :=
    List.findIdx?_eq_some_iff_getElem.2 ⟨h, by simp, fun i hi c => hi.ne ((List.Nodup.getElem_inj_iff nd (hi := by simpa using hi.trans h)
      (hj := by simpa using h)).1 (by simpa using c))⟩
  have le : (formedIn t (cs .sum)).length + t.lasts.val.length = (earlyRows C P t j (rest .one) (cs .one)).length := by simp [earlyRows, eΦ]
  rw [tally_eq, tally_eq, inp, inp .two, hB, off, off, ← off1]
  refine (by simpa using g.cat · : Good (block ..) (block ..) [] → _) (good_inputs (List.rel_append early (.cons (by simp [lastRow]) .nil)) (fun u hu => ?_) ?_)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    obtain ⟨k, hk, e, q⟩ := mem_inputs.1 hv
    obtain ⟨lt, -⟩ := fm q
    simp [lastRow, hB, e]; omega
  rw [List.zipWith_append early.length_eq, List.zipWith_cons_cons, List.zipWith_nil_left, last, show ((earlyRows C P t j (rest .one) (cs .one)).map (·.1.length)).sum =
    ((List.zipWith plus (earlyRows C P t j (rest .one) (cs .one)) (earlyRows C P t j (rest .two) (cs .two))).flatMap (·.1)).length by
      rw [off, List.map_zipWith]
      refine congrArg _ (List.ext_getElem (by simp [early.length_eq]) fun i h1 h2 => ?_)
      simpa [plus] using ((List.forall₂_iff_get.1 early).2 i (by simpa using h1) (early.length_eq ▸ by simpa using h1)).le, sum]
  have inj {i k} (hi : i < B.length) (hk : k < B.length) (e : B[i].2 = B[k].2) : i = k :=
    (List.Nodup.getElem_inj_iff B1 (hi := by simpa using hi) (hj := by simpa using hk)).1 (by simpa using e)
  have pw : (inputsIn t (cs .sum) t.lasts.val.length B).Pairwise fun u v => u.2 < v.2 := by
    refine List.Pairwise.filterMap _ (R := fun u v : (Wire × ℕ) × ℕ => u.2 < v.2) (fun u v c p hp q hq => ?_)
      (List.pairwise_map.1 (List.zipIdx_map_snd _ B ▸ List.pairwise_lt_range'))
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact c
  refine nil_last _ _ _ (List.pairwise_map.2 (pw.imp_of_mem fun hu hv c e => ?_)) (List.pairwise_map.2 (pw.imp ne_of_lt)) (fun u hu => ?_) (fun i hi => ?_)
    (fun k => if k < t.lasts.val.length then ((t.lasts.val.zipIdx.map fun a => firstIn (cs .sum) (·.xw) a.1.slot.val - o a.2).getD k 0)
      else E ((B.map (·.2)).getD (k - t.lasts.val.length) 0)) (fun u hu => ?_) (fun k hk n => ?_) ?_
  · obtain ⟨i, hi, e1, q1⟩ := mem_inputs.1 hu
    obtain ⟨k, hk, e2, q2⟩ := mem_inputs.1 hv
    obtain ⟨_, z1⟩ := fm q1
    obtain ⟨_, z2⟩ := fm q2
    have := inj hi hk (by rw [← z1, ← z2]; simp only [e])
    omega
  · obtain ⟨k, hk, e, q⟩ := mem_inputs.1 hu
    obtain ⟨lt, -⟩ := fm q
    simp [e]; omega
  · by_cases c : i < (formedIn t (cs .sum)).length
    · obtain ⟨a1, a2, a3⟩ := at' (List.getElem_mem c)
      obtain ⟨w, hw⟩ := has a1 _ _ a2 a3
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem (B3 _ _ hw)
      exact .inl (List.mem_map.2 ⟨(i, _), mem_inputs.2 ⟨k, hk, rfl, by rw [e]; exact find c⟩, rfl⟩)
    · exact .inr (by simp [List.getElem_append_right, Nat.le_of_not_lt c, worth])
  · obtain ⟨k, hk, e, q⟩ := mem_inputs.1 hu
    obtain ⟨lt, z⟩ := fm q
    obtain ⟨a1, a2, -⟩ := at' (List.getElem_mem lt)
    simp only [e, Nat.add_sub_cancel_left, Nat.not_lt_of_le (Nat.le_add_right ..), if_false, hE, a1, if_true]
    simp [hk, lt, ← z, a2, worth, dot, List.zip, List.map_zipWith, sub_eq_add_neg]
  · split
    · simp [List.getElem?_append_left, *]
    rename_i c
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    have hk : k < B.length := by simpa using hk
    have e : (formedIn t (cs .sum)).findIdx? (·.2 = B[k].2) = none := Option.eq_none_iff_forall_not_mem.2 fun m hm =>
      n (List.mem_map.2 ⟨(m, _), mem_inputs.2 ⟨k, hk, rfl, hm⟩, rfl⟩)
    simp only [Nat.add_sub_cancel_left, hE]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_append_right (show (List.map _ t.lasts.val.zipIdx).length ≤
      t.lasts.val.length + k by simp), List.length_map, List.length_zipIdx, Nat.add_sub_cancel_left, Option.map_some, Option.getD_some]
    split
    swap
    · rfl
    rename_i l
    simp only [partIn, l, List.zipIdx_nil, List.filter_nil, List.map_nil, List.sum_nil]
    cases q : (cs .sum)[B[k].2]? with
    | none => simp
    | some p =>
      have : p.xw = [] := by_contra fun c => by
        simpa using List.findIdx?_eq_none_iff.1 e (p, B[k].2) (by simp [formedIn, l, c, List.mem_zipIdx_iff_getElem?, q])
      simp [this, dot]
  · rw [h2, blinded_eq, hB, List.length_append, Finset.sum_range_add, add_neg_eq_zero]
    simp only [List.length_map, Finset.sum_range_list]
    congr 2 <;> refine List.ext_getElem (by simp) fun k h _ => ?_
    · have : k < t.lasts.val.length := by simpa using h
      simp [this, List.getElem?_append_left, mul_assoc]
    · have : k < B.length := by simpa using h
      simp [this, List.getElem?_append_right]

end Refine.SeedEngineFirm.Honest.Rows
