import Refine.SeedEngine.Proof.OnSlots.Places
import Refine.SeedEngine.Proof.Relay.Parts
import Refine.SeedEngine.Witness.Decide
import Refine.SeedEngine.Witness.Plans.Flat
/-! # One chain, with parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.OnSlots
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.OnSlots Relay
variable {P : Plan}

/-- The pieces from number k on start where the earlier ones end. -/
theorem drop_pieces (f : ℕ → Bytes) (w : ℕ → ℕ) (L : List ℕ) (h : ∀ i < L.length, (f i).length = w L[i]!) (tail : Bytes) {k : ℕ} (hk : k ≤ L.length) :
    ((List.range L.length).flatMap f ++ tail).drop ((L.take k).map w).sum = (List.range' k (L.length - k)).flatMap f ++ tail := by
  have e : List.range L.length = List.range k ++ List.range' k (L.length - k) := by
    rw [List.range_eq_range', List.range_eq_range']
    have := List.range'_append_1 (s := 0) (m := k) (n := L.length - k)
    rw [Nat.zero_add, Nat.add_sub_cancel' hk] at this
    exact this.symm
  rw [e, List.flatMap_append, List.append_assoc]
  refine List.drop_left' ?_
  rw [List.length_flatMap]
  refine congrArg List.sum (List.ext_getElem (by simp [hk]) fun i h1 h2 => ?_)
  have hi : i < k := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [h i (by omega), getElem!_pos L i (by omega)]
theorem own_length (h : Regular P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} (hf : Fits P r m) {i : ℕ}
    (hi : i < (places P r).length) {v : ℕ} (hv : v ∈ ranks P) :
    (ownAt P r (holder P v) m[v]! i).length = ownBytes (step P (places P r)[i]!) (holder P v) := by
  have hp := place_lt h h1 h2 hi
  have hs := sent_of_kind h hp
  refine piece_length ?_
  by_cases c : Sends (step P (places P r)[i]!) (holder P v)
  · refine le_trans (Nat.add_le_add_left ?_ _) (by rw [(hf v hv).1]; exact (part_fits hi c).trans (Nat.le_add_right ..))
    rw [if_pos c]
    cases hk : (step P (places P r)[i]!).kind <;> simp only [hk] at hs ⊢ <;> first
      | exact Nat.zero_le _
      | exact (hs nofun nofun).ge
      | exact (list_length h h1 h2 hf hi hk (mem_senders.2 ⟨hv, c⟩)).1
  · rw [if_neg c, (hf v hv).1]
    exact (sentBy_mono r _ (List.take_sublist ..)).trans (Nat.le_add_right ..)

/-- A place leaves the masks of later places as they are. -/
theorem also_other (e : Vec) (a : ℕ) : ∀ (l : List (Wire × Wire)) (f : ℕ → Vec), (∀ b ∈ l, a ≠ b.1.val ∧ a ≠ b.2.val) →
    (l.foldl (fun v b => update (update v b.1.val .none) b.2.val ((v b.1.val).add e)) f) a = f a
  | [], _, _ => rfl
  | b :: l, f, h => by
    rw [List.foldl_cons, also_other e a l _ fun c hc => h c (List.mem_cons_of_mem _ hc), update_of_ne (h b (by simp)).2, update_of_ne (h b (by simp)).1]
theorem shows_other (p a : ℕ) (e : Vec × Vec) (m : Mem) (h1 : ∀ u ∈ (step P p).mask, a ≠ u.val) (h2 : ∀ o ∈ (step P p).out, a ≠ o.val)
    (h3 : ∀ b ∈ (step P p).also.val, a ≠ b.1.val ∧ a ≠ b.2.val) : (Party.shows P p e m).points a = m.points a := by
  have e1 : (Places.unmasked (step P p) e.1 m).points a = m.points a := by
    unfold Places.unmasked
    split
    · rename_i u o eu eo
      simp only [update_of_ne (h2 o eo), update_of_ne (h1 u eu)]
    · rfl
  rw [Places.shows_eq, ← e1, ← also_other e.1 a _ (Places.unmasked (step P p) e.1 m).points h3]
  unfold Places.stored
  split_ifs <;> rfl
theorem taken_other (s : Step) (j a : ℕ) (b : Bytes) (m : Mem) (h1 : ∀ u ∈ s.mask, a ≠ u.val) (h2 : ∀ o ∈ s.out, a ≠ o.val) :
    (partTaken P s j b m).2.points a = m.points a := by
  unfold partTaken
  split
  · rename_i u o eu eo
    dsimp only
    split
    · simp only [update_of_ne (h2 o eo), update_of_ne (h1 u eu)]
    · split <;> simp only [update_of_ne (h2 o eo), update_of_ne (h1 u eu)]
  · rfl
theorem apart (h : Regular P) (nd : (P.steps.val.flatMap fun s => s.mask.toList ++ s.also.val.map (·.1)).Nodup) {p q : ℕ} (lt : q < p)
    (hp : p < P.steps.val.length) {a : Wire} (ha : a ∈ (step P p).mask) : (∀ u ∈ (step P q).mask, a.val ≠ u.val) ∧
    (∀ o ∈ (step P q).out, a.val ≠ o.val) ∧ ∀ b ∈ (step P q).also.val, a.val ≠ b.1.val ∧ a.val ≠ b.2.val := by
  have dj := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 nd).2 q p (by omega) hp lt
  rw [← getElem!_pos P.steps.val q (by omega), ← getElem!_pos P.steps.val p hp] at dj
  have out : a ∉ (step P q).mask.toList ++ (step P q).also.val.map (·.1) := fun c => dj c (List.mem_append_left _ (Option.mem_toList.2 ha))
  have op : (node P a.val).op ≠ .Shown := by
    rcases ((h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.1 a ha).2 with ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;> nofun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, more, -, -, -, -, -, -, kind⟩ := h.steps q (by omega)
  refine ⟨fun u hu c => out (List.mem_append_left _ (by rw [UScalar.eq_of_val_eq c]; simpa using hu)), fun o ho c => op ?_,
    fun b hb => ⟨fun c => out (List.mem_append_right _ (List.mem_map.2 ⟨b, hb, (UScalar.eq_of_val_eq c).symm⟩)), fun c => op (c ▸ (more.2 b hb).2.2.2.2.2.1)⟩⟩
  have masked : (∃ a o u, (step P q).mask = some a ∧ (step P q).out = some o ∧ (step P q).public = some u ∧ (node P o.val).op = .Shown ∧
      (node P o.val).ready = (step P q).round) → (node P a.val).op = .Shown := fun ⟨_, o', _, _, e, _, s, _⟩ => by
    obtain rfl : o = o' := Option.some.inj (ho.symm.trans e)
    exact c ▸ s
  have none : (step P q).out = none → (node P a.val).op = .Shown := fun e => by rw [e] at ho; cases ho
  cases hk : (step P q).kind <;> simp only [hk] at kind
  exacts [masked kind.2.2.2, none kind.2.2.2.2.2.1, masked kind.1, none kind.1.2.1, none kind.2.2.2.2.1, none kind.2.2.2.1, none kind.2.2.1.2.1]

theorem one_hash (Z : List ℕ) (j : ℕ) (f : ℕ → Bytes) (hf : ∀ i, (f i).length = 64) (one : Z.countP (·.testBit j) ≤ 1) {i : ℕ} (hi : i < Z.length)
    (c : Z[i]!.testBit j) : ((List.range Z.length).flatMap fun k => if Z[k]!.testBit j then f k else []).take 64 = f i := by
  have e : ((List.range Z.length).flatMap fun k => if Z[k]!.testBit j then f k else []) =
      (List.range Z.length).flatMap fun k => if k = i then f k else [] := List.flatMap_congr fun k hk => by
    have hk := List.mem_range.1 hk
    refine if_congr ⟨fun d => ?_, fun d => d ▸ c⟩ rfl rfl
    by_contra ne
    have two : [Z[min k i]!, Z[max k i]!].Sublist Z := by
      have := List.map_getElem_sublist (l := Z) (is := [⟨min k i, by omega⟩, ⟨max k i, by omega⟩]) (by simp; omega)
      simpa [getElem!_pos Z (min k i) (by omega), getElem!_pos Z (max k i) (by omega)] using this
    have := two.countP_le (p := (·.testBit j))
    rcases Nat.lt_or_gt_of_ne ne with o | o
    · simp only [min_eq_left o.le, max_eq_right o.le, List.countP_cons, c, d, if_true] at this; omega
    · simp only [min_eq_right o.le, max_eq_left o.le, List.countP_cons, c, d, if_true] at this; omega
  rw [e, flatMap_single List.nodup_range, if_pos (List.mem_range.2 hi), List.take_of_length_le (hf i).le]

theorem chainsParts_holds : ChainsParts := by
  intro x m v P r l h hq h2 pass hv em el one nd there ok
  have h1 : 1 ≤ r := Nat.le_add_left ..
  obtain ⟨A, hA, e⟩ := answers_of_passes pass
  change l = _ at e
  have split (g : Answer → Bytes) : l.flatMap g = (List.range (places P r).length).flatMap fun i => g (A i) := by rw [e, List.flatMap_map]
  have e1 : seenTo P l v = (List.range (places P r).length).flatMap fun i => seenTo P [A i] v := by
    rw [seenTo, split]; simp only [seenTo, List.flatMap_singleton]
  have rest (k) (hk : k ≤ (places P r).length) := drop_pieces (fun i => seenTo P [A i] v) (fun p => seenBytes (step P p) x.me) (places P r)
    (fun i hi => em ▸ seen_length h h1 h2 pass.1 hi (hA i hi) hv) (hashesTo P r x.g l v) hk
  have own (k) (hk : k ≤ (places P r).length) := drop_pieces (ownAt P r (holder P v) m[v]!) (fun p => ownBytes (step P p) x.me) (places P r)
    (fun i hi => em ▸ own_length h h1 h2 pass.1 hi hv) [] hk
  have eo : x.lists = (List.range (places P r).length).flatMap (ownAt P r (holder P v) m[v]!) ++ [] := by rw [el, em, List.append_nil]; rfl
  rw [← e1] at rest
  rw [← eo] at own
  generalize seenTo P l v ++ hashesTo P r x.g l v = reply at rest ok ⊢
  let upto (k : ℕ) : Read := (List.range k).foldl (OnSlots.readAt x reply) ⟨.ok (), x.mem, [], fun _ => []⟩
  have key : ∀ k ≤ (places P r).length, (upto k).ok = .ok () →
      (upto k).chain = (List.range k).flatMap (fun i => chainedApart [A i]) ∧
      (∀ j, (upto k).parts j = (List.range k).flatMap fun i => let s := step P (places P r)[i]!
        if s.unseen.val ≠ 0 ∧ s.part.val = j ∧ ¬ s.unseen.val.testBit x.me then (A i).sum else []) ∧
      ∀ i < (places P r).length, k ≤ i → ∀ a ∈ (step P (places P r)[i]!).mask, (upto k).mem.points a.val = x.mem.points a.val := by
    intro k
    induction k with
    | zero => exact fun _ _ => ⟨rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
    | succ k ih =>
      intro hk good
      have next : upto (k + 1) = OnSlots.readAt x reply (upto k) k := by
        simp only [upto, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have before : (upto k).ok = .ok () := by
        by_contra c
        rw [next, OnSlots.readAt, if_pos c] at good
        exact c good
      obtain ⟨i1, i2, i3⟩ := ih (by omega) before
      have place := (answer_length h h1 h2 pass.1 hk (hA k hk) hv).1
      have far (i) (hi : i < (places P r).length) (le : k + 1 ≤ i) (a) (ha : a ∈ (step P (places P r)[i]!).mask) :=
        apart h nd (q := (places P r)[k]!) (by
          rw [getElem!_pos _ k hk, getElem!_pos _ i hi]
          exact List.pairwise_iff_getElem.1 (h.places_sorted h1 h2) k i hk hi le) (place_lt h h1 h2 hi) ha
      have r1 := rest k (by omega)
      have r2 := own k (by omega)
      rw [show (places P r).length - k = ((places P r).length - (k + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc] at r1 r2
      rw [OnSlots.readAt, if_neg (not_not.2 before)] at next
      change upto (k + 1) = if (step P (places P r)[k]!).unseen.val ≠ 0 then _ else _ at next
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      generalize upto (k + 1) = b at next good ⊢
      by_cases u : (step P (places P r)[k]!).unseen.val = 0
      · rw [if_neg (not_not.2 u)] at next
        have sp := place_splits h h1 h2 pass.1 hk (hA k hk) hv []
        have s1 : seenTo P [A k] v = replyTo P [A k] v := by simp only [seenTo, replyTo, Hides, List.flatMap_singleton, place, u, Nat.zero_testBit, Bool.false_eq_true, and_false, not_false_eq_true, and_true]
        have s2 : chainedApart [A k] = chained [A k] := by simp only [chainedApart, chained, List.flatMap_singleton, place, u, ne_eq, not_true, false_or]
        simp only [List.append_nil, rebuild, ← em] at sp
        revert next
        change (b = match Party.opened _ _ _ with | some e => _ | none => _) → _
        generalize Party.opened _ _ _ = y
        rcases y with _ | y <;> rintro rfl
        · cases good
        refine ⟨?_, fun j => by simp only [i2 j, u, ne_eq, not_true, false_and, if_false, List.append_nil], fun i hi le a ha => ?_⟩
        · show _ ++ rebuild _ (reply.drop _) (x.lists.drop _) = _
          rw [i1, r1, r2, s1, s2, em, ← sp, em]
        · obtain ⟨f1, f2, f3⟩ := far i hi le a ha
          exact (shows_other _ _ _ _ f1 f2 f3).trans (i3 i hi (by omega) a ha)
      · rw [if_pos u] at next
        have lt := place_lt h h1 h2 hk
        have kind := (hq _ lt u).1
        have none := lists_none h h1 h2 hk (hA k hk) (by rw [kind]; nofun)
        have len := seen_length h h1 h2 pass.1 hk (hA k hk) hv
        have cut : (reply.drop (((places P r).take k).map fun p => seenBytes (step P p) x.me).sum).take (seenBytes (step P (places P r)[k]!) x.me) =
            seenTo P [A k] v := by rw [r1]; exact List.take_left' (em ▸ len)
        have pts := fun i hi le a ha => taken_other (P := P) (step P (places P r)[k]!) x.me a.val (seenTo P [A k] v) (upto k).mem
          (far i hi le a ha).1 (far i hi le a ha).2.1
        have got : ∀ z, (partTaken P (step P (places P r)[k]!) x.me (seenTo P [A k] v) (upto k).mem).1 = .ok z →
            z = if (step P (places P r)[k]!).unseen.val.testBit x.me then [] else (A k).sum := fun z ez => by
          unfold partTaken at ez
          split at ez
          · rename_i a o ea eo
            by_cases c : (step P (places P r)[k]!).unseen.val.testBit x.me
            · simp only [c, true_or, if_true] at ez ⊢
              cases ez; rfl
            · have t := there _ (by rw [getElem!_pos _ k hk]; exact List.getElem_mem hk) u c a ea
              rw [← i3 k hk le_rfl a ea] at t
              simp only [c, t, not_true, or_self, if_false, Bool.false_eq_true] at ez ⊢
              split at ez <;> cases ez
              have g : Gets (step P (places P r)[k]!) (holder P v) := by rw [Gets, kind]; trivial
              have n : ¬ Hides (step P (places P r)[k]!) (holder P v) := fun d => c (em ▸ d.2)
              simp only [seenTo, List.flatMap_singleton, none, place, g, n, List.filter_nil, List.flatMap_nil, List.nil_append, not_false_eq_true,
                and_self, if_true]
          · cases ez
        revert next
        change (b = match partTaken P _ _ ((reply.drop _).take _) _ with | (.ok z, m) => _ | (.error e, m) => _) → _
        rw [cut]
        generalize partTaken _ _ _ _ _ = y at pts got
        obtain ⟨y1 | y1, y2⟩ := y <;> rintro rfl
        · cases good
        have c0 : chainedApart [A k] = [] := by
          simp only [chainedApart, List.flatMap_singleton, none, place, List.flatMap_nil, List.nil_append]
          exact if_pos (.inl u)
        refine ⟨by rw [c0, List.append_nil]; exact i1, fun j => ?_, fun i hi le a ha => (pts i hi le a ha).trans (i3 i hi (by omega) a ha)⟩
        show update (upto k).parts (step P (places P r)[k]!).part.val ((upto k).parts (step P (places P r)[k]!).part.val ++ y1) j = _
        rw [got y1 rfl, ← i2 j]
        by_cases c : (step P (places P r)[k]!).part.val = j
        · subst c
          rw [update_self]
          congr 1
          by_cases t : (step P (places P r)[k]!).unseen.val.testBit x.me
          · rw [if_pos t, if_neg fun d => d.2.2 t]
          · rw [if_neg t, if_pos ⟨u, rfl, t⟩]
        · rw [update_of_ne (Ne.symm c), if_neg fun d => c d.2.1, List.append_nil]
  obtain ⟨k1, k2, -⟩ := key _ le_rfl ok
  have last := rest _ le_rfl
  rw [List.take_length, Nat.sub_self] at last
  show (upto _).chain ++ closing (unseenSets P r) x.me r x.g (upto _).parts (reply.drop _) = _
  rw [k1, last, partHashes, ← List.flatMap_def]
  congr 1
  · rw [chainedApart, split]; simp only [chainedApart, List.flatMap_singleton]
  refine Parts.readsAll_holds _ _ _ _ _ (partBytes l) _ fun i hi => ?_
  split <;> rename_i c
  · simp only [List.range'_zero, List.flatMap_nil, List.nil_append, hashesTo, ← em]
    exact one_hash _ _ _ (fun _ => by simp [partHash, digest]) one hi c
  · rw [k2, partBytes, split]
    refine List.flatMap_congr fun n hn => ?_
    have hn := List.mem_range.1 hn
    rw [(answer_length h h1 h2 pass.1 hn (hA n hn) hv).1]
    refine if_congr ⟨fun d => ⟨d.1, d.2.1⟩, fun d => ⟨d.1, d.2, fun t => c ?_⟩⟩ rfl rfl
    have := unseen_at h hq h1 h2 (p := (places P r)[n]!) (by rw [getElem!_pos _ n hn]; exact List.getElem_mem hn) d.1
    rw [d.2] at this
    rwa [List.getElem!_eq_getElem?_getD, this]

open Witness in
def hidden : Plan := { flat with steps := v (flat.steps.val.map fun t => { t with unseen := s 1 }) }
theorem partsPlanned_holds : PartsPlanned := by
  refine ⟨hidden, by decide +kernel, fun p hp => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have two : ∀ q < hidden.steps.val.length, q = 0 ∨ q = 1 := fun q hq => by change q < 2 at hq; omega
  rcases two p hp with rfl | rfl <;> refine fun _ => ⟨rfl, rfl, by decide +kernel, fun q hq => ?_⟩ <;> rcases two q hq with rfl | rfl <;>
    exact fun _ _ _ => rfl

theorem readsParts_holds : ReadsParts := ⟨takesPlaces_holds, chainsParts_holds, partsPlanned_holds⟩

end Refine.SeedEngine.Batch.Proof.OnSlots
