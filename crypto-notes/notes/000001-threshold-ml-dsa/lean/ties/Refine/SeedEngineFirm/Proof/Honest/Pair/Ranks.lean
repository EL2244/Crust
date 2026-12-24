import Refine.SeedEngineFirm.Proof.Honest.Pair.Message
import Refine.SeedEngineFirm.Proof.Base
/-! # The steps of the coordinator, seen from one rank -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Pair
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Codes Vectors
open Refine.SeedEngineFirm.Desk (naming shownAt repliesAt partAt sole)
open Refine.SeedEngineFirm.Proof.Desk (keptOf bodyOf)
variable {x : Member} {P : Plan} {D : Desk} {m : List Bytes} {r v : ℕ}

theorem rank_lt (C : Safe.Core x.toParty) : rank x < (listed (preparers x.plan)).length := List.idxOf_lt_length_of_mem C.listed
theorem ranks_length (h : FirmOk P) : (ranks P).length = (listed (preparers P)).length := by rw [ranks, List.length_range, h.targets]
theorem mem_ranks (h : FirmOk P) : v ∈ ranks P ↔ v < (listed (preparers P)).length := by rw [ranks, List.mem_range, h.targets]
theorem holder_eq (h : FirmOk P) (hv : v < (listed (preparers P)).length) : holder P v = (listed (preparers P))[v] := by
  rw [holder, h.targets, getElem!_pos (listed (preparers P)) v hv]
theorem rank_mem (C : Safe.Core x.toParty) : rank x ∈ ranks x.plan ∧ holder x.plan (rank x) = x.me :=
  ⟨(mem_ranks C.1).2 (rank_lt C), by rw [holder_eq C.1 (rank_lt C)]; exact List.getElem_idxOf _⟩

/-! ## Names -/
theorem bit_sum {l : List ℕ} (h : l.Nodup) (a : ℕ) : (l.map (2 ^ ·)).sum.testBit a ↔ a ∈ l := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    obtain ⟨n, h⟩ := List.nodup_cons.1 h
    have : (l.map (2 ^ ·)).sum.testBit c = false := Bool.eq_false_iff.2 fun t => n ((ih h c).1 t)
    rw [List.map_cons, List.sum_cons, add_of_disjoint _ _ (by rw [Nat.two_pow_and, this]; rfl), Nat.testBit_or, Bool.or_eq_true, ih h,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, eq_comm]
/-- The step does not name the holder with rank v. -/
def Spares (P : Plan) (v : ℕ) (a : Desk.Move) : Prop := ∀ U, a.1 = .error (.named U) → ¬ U.testBit (holder P v)
theorem spares_naming {bad : ℕ → Prop} {next} (hv : v ∈ ranks P) (n : ¬ bad v) (h : (∀ j ∈ ranks P, ¬ bad j) → Spares P v next) :
    Spares P v (naming P D bad next) := by
  unfold naming
  split
  swap
  · rename_i c; exact h fun j a b => c ⟨j, a, b⟩
  rintro _ ⟨⟩ t
  have nd : (((ranks P).filter bad).map (holder P)).Nodup := (List.nodup_range.filter _).map_on fun a ha b hb =>
    Relay.holder_inj (List.mem_of_mem_filter ha) (List.mem_of_mem_filter hb)
  rw [show ((ranks P).filter bad).map (2 ^ holder P ·) = (((ranks P).filter bad).map (holder P)).map (2 ^ ·) by rw [List.map_map]; rfl,
    bit_sum nd] at t
  obtain ⟨j, hj, e⟩ := List.mem_map.1 t
  obtain rfl := Relay.holder_inj (List.mem_of_mem_filter hj) hv e
  exact n (of_decide_eq_true (List.mem_filter.1 hj).2)
theorem naming_ok {bad : ℕ → Prop} {next out D'} (e : naming P D bad next = (.ok out, D')) : (∀ j ∈ ranks P, ¬ bad j) ∧ next = (.ok out, D') := by
  obtain ⟨_, c⟩ | ⟨a, c⟩ := Desk.naming_cases (P := P) (x := D) bad next <;> rw [c] at e
  · cases e
  · exact ⟨a, e⟩

/-! ## Lists of the others -/
theorem others_at (hv : v < m.length) : (Desk.others m)[v]! = (m.eraseIdx v).flatten := by simp [Desk.others, hv]
theorem piece_others {U n i : ℕ} (hm : m.length = (listed U).length) (all : ∀ b ∈ m, b.length = n) (hv : v < (listed U).length)
    (hi : i < (listed U).length) (ne : i ≠ v) : piece (m.eraseIdx v).flatten (n * (besides U (listed U)[v]).idxOf (listed U)[i]) n = m[i] := by
  have e : besides U (listed U)[v] = (listed U).eraseIdx v := (listed_nodup U).erase_getElem v hv
  obtain ⟨a, ha, e1, e2⟩ : ∃ a, ∃ ha : a < ((listed U).eraseIdx v).length, ((listed U).eraseIdx v)[a] = (listed U)[i] ∧
      (m.eraseIdx v)[a]'(by simpa [List.length_eraseIdx, hm] using ha) = m[i] := by
    by_cases c : i < v
    · exact ⟨i, by rw [List.length_eraseIdx_of_lt hv]; omega, List.getElem_eraseIdx_of_lt _ c, List.getElem_eraseIdx_of_lt _ c⟩
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
      exact ⟨a, by rw [List.length_eraseIdx_of_lt hv]; omega, List.getElem_eraseIdx_of_ge _ (by omega), List.getElem_eraseIdx_of_ge _ (by omega)⟩
  rw [e, ← e1, ((listed_nodup U).eraseIdx v).idxOf_getElem, ← e2]
  exact chunk_flatten (fun b hb => all b (List.mem_of_mem_eraseIdx hb)) _
theorem with_own {U n : ℕ} (hm : m.length = (listed U).length) (all : ∀ b ∈ m, b.length = n) (hv : v < (listed U).length) :
    withOwn U (listed U)[v] n m[v] (m.eraseIdx v).flatten = m := by
  refine List.ext_getElem (by simp [withOwn, hm]) fun i a b => ?_
  simp only [withOwn, List.getElem_map]
  split <;> rename_i c
  · obtain rfl := (listed_nodup U).getElem_inj_iff.1 c; rfl
  · exact piece_others hm all hv (hm ▸ b) fun e => c (by subst e; rfl)
theorem all_ranks (h : FirmOk P) (hm : m.length = (ranks P).length) {Q : Bytes → Prop} (q : ∀ j ∈ ranks P, Q m[j]!) : ∀ b ∈ m, Q b := fun b hb => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  exact getElem!_pos m j hj ▸ q j ((mem_ranks h).2 (ranks_length h ▸ hm ▸ hj))
/-- The party reads the verdict of the coordinator from the list. -/
theorem passes_iff (C : Safe.Core x.toParty) {label view rings commits} (hm : m.length = (ranks x.plan).length)
    (hc : commits.length = (ranks x.plan).length) (t : x.tally = some ⟨label, view, m[rank x]!, some (rootOf label view commits), true⟩)
    (ok : ∀ j ∈ ranks x.plan, ¬ (commitOf label view (holder x.plan j) m[j]! ≠ commits[j]! ∨ entryOf rings m[j]! = none)) :
    x.Passes rings (m.eraseIdx (rank x)).flatten ↔ ∃ v ∈ m.mapM (entryOf rings), Cancel rings v := by
  have lt := rank_lt C
  have len := ranks_length C.1
  have all := all_ranks (Q := fun b => b.length = eachBytes rings + 32) C.1 hm fun j hj => entry_length fun c => ok j hj (.inr c)
  have lv : rank x < m.length := by omega
  have own := with_own (hm.trans len) all lt
  rw [show (listed (preparers x.plan))[rank x] = x.me from List.getElem_idxOf _] at own
  have root : List.zipWith (commitOf label view) (listed (preparers x.plan)) m = commits := List.ext_getElem (by simp; omega) fun j a b => by
    have := not_not.1 fun c => ok j ((mem_ranks C.1).2 (by omega)) (.inl c)
    rw [holder_eq C.1 (by omega), getElem!_pos m j (by omega), getElem!_pos commits j b] at this
    exact List.getElem_zipWith.trans this
  rw [getElem!_pos m (rank x) lv] at t
  simp only [Member.Passes, t, Option.mem_def, Option.some.injEq, exists_eq_left', all _ (List.getElem_mem lv), own, root,
    true_and]
  rw [flatten_length fun b hb => all b (List.mem_of_mem_eraseIdx hb), List.length_eraseIdx_of_lt lv, hm, len]
  simp

/-! ## The replies to places -/
theorem told_unlaid {ring : Batch.Ring} (hr : LaneRing ring ∨ ∃ n, ring = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 41) (d points a c : ℕ) (u : Vec) :
    Wide.Told d ring c (unlaid d ring points a c u) := by
  rcases hr with (rfl | rfl | rfl) | ⟨n, rfl, h1, h2⟩
  · refine .inl ⟨.inl rfl, by simp [unlaid], .inr ⟨rfl, fun y hy => ?_⟩⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact plane_one.2 ⟨_, rfl⟩
  · exact told_of_has (.inl rfl) (Desk.unlaid_has (.inl (.inr (.inl rfl))) ..)
  · exact told_of_has (.inr (.inr (.inr (.inl (.inl rfl))))) (Desk.unlaid_has (.inl (.inr (.inr rfl))) ..)
  · exact told_numbers h1 h2 (by simp)
section
variable (h : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include h h1 h2
theorem shown_reads {p : ℕ} (hp : p ∈ places P r) : (decode (step P p).ring (step P p).count.val (shownAt P m r p)).isSome := by
  obtain ⟨i, hi, hk⟩ := Desk.home_exists h.laid h1 h2 hp
  have mem := Desk.shown_mem (m := m) h.carried h1 h2 hi hk
  have hl := Desk.load_mem hi
  have hm := h.toFramed.degree
  unfold repliesAt at mem
  dsimp only at mem
  split at mem <;> rename_i c
  · simp only [openedOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq] at mem
    obtain ⟨s, -, a, ⟨ha, -⟩, rfl, e⟩ := mem
    rw [← e, (Desk.place_facts h.carried h1 h2 hl a ha).2.1, (told_unlaid (pointed h.carried h1 h2 hl c).ring ..).reads hm]; rfl
  · obtain ⟨rfl, e⟩ := Prod.mk.inj (List.mem_singleton.1 mem)
    obtain ⟨S, -⟩ := Desk.summed_single h.carried h1 h2 hl c
    have ok : RingOk (loads P r)[i]!.ring := S.ring ▸ (h.toFramed.sized S.place.1).ring
    rw [e, ← S.ring, Wide.Told.reads hm (List.foldlRecOn _ _ (.zero ok) fun _ t y hy => t.add hm ?_)]; rfl
    obtain ⟨j, -, e⟩ := List.mem_filterMap.1 hy
    exact .of_decode ok ((if_neg c).symm.trans e)
theorem own_length {p : ℕ} (hp : p ∈ places P r) (j : ℕ) :
    (if IsList (step P p) ∧ Sends (step P p) j then shownAt P m r p else []).length = ownBytes (step P p) j := by
  have cut := Desk.no_cut h.laid ((h.toFramed.mem_places h1 h2).1 hp).1
  have len := Desk.shown_length (m := m) h.carried h1 h2 hp
  unfold ownBytes IsList
  by_cases s : Sends (step P p) j <;> cases e : (step P p).kind <;> first | exact (cut _ e).elim | simp [s, len]
end
theorem entry_eq (h : FirmOk x.plan) (hd : x.done < rounds x.plan) (hv : holder x.plan v = x.me) {rest : Bytes}
    (l : x.lists = (places x.plan (x.done + 1)).flatMap fun p =>
      if IsList (step x.plan p) ∧ Sends (step x.plan p) x.me then shownAt x.plan m (x.done + 1) p else [])
    {i : ℕ} (hi : i < (places x.plan (x.done + 1)).length) : x.entry (bodyOf x.plan (x.done + 1) m (places x.plan (x.done + 1)) v ++ rest) i =
      shownAt x.plan m (x.done + 1) (places x.plan (x.done + 1))[i] := by
  have mem := List.getElem_mem hi
  have cut : places x.plan (x.done + 1) = (places x.plan (x.done + 1)).take i ++ (places x.plan (x.done + 1))[i] ::
    (places x.plan (x.done + 1)).drop (i + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
  have l1 := Desk.body_length (m := m) h (by omega) hd (List.take_subset i _) v
  have l2 : (((places x.plan (x.done + 1)).take i).flatMap fun p => if IsList (step x.plan p) ∧ Sends (step x.plan p) x.me then
      shownAt x.plan m (x.done + 1) p else []).length = (((places x.plan (x.done + 1)).take i).map fun p => ownBytes (step x.plan p) x.me).sum := by
    rw [List.length_flatMap]
    exact congrArg _ (List.map_congr_left fun p hp => own_length h (by omega) hd (List.mem_of_mem_take hp) _)
  have S := Desk.place_splits (m := m) h (by omega) hd mem x.me []
  simp only [Party.entry, List.map_map, Function.comp_def, getElem!_pos (places x.plan (x.done + 1)) i hi]
  rw [if_neg fun ⟨t, c⟩ => (Desk.place_rules h ((h.toFramed.mem_places (by omega) hd).1 mem).1).2 t c, l]
  generalize (places x.plan (x.done + 1))[i] = p at *
  generalize (places x.plan (x.done + 1)).take i = A, (places x.plan (x.done + 1)).drop (i + 1) = Z at *
  rw [cut, bodyOf, List.flatMap_append, List.flatMap_append, List.append_assoc, List.drop_left' (hv ▸ l1), List.drop_left' l2, List.flatMap_cons,
    List.flatMap_cons, List.append_assoc, hv]
  simpa [rebuild] using S _ _
theorem shows_publics (p : ℕ) (e : Vec) (y : Mem) : (shows P p e y).publics = put (step P p).public e y.publics := by
  unfold shows
  dsimp only
  exact congrArg (put _ e) (List.foldlRecOn (motive := fun a : Mem => a.publics = y.publics) _ _ rfl fun _ t _ _ => t)
theorem after_publics {reply : Bytes} {y : ℕ → Vec} {u : ℕ} (same : x.mem.publics u = y u) (all : ∀ i (hi : i < (places x.plan (x.done + 1)).length),
    let p := (places x.plan (x.done + 1))[i]; ∃ e, decode (step x.plan p).ring (step x.plan p).count.val (shownAt x.plan m (x.done + 1) p) = some e ∧
      x.openedAt reply i = some (e, .none)) :
    (x.afterPlaces reply).publics u = keptOf x.plan (x.done + 1) m (places x.plan (x.done + 1)) y u := by
  unfold Member.afterPlaces keptOf
  rw [List.takeWhile_eq_self_iff.2 fun i hi => by obtain ⟨e, -, q⟩ := all i (List.mem_range.1 hi); simp [q]]
  suffices ∀ n ≤ (places x.plan (x.done + 1)).length, ((List.range n).foldl (init := x.mem) fun a i =>
      shows x.plan (places x.plan (x.done + 1))[i]! ((x.openedAt reply i).getD default).1 a).publics u =
      keptOf x.plan (x.done + 1) m ((places x.plan (x.done + 1)).take n) y u by simpa [keptOf] using this _ le_rfl
  intro n hn
  induction n with
  | zero => exact same
  | succ n ih =>
    obtain ⟨e, d, q⟩ := all n hn
    rw [List.range_succ, List.foldl_append, keptOf, List.take_succ_eq_append_getElem hn, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, shows_publics, d, q, Option.elim_some, Option.getD_some, getElem!_pos (places x.plan (x.done + 1)) n hn]
    cases (step x.plan (places x.plan (x.done + 1))[n]).public with
    | none => exact ih (by omega)
    | some a =>
      simp only [put, Option.elim_some, update_apply]
      split
      exacts [rfl, ih (by omega)]
theorem kept_off {L : List ℕ} {y : ℕ → Vec} {u : Public} (no : ∀ p ∈ L, (step P p).public ≠ some u) : keptOf P r m L y u.val = y u.val := by
  refine List.foldlRecOn (motive := fun a : ℕ → Vec => a u.val = y u.val) _ _ rfl fun a t p hp => ?_
  cases decode (step P p).ring (step P p).count.val (shownAt P m r p) with
  | none => exact t
  | some e =>
    have := no p hp
    cases q : (step P p).public with
    | none => exact t
    | some b => exact (update_of_ne (fun c => this (q.trans (congrArg some (UScalar.eq_of_val_eq c.symm)))) _ _).trans t
theorem kept_at {L : List ℕ} (nd : L.Nodup) {y : ℕ → Vec} {u : Public} {p e} (hp : p ∈ L) (q : (step P p).public = some u)
    (one : ∀ p' ∈ L, (step P p').public = some u → p' = p) (d : decode (step P p).ring (step P p).count.val (shownAt P m r p) = some e) :
    keptOf P r m L y u.val = e := by
  obtain ⟨A, Z, rfl⟩ := List.append_of_mem hp
  rw [keptOf, List.foldl_append, List.foldl_cons]
  refine (kept_off fun p' hp' c => ?_).trans (by simp [d, q, put])
  obtain rfl := one p' (by simp [hp']) c
  exact (List.nodup_cons.1 (List.nodup_append.1 nd).2.1).1 hp'

end Refine.SeedEngineFirm.Honest.Pair
