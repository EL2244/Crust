import Refine.FrazilRobust.Proof.Coordinator.Lists
/-! # Items and their batches -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable {g : Group} {t : Terms} {B : Board} {a : ℕ} {β : Option (Course × Got)} {O : Office} {E I I' : Tagged} {x : Ident} {p p' : Prop}
  {bs bs' : List (Stored × ℕ × ℕ)}

/-! ## The batch of an item -/
theorem digest_eq {a b : Digest} (h : bytes a.val = bytes b.val) : a = b := Std.Array.ext _ _ (bytes_inj.1 h)
theorem stored_eq (O : Office) (x : Ident) : O.stored x = O.batches.find? fun b => bytes b.1.digest.val = x.1 := by
  unfold Office.stored Office.place
  induction O.batches with
  | nil => rfl
  | cons b l ih =>
    rw [List.findIdx?_cons, List.find?_cons]
    by_cases c : bytes b.1.digest.val = x.1
    · simp [c]
    · simp only [c, decide_false, Bool.false_eq_true, if_false, ← ih]
      cases List.findIdx? _ l <;> simp
theorem mem_of_stored {b} (h : O.stored x = some b) : b ∈ O.batches ∧ bytes b.1.digest.val = x.1 := by
  rw [stored_eq] at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem stored_of_mem {b} (n : (O.batches.map fun b => b.1.digest).Nodup) (m : b ∈ O.batches) (e : bytes b.1.digest.val = x.1) : O.stored x = some b := by
  rcases k : O.stored x with _ | b'
  · rw [stored_eq, List.find?_eq_none] at k
    exact absurd (by simpa using e) (k b m)
  · have := mem_of_stored k
    rw [List.inj_on_of_nodup_map n this.1 m (digest_eq (this.2.trans e.symm))]
theorem place_some {i} (h : O.place x = some i) : ∃ hi : i < O.batches.length, bytes O.batches[i].1.digest.val = x.1 := by
  obtain ⟨hi, k, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨hi, by simpa using k⟩
theorem place_none (h : O.place x = none) : ∀ b ∈ O.batches, bytes b.1.digest.val ≠ x.1 := fun b m => by
  simpa using List.findIdx?_eq_none_iff.1 h b m
/-- An item of the invariant has its batch. -/
theorem Inv.stored (h : Inv g t B a β O E) {k} (m : (k, x) ∈ loose O ++ (aside β ++ E)) :
    ∃ b ∈ O.batches, O.stored x = some b ∧ Has b.1 (k, x) ∧ FitStored g b.1 ∧ b.2.2 &&& crew b.1.source = b.2.2 := by
  obtain ⟨b, hb, e⟩ := h.stock.known _ m
  exact ⟨b, hb, stored_of_mem h.stock.names hb e.1, e, h.stock.fit b hb⟩
theorem Inv.kept (h : Inv g t B a β O E) (m : (0, x) ∈ loose O ++ (aside β ++ E)) :
    ∃ k, O.kept x = some k ∧ Sized 1280 q k.e.val ∧ Sized 1536 (2 ^ 14) k.w.val ∧ Sized 256 (2 ^ 17) k.shown.val := by
  obtain ⟨b, -, e, k, f, -⟩ := h.stored m
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (show b.1.attempts.val[x.2]?.join.isSome by simpa using k.2)
  exact ⟨y, by rw [Office.kept, e]; exact hy, f.2.2.1 y (List.mem_of_getElem? (Option.join_eq_some_iff.1 hy))⟩
theorem mem_loose {k} (hk : k < 3) (m : x ∈ O.free[k]!) : (k, x) ∈ loose O := by
  unfold loose
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals simp only [List.mem_append, List.mem_map]
  exacts [.inl (.inl ⟨x, m, rfl⟩), .inl (.inr ⟨x, m, rfl⟩), .inr ⟨x, m, rfl⟩]
theorem Inv.left_lt (h : Inv g t B a β O E) (x : Ident) : O.left x < 2 ^ g.profile.n.val := by
  unfold Office.left
  rcases e : O.stored x with _ | b
  · exact Nat.two_pow_pos _
  · have := h.stock.fit b (mem_of_stored e).1
    exact lt_of_sub this.2 this.1.1.crew.1
/-- The list beside joins the other items. -/
theorem Inv.unside {y} (h : Inv g t B a (some y) O E) : Inv g t B a none { O with beside := none } (tags y.1 ++ E) :=
  { h with stock := h.stock, few := h.few, beside := ⟨rfl, nofun⟩ }
theorem Inv.toside {c : Course} (h : Inv g t B a none O (tags c ++ E)) (w : Waits g c ∧ c.tale.steps = [] ∧ c.cut = 0) (got : Got) :
    Inv g t B a (some (c, got)) { O with beside := some (c, got) } E :=
  { h with stock := h.stock, few := h.few, beside := ⟨rfl, fun _ m => by cases m; exact w⟩ }

/-! ## Changes of the stock -/
theorem Has.kind {s y} (h : Has s y) : y.1 < 3 := by
  have := h.2
  split_ifs at this
  exacts [by omega, by omega, by have := this.1; omega]
theorem Stock.weaken (h : Stock g p bs I) (k : p' → p) : Stock g p' bs I := { h with count := fun b m => ⟨(h.count b m).1, fun c => (h.count b m).2 (k c)⟩ }
/-- After a stop items may be lost. -/
theorem Stock.drop (h : Stock g p bs I) (s : I'.Sublist I) (k : ¬ p') : Stock g p' bs I' :=
  { h with once := h.once.sublist s, count := fun b m => ⟨s.countP_le.trans (h.count b m).1, fun c => absurd c k⟩, known := fun y m => h.known y (s.subset m) }
/-- Batches that leave or change their counts and holders. -/
theorem Stock.change (h : Stock g p bs I) (s : (bs'.map (·.1)).Sublist (bs.map (·.1))) (left : ∀ b ∈ bs', b.2.2 &&& crew b.1.source = b.2.2)
    (once : I'.Nodup)
    (count : ∀ b ∈ bs', I'.countP (·.2.1 = bytes b.1.digest.val) ≤ b.2.1 ∧ (p → I'.countP (·.2.1 = bytes b.1.digest.val) = b.2.1))
    (known : ∀ x ∈ I', ∃ b ∈ bs', Has b.1 x) : Stock g p bs' I' := by
  have old : ∀ b ∈ bs', ∃ a ∈ bs, a.1 = b.1 := fun b m => by simpa using s.subset (List.mem_map_of_mem m)
  refine ⟨once, ?_, fun a m b m' => ?_, fun b m => ?_, count, known⟩
  · simpa [Function.comp_def] using List.Nodup.sublist (s.map (·.digest)) (by simpa [Function.comp_def] using h.names)
  · obtain ⟨u, hu, e⟩ := old a m
    obtain ⟨v, hv, e'⟩ := old b m'
    rw [← e, ← e']; exact h.rids u hu v hv
  · obtain ⟨u, hu, e⟩ := old b m
    exact ⟨e ▸ (h.fit u hu).1, left b m⟩
theorem Stock.strike (h : Stock g p bs I) (U : ℕ) : Stock g p (bs.map fun x => (x.1, x.2.1, x.2.2.ldiff U)) I := by
  refine h.change (by simp [Function.comp_def]) (fun b m => ?_) h.once (fun b m => ?_) fun x m => ?_
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
    exact sub_iff.2 fun j c => sub_iff.1 (h.fit u hu).2 j (sub_iff.1 (ldiff_sub ..) j c)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
    exact h.count u hu
  · obtain ⟨u, hu, e⟩ := h.known x m
    exact ⟨_, List.mem_map_of_mem hu, e⟩
/-- An item of batch number i is spent. -/
theorem Stock.spend {y} (h : Stock g p bs (y :: I)) {i} (hi : i < bs.length) (e : bytes bs[i].1.digest.val = y.2.1) : 0 < bs[i].2.1 ∧
    Stock g p (if bs[i].2.1 = 1 then bs.eraseIdx i else bs.set i (bs[i].1, bs[i].2.1 - 1, bs[i].2.2)) I := by
  have c := h.count _ (List.getElem_mem hi)
  rw [List.countP_cons_of_pos (by simp [e])] at c
  have other : ∀ j (hj : j < bs.length), j ≠ i → I.countP (·.2.1 = bytes bs[j].1.digest.val) ≤ bs[j].2.1 ∧
      (p → I.countP (·.2.1 = bytes bs[j].1.digest.val) = bs[j].2.1) := fun j hj ne => by
    have k := h.count _ (List.getElem_mem hj)
    rwa [List.countP_cons_of_neg] at k
    simp only [decide_eq_true_eq, ← e]
    exact fun u => ne (h.names.getElem_inj_iff.1 (show (bs.map fun b => b.1.digest)[j]'(by simpa) = (bs.map fun b => b.1.digest)[i]'(by simpa) by
      simpa using (digest_eq u).symm))
  have known : ∀ x ∈ I, ∃ j, ∃ hj : j < bs.length, Has bs[j].1 x := fun x m => by
    obtain ⟨b, hb, k⟩ := h.known x (List.mem_cons_of_mem _ m)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    exact ⟨j, hj, k⟩
  refine ⟨by omega, ?_⟩
  split
  · refine h.change ((List.eraseIdx_sublist ..).map _) (fun b m => (h.fit b (List.mem_of_mem_eraseIdx m)).2) h.once.of_cons (fun b m => ?_) fun x m => ?_
    · obtain ⟨j, hj, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 m
      exact other j hj ne
    · obtain ⟨j, hj, k⟩ := known x m
      refine ⟨_, List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, ?_, rfl⟩, k⟩
      rintro rfl
      have : 0 < I.countP (·.2.1 = bytes bs[j].1.digest.val) := List.countP_pos_iff.2 ⟨x, m, decide_eq_true k.1.symm⟩
      omega
  · have at' : ∀ b ∈ bs.set i (bs[i].1, bs[i].2.1 - 1, bs[i].2.2), b = (bs[i].1, bs[i].2.1 - 1, bs[i].2.2) ∨ ∃ j, ∃ hj : j < bs.length, j ≠ i ∧ b = bs[j] :=
      fun b m => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 m
        rw [List.getElem_set]
        split
        exacts [.inl rfl, .inr ⟨j, by simpa using hj, Ne.symm ‹_›, rfl⟩]
    refine h.change (by rw [List.map_set, ← List.getElem_map (f := Prod.fst) (h := by simpa), List.set_getElem_self]) (fun b m => ?_) h.once.of_cons (fun b m => ?_) fun x m => ?_
    · obtain rfl | ⟨j, hj, -, rfl⟩ := at' b m <;> exact (h.fit _ (List.getElem_mem _)).2
    · obtain rfl | ⟨j, hj, ne, rfl⟩ := at' b m
      · exact ⟨by dsimp only; omega, fun u => by have := c.2 u; dsimp only; omega⟩
      · exact other j hj ne
    · obtain ⟨j, hj, k⟩ := known x m
      refine ⟨_, List.getElem_mem (l := bs.set i _) (n := j) (by simpa), ?_⟩
      rw [List.getElem_set]
      split
      · subst_vars; exact k
      · exact k

/-! ## Free items -/
theorem three {L : List (List Ident)} (h : L.length = 3) : ∃ u v w, L = [u, v, w] := List.length_eq_three.1 h
theorem loose_length (h : O.free.length = 3) : (loose O).length = O.free.flatten.length := by
  obtain ⟨u, v, w, e⟩ := three h
  simp [loose, e, Nat.add_assoc]
/-- All free items of a kind leave, and one returns. -/
theorem loose_take (h : O.free.length = 3) {k} (hk : k < 3) :
    (loose O).Perm (loose { O with free := O.free.set k [] } ++ O.free[k]!.map (k, ·)) := by
  obtain ⟨u, v, w, e⟩ := three h
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals simp [loose, e, List.perm_iff_count, Nat.add_comm, Nat.add_left_comm]
theorem loose_put (h : O.free.length = 3) {k} (hk : k < 3) (x : Ident) :
    (loose { O with free := O.free.modify k (· ++ [x]) }).Perm (loose O ++ [(k, x)]) := by
  obtain ⟨u, v, w, e⟩ := three h
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals simp only [loose, e, List.perm_iff_count, List.modify_cons, List.count_append, List.map_append]; simp; try omega
/-- Other free lists, with the same items in all. -/
theorem Inv.refree (h : Inv g t B a β O E) {L E'} (hL : L.length = 3) (k : (loose O ++ E).Perm (loose { O with free := L } ++ E')) :
    Inv g t B a β { O with free := L } E' :=
  have q : (loose O ++ (aside β ++ E)).Perm (loose { O with free := L } ++ (aside β ++ E')) := by
    rw [List.perm_iff_count] at k ⊢
    intro y; have := k y
    simp only [List.count_append] at this ⊢; omega
  { h with free := hL, stock := h.stock.perm q, few := q.length_eq ▸ h.few }

/-! ## The items of the statement -/
theorem live_eq (O : Office) : O.live.flatMap tags = listedIn O.work ++ aside O.beside := by
  unfold Office.live
  cases O.work <;> cases O.beside <;> simp [listedIn, aside]
theorem items_perm (O : Office) : ((List.range 3).flatMap fun k => (O.items k).map (k, ·)).Perm (loose O ++ O.live.flatMap tags) := by
  rw [List.perm_iff_count]
  intro y
  unfold Office.items loose
  generalize O.live = L
  simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_singleton, List.nil_append, List.map_append, List.count_append]
  induction L with
  | nil => simp
  | cons c L ih => simp [tags, Function.comp_def, List.count_cons] at ih ⊢; omega
theorem kinds_nodup (f : ℕ → List Ident) : ((List.range 3).flatMap fun k => (f k).map (k, ·)).Nodup ↔ ∀ k < 3, (f k).Nodup := by
  rw [List.nodup_flatMap]
  simp only [List.mem_range, List.nodup_map_iff (Prod.mk_right_injective _)]
  refine and_iff_left (List.nodup_range.imp fun ne => ?_)
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨u, -, rfl⟩ ⟨v, -, e⟩
  exact ne (congrArg Prod.fst e).symm
theorem kinds_count (f : ℕ → List Ident) (d : Bytes) :
    ((List.range 3).flatMap fun k => (f k).map (k, ·)).countP (·.2.1 = d) = ((List.range 3).flatMap f).countP (·.1 = d) := by
  simp [List.range_succ, List.countP_map, Function.comp_def]
/-- The clauses on stock and items, in the two forms. -/
theorem stock_iff (O : Office) : Stock g (¬ O.broken) O.batches (loose O ++ (aside O.beside ++ listedIn O.work)) ↔
    ((O.batches.map fun b => b.1.digest).Nodup ∧ (∀ a ∈ O.batches, ∀ b ∈ O.batches, a.1.source.rid = b.1.source.rid → a.1.source = b.1.source) ∧
      ∀ b ∈ O.batches, FitStored g b.1 ∧ b.2.2 &&& crew b.1.source = b.2.2 ∧
        let n := ((List.range 3).flatMap O.items).countP (·.1 = bytes b.1.digest.val); n ≤ b.2.1 ∧ (¬ O.broken → n = b.2.1)) ∧
    (∀ kind < 3, (O.items kind).Nodup) ∧ (∀ x ∈ O.items 0, (O.kept x).isSome) ∧
      (∀ x ∈ O.items 1, ∃ b ∈ O.stored x, x.2 < b.1.source.order.kits.val) ∧ ∀ x ∈ O.items 2, ∃ b ∈ O.stored x, x.2 < b.1.source.order.coins.val := by
  have q := (items_perm O).trans (live_eq O ▸ List.perm_append_comm.append_left _)
  have mem : ∀ y, y ∈ ((List.range 3).flatMap fun k => (O.items k).map (k, ·)) ↔ y.1 < 3 ∧ y.2 ∈ O.items y.1 := fun y => by
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨by rintro ⟨k, a, x, b, rfl⟩; exact ⟨a, b⟩, fun k => ⟨_, k.1, _, k.2, rfl⟩⟩
  constructor
  · intro h
    have h := h.perm q.symm
    have st : ∀ k < 3, ∀ x ∈ O.items k, ∃ b, O.stored x = some b ∧ Has b.1 (k, x) := fun k hk x m => by
      obtain ⟨b, hb, e⟩ := h.known (k, x) ((mem _).2 ⟨hk, m⟩)
      exact ⟨b, stored_of_mem h.names hb e.1, e⟩
    refine ⟨⟨h.names, h.rids, fun b m => ⟨(h.fit b m).1, (h.fit b m).2, kinds_count .. ▸ h.count b m⟩⟩, (kinds_nodup _).1 h.once, fun x m => ?_,
      fun x m => ?_, fun x m => ?_⟩
    · obtain ⟨b, e, k⟩ := st 0 (by omega) x m
      rw [Office.kept, e]; simpa using k.2
    · obtain ⟨b, e, k⟩ := st 1 (by omega) x m
      exact ⟨b, e, by simpa using k.2⟩
    · obtain ⟨b, e, k⟩ := st 2 (by omega) x m
      exact ⟨b, e, by simpa using k.2⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
    refine Stock.perm ⟨(kinds_nodup _).2 h4, h1, h2, fun b m => ⟨(h3 b m).1, (h3 b m).2.1⟩, fun b m => kinds_count .. ▸ (h3 b m).2.2, fun ⟨k, x⟩ m => ?_⟩ q
    obtain ⟨hk, m⟩ := (mem _).1 m
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by dsimp only at hk; omega
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h5 x m)
      obtain ⟨b, e, u⟩ := Option.bind_eq_some_iff.1 hy
      exact ⟨b, (mem_of_stored e).1, (mem_of_stored e).2, by simp [u]⟩
    · obtain ⟨b, e, u⟩ := h6 x m
      exact ⟨b, (mem_of_stored e).1, (mem_of_stored e).2, by simpa using u⟩
    · obtain ⟨b, e, u⟩ := h7 x m
      exact ⟨b, (mem_of_stored e).1, (mem_of_stored e).2, by simpa using u⟩

end Refine.FrazilRobust.Proof.Bureau
