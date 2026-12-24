import MoulinMajority.Sealed.Adaptive.Moves.Witness.Steps
import MoulinMajority.Sealed.Adaptive.Moves.Witness.KeysBase
/-! # Both ends of a pair read the same keys, tags and streams -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Pairs
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i j : Party G} {S : Party G × Party G → Dig} {h x : Party G → Dig} {y : List Bytes} {key : KeyInfo} {name : Bytes}
  {t : Task G} {s : Store G}

/-! ## Names and stores -/
theorem in_placed {U : Finset (Party G)} : j ∈ placed t U ↔ j ∈ U := by
  simp only [placed, List.mem_append, mem_sort, mem_sdiff, mem_inter]; tauto
theorem name_swap (ne : j ≠ i) : nameOf K t o h x y j i = nameOf K t o h x y i j := by
  rcases lt_or_gt_of_ne ne with u | u <;> simp [nameOf, u, u.not_gt]
theorem name_from (ne : j ≠ i) : (nameOf K t o h x y i j).from i j = (capsule K t o h x y i j).1 ∧ (nameOf K t o h x y i j).from j i = (capsule K t o h x y j i).1 := by
  rcases lt_or_gt_of_ne ne with u | u <;> simp [nameOf, Handle.from, u, u.not_gt]
theorem trueKey_swap (ne : j ≠ i) : trueKey K t o h x y j i = trueKey K t o h x y i j := by
  unfold trueKey; rw [name_swap ne]; exact joined_swap ..
theorem look_made {l : List (Party G)} (f : Party G → Ct × Short) (m : j ∈ l) : (l.map fun j => ((j, (f j).1), (f j).2)).lookup (j, (f j).1) = some (f j).2 := by
  induction l with
  | nil => cases m
  | cons k l ih =>
    by_cases u : j = k
    · subst u; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne fun e => u (congrArg Prod.fst e)]; exact ih ((List.mem_cons.1 m).resolve_left u)
/-- A machine that has kept its secret and holds its seed forms the true key. -/
theorem key_true (ne : j ≠ i) (made : s.2.made.lookup (j, (capsule K t o h x y i j).1) = some (capsule K t o h x y i j).2) (seed : s.2.seed = x i)
    (ok : decaps (gear K G) (x i) (capsule K t o h x y j i).1 = (capsule K t o h x y j i).2) : keyAt T K o i s j (some (nameOf K t o h x y i j)) = trueKey K t o h x y i j := by
  rw [key_some ne, (name_from ne).1, (name_from ne).2, made, seed, ok]; rfl
theorem old_new (mi : i ∈ G.members 0) : i ∉ G.members 1 := fun u => absurd ((mem_filter.1 mi).2.symm.trans (mem_filter.1 u).2) (by decide)
theorem all_born : everyone (born G) = G.members 0 := union_empty _
theorem mates_handed : j ∈ mates i (handed G key) ↔ if i ∈ G.members 1 then j ≠ i ∧ j ∈ everyone (handed G key) else j ∈ G.members 1 := by
  show j ∈ (if i ∈ G.members 1 then _ else _) ↔ _
  split_ifs; exacts [mem_erase, .rfl]
theorem mate_ne (m : j ∈ mates i (handed G key)) : j ≠ i := by
  rw [mates_handed] at m; split_ifs at m with u
  exacts [m.1, fun e => u (e ▸ m)]
theorem mates_swap (mi : i ∈ everyone (handed G key)) (m : j ∈ mates i (handed G key)) : j ∈ everyone (handed G key) ∧ i ∈ mates j (handed G key) := by
  have ne := mate_ne m
  rw [mates_handed] at m ⊢
  by_cases u : i ∈ G.members 1
  · rw [if_pos u] at m; exact ⟨m.2, by split_ifs; exacts [⟨ne.symm, mi⟩, u]⟩
  · rw [if_neg u] at m; exact ⟨mem_union_right _ m, by rw [if_pos m]; exact ⟨ne.symm, mi⟩⟩
theorem one_fixed : (storeOne T K o i S h x).2.seed = x i ∧ (storeOne T K o i S h x).2.pk = keysOf K x := by unfold storeOne; split_ifs <;> exact ⟨rfl, rfl⟩
theorem two_fixed : (storeTwo T K o i S h x y key).2.seed = x i ∧ (storeTwo T K o i S h x y key).2.pk = keysOf K x := by unfold storeTwo; split_ifs <;> exact one_fixed
theorem one_made {a} (m : a ∈ (storeOne T K o i S h x).2.made) : i ∈ G.members 0 ∧ a.1.1 ∈ G.members 0 ∧ a.2 = (capsule K (born G) o h x (partsOne T K o x) i a.1.1).2 := by
  unfold storeOne at m; split_ifs at m with u
  · obtain ⟨k, mk, rfl⟩ := List.mem_map.1 m
    exact ⟨u, mem_of_mem_erase (in_placed.1 mk), rfl⟩
  · cases m
theorem one_look (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) :
    (storeOne T K o i S h x).2.made.lookup (j, (capsule K (born G) o h x (partsOne T K o x) i j).1) = some (capsule K (born G) o h x (partsOne T K o x) i j).2 := by
  rw [storeOne, if_pos mi]; exact look_made (fun j => capsule K (born G) o h x (partsOne T K o x) i j) (in_placed.2 mj)
theorem two_made (mi : i ∈ everyone (handed G key)) : (storeTwo T K o i S h x y key).2.made = (storeOne T K o i S h x).2.made ++
    (placed (handed G key) (mates i (handed G key))).map fun j => ((j, (capsule K (handed G key) o h x y i j).1), (capsule K (handed G key) o h x y i j).2) := by
  rw [storeTwo, if_pos mi]; rfl
theorem not_mate {a} (m : a ∈ (storeOne T K o i S h x).2.made) : a.1.1 ∉ mates i (handed G key) := fun u => by
  obtain ⟨a, b, -⟩ := one_made m
  rw [mates_handed, if_neg (old_new a)] at u
  exact old_new b u

/-! ## The keys of the two runs -/
theorem at_born (un : Unfailing K (born G) o h x (partsOne T K o x)) (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) :
    keyAt T K o i (storeOne T K o i S h x) j (some (nameOf K (born G) o h x (partsOne T K o x) i j)) = trueKey K (born G) o h x (partsOne T K o x) i j :=
  key_true (ne_of_mem_erase mj) (one_look mi mj) one_fixed.1 (un j (all_born ▸ mem_of_mem_erase mj) i (mem_erase.2 ⟨(ne_of_mem_erase mj).symm, mi⟩))
theorem at_kept (un : Unfailing K (born G) o h x (partsOne T K o x)) (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) :
    keyAt T K o i (storeTwo T K o i S h x y key) j (some (nameOf K (born G) o h x (partsOne T K o x) i j)) = trueKey K (born G) o h x (partsOne T K o x) i j :=
  key_true (ne_of_mem_erase mj) (by rw [two_made (mem_union_left _ mi), List.lookup_append, one_look mi mj, Option.some_or]) two_fixed.1
    (un j (all_born ▸ mem_of_mem_erase mj) i (mem_erase.2 ⟨(ne_of_mem_erase mj).symm, mi⟩))
theorem at_handed (un' : Unfailing K (handed G key) o h x y) (mi : i ∈ everyone (handed G key)) (m : j ∈ mates i (handed G key)) :
    keyAt T K o i (storeTwo T K o i S h x y key) j (some (nameOf K (handed G key) o h x y i j)) = trueKey K (handed G key) o h x y i j := by
  refine key_true (mate_ne m) ?_ two_fixed.1 (un' j (mates_swap mi m).1 i (mates_swap mi m).2)
  rw [two_made mi, List.lookup_append, List.lookup_eq_none_iff.2 fun a u => bne_iff_ne.2 fun e => not_mate (key := key) u (by rw [← e]; exact m), Option.none_or]
  exact look_made (fun j => capsule K (handed G key) o h x y i j) (in_placed.2 m)
theorem ring_one (mj : j ∈ (G.members 0).erase i) : ringOne T K o i h x j = some (nameOf K (born G) o h x (partsOne T K o x) i j) := if_pos mj
theorem ring_mate (m : j ∈ mates i (handed G key)) : ringTwo T K o i h x y key j = some (nameOf K (handed G key) o h x y i j) := if_pos m
theorem ring_old (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) : ringTwo T K o i h x y key j = some (nameOf K (born G) o h x (partsOne T K o x) i j) := by
  refine (if_neg fun u => ?_).trans ((congrFun (if_pos mi) j).trans ((if_pos (mem_of_mem_erase mj)).trans (ring_one mj)))
  rw [mates_handed, if_neg (old_new mi)] at u
  exact old_new (mem_of_mem_erase mj) u
/-- The labels of two members of one committee in a key generation. -/
theorem labels_born (hG : G.Fit) (e : Option (Handle G)) (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) :
    nums e ∅ i j = (.inl (G.point i), .inl (G.point j)) ∧ marks e ∅ i j = (.inl (G.point i), .inl (G.point j)) ∧
      rising e ∅ (pairOf i j) = (.inl (min (G.point i) (G.point j)), .inl (max (G.point i) (G.point j))) := by
  have mono := (hG.2 0).1
  have mj' := mem_of_mem_erase mj
  have one {a b : Party G} (ma : a ∈ G.members 0) (mb : b ∈ G.members 0) (ne : b ≠ a) : Proper e ∅ a b ∧ marks e ∅ a b = (.inl (G.point a), .inl (G.point b)) := by
    have p : Proper e ∅ a b := .inl ⟨(mem_filter.1 ma).2.trans (mem_filter.1 mb).2.symm, by simp, .inl fun u => ne (mono.injOn ma mb u).symm⟩
    exact ⟨p, by rw [marks, if_pos p, if_pos rfl, number_empty, number_empty]; rfl⟩
  have ne := ne_of_mem_erase mj
  refine ⟨by rw [nums, if_pos (one mi mj' ne).1, number_empty, number_empty], (one mi mj' ne).2, ?_⟩
  rcases lt_or_gt_of_ne ne with u | u
  · have w : G.point j < G.point i := mono mj' mi u
    rw [pairOf, min_eq_right u.le, max_eq_left u.le, rising, if_neg fun c => by simp only [number_empty] at c; omega, (one mj' mi ne.symm).2, min_eq_right w.le, max_eq_left w.le]
  · have w : G.point i < G.point j := mono mi mj' u
    rw [pairOf, min_eq_left u.le, max_eq_right u.le, rising, if_neg fun c => by simp only [number_empty] at c; omega, (one mi mj' ne).2, min_eq_left w.le, max_eq_right w.le]

theorem _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.hears_born (hG : Ready G) (_ev : T.Even K) {g A} (ch : Chosen T K o h x g A) (un : Unfailing K (born G) o h x (partsOne T K o x)) :
    ∃ A' mac mark, Alike A A' ∧ ∀ i ∈ G.members 0, Hears o i (born G) 0 A' mac mark (ringOne T K o i h x) (answers T K o i (storeOne T K o i S h x)) := by
  obtain ⟨A', mac, mark, e, hs⟩ := hears_of (T := T) (K := K) (o := o) hG.1 (t := born G) 0 (fun i => storeOne T K o i S h x) (fun i => ringOne T K o i h x) (fun _ => one_fixed.2)
    (fun _ => rfl) (fun i mi j mj => by
      rw [all_born] at mi mj
      have ne := ne_of_mem_erase mj
      have mi' := mem_erase.2 ⟨ne.symm, mi⟩
      rw [ring_one mj, ring_one mi', at_born un mi mj, at_born un (mem_of_mem_erase mj) mi', name_swap ne, trueKey_swap ne]; exact ⟨rfl, rfl⟩) ch.2.2.1
  refine ⟨A', mac, mark, fun i mi j mj => ?_, fun i mi => hs i (all_born ▸ mi)⟩
  obtain ⟨l₁, l₂, l₃⟩ := labels_born hG.1 (some (nameOf K (born G) o h x (partsOne T K o x) i j)) mi mj
  have a := (hG.1.1 i).2
  have b := (hG.1.1 j).2
  have c := ch.2.2.2 i mi j mj
  have e := e i (all_born ▸ mi) j
  rw [ring_one mj, at_born un mi mj, flowAt, show (born G).receivers = ∅ from rfl, l₁, l₂, l₃, point_run _ _ (by omega) (by omega)] at e
  have few : G.point i ≤ 256 ∧ G.point j ≤ 256 := by omega
  have half (u : Use) (ne : u ≠ .online) (m) := (congrFun ((congrFun e u).trans (update_of_ne ne ..)) m).trans (point_streams ..)
  have p (u : Use) (ne : u ≠ .online) (w : (StreamId.input (u, false, .ofNat _ (G.point i), .ofNat _ (G.point j))).isSome) (m) : (A' i j u m).1 = (A i j u m).1 :=
    (congrArg Prod.fst (half u ne m)).trans (draws_p ((c false).1 u) (by rw [streamIn, if_pos few, Option.isSome_map]; exact w) ..)
  have q (u : Use) (ne : u ≠ .online) (w : (StreamId.input (u, true, .ofNat _ (G.point i), .ofNat _ (G.point j))).isSome) (m) : (A' i j u m).2 = (A i j u m).2 :=
    (congrArg Prod.snd (half u ne m)).trans (draws_q ((c true).1 u) (by rw [streamIn, if_pos few, Option.isSome_map]; exact w) ..)
  refine ⟨fun d => ⟨funext fun m => Prod.ext (p (.point d) nofun rfl m) (q (.point d) nofun rfl m), funext fun m => Prod.ext (p (.deal d) nofun rfl m) (q (.deal d) nofun rfl m)⟩,
    funext fun m => Prod.ext (p .rounding nofun rfl m) (q .rounding nofun rfl m), funext fun m => ?_, fun f m => p (.opening f) nofun rfl m⟩
  have w (k rid b) : (padIn (G := G) k rid (.inl (G.point i), .inl (G.point j)) b).isSome := by rw [padIn, inParts, if_pos (by omega)]; rfl
  exact (congrFun ((congrFun e .online).trans (update_self ..)) m).trans ((point_pad ..).trans (Prod.ext (draws_p (c false).2 (w ..) ..) (draws_q (c true).2 (w ..) ..)))
theorem _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.hears_handed (hG : Ready G) (_ev : T.Even K) {g A} (ch : Chosen T K o h x g A) (un : Unfailing K (born G) o h x (partsOne T K o x)) (_home : key.committee = 0)
    (un' : Unfailing K (handed G key) o h x y) (rid : Dig) :
    ∃ A' mac mark, ∀ i ∈ everyone (handed G key), Hears o i (handed G key) rid A' mac mark (ringTwo T K o i h x y key) (answers T K o i (storeTwo T K o i S h x y key)) := by
  obtain ⟨A', mac, mark, -, hs⟩ := hears_of (T := T) (K := K) (o := o) hG.1 (t := handed G key) rid (fun i => storeTwo T K o i S h x y key) (fun i => ringTwo T K o i h x y key)
    (fun _ => two_fixed.2) (fun _ => rfl) (fun i mi j mj => by
      obtain ⟨ne, mj⟩ := mem_erase.1 mj
      by_cases m : j ∈ mates i (handed G key)
      · have m' := (mates_swap mi m).2
        rw [ring_mate m, ring_mate m', at_handed un' mi m, at_handed un' mj m', name_swap ne, trueKey_swap ne]; exact ⟨rfl, rfl⟩
      have old {a b : Party G} (ma : a ∈ everyone (handed G key)) (mb : b ∈ everyone (handed G key)) (ne : b ≠ a) (u : b ∉ mates a (handed G key)) : a ∈ G.members 0 :=
        (mem_union.1 ma).resolve_right fun w => u (mates_handed.2 ((if_pos w).mpr ⟨ne, mb⟩))
      have oi := old mi mj ne m
      have oj := old mj mi ne.symm fun u => m (mates_swap mj u).2
      have a := mem_erase.2 ⟨ne, oj⟩
      have b := mem_erase.2 ⟨ne.symm, oi⟩
      rw [ring_old oi a, ring_old oj b, at_kept un oi a, at_kept un oj b, name_swap ne, trueKey_swap ne]; exact ⟨rfl, rfl⟩) ch.2.2.1
  exact ⟨A', mac, mark, hs⟩
theorem _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.key_born (_hG : Ready G) (un : Unfailing K (born G) o h x (partsOne T K o x)) (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) :
    let e := nameOf K (born G) o h x (partsOne T K o x) i j; let k := trueKey K (born G) o h x (partsOne T K o x) i j
    pairKey T K o i (storeOne T K o i S h x) j e = .pure k ∧ pairKey T K o j (storeOne T K o j S h x) i e = .pure k := by
  have ne := ne_of_mem_erase mj
  refine ⟨by rw [pairKey_eq, at_born un mi mj], ?_⟩
  rw [pairKey_eq, ← name_swap ne, at_born un (mem_of_mem_erase mj) (mem_erase.2 ⟨ne.symm, mi⟩), trueKey_swap ne]
theorem _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.key_handed (_hG : Ready G) (_home : key.committee = 0) (un' : Unfailing K (handed G key) o h x y) (mi : i ∈ G.members 1) (mj : j ∈ (G.members 1).erase i) :
    let e := nameOf K (handed G key) o h x y i j; let k := trueKey K (handed G key) o h x y i j
    pairKey T K o i (storeTwo T K o i S h x y key) j e = .pure k ∧ pairKey T K o j (storeTwo T K o j S h x y key) i e = .pure k := by
  obtain ⟨ne, mj⟩ := mem_erase.1 mj
  have mi' : i ∈ everyone (handed G key) := mem_union_right _ mi
  have m : j ∈ mates i (handed G key) := mates_handed.2 ((if_pos mi).mpr ⟨ne, mem_union_right _ mj⟩)
  refine ⟨by rw [pairKey_eq, at_handed un' mi' m], ?_⟩
  rw [pairKey_eq, ← name_swap ne, at_handed un' (mates_swap mi' m).1 (mates_swap mi' m).2, trueKey_swap ne]
/-- No machine makes two ciphertexts for one partner. -/
theorem _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.made_once (_hG : Ready G) (_home : key.committee = 0) : ∀ s ∈ [storeZero K i S h x, storeOne T K o i S h x, storeTwo T K o i S h x y key], ∀ a ∈ s.2.made, ∀ b ∈ s.2.made, a.1 = b.1 → a.2 = b.2 := by
  have one : ∀ a ∈ (storeOne T K o i S h x).2.made, ∀ b ∈ (storeOne T K o i S h x).2.made, a.1 = b.1 → a.2 = b.2 := fun a u b v e => by rw [(one_made u).2.2, (one_made v).2.2, e]
  refine List.forall_mem_cons.2 ⟨fun _ u => (nomatch u), List.forall_mem_cons.2 ⟨one, List.forall_mem_singleton.2 ?_⟩⟩
  by_cases mi : i ∈ everyone (handed G key)
  swap; · rw [storeTwo, if_neg mi]; exact one
  rw [two_made mi]
  intro a u b v e
  rcases List.mem_append.1 u with u | u <;> rcases List.mem_append.1 v with v | v
  · exact one a u b v e
  · obtain ⟨k, mk, rfl⟩ := List.mem_map.1 v
    exact (not_mate (key := key) u (by rw [e]; exact in_placed.1 mk)).elim
  · obtain ⟨k, mk, rfl⟩ := List.mem_map.1 u
    exact (not_mate (key := key) v (by rw [← e]; exact in_placed.1 mk)).elim
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 u
    obtain ⟨k', -, rfl⟩ := List.mem_map.1 v
    obtain rfl : k = k' := congrArg Prod.fst e
    rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Pairs
