import MoulinMajority.Sealed.Adaptive.Keys.WitnessHands
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Stores
/-! # The keys of a resharing, and the moves of its network -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Given
variable {G : Setup} {o : Tables G} {W : Gear G} {dec : Bytes → Inner G} {K : Party G × Party G → Dig} {h x : Party G → Dig} {i j : Party G} {N : ℕ} {F : Party G → Option ℕ}

/-! ## The moves -/
section
variable {c : Threshold.Move (layered W) → Bool} {a b b' : ℕ} {key : KeyInfo} (q : ∀ y, c (.oracle y) = false) (g : ∀ i p y, (c (.step i 0 (.inr (.give p y)))).toNat ≤ a)
    (f : ∀ i, (c (.corrupt i)).toNat ≤ a) (s : Law.Calls c (starting W) b) (s' : Law.Calls c (toEach W (everyone (handed G key)) fun _ => .start 1 (handed G key) (0, 0)) b')
include q g f s s'
theorem calls_hand (m) : Law.Calls c (handTurns W dec N key F (m + 1)) (b + b' + a * G.n * (2 * N + 10 + 2 * m)) := by
  have falls (n) : Law.Calls c (each G.n fun i => if F i = some n then discard (fall W i) else pure ()) (G.n * a) :=
    calls_each fun i => calls_ite (Law.calls_map.2 ⟨f i, fun _ => trivial⟩) trivial
  have later (m y) : Law.Calls c (handTurn W dec key (m + 1) y) (a * G.n) := by
    rw [handTurn, if_neg (Nat.succ_ne_zero _)]; split_ifs
    · exact Law.calls_mono (calls_add (calls_none fun _ => calls_look q _) fun _ => calls_add (calls_look q _) fun _ => calls_add (calls_look q _) fun _ =>
        calls_add (m := 0) (calls_gives g ..) fun _ => trivial) (by omega)
    all_goals exact Law.calls_mono (calls_add (calls_reply q ..) fun _ => calls_add (m := 0) (calls_gives g ..) fun _ => trivial) (by omega)
  induction m with
  | zero => exact Law.calls_mono (calls_add (calls_turns q g f s (N + 4)) fun _ => calls_add (falls _) fun _ => Law.calls_map.2 s') (le_of_eq (by ring))
  | succ m ih => exact Law.calls_mono (calls_add ih fun y => calls_add (falls _) fun _ => later m y) (le_of_eq (by ring))
attribute [local irreducible] handTurns in
theorem calls_moving : Law.Calls c (moving W dec N key F) (b + b' + a * G.n * (2 * N + 22)) :=
  Law.calls_map.2 (calls_acting q (Law.calls_mono (calls_hand q g f s s' 6) (le_of_eq (by ring))) _)
end
theorem old_new (mi : i ∈ G.members 0) : i ∉ G.members 1 := fun u => absurd ((mem_filter.1 mi).2.symm.trans (mem_filter.1 u).2) (by decide)
theorem mates_handed {key} : j ∈ mates i (handed G key) ↔ if i ∈ G.members 1 then j ≠ i ∧ j ∈ everyone (handed G key) else j ∈ G.members 1 := by
  show j ∈ (if i ∈ G.members 1 then _ else _) ↔ _
  split_ifs; exacts [mem_erase, .rfl]
theorem mate_ne {key} (m : j ∈ mates i (handed G key)) : j ≠ i := by
  rw [mates_handed] at m; split_ifs at m with u
  exacts [m.1, fun e => u (e ▸ m)]
attribute [local irreducible] moving in
theorem paced_moving {key} (hN : N ≤ 30) : Paced (fun _ => moving W dec N key F) (84 * G.n) univ.offDiag 2 := by
  refine ⟨fun _ => ?_, fun _ => ⟨fun i => ?_, ?_⟩⟩
  · have few : G.n + G.n + 1 * G.n * (2 * N + 22) ≤ 84 * G.n := by nlinarith
    refine Law.calls_mono (calls_moving (c := (!·.isOracle)) (a := 1) (b := G.n) (b' := G.n) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) ?_ ?_) few
    · simpa [starting] using calls_toEach (c := (!·.isOracle)) (k := fun _ => 1) fun _ => le_rfl
    · simpa using calls_toEach (c := (!·.isOracle)) (k := fun _ => 1) fun _ => le_rfl
  · refine Law.calls_mono (calls_moving (a := 0) (b := 1) (b' := 1) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) ?_ ?_) (by simp)
    · simpa [starting] using calls_toEach (c := keyStart i) (k := fun j => if j = i then 1 else 0) fun j => by by_cases u : j = i <;> simp [keyStart, u]
    · simpa using calls_toEach (c := keyStart i) (k := fun j => if j = i then 1 else 0) fun j => by by_cases u : j = i <;> simp [keyStart, u]
  · refine Law.calls_mono (calls_moving (a := 0) (b := 0) (b' := 0) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) ?_ ?_) (by simp)
    · simpa [starting] using calls_toEach (c := outside univ.offDiag) (k := fun _ => 0) fun j => by simp +contextual [outside, mates_born, eq_comm]
    · simpa using calls_toEach (c := outside univ.offDiag) (k := fun _ => 0) fun j => by simpa [outside] using fun u => mate_ne u rfl

/-! ## The keys -/
/-- The resharing on the static side. -/
abbrev handed₀ (G : Setup) (key : MoulinMajority.KeyInfo) : MoulinMajority.Task (Old G) := .reshare (G.members 0) key 1
variable {key : MoulinMajority.KeyInfo} {v : Party G → Vals}
variable (o W K h x key) in
/-- The names that a party brings to the resharing. -/
def brought (i j : Party G) : Option (MoulinMajority.Sealed.Keys.Handle (Old G)) :=
  if i ∈ G.members 0 then if j ∈ G.members key.committee then names o W K h x (trueCts o W K h x i) i j else none else none
variable (o W K h x key) in
abbrev lastStores : Party G → Store G := startedAll o W (handed₀ G key) (laterStores o W K h x)
variable (o W K h x key) in
abbrev newCts : Party G → Party G → Ct := sentTo (handed G key.up) (firstWords o W (handed₀ G key) (laterStores o W K h x))
variable (o W K h x key v) in
def newNames (i : Party G) : MoulinMajority.Sealed.Keys.Ring (Old G) :=
  ringAfter (firstSeat o W i (laterStores o W K h x i) (handed₀ G key) (v i) (brought o W K h x key i)) i (newCts o W K h x key i)
variable (o W h x key) in
def again (i j : Party G) : Ct × Short := encaps W (publicKeys W x j) (coinsAt o (h i) (0, 0) (handed G key.up) i j)
variable (o W h x key) in
def newName (i j : Party G) : Handle G :=
  if i < j then (handed G key.up, (again o W h x key i j).1, (again o W h x key j i).1) else (handed G key.up, (again o W h x key j i).1, (again o W h x key i j).1)
theorem sealed_again : sealedFor o W i (laterStores o W K h x i) (handed G key.up) j = again o W h x key i j := by unfold laterStores startedAll; split_ifs <;> rfl
theorem mates_swap (mi : i ∈ everyone (handed G key.up)) (m : j ∈ mates i (handed G key.up)) : j ∈ everyone (handed G key.up) ∧ i ∈ mates j (handed G key.up) := by
  have ne := mate_ne m
  rw [mates_handed] at m ⊢
  by_cases u : i ∈ G.members 1
  · rw [if_pos u] at m; exact ⟨m.2, by split_ifs; exacts [⟨ne.symm, mi⟩, u]⟩
  · rw [if_neg u] at m; exact ⟨mem_union_right _ m, by rw [if_pos m]; exact ⟨ne.symm, mi⟩⟩
theorem newNames_up (mi : i ∈ everyone (handed G key.up)) : upRing (newNames o W K h x key v i) j =
    if j ∈ mates i (handed G key.up) then some (newName o W h x key i j) else upRing (brought o W K h x key i) j := by
  unfold upRing newNames ringAfter
  refine (apply_ite (Option.map upHandle) ..).trans (ite_congr rfl (fun u => congrArg some ?_) fun _ => rfl)
  rw [show (firstSeat o W i (laterStores o W K h x i) (handed₀ G key) (v i) (brought o W K h x key i)).sent j = _ from (if_pos u).trans (congrArg Prod.fst sealed_again),
    show newCts o W K h x key i j = _ from (sentTo_first (t := handed₀ G key) (mates_swap mi u).1 (mates_swap mi u).2).trans (congrArg Prod.fst sealed_again)]
  exact apply_ite upHandle ..
theorem key_again (ok : UnfailingAgain W key.up o h x) (mi : i ∈ everyone (handed G key.up)) (m : j ∈ mates i (handed G key.up)) : let e := newName o W h x key i j
    keyAt o W i (lastStores o W K h x key i) j (some e) = joined (o (.inr (.half (List.ofFn (again o W h x key i j).2) (W.input i j e))))
      (o (.inr (.half (List.ofFn (again o W h x key j i).2) (W.input j i e)))) := by
  intro e
  have ne := mate_ne m
  have fr : e.from i j = (again o W h x key i j).1 ∧ e.from j i = (again o W h x key j i).1 := by
    rcases lt_or_gt_of_ne ne with u | u <;> simp [e, newName, Handle.from, u, u.not_gt]
  have sd : (laterStores o W K h x i).2.seed = x i := by unfold laterStores startedAll; split_ifs <;> rfl
  have none : (laterStores o W K h x i).2.made.lookup (j, (again o W h x key i j).1) = none := by
    unfold laterStores startedAll; split_ifs with u
    swap; · rfl
    refine List.lookup_eq_none_iff.2 fun y my => bne_iff_ne.2 fun e => ?_
    obtain ⟨k, mk, rfl⟩ := List.mem_map.1 my
    have u' : i ∈ G.members 0 := everyone_born ▸ u
    rw [mates_handed, if_neg (old_new u')] at m
    exact old_new (mem_of_mem_erase ((mem_sort _).1 mk)) ((show j = k from congrArg Prod.fst e) ▸ m)
  have := look_made (fun j => again o W h x key i j) ((mem_sort (· ≤ ·)).2 m)
  rw [key_some ne, fr.1, fr.2, show lastStores o W K h x key i = _ from if_pos mi]
  dsimp only [started]
  rw [List.lookup_append, none, Option.none_or, sd, show decaps W (x i) (again o W h x key j i).1 = _ from ok j i,
    show (fun j => ((j, (sealedFor o W i (laterStores o W K h x i) (handed₀ G key).up j).1), (sealedFor o W i (laterStores o W K h x i) (handed₀ G key).up j).2)) = _ from
      funext fun j => congrArg (fun y : Ct × Short => ((j, y.1), y.2)) sealed_again]
  erw [this]; rfl
theorem newName_swap (ne : j ≠ i) : newName o W h x key j i = newName o W h x key i j := by
  rcases lt_or_gt_of_ne ne with u | u <;> simp [newName, u, u.not_gt]
theorem key_both (ok : UnfailingAgain W key.up o h x) (mi : i ∈ everyone (handed G key.up)) (m : j ∈ mates i (handed G key.up)) :
    keyAt o W j (lastStores o W K h x key j) i (some (newName o W h x key i j)) = keyAt o W i (lastStores o W K h x key i) j (some (newName o W h x key i j)) := by
  have := key_again (K := K) ok (mates_swap mi m).1 (mates_swap mi m).2
  rw [newName_swap (mate_ne m)] at this
  exact this.trans ((joined_swap ..).trans (key_again ok mi m).symm)
theorem key_kept (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) (c) : let e := named i j (made W o h x i j).1 c
    keyAt o W i (lastStores o W K h x key i) j (some e) = keyAt o W i (laterStores o W K h x i) j (some e) := by
  intro e
  have ne := ne_of_mem_erase mj
  have : (laterStores o W K h x i).2.made.lookup (j, (made W o h x i j).1) = some (made W o h x i j).2 := by
    rw [laterStores, startedAll, if_pos (everyone_born ▸ mi)]; exact look_made (fun j => made W o h x i j) ((mem_sort (· ≤ ·)).2 mj)
  rw [key_some ne, key_some ne, (from_named ne ..).1, show lastStores o W K h x key i = _ from if_pos (mem_union_left _ mi)]
  dsimp only [started]
  rw [List.lookup_append, this, Option.some_or]
theorem new_keys (home : key.committee = 0) (ok : Unfailing W o h x) (ok' : UnfailingAgain W key.up o h x) : ∃ K' : Party G × Party G → Dig, ∀ i ∈ everyone (handed G key.up), ∀ j,
    keyAt o W i (lastStores o W K h x key i) j (upRing (newNames o W K h x key v i) j) = K' (pairOf i j) := by
  let k (i j) := keyAt o W i (lastStores o W K h x key i) j (upRing (newNames o W K h x key v i) j)
  have both (i) (mi : i ∈ everyone (handed G key.up)) (j) (mj : j ∈ everyone (handed G key.up)) : k i j = k j i := by
    by_cases e : j = i
    · rw [e]
    simp only [k, newNames_up mi, newNames_up mj]
    by_cases m : j ∈ mates i (handed G key.up)
    · rw [if_pos m, if_pos (mates_swap mi m).2, newName_swap e, key_both ok' mi m]
    have old {a b : Party G} (ma : a ∈ everyone (handed G key.up)) (mb : b ∈ everyone (handed G key.up)) (ne : b ≠ a) (u : b ∉ mates a (handed G key.up)) : a ∈ G.members 0 :=
      (mem_union.1 ma).resolve_right fun w => u (mates_handed.2 ((if_pos w).mpr ⟨ne, mb⟩))
    have m' : i ∉ mates j (handed G key.up) := fun u => m (mates_swap mj u).2
    have oi := old mi mj e m
    have oj := old mj mi (Ne.symm e) m'
    have up {a b : Party G} (ma : a ∈ G.members 0) (mb : b ∈ (G.members 0).erase a) : upRing (brought o W K h x key a) b = some (named a b (made W o h x a b).1 (made W o h x b a).1) := by
      rw [← true_ct (K := K) ma mb, ← if_pos mb (t := some _) (e := none), ← names_up]
      exact congrArg (Option.map upHandle) ((if_pos ma).trans (if_pos (home ▸ mem_of_mem_erase mb)))
    have a := mem_erase.2 ⟨e, oj⟩
    have b := mem_erase.2 ⟨Ne.symm e, oi⟩
    rw [if_neg m, if_neg m', up oi a, up oj b, key_kept oi a, key_kept oj b, (true_key ok oi a).1, named_swap e, (true_key ok oi a).2]
  obtain ⟨K', e⟩ := shared_keys (f := fun i j => if i ∈ everyone (handed G key.up) then k i j else if j ∈ everyone (handed G key.up) then k j i else K (pairOf i j)) fun i j => by
    split_ifs with a b b
    exacts [both i a j b, rfl, rfl, congrArg K (swap ..)]
  exact ⟨K', fun i mi j => (if_pos mi).symm.trans (e i j)⟩
end MoulinMajority.Adaptive.Sealed.Keys.Witness
