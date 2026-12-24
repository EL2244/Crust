import Refine.MoulinHelpedSealed.Proof.WrapperEnds
import Refine.MoulinHelpedSealed.Proof.ValuesSteps
import MoulinHelped.Proof.ByteEncode
/-! # The wrapper: how a task is read -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
open Aeneas.Std.WP
open Refine.HelpedLayer (Among Seated Waits Tested Wrapped Cuts onChannel digest closedBytes Leaves Octets)
variable {G : Setup} {V α : Type}
open Refine.Helped (taskParts keyHashAt)
theorem le_one (x : Fin 256) : le 1 x.val = [x] := by simp [le]
theorem le_one' (x : ℕ) : le 1 x = [.ofNat 256 x] := by simp [le]
theorem encode_append (l l' : List Bytes) : encode (l ++ l') = encode l ++ encode l' := List.flatMap_append
variable {N : Setting G V} {X : Tables} {pub : List KeyInfo} {S : Finset (Party G)} {key : KeyInfo} {K : Size}
/-- Parts that the game reads as a task, with the right hashes, are those that the code forms. -/
theorem parts_of {ps : List Bytes} {t} (h : N.task pub ps = some t) : ∃ S key K, t = .batch S key K ∧ pub.find? (N.name · = ps.getD 5 []) = some key ∧
    (ps.getD 3 [] = List.ofFn (X.hashOf "cohort" [N.committee]) → ps.getD (ps.length - 2) [] = keyHashAt X key →
      ps = taskParts X N.committee [] (N.name key) t ++ [text "sealed"]) := by
  unfold Setting.task at h
  split at h
  swap; · cases h
  next version kind K c listed nb sg more =>
  obtain ⟨key, hk, h2⟩ := Option.bind_eq_some_iff.1 h
  clear h
  have nm : N.name key = nb := by simpa using List.find?_some hk
  split at h2
  swap; · cases h2
  next u =>
  obtain ⟨rfl, el, es⟩ := u
  have k2 (e : kind.val = 2) : kind = 2 := Fin.ext e
  have k4 (e : kind.val = 4) : kind = 4 := Fin.ext e
  split at h2
  · split at h2
    swap; · cases h2
    next v =>
    cases h2; subst v
    refine ⟨_, key, _, rfl, hk, fun h1 h2 => ?_⟩
    obtain rfl := k2 ‹_›
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons, List.length_nil] at h1 h2
    simp only [taskParts, if_true, Task.attempts, le_one, Task.partyList, Task.parties, ← el, ← es, nm, ← h1, ← h2]; rfl
  · split at h2
    swap; · cases h2
    next v =>
    cases h2; obtain ⟨v, rfl⟩ := v
    refine ⟨_, key, _, rfl, hk, fun h1 h2 => ?_⟩
    obtain rfl := k4 ‹_›
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons, List.length_nil] at h1 h2
    simp only [taskParts, Task.attempts, le_one, Task.partyList, Task.parties, ← el, ← es, nm, ← h1, ← h2]
    split
    · next c => exact (v (Fin.ext c)).elim
    · rfl
  · cases h2
theorem task_of (hG : Laid G) (hk : pub.find? (N.name · = N.name key) = some key) (home : key.committee = N.home) (ok : (Task.batch S key K : MoulinHelped.Task G).Ok) :
    let ps := taskParts X N.committee [] (N.name key) (.batch S key K : MoulinHelped.Task G) ++ [text "sealed"]
    N.task pub ps = some (.batch S key K) ∧ ps.getD 5 [] = N.name key ∧ ps.getD 3 [] = List.ofFn (X.hashOf "cohort" [N.committee]) ∧
      ps.getD (ps.length - 2) [] = keyHashAt X key := by
  have sub : S ⊆ G.members N.home := home ▸ ok.1
  have h128 : #S ≤ 128 := (card_le_card sub).trans (hG.card_le _)
  have es : (G.members N.home).filter (fun i => (counted ((S.sort (· ≤ ·)).map G.point)).tail.contains (.ofNat 256 (G.point i))) = S := by
    ext i
    simp only [mem_filter, MoulinHelped.counted, le_one', List.singleton_append, List.tail_cons, List.contains_iff_mem, List.mem_flatMap, List.mem_map, mem_sort, List.mem_singleton]
    refine ⟨fun ⟨m, _, ⟨j, hj, rfl⟩, e⟩ => ?_, fun m => ⟨sub m, _, ⟨i, m, rfl⟩, rfl⟩⟩
    have a := hG.ok.1 i; have b := hG.ok.1 j
    have : G.point i = G.point j := by have := congrArg Fin.val e; simp only [Fin.ofNat] at this; omega
    rwa [(hG.ok.2 _).1.injOn m (sub hj) this]
  have et : ((counted (K.signers.sort (· ≤ ·))).tail.map (·.val)).toFinset = K.signers := by
    ext n
    simp only [MoulinHelped.counted, le_one', List.singleton_append, List.tail_cons, List.mem_toFinset, List.mem_map, List.mem_flatMap, mem_sort, List.mem_singleton]
    have lt {x} (m : x ∈ K.signers) : x % 256 = x := by
      obtain ⟨j, -, rfl⟩ := mem_image.1 (ok.2.2.1.2.2 m); have := hG.ok.1 j; omega
    exact ⟨fun ⟨_, ⟨x, m, rfl⟩, e⟩ => by rw [← e]; exact (show (Fin.ofNat 256 x).val = x from lt m).symm ▸ m, fun m => ⟨_, ⟨n, m, rfl⟩, lt m⟩⟩
  obtain ⟨k, sl, w, T⟩ := K
  dsimp only at et
  have k32 : k % 256 = k := Nat.mod_eq_of_lt (by have := ok.2.2.2.2.1; omega)
  rcases ok.2.2.2.2.2.2 with ⟨rfl, rfl⟩ | u
  · simp only [taskParts, if_true, Task.attempts, le_one', Task.partyList, Task.parties, List.cons_append, List.nil_append, Setting.task, hk, Option.bind_some, es, et, and_self]
    exact ⟨by simp only [Fin.ofNat, k32]; rfl, rfl, rfl, rfl⟩
  · have s0 : sl ≠ 0 := by omega
    have s1 : sl % 256 = sl := Nat.mod_eq_of_lt (by omega)
    have s2 : w % 256 = w := Nat.mod_eq_of_lt (by omega)
    simp only [taskParts, if_neg s0, Task.attempts, le_one', Task.partyList, Task.parties, List.cons_append, List.nil_append, Setting.task, hk, Option.bind_some, es, et, and_self, if_true]
    refine ⟨(if_pos ⟨fun c => s0 (s1 ▸ congrArg Fin.val c), rfl⟩).trans ?_, rfl, rfl, rfl⟩
    simp only [Fin.ofNat, k32, s1, s2]
namespace Fixed
variable {F : Fixed G V} {task : Bytes}
/-- The bytes of the sealed task on the key. -/
def Takes (F : Fixed G V) (task : Bytes) (S : Finset (Party G)) (key : KeyInfo) (K : Size) : Prop := (Task.batch S key K : MoulinHelped.Task G).Ok ∧
  task = encode (taskParts F.X F.N.committee [] (F.N.name key) (.batch S key K : MoulinHelped.Task G) ++ [text "sealed"])
theorem Takes.order (g : F.Good) (h : F.Takes task S key K) (hl : task.length < 2 ^ 60) (hk : (F.store.1.map (·.2.1)).find? (F.N.name · = part task 5) = some key) (p period seed) :
    let ps := taskParts F.X F.N.committee [] (F.N.name key) (.batch S key K : MoulinHelped.Task G) ++ [text "sealed"]
    decodeParts task = some ps ∧ F.N.task (F.store.1.map (·.2.1)) ps = some (.batch S key K) ∧
      Hop.eval F.octet (F.N.order (F.store.1.map (·.2.1)) (.open p task period seed)) =
        .start p (.batch S key K) (period + 2 ^ 64 * (if K.slots = 0 then 2 else 4), seed) ps := by
  intro ps
  have dc : decodeParts task = some ps := by rw [h.2]; exact Byte.decode_encode _ (h.2 ▸ hl.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  have nm : F.N.name key = part task 5 := by simpa using List.find?_some hk
  obtain ⟨y, my, ey⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hk)
  obtain ⟨a, -, c, e⟩ := task_of (X := F.X) g.suits.laid (nm ▸ hk) (ey ▸ g.home y my) h.1
  refine ⟨dc, a, ?_⟩
  rw [eval_order, dc, Option.bind_some, a]
  exact if_pos ⟨c, e⟩
/-- The game refuses where the code forms no such task. -/
theorem refuses (d' : Desk G V) (p period seed)
    (no : d'.procs p = none → ∀ S key K, (F.store.1.map (·.2.1)).find? (F.N.name · = part task 5) = some key → F.Takes task S key K → F.i ∈ S →
      F.store.1.find? (fun y => y.1 = F.i ∧ y.2.1 = key) = none) :
    F.runs (d'.step F.i F.D F.store.1 (.inr (Hop.eval F.octet (F.N.order (F.store.1.map (·.2.1)) (.open p task period seed))))) = ((.nothing, none), d') := by
  rw [eval_order]
  split
  swap; · exact runs_self ..
  next ps S key K e =>
  split
  swap; · exact runs_self ..
  next u =>
  rw [runs_start, if_neg]
  rintro ⟨fr, ad, -⟩
  obtain ⟨ps', dc, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨t, et, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  obtain ⟨_, _, _, e, hk, hp⟩ := parts_of (X := F.X) et
  cases e
  have := no fr S key K (by rw [Helped.part, dc]; exact hk) ⟨ad.1, (Byte.decode_sound _ _ dc).symm.trans (congrArg encode (hp u.1 u.2))⟩ ad.2.2.1
  have sh := ad.2.2.2
  simp only [Sessions.share, State.share, if_pos ad.2.2.1, this] at sh
  cases sh
end Fixed
end Refine.MoulinHelpedSealed
