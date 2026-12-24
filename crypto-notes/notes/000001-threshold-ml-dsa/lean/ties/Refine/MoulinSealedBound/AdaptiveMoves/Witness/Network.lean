import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Short
/-! # The bids of the two runs are short -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Kind bytesIn tell toEach cohortOf replying greeting turn turns falls fall acting machine fieldsAt slots piece commonIn ownIn opened points Net Ready twin born handed bornParts handedParts hashAt Apart Chosen Unfailing making moving keysOf trueKey spoiling outright)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table)
open MoulinMajority.Adaptive.Sessions (types pairOf)
open Refine.Moulin (Tables Rest upper)
open Moulin.Proof.Box (Ora Finds)
open MeasureTheory
open scoped ENNReal
open MoulinMajority (encode text counted decodeParts cutBy)
open MoulinMajority.Adaptive (Task)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Forms (flat_le fields_fine deal_size entry_size one_size senders_le first_short places_le ceil_le)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {t : Task G} {d : ℕ}

def Opens : Bid → Prop | .open .. => True | _ => False
theorem Sent.mono {p : Net T K G α} {P Q : α → Prop} (h : Sent p P) (u : ∀ a, P a → Q a) : Sent p Q := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r v => ih r (h.2 r v)⟩
theorem sent_tell {i : Party G} {b : Bid} (h : Short (G := G) (invFun upBidden (.inr b))) : Sent (tell T K i b) fun w => Opens b → (bytesIn w).length ≤ 64 := by
  refine ⟨h, fun r u m => ?_⟩
  rcases r with _ | r
  · exact Nat.zero_le _
  · cases b <;> first | exact u r rfl | cases m
theorem sent_toEach {s} {x : Party G → Bid} (h : ∀ i, Short (G := G) (invFun upBidden (.inr (x i)))) : Sent (toEach T K s x) fun w => ∀ i, Opens (x i) → (bytesIn (w i)).length ≤ 64 :=
  .each (P := fun i w => Opens (x i) → (bytesIn w).length ≤ 64) fun i => by split_ifs; exacts [sent_tell (h i), fun _ => Nat.zero_le _]
theorem Sent.any {p : Net T K G α} {P} (h : Sent p P) : Sent p fun _ => True := h.mono fun _ _ => trivial
theorem sent_cohort (ρ) : Sent (cohortOf T K (G := G) ρ) (·.length = 64) :=
  (Sent.each (P := fun _ _ => True) fun _ => by exact ⟨rfl, fun _ _ => trivial⟩).bind fun _ _ => (Sent.seen _).map fun _ _ => List.length_ofFn
theorem sent_falls (F : Party G → Option ℕ) (n) : Sent (falls T K F n) fun _ => True :=
  (Sent.each (P := fun _ _ => True) fun i => by split_ifs; exacts [⟨trivial, fun _ _ => trivial⟩, trivial]).map fun _ _ => trivial
variable (hG : Ready G) (k : Kind t)
include hG k
theorem sent_replying (p s th) {common : Bytes} {own : Party G → Bytes} (a : common.length ≤ 2 ^ 40) (b : ∀ i, (own i).length ≤ 2 ^ 40) : Sent (replying T K p t s th common own) fun _ => True := by
  have n := places_le hG k
  refine Sent.bind (P := fun row : Bytes => row.length ≤ 256 * 64) ((Sent.mapM (P := fun y : Bytes => y.length = 64) (fun _ => (Sent.seen _).map fun _ _ => by simp [MoulinMajority.Stream.read]) _).map fun v u => ?_) fun row r =>
    (Sent.seen _).bind fun _ _ => (sent_toEach fun i => short_reply ?_).bind fun _ _ => trivial
  · rw [← List.flatMap_id]; exact flat_le (u.1.trans_le (n.1.trans_le n.2.1)) fun y m => (u.2 y m).le
  · have := b i; simp only [List.length_append, MoulinMajority.Byte.le_length]; omega
theorem sent_greeting (p y) {w} (h : ∀ i, (bytesIn (w i)).length ≤ 64) : Sent (greeting T K p t y w) fun _ => True := by
  have n := places_le hG k
  refine (Sent.seen _).bind fun _ _ => sent_replying hG k _ _ _ ?_ fun i => ?_
  · rw [← List.flatMap_def]; exact (flat_le (n.1.trans_le n.2.1) fun i _ => h i).trans (by norm_num)
  · exact (flat_le (first_short (i := i) hG k).1 fun f m => flat_le (c := 1568) ((first_short hG k).2 f m) fun _ _ => List.length_ofFn.le).trans (by norm_num)
omit hG k in
theorem look_mem {κ : Type} [BEq κ] [LawfulBEq κ] {l : List (κ × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨u, v, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
omit hG
theorem piece_short (pos : 1 ≤ d) (m j f i) : (piece t d m j f i).length ≤ 2 ^ 22 := by
  have small : ∀ s ∈ slots t d j, s.2.1.size + s.2.2 ≤ 2 ^ 22 := fun s u => by
    obtain ⟨g, mg, u⟩ := List.mem_flatMap.1 u
    have fn := (fields_fine k pos).2.1 g (List.mem_filter.1 mg).1
    have en := entry_size (j := j) fn
    have tag {l : List (Party G)} {s : (_ × Option (Party G)) × MoulinMajority.Form × ℕ} (u : s ∈ l.map fun i => ((g, some i), ([] : MoulinMajority.Form), 32)) : s.2.1.size + s.2.2 ≤ 2 ^ 22 := by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 u; exact show 0 + 32 ≤ _ by norm_num
    cases g with
    | deal b => obtain ⟨_, -, rfl⟩ := List.mem_map.1 u; exact (deal_size k b).trans (by norm_num)
    | sum a x => cases List.mem_singleton.1 u; exact fn.2.2.trans (by norm_num)
    | batched a x => rcases List.mem_cons.1 u with rfl | u; exacts [(one_size (x := x) fn.2.2.2).trans (by norm_num), tag u]
    | list | echo => rcases List.mem_cons.1 u with rfl | u; exacts [en.trans (by norm_num), tag u]
    | _ => exact fn.elim
  unfold piece
  dsimp only
  rcases e : List.lookup (f, i) _ with _ | y
  · exact Nat.zero_le _
  have my := (List.of_mem_zip (look_mem e)).2
  rcases c : cutBy ((slots t d j).map (·.2)) (m j) with _ | l <;> rw [c] at my
  · cases my
  unfold cutBy at c
  dsimp only at c
  split_ifs at c with u
  cases c
  obtain ⟨x, mx, v⟩ : ∃ x ∈ (slots t d j).map (·.2), y.length = x.1.size + x.2 := by
    have := u.2
    generalize MoulinMajority.pieces _ _ = q at this my
    generalize (slots t d j).map (·.2) = r at this
    induction this with
    | nil => cases my
    | cons a _ ih => rcases List.mem_cons.1 my with rfl | my; exacts [⟨_, .head _, a.1⟩, (ih my).imp fun _ z => ⟨.tail _ z.1, z.2⟩]
  obtain ⟨s, ms, rfl⟩ := List.mem_map.1 mx
  exact v.trans_le (small s ms)
include hG
theorem parts_small (pos : 1 ≤ d) (m i) : (commonIn t d m).length ≤ 2 ^ 32 ∧ (ownIn t d m i).length ≤ 2 ^ 32 := by
  obtain ⟨two, fine, -⟩ := fields_fine k pos
  refine ⟨(flat_le (c := 256 * 2 ^ 22) two fun f u => ?_).trans (by norm_num), (flat_le (c := 256 * 2 ^ 23) two fun f u => ?_).trans (by norm_num)⟩ <;> have fn := fine f u
  · cases f <;> first | exact Nat.zero_le _ | skip
    · exact (MoulinMajority.Byte.pack_length ..).trans_le (fn.2.2.trans (by norm_num))
    all_goals exact flat_le (senders_le hG k fn) fun j _ => piece_short k pos ..
  · refine flat_le (le_trans ?_ (senders_le hG k fn)) fun j _ => ?_
    · cases f <;> first | exact fn.elim | exact List.length_filter_le ..
    have := piece_short k pos m j f (some i)
    cases f <;> first | exact this.trans (by norm_num) | skip
    rename_i x _
    have b := one_size (x := x) ((ceil_le x.2 (t.f + 1)).trans fn.2.2.2)
    rw [List.length_append, MoulinMajority.Byte.pack_length]
    exact (Nat.add_le_add b this).trans (by norm_num)
variable {y : List Bytes} (hy : y.length ≤ 9 ∧ ∀ u ∈ y, u.length ≤ 300) (named : ∀ i, i ∈ t.receivers → (y.getD 5 []).length = 64)
include hy named
theorem sent_turn (p n x) (h : n = 1 → ∀ i, (bytesIn (x.2 i)).length ≤ 64) : Sent (turn T K p t y n x) fun z => n = 0 → ∀ i, (bytesIn (z.2 i)).length ≤ 64 := by
  have len : (encode y).length ≤ 9 * 556 := (MoulinMajority.Byte.encode_length_le y fun u m => (hy.2 u m).trans_lt (lt_of_lt_of_le (b := 2 ^ 9) (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by norm_num)))).trans (by
    refine le_trans (List.sum_le_card_nsmul _ 556 fun u m => ?_) (by rw [List.length_map, smul_eq_mul]; omega)
    obtain ⟨v, mv, rfl⟩ := List.mem_map.1 m
    have := hy.2 v mv; omega)
  rcases n with _ | _ | n
  · refine (sent_toEach fun i => short_open (by omega) fun u => ?_).map fun w u _ i => u i trivial
    rw [Refine.Moulin.part, MoulinMajority.Byte.decode_encode _ (lt_of_le_of_lt (b := 2 ^ 13) (by omega) (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]
    exact named i (by_contra fun v => by simp [v] at u)
  · exact (sent_greeting hG k p y (h rfl)).mono fun _ _ u => nomatch u
  · refine ((Sent.seen _).bind fun m _ => sent_replying hG k _ _ _ ((parts_small hG k (Nat.succ_pos _) m hG.2.1.choose).1.trans (by norm_num)) fun i => ?_).mono fun _ _ u => nomatch u
    have := (parts_small (d := n + 1) hG k (Nat.succ_pos n) m i).2
    rw [List.length_append]; split_ifs <;> simp only [List.length_nil, List.length_ofFn] <;> omega
theorem sent_turns (p F n₀) : ∀ n, Sent (turns T K p t y F n₀ n) fun x => n = 1 → ∀ i, (bytesIn (x.2 i)).length ≤ 64
  | 0 => nofun
  | n + 1 => (sent_turns p F n₀ n).bind fun x u => (sent_falls ..).bind fun _ _ => by
    have := sent_turn (T := T) (K := K) hG k hy named p n x u
    simpa only [Nat.add_eq_right] using this
omit k hy named
theorem points_short : (points G).length ≤ 128 ∧ ∀ k, ((points G).flatMap (MoulinMajority.le k)).length = (points G).length * k :=
  ⟨by rw [MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.points, List.length_map, length_sort]; exact MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.few hG.1 0, fun k => by rw [List.length_flatMap]; simp [MoulinMajority.Byte.le_length]⟩
omit hG in
theorem texts : (text "moulin-m-1").length = 10 ∧ (text "sealed").length = 6 := by decide +kernel
theorem born_short {u : Bytes} (h : u.length = 64) : (bornParts G u).length ≤ 9 ∧ ∀ v ∈ bornParts G u, v.length ≤ 300 := by
  obtain ⟨n, l⟩ := points_short hG
  exact ⟨by simp [bornParts], by simp [bornParts, MoulinMajority.counted, l, h, texts, MoulinMajority.Byte.le_length]; omega⟩
omit hG in
theorem born_none {y : List Bytes} (i) (m : i ∈ (born G).receivers) : (y.getD 5 []).length = 64 := absurd m (Finset.notMem_empty i)
attribute [local irreducible] MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.turns MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.turn MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.falls
theorem sent_making (F) : Sent (making T K (G := G) F) (·.1.2.length = 64) := by
  refine Sent.acting (P := fun r : KeyInfo × Bytes => r.2.length = 64) ((sent_cohort 0).bind fun u hu => ?_) _
  have y := born_short hG hu
  refine (sent_turns hG (.inl rfl) y born_none 0 F 0 28).bind fun x _ => (sent_falls F 28).bind fun _ _ => (sent_turn hG (.inl rfl) y born_none 0 28 x (by omega)).bind fun _ _ => ?_
  exact List.length_ofFn
theorem sent_moving (F) {x : (KeyInfo × Bytes) × MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Taken G} (home : x.1.1.committee = 0) (named : x.1.2.length = 64) : Sent (moving T K F x) fun _ => True := by
  obtain ⟨n, l⟩ := points_short hG
  have hash : Leaves (fun y : Bytes => y.length = 64) (keyHash (G := G) x.1.1) := fun _ _ _ => List.length_ofFn
  refine Sent.map (Sent.acting (P := fun _ => True) ((sent_cohort 0).bind fun u hu => (sent_cohort 1).bind fun v hv => (Sent.look hash).bind fun w hw => ?_) _) fun _ _ => trivial
  refine (sent_turns (y := handedParts G u x.1.2 v w) hG (.inr ⟨_, home, rfl⟩) ?_ (fun _ _ => named) 1 F 29 8).any
  exact ⟨by simp [handedParts], by simp [handedParts, l, hu, hv, hw, named, texts, MoulinMajority.Byte.le_length]; omega⟩
theorem sent_spoiling : Sent (spoiling T K (G := G)) fun _ => True := by
  refine (sent_cohort 0).bind fun u hu => ?_
  have y := born_short hG hu
  refine (sent_turn hG (.inl rfl) y born_none 0 0 _ (by omega)).bind fun x hx => (sent_toEach fun _ => short_copy).bind fun _ _ => ?_
  exact (sent_turn hG (.inl rfl) y born_none 0 1 x fun _ => hx rfl).bind fun _ _ => (sent_turn hG (.inl rfl) y born_none 1 1 x fun _ => hx rfl).map fun _ _ => trivial
end Refine.MoulinSealedBound.AdaptiveMoves
