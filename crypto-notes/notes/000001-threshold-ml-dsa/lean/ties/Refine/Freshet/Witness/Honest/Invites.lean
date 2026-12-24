import Refine.Freshet.Witness.Honest.Greets
import Refine.RangeKeys.Proof.Honest.Invites
/-! # The joins, the draw and the seal in an honest run -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical
open Refine.RangeKeys (range_map_get cut_length append_get!)
open Refine.RangeKeys.Spec (Vals cut zeros pack keyIn numbers)
open Refine.RangeKeys.Honest (cut_flatMap length_flatMap)
open Refine.Nilas (label byteList)
variable {R : Run}
open Refine.RangeKeys.Honest (cut_left cut_right cut_within)
open Refine.RangeKeys.Bridge (cut_append)
namespace Greet

theorem join_key (h : R.Fair) {l : ℕ} (hl : l ∈ R.g.s.parties) (σ : Bytes) {i : ℕ} (hi : i ∈ R.g.s.parties) (ne : i ≠ l) :
    keyIn (R.joinKeys l ++ σ) i l = R.ek l i := by
  obtain ⟨a, b⟩ := mem_parties.1 hl
  obtain ⟨c, d⟩ := mem_parties.1 hi
  have lt : (if i < l then i - 1 else i - 2) < R.g.s.n - 1 := by split <;> omega
  rw [keyIn, cut_left _ _ (by rw [joinKeys_length h hl, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt), Run.joinKeys,
    cut_flatMap (fun i _ => ek_length h l i) (by rw [others_eq hl]; simpa using lt), others_eq hl, range_map_get _ lt]
  congr 1
  split_ifs <;> omega
theorem admitted_eq (h : R.Joins) {l : ℕ} (hl : l ∈ R.g.s.parties) :
    admitted R.O R.g R.sid l (R.all fun l => R.joinKeys l ++ R.joinSig l)[l - 1]! = if l ∈ R.S then R.keys l else [] := by
  rw [all_at _ hl]
  split
  · next c =>
    have len := joinKeys_length h.toFair hl
    obtain ⟨s1, s2⟩ := h.join l c
    have e : (R.g.s.parties.flatMap fun i => if i = l then zeros 64 else
        keyDig R.O (keyIn (R.joinKeys l ++ R.joinSig l) i l)) = R.keys l :=
      List.flatMap_congr fun i hi => by split; exacts [rfl, by rw [join_key h.toFair hl _ hi ‹_›]]
    unfold admitted
    dsimp only
    rw [e, if_pos ⟨by rw [List.length_append, len]; exact congrArg _ s1,
      fun i hi ne => by rw [join_key h.toFair hl _ hi ne]; exact (h.std.kem _ []).1, by rw [List.drop_left' len]; exact s2⟩]
  · unfold admitted
    refine if_neg fun c => ?_
    have := c.1
    rw [List.length_nil] at this
    omega
theorem keys_ne (h : R.Fair) (l : ℕ) : R.keys l ≠ [] := fun e => by
  have := (keys_eq (R := R) l).1
  have := h.ok.1
  rw [e, List.length_nil] at *
  omega
theorem opens (h : R.Joins) :
    Checking.new R.O R.g R.sh R.lives (R.all fun l => R.joinKeys l ++ R.joinSig l) = .ok (R.opened, R.all R.invite) := by
  have keys : (R.g.s.parties.map fun l => admitted R.O R.g R.sid l (R.all fun l => R.joinKeys l ++ R.joinSig l)[l - 1]!) =
      R.all R.keys := List.map_congr_left fun l hl => admitted_eq h hl
  have P : (R.g.s.parties.filter fun l => decide ((R.all R.keys)[l - 1]! ≠ [])) = R.S := filter_eq h.rising fun l hl => by
    rw [decide_eq_true_iff, all_at _ hl]
    split
    · next c => exact iff_of_true (keys_ne h.toFair l) c
    · next c => exact iff_of_false (fun e => e rfl) c
  unfold Checking.new
  dsimp only
  rw [show sessionId R.O R.g.mark R.lives R.sh = R.sid from rfl, keys, P,
    if_neg (not_or.2 ⟨not_not.2 h.fits, not_not.2 (lives_eq h.toFair).1⟩), if_neg (not_lt.2 h.quorum)]
  refine congrArg (fun x => Except.ok (R.opened, x)) (List.map_congr_left fun i hi => ?_)
  by_cases c : i ∈ R.S
  · rw [if_neg (not_not.2 c), if_pos c]
    refine congrArg _ (List.flatMap_congr fun l hl => ?_)
    obtain ⟨a, b⟩ := Run.mem_rest.1 hl
    have p := rising_mem h.rising a
    rw [all_mem h.toFair _ a, all_mem h.toFair _ a, join_key h.toFair p _ hi b.symm, List.drop_left' (joinKeys_length h.toFair p)]
  · rw [if_pos c, if_neg c]

/-! ## The request of round 3 -/

/-- What dealer i is shown of party l. -/
def shownPart (R : Run) (i l : ℕ) : Bytes := R.keys l ++ R.ek l i ++ R.joinSig l
theorem part_length (h : R.Joins) {i l : ℕ} (hl : l ∈ R.rest i) : (shownPart R i l).length = R.g.shownJoinLen := by
  rw [shownPart, List.length_append, List.length_append, (keys_eq l).1, ek_length h.toFair]
  exact congrArg _ (h.join l (Run.mem_rest.1 hl).1).1
theorem invite_drop (i : ℕ) : (R.invite i).drop R.g.s.n = (R.rest i).flatMap (shownPart R i) := List.drop_left' (on_length ..)
theorem invite_flag (i : ℕ) {l : ℕ} (hl : l ∈ R.g.s.parties) : (R.invite i)[l - 1]! = if l ∈ R.S then 1 else 0 := by
  obtain ⟨a, b⟩ := mem_parties.1 hl
  rw [Run.invite, append_get!, if_pos (by rw [on_length]; omega), on_at _ _ hl]
theorem admits (h : R.Joins) {i : ℕ} (hi : i ∈ R.S) : (R.joined i).admit R.O R.g (R.invite i) = .ok (R.rest i) := by
  have P : (R.g.s.parties.filter fun l => decide (l ≠ i ∧ (R.invite i)[l - 1]! = 1)) = R.rest i :=
    filter_eq (rest_rising h.toFair i) fun l hl => by
      rw [decide_eq_true_iff, invite_flag i hl, Run.mem_rest]
      by_cases c : l ∈ R.S <;> simp [c]
  have len : (R.invite i).length = R.g.s.n + R.g.shownJoinLen * (R.rest i).length := by
    rw [Run.invite, List.length_append, on_length]
    exact congrArg _ (length_flatMap (f := shownPart R i) fun _ => part_length h)
  have fl : ¬ ((R.invite i).length < R.g.s.n ∨ ∃ l < R.g.s.n, 1 < (R.invite i)[l]!.val) := not_or.2 ⟨by omega, fun ⟨l, hl, c⟩ => by
    have := invite_flag (R := R) i (l := l + 1) (mem_parties.2 ⟨by omega, hl⟩)
    rw [Nat.add_sub_cancel] at this
    rw [this] at c
    split at c <;> exact absurd c (by decide)⟩
  have q := h.quorum
  have r := rest_length h.toFair hi
  unfold Joined.admit
  rw [show (R.joined i).session.on R.g = .ok () from if_pos rfl]
  dsimp only [Run.joined, Run.session, bind, Except.bind]
  rw [P]
  refine (if_neg fl).trans ((if_neg (by omega)).trans ((if_neg (not_not.2 len)).trans (if_pos fun j hj => ?_)))
  have m : (R.rest i)[j]! ∈ R.rest i := by rw [getElem!_pos _ j hj]; exact List.getElem_mem hj
  rw [Run.invite, cut_right _ _ (on_length ..)]
  erw [cut_flatMap (f := shownPart R i) (fun _ => part_length h) hj]
  generalize (R.rest i)[j]! = l at m
  obtain ⟨a, b⟩ := Run.mem_rest.1 m
  obtain ⟨k1, k2⟩ := keys_eq (R := R) l
  obtain ⟨c, d⟩ := mem_parties.1 (rising_mem h.rising hi)
  refine ⟨?_, ?_⟩
  · rw [shownPart, cut_append _ _ _ k1 (ek_length h.toFair ..), List.append_assoc, cut_left _ _ (by rw [k1]; omega),
      k2 i (rising_mem h.rising hi) b.symm]
  · rw [shownPart, List.drop_left' (by rw [List.length_append, k1, ek_length h.toFair]), List.append_assoc, List.take_left' k1]
    exact (h.join l a).2
theorem key_shown (h : R.Joins) {i l : ℕ} (hl : l ∈ R.rest i) :
    cut ((R.invite i).drop R.g.s.n) (R.g.shownJoinLen * (R.rest i).idxOf l + 64 * R.g.s.n) 1568 = R.ek l i := by
  have lt := List.idxOf_lt_length_of_mem hl
  have := cut_flatMap (f := shownPart R i) (fun _ => part_length h) lt
  rw [getElem!_pos (R.rest i) _ lt, List.getElem_idxOf lt] at this
  rw [invite_drop, ← cut_within (n := R.g.shownJoinLen) _ (by rw [Group.shownJoinLen]; omega), this, shownPart,
    cut_append _ _ _ (keys_eq l).1 (ek_length h.toFair ..)]

/-! ## The draw and the seal -/

theorem sealed_all (h : R.Joins) (i : ℕ) : sealAll R.O R.g (R.rest i) ((R.invite i).drop R.g.s.n) (R.head i) = .ok (R.capsules i) := by
  unfold sealAll
  dsimp only
  rw [if_pos fun l hl => by rw [key_shown h hl]; exact (h.std.kem ..).2]
  refine congrArg Except.ok (congr (congr (congrArg Keys.mk ?_) ?_) ?_) <;> refine List.map_congr_left fun l _ => ?_
  · split
    exacts [by rw [key_shown h ‹_›], rfl]
  · split
    exacts [by rw [key_shown h ‹_›]; rfl, rfl]
  · unfold Run.secret
    split
    exacts [by rw [key_shown h ‹_›]; rfl, rfl]
theorem draws (h : R.Joins) {i : ℕ} (hi : i ∈ R.S) :
    (R.joined i).draw R.O R.g (R.invite i) (R.seed i 3) (R.lasting i) = .ok (R.drawn i) := by
  unfold Joined.draw
  rw [admits h hi]
  change (sealAll R.O R.g (R.rest i) ((R.invite i).drop R.g.s.n) (R.head i) >>= _) = _
  rw [sealed_all h]
  rfl
theorem on_nil {α : Type} (x : ℕ → α) (z : α) : R.on [] x z = .replicate R.g.s.n z := by
  rw [Run.on, ← parties_length, ← List.map_const']
  exact List.map_congr_left fun l _ => if_neg List.not_mem_nil
/-- One more party of T. -/
theorem on_set {α : Type} {T : List ℕ} (x : ℕ → α) (z : α) {i : ℕ} (hi : i ∈ R.g.s.parties) :
    (R.on T x z).set (i - 1) (x i) = R.on (T ++ [i]) x z := by
  obtain ⟨a, b⟩ := mem_parties.1 hi
  refine List.ext_getElem (by simp only [List.length_set, on_length]) fun k h1 h2 => ?_
  simp only [List.getElem_set, Run.on, Setting.parties, List.getElem_map, List.getElem_range', List.mem_append, List.mem_singleton,
    Nat.one_mul]
  by_cases c : i - 1 = k
  · rw [if_pos c, if_pos (.inr (by omega)), show 1 + k = i by omega]
  · rw [if_neg c]
    exact if_congr ⟨.inl, fun d => d.resolve_right (by omega)⟩ rfl rfl
theorem own_eq {α : Type} (x : ℕ → α) (z : α) {i : ℕ} (hi : i ∈ R.g.s.parties) :
    (List.replicate R.g.s.n z).set (i - 1) (x i) = R.on [i] x z := by rw [← on_nil x, on_set x z hi]; rfl
theorem secrets_at (i : ℕ) {l : ℕ} (hl : l ∈ R.g.s.parties) : (R.capsules i).secrets[l - 1]! = R.secret i l := parties_at _ hl
theorem seals (h : R.Joins) {i : ℕ} (hi : i ∈ R.S) :
    (R.drawn i).«seal» R.O R.g = if (R.sealSig i).isSome then .ok (R.taken [i] i, R.deal i) else .error .Signature := by
  have hp := rising_mem h.rising hi
  unfold Drawn.«seal»
  dsimp only
  rw [show (R.drawn i).joined.session.on R.g = .ok () from if_pos rfl, show (R.drawn i).joined.once = R.onceSeed i from rfl, once_eq,
    if_pos (h.once i hi)]
  change (match R.sealSig i with | none => _ | some σ => _) = _
  unfold Run.deal Run.front
  cases R.sealSig i with
  | none => rfl
  | some σ =>
    refine congrArg (fun x : Dealt => (Except.ok (x, _) : Except Spec.Abort (Dealt × Deal))) ?_
    have out : (R.g.s.parties.map fun l => link R.O R.sid i l (R.capsules i).secrets[l - 1]!) =
        R.g.s.parties.map fun j => link R.O R.sid i j (R.secret i j) := List.map_congr_left fun l hl => by rw [secrets_at i hl]
    simp only [Run.taken, Run.heldOn, Run.linksOn, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      if_false, List.filter_nil, on_nil, ← own_eq _ _ hp, ← out, ← secrets_at i hp]
    rfl
end Greet
open Greet

theorem invites (h : R.Joins) (_ : R.Greets) : R.Invites := ⟨opens h, fun _ => draws h, fun _ => seals h⟩

end Refine.Freshet.Prepare.Honest
