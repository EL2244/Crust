import Refine.Freshet.Witness.Honest.Run
/-! # Hello, Join and the test of echoes in an honest run -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical
open Refine.RangeKeys (range_map_get cut_length append_get!)
open Refine.RangeKeys.Spec (Vals cut zeros pack keyIn numbers)
open Refine.RangeKeys.Honest (cut_flatMap length_flatMap)
open Refine.Nilas (label byteList)
variable {R : Run}

namespace Greet

theorem nne {α : Type} {a b : α} (h : a = b) : ¬ a ≠ b := fun c => c h
theorem zeros_len (n : ℕ) : (zeros n).length = n := List.length_replicate
theorem g_len (O : Oracles) (s : String) (x : Bytes) (n : ℕ) : (bytesG O s x n).length = n := List.length_ofFn
theorem range_self {n j : ℕ} (h : j < n) : (List.range n)[j]! = j := by simp [h]
theorem parties_self {s : Setting} {l : ℕ} (h : l ∈ s.parties) : s.parties[l - 1]! = l := by
  simpa using parties_at (fun x => x) h
theorem all_at (x : ℕ → Bytes) {l : ℕ} (h : l ∈ R.g.s.parties) : (R.all x)[l - 1]! = if l ∈ R.S then x l else [] := on_at x [] h
theorem all_mem (h : R.Fair) (x : ℕ → Bytes) {l : ℕ} (hl : l ∈ R.S) : (R.all x)[l - 1]! = x l := on_mem h.rising x [] hl
theorem ek_length (h : R.Fair) (l i : ℕ) : (R.ek l i).length = 1568 := h.std.lengths.kemKey _

theorem once_eq (l : ℕ) : oneTime R.O (R.onceSeed l) = if (R.onceKey l).isSome then .ok (R.once l) else .error .Signature := by
  unfold oneTime Run.once Run.onceKey
  cases R.O.keygen 87 (fix 32 (R.onceSeed l)) <;> rfl
theorem hello_eq (h : R.Fair) {l : ℕ} (hl : l ∈ R.S) : hello R.O R.g l (R.seed l 1) (R.lasting l) =
    if (R.onceKey l).isSome then .ok (R.greeted l, R.life l) else .error .Signature := by
  rw [hello, if_neg (not_not.2 (rising_mem h.rising hl))]
  change (oneTime R.O (R.onceSeed l) >>= fun k => pure ((⟨R.g.mark, l, keyDig R.O k.1, R.onceSeed l⟩ : Greeted), keyDig R.O k.1)) = _
  rw [once_eq]
  split <;> rfl
theorem lives_eq (h : R.Fair) : R.lives.length = 64 * R.g.s.n ∧ ∀ l ∈ R.S, cut R.lives (64 * (l - 1)) 64 = R.life l := by
  have len : ∀ j ∈ List.range R.g.s.n, (if (R.all R.life)[j]!.length = 64 then (R.all R.life)[j]! else zeros 64).length = 64 :=
    fun j _ => by split; exacts [‹_›, zeros_len _]
  refine ⟨by rw [Run.lives, Prepare.lives, length_flatMap len, List.length_range], fun l hl => ?_⟩
  have := h.rising.2 l hl
  rw [Run.lives, Prepare.lives, cut_flatMap len (by rw [List.length_range]; omega), range_self (by omega), all_mem h _ hl,
    if_pos (show (R.life l).length = 64 from g_len ..)]
theorem keys_eq (l : ℕ) : (R.keys l).length = 64 * R.g.s.n ∧
    ∀ i ∈ R.g.s.parties, i ≠ l → cut (R.keys l) (64 * (i - 1)) 64 = keyDig R.O (R.ek l i) := by
  have len : ∀ i ∈ R.g.s.parties, (if i = l then zeros 64 else keyDig R.O (R.ek l i)).length = 64 :=
    fun j _ => by split; exacts [zeros_len _, g_len ..]
  refine ⟨by rw [Run.keys, length_flatMap len, parties_length], fun i hi ne => ?_⟩
  have := mem_parties.1 hi
  rw [Run.keys, cut_flatMap len (by rw [parties_length]; omega), parties_self hi, if_neg ne]
theorem join_eq (h : R.Fair) {l : ℕ} (hl : l ∈ R.S) : (R.greeted l).join R.O R.g R.sh R.lives (R.seed l 2) (R.lasting l) =
    .ok (R.joined l, R.joinKeys l, R.joinBody l) := by
  rw [Greeted.join]
  exact (if_neg (not_or.2 ⟨not_not.2 h.fits, nne (lives_eq h).1⟩)).trans
    ((if_neg (not_or.2 ⟨nne rfl, nne ((lives_eq h).2 l hl)⟩)).trans rfl)
/-- The parties other than l, by place. -/
theorem others_eq {s : Setting} {l : ℕ} (hl : l ∈ s.parties) :
    s.parties.filter (· ≠ l) = (List.range (s.n - 1)).map fun j => if j + 1 < l then j + 1 else j + 2 := by
  obtain ⟨a, b⟩ := mem_parties.1 hl
  refine filter_eq ⟨List.pairwise_map.2 (List.pairwise_lt_range.imp fun c => by split_ifs <;> omega), fun p hp => ?_⟩ fun m hm => ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    have := List.mem_range.1 hj
    split <;> omega
  · obtain ⟨c, d⟩ := mem_parties.1 hm
    rw [decide_eq_true_iff, List.mem_map]
    refine ⟨fun e => ⟨if m < l then m - 1 else m - 2, List.mem_range.2 (by split <;> omega), by split_ifs <;> omega⟩, ?_⟩
    rintro ⟨j, -, rfl⟩
    split <;> omega
theorem joinKeys_length (h : R.Fair) {l : ℕ} (hl : l ∈ R.g.s.parties) : (R.joinKeys l).length = 1568 * (R.g.s.n - 1) := by
  rw [Run.joinKeys, length_flatMap fun i _ => ek_length h l i, others_eq hl, List.length_map, List.length_range]

theorem echo_facts (i : ℕ) (d : Bytes) : ((R.links i).echo R.O d).length = 32 * R.g.s.n ∧ ∀ l ∈ R.g.s.parties, l ≠ i →
    cut ((R.links i).echo R.O d) (32 * (l - 1)) 32 = echoTag R.O (link R.O R.sid i l (R.secret i l)) d := by
  have out : (R.links i).out.length = R.g.s.n := by rw [Run.links, Run.linksOn, List.length_map, parties_length]
  have len : ∀ j ∈ List.range (R.links i).out.length, (if j + 1 = (R.links i).me then zeros 32 else
      echoTag R.O (R.links i).out[j]! d).length = 32 := fun j _ => by split; exacts [zeros_len _, g_len ..]
  refine ⟨by rw [Links.echo, length_flatMap len, List.length_range, out], fun l hl ne => ?_⟩
  have := mem_parties.1 hl
  rw [Links.echo, cut_flatMap len (by rw [List.length_range, out]; omega), range_self (by rw [out]; omega),
    Nat.sub_add_cancel this.1, if_neg (show ¬ l = (R.links i).me from ne)]
  exact congrArg (echoTag R.O · d) (parties_at _ hl)
theorem rest_length (h : R.Fair) {i : ℕ} (hi : i ∈ R.S) : (R.rest i).length + 1 = R.S.length := by
  have e : R.rest i = R.S.erase i := by
    rw [(rising_nodup h.rising).erase_eq_filter, Run.rest]
    exact List.filter_congr fun l _ => by by_cases c : l = i <;> simp [c]
  rw [e, List.length_erase_of_mem hi]
  have := List.length_pos_of_mem hi
  omega
theorem rest_rising (h : R.Fair) (i : ℕ) : R.g.s.Rising (R.rest i) :=
  ⟨h.rising.1.filter _, fun l hl => h.rising.2 l (Run.mem_rest.1 hl).1⟩
theorem hold_eq (h : R.Fair) (d : Bytes) {l : ℕ} (hl : l ∈ R.S) : (R.links l).hold R.O R.g d (R.tags d l) = .ok () := by
  have hn := h.rising.2 l hl
  let E := R.all fun j => (R.links j).echo R.O d
  have len : ∀ i ∈ List.range R.g.s.n, (if E[i]!.length = 32 * R.g.s.n then cut E[i]! (32 * (l - 1)) 32 else zeros 32).length = 32 :=
    fun i _ => by
      split
      · rw [cut_length]; omega
      · exact zeros_len _
  have e : R.tags d l = (List.range R.g.s.n).flatMap fun i =>
      if E[i]!.length = 32 * R.g.s.n then cut E[i]! (32 * (l - 1)) 32 else zeros 32 := range_map_get _ (by omega)
  rw [Links.hold, if_neg (nne (by rw [e, length_flatMap len, List.length_range])), if_pos]
  have nd : ((R.rest l).map (· - 1)).Nodup := (rising_nodup (rest_rising h l)).map_on fun i hi j hj e => by
    have a := (rest_rising h l).2 i hi
    have b := (rest_rising h l).2 j hj
    omega
  have := (List.subperm_of_subset nd (l₂ := (List.range R.g.s.n).filter fun j => j + 1 ≠ (R.links l).me ∧ (R.links l).heard[j]! = true ∧
      cut (R.tags d l) (32 * j) 32 = echoTag R.O (R.links l).back[j]! d) fun j hj => by
    obtain ⟨i, hr, rfl⟩ := List.mem_map.1 hj
    obtain ⟨hi, ne⟩ := Run.mem_rest.1 hr
    have hp := rising_mem h.rising hi
    have := h.rising.2 i hi
    refine List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true ⟨?_, ?_, ?_⟩⟩
    · rw [Nat.sub_add_cancel this.1]; exact ne
    · exact (on_at _ _ hp).trans (if_pos hr)
    · have ei : E[i - 1]! = (R.links i).echo R.O d := all_mem h _ hi
      rw [e, cut_flatMap len (by rw [List.length_range]; omega), range_self (by omega), ei, if_pos (echo_facts i d).1,
        (echo_facts i d).2 l (rising_mem h.rising hl) ne.symm]
      exact congrArg (echoTag R.O · d) ((on_at (fun i => link R.O R.sid i l (R.secret i l)) _ hp).trans (if_pos hr)).symm).length_le
  rw [List.length_map] at this
  have := h.quorum
  have := rest_length h hl
  omega
end Greet
open Greet

theorem greets (h : R.Fair) : R.Greets :=
  ⟨fun _ => hello_eq h, lives_eq h, keys_eq, fun _ => join_eq h, fun _ hl => joinKeys_length h (rising_mem h.rising hl),
    fun d _ => hold_eq h d⟩

end Refine.Freshet.Prepare.Honest
