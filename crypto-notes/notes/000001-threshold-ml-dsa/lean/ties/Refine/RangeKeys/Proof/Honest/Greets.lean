import Refine.RangeKeys.Proof.Honest.Plan
/-! # Hello, Join and the hold in an honest run -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Aeneas.Std Common Rust Spec Bridge Classical
open Refine.Nilas (label first)
variable {R : Run} {g : Group}

theorem nne {α : Type} {a b : α} (h : a = b) : ¬ a ≠ b := fun c => c h
theorem oneTime_cases (O : Oracles) (s : Bytes) : (∃ k, oneTime O s = .ok k) ∨ oneTime O s = .error .Identity := by
  unfold oneTime; split
  exacts [.inl ⟨_, rfl⟩, .inr rfl]
theorem sign_cases (O : Oracles) (id : Identity) (c : String) (m r : Bytes) :
    (∃ σ, id.sign O c m r = .ok σ) ∨ id.sign O c m r = .error .Identity := by
  unfold Identity.sign; split
  exacts [.inl ⟨_, rfl⟩, .inr rfl]
theorem dig_len (O : Oracles) (s : String) (x : Bytes) : (dig O s x).length = 64 := List.length_ofFn
theorem short_len (O : Oracles) (s : String) (x : Bytes) : (short O s x).length = 32 := List.length_ofFn
theorem zeros_len (n : ℕ) : (zeros n).length = n := List.length_replicate
theorem parties_self {l : ℕ} (h : l ∈ g.parties) : g.parties[l - 1]! = l := by
  simpa using parties_at (fun x => x) h
theorem range_self {n j : ℕ} (h : j < n) : (List.range n)[j]! = j := by simp [h]

theorem hello_eq (h : R.Fair) {l : ℕ} (hl : l ∈ R.S) : hello R.O R.g l (R.seed l 1) (R.lasting l) =
    if (oneTime R.O (R.onceSeed l)).toBool = true then .ok (R.greeted l, R.life l) else .error .Identity := by
  rw [hello, if_neg (not_not.2 (h.rising.2 l hl))]
  change (oneTime R.O (R.onceSeed l) >>= fun k => pure ((⟨R.g.mark, l, keyDig R.O k.pub, R.onceSeed l⟩ : Greeted), keyDig R.O k.pub)) = _
  unfold Run.greeted Run.life Run.once
  rcases oneTime_cases R.O (R.onceSeed l) with ⟨k, e⟩ | e <;> rw [e] <;> rfl

theorem lives_eq (h : R.Fair) : R.lives.length = 64 * R.g.n ∧ ∀ l ∈ R.S, cut R.lives (64 * (l - 1)) 64 = R.life l := by
  have len : ∀ j ∈ List.range R.g.n, (if (R.all R.life)[j]!.length = 64 then (R.all R.life)[j]! else zeros 64).length = 64 :=
    fun j _ => by split; exacts [‹_›, zeros_len _]
  refine ⟨by rw [Run.lives, Spec.lives, length_flatMap len, List.length_range], fun l hl => ?_⟩
  have := h.rising.2 l hl
  rw [Run.lives, Spec.lives, cut_flatMap len (by rw [List.length_range]; omega), range_self (by omega),
    fill_at _ (rising_mem h.rising hl), if_pos hl, if_pos (show (R.life l).length = 64 from dig_len ..)]

theorem keys_eq (l : ℕ) : (R.keys l).length = 64 * R.g.n ∧
    ∀ i ∈ R.g.parties, i ≠ l → cut (R.keys l) (64 * (i - 1)) 64 = keyDig R.O (R.ek l i) := by
  have len : ∀ i ∈ R.g.parties, (if i = l then zeros 64 else keyDig R.O (R.ek l i)).length = 64 :=
    fun j _ => by split; exacts [zeros_len _, dig_len ..]
  refine ⟨by rw [Run.keys, length_flatMap len, parties_length], fun i hi ne => ?_⟩
  have := mem_parties.1 hi
  rw [Run.keys, cut_flatMap len (by rw [parties_length]; omega), parties_self hi, if_neg ne]

theorem join_eq (h : R.Fair) {l : ℕ} (hl : l ∈ R.S) :
    (R.greeted l).join R.O R.g (R.id l) R.sh R.τ R.lives (R.seed l 2) (R.lasting l) (R.rnd l 2) =
      if (R.joinSign l).toBool = true then .ok (R.joined l, R.joinMsg l) else .error .Identity := by
  rw [Greeted.join]
  refine (if_neg (nne rfl)).trans ((if_neg (nne (h.ids l hl).2.1.symm)).trans ((if_neg (not_or.2 ⟨nne (lives_eq h).1,
    not_not.2 h.fits⟩)).trans ((if_neg (not_not.2 h.allows)).trans ((if_neg (nne ((lives_eq h).2 l hl))).trans ?_))))
  change (R.joinSign l >>= fun σ => pure (R.joined l, (R.g.parties.filter (· ≠ l)).flatMap (R.ek l) ++ σ)) = _
  unfold Run.joinMsg
  rcases sign_cases R.O (R.id l) "range-keys/join" (joinDig R.O R.sid l (R.keys l)) (R.rnd l 2) with ⟨k, e⟩ | e <;>
    rw [show R.joinSign l = _ from e] <;> rfl

theorem echo_facts (i : ℕ) (d : Bytes) : ((R.links i).echo R.O d).length = 32 * R.g.n ∧ ∀ l ∈ R.g.parties, l ≠ i →
    cut ((R.links i).echo R.O d) (32 * (l - 1)) 32 = tag R.O (tagKey R.O R.sid i l (R.secret i l)) i l d := by
  have out : (R.links i).out.length = R.g.n := by rw [Run.links, List.length_map, parties_length]
  have len : ∀ j ∈ List.range (R.links i).out.length, (if j + 1 = (R.links i).me then zeros 32 else
      tag R.O (R.links i).out[j]! (R.links i).me (j + 1) d).length = 32 := fun j _ => by split; exacts [zeros_len _, short_len ..]
  refine ⟨by rw [Links.echo, length_flatMap len, List.length_range, out], fun l hl ne => ?_⟩
  have := mem_parties.1 hl
  rw [Links.echo, cut_flatMap len (by rw [List.length_range, out]; omega), range_self (by rw [out]; omega),
    Nat.sub_add_cancel this.1, if_neg (show ¬ l = (R.links i).me from ne)]
  exact congrArg (tag R.O · i l d) (parties_at _ hl)

theorem hold_eq (h : R.Fair) (d : Bytes) {l : ℕ} (hl : l ∈ R.S) : (R.links l).hold R.O R.g d (R.tags d l) = .ok () := by
  have hn := h.rising.2 l hl
  let E := R.all fun j => (R.links j).echo R.O d
  have len : ∀ i ∈ List.range R.g.n, (if E[i]!.length = 32 * R.g.n then cut E[i]! (32 * (l - 1)) 32 else zeros 32).length = 32 :=
    fun i _ => by
      split
      · rw [cut_length]; omega
      · exact zeros_len _
  have e : R.tags d l = (List.range R.g.n).flatMap fun i =>
      if E[i]!.length = 32 * R.g.n then cut E[i]! (32 * (l - 1)) 32 else zeros 32 := range_map_get _ (by omega)
  rw [Links.hold, if_neg (nne (by rw [e, length_flatMap len, List.length_range])), if_pos]
  have := Finset.card_le_card_of_injOn (s := R.S.toFinset.erase l)
    (t := (Finset.range R.g.n).filter ((R.links l).Counts R.O d (R.tags d l))) (fun i => i - 1) (fun i hi => by
      obtain ⟨ne, hi⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hi)
      have hi := List.mem_toFinset.1 hi
      have hp := rising_mem h.rising hi
      have := h.rising.2 i hi
      have hr : i ∈ R.rest l := Run.mem_rest.2 ⟨hi, ne⟩
      beta_reduce
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_, ?_, ?_⟩)
      · rw [Nat.sub_add_cancel this.1]; exact ne
      · exact (parties_at _ hp).trans (decide_eq_true hr)
      · have ei : E[i - 1]! = (R.links i).echo R.O d := (fill_at _ hp).trans (if_pos hi)
        rw [e, cut_flatMap len (by rw [List.length_range]; omega), range_self (by omega), ei, if_pos (echo_facts i d).1,
          (echo_facts i d).2 l (rising_mem h.rising hl) ne.symm, Nat.sub_add_cancel this.1]
        have eb : (R.links l).back[i - 1]! = tagKey R.O R.sid i l (R.secret i l) := by
          simp only [Run.links, parties_at _ hp, if_pos hr]
        rw [eb]; rfl)
    fun i hi j hj e => by
      have a := h.rising.2 i (List.mem_toFinset.1 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hi)))
      have b := h.rising.2 j (List.mem_toFinset.1 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hj)))
      simp only at e; omega
  rw [Finset.card_erase_of_mem (List.mem_toFinset.2 hl), List.toFinset_card_of_nodup (rising_nodup h.rising)] at this
  have := h.quorum
  have := List.length_pos_of_mem hl
  omega

theorem greets (h : R.Fair) : R.Greets :=
  ⟨fun _ => hello_eq h, lives_eq h, keys_eq, fun _ => join_eq h, fun d _ => hold_eq h d⟩

end Refine.RangeKeys.Honest
