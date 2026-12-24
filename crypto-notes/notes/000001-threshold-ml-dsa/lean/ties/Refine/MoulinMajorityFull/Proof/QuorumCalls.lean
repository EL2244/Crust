import Refine.MoulinMajorityFull.Proof.QuorumSeed
open MoulinMajority
open _root_.Rust moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} {c : Quorum} {t : MoulinMajority.Task G}

@[step] theorem quorum_has_spec (h : QuorumIs c t) (hs : Small t) (s : Side) (p : Usize) :
    c.has s p ⦃ b => b = decide (inSide t s p.val) ⦄ := by
  unfold Quorum.has
  step with quorum_places_spec h hs s as ⟨r, h1, h2⟩
  split
  · simp only [spec_ok]; rw [decide_eq_decide]; unfold inSide; scalar_tac
  · simp only [spec_ok]; rw [eq_comm, decide_eq_false_iff_not]; unfold inSide; scalar_tac

@[step] theorem quorum_is_dealer_spec (h : QuorumIs c t) (hs : Small t) (p : Usize) :
    c.is_dealer p ⦃ b => b = decide (p.val < dealersEnd t) ⦄ := by
  unfold Quorum.is_dealer
  step with quorum_has_spec h hs .Dealers p as ⟨b, hb⟩
  simp [hb, inSide, placesOf]

@[step] theorem quorum_is_new_spec (h : QuorumIs c t) (p : Usize) : c.is_new p ⦃ b => b = decide (t.partyList.length ≤ p.val) ⦄ := by
  unfold Quorum.is_new
  have a := old_length h
  simp only [spec_ok]; simp [a]

@[step] theorem quorum_is_signer_spec (h : QuorumIs c t) (hs : Small t) (p : Usize) :
    c.is_signer p ⦃ b => b = decide (p.val < t.signers.card) ⦄ := by
  unfold Quorum.is_signer
  step with quorum_has_spec h hs .Signers p as ⟨b, hb⟩
  simp [hb, inSide, placesOf]

@[step] theorem quorum_is_helper_spec (h : QuorumIs c t) (hs : Small t) (p : Usize) :
    c.is_helper p ⦃ b => b = decide (t.signers.card ≤ p.val ∧ p.val < t.partyList.length) ⦄ := by
  unfold Quorum.is_helper
  have a := old_length h
  dsimp only
  split
  · step with quorum_is_signer_spec h hs p as ⟨b, hb⟩
    rw [hb, decide_eq_decide, decide_eq_true_eq]; scalar_tac
  · simp only [spec_ok]; rw [eq_comm, decide_eq_false_iff_not]; scalar_tac

@[step] theorem quorum_targeted_spec (h : QuorumIs c t) (hs : Small t) (s : Side) :
    c.targeted s ⦃ r => r.start.val = (targetOf t s).1 ∧ r.end.val = (targetOf t s).2 ⦄ := by
  unfold Quorum.targeted targetOf
  refine spec_bind (quorum_places_spec h hs s) fun r ⟨h1, h2⟩ => ?_
  have pk : c.kind = .Packed ↔ t.slots ≠ 0 := h.kind ▸ kindOf_packed
  have w := h.w
  by_cases z : t.slots = 0 <;> cases hk : c.kind <;>
    simp only [hk, z, ne_eq, not_true, not_false_iff, reduceCtorEq, iff_false, iff_true] at pk
  iterate 3 exact (spec_ok _).2 (by rw [if_pos (.inl z)]; exact ⟨h1, h2⟩)
  cases s
  case New =>
    rw [if_pos (.inr rfl)]
    simp only [bind_tc_ok, if_true, spec_ok]; exact ⟨h1, h2⟩
  all_goals
    rw [if_neg (by simp [z])]
    simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    step*

@[step] theorem quorum_count_spec (h : QuorumIs c t) (hs : Small t) (s : Side) :
    c.count s ⦃ r => r.val = (sideParties t s).length ⦄ := by
  rw [Quorum.count]
  step with quorum_places_spec h hs s as ⟨r, h1, h2⟩
  have := placesOf_le t s
  rw [← placesOf_parties]
  step*
  have := placesOf_le_length t s
  simp [allParties] at this ⊢; omega

@[step] theorem quorum_degree_spec (h : QuorumIs c t) (s : Side) : c.degree s ⦃ r => r.val = degreeOf t s ⦄ := by
  unfold Quorum.degree
  cases s <;> simp [degreeOf, h.f, h.newF]

@[step] theorem quorum_circle_spec (h : QuorumIs c t) (hs : Small t) (s : Side) :
    c.circle s ⦃ r => r.start.val = (placesOf t (circleSide s)).1 ∧ r.end.val = (placesOf t (circleSide s)).2 ⦄ := by
  unfold Quorum.circle
  cases s <;> simp only [bind_tc_ok, if_true, if_false, Bool.false_eq_true, circleSide] <;>
    exact quorum_places_spec h hs _

@[step] theorem quorum_others_spec (h : QuorumIs c t) (hs : Small t) (s : Side) (p : Usize) :
    c.others s p ⦃ r => r.val = (sideParties t s).length - if inSide t s p.val then 1 else 0 ⦄ := by
  unfold Quorum.others
  step with quorum_count_spec h hs s as ⟨n, hn⟩
  step with quorum_has_spec h hs s p as ⟨b, hb⟩
  subst hb
  have e : (sideParties t s).length = (placesOf t s).2 - (placesOf t s).1 := by
    rw [← placesOf_parties]; have := placesOf_le_length t s; simp [allParties] at this ⊢; omega
  by_cases m : inSide t s p.val
  · have : 1 ≤ n.val := by unfold inSide at m; omega
    simp only [m, decide_true, if_true]
    step*
  · simp only [m, decide_false, if_false]
    step*

@[step] theorem quorum_made_spec (h : QuorumIs c t) (p o : Usize) : c.made p o ⦃ r => r = match t with
    | .keygen _ => true | .batch .. => false
    | .reshare .. => decide (t.partyList.length ≤ p.val ∨ t.partyList.length ≤ o.val) ⦄ := by
  unfold Quorum.made
  have k := h.kind
  cases t <;> simp only [kindOf] at k <;> (try split at k) <;> rw [k] <;> simp only [spec_ok]
  step with quorum_is_new_spec h p as ⟨b, hb⟩
  split
  · simp_all
  · step with quorum_is_new_spec h o as ⟨b', hb'⟩
    simp_all

theorem point_old (h : QuorumIs c t) {p : ℕ} (hp : p < t.partyList.length) (hp' : p < c.old.val.length) :
    c.old.val[p].val = G.point t.partyList[p] := by
  have := congrArg (·[p]?) h.old
  simp only [List.getElem?_map, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hp', Option.map_some,
    Option.some.injEq] at this
  exact this

@[step] theorem quorum_point_spec (ok : G.Ok) (hn : NewPoints t) (h : QuorumIs c t) (p : Usize)
    (hp : p.val < (allParties t).length) : c.point p ⦃ r => r.val = G.point (allParties t)[p.val] ⦄ := by
  have a := old_length h
  unfold Quorum.point
  dsimp only
  split
  · rename_i lt
    have lt' : p.val < t.partyList.length := by scalar_tac
    step as ⟨r, hr⟩
    rw [hr, point_old h lt' (by scalar_tac), allParties_old lt']
  · rename_i ge
    have ge' : t.partyList.length ≤ p.val := by scalar_tac
    have hk : p.val - t.partyList.length < t.receiverList.length := by simp [allParties] at hp; omega
    have e : (allParties t)[p.val] = t.receiverList[p.val - t.partyList.length] := by
      simp [allParties, List.getElem_append_right ge']
    have pt := hn _ hk
    have le := (ok.1 t.receiverList[p.val - t.partyList.length]).2
    step*

theorem party_new_iff (ht : t.Ok) {p : ℕ} (hp : p < (allParties t).length) :
    (allParties t)[p] ∈ t.receivers ↔ t.partyList.length ≤ p := by
  rw [← mem_news]
  constructor
  · intro m
    by_contra lt
    rw [allParties_old (not_le.1 lt)] at m
    exact olds_news_disjoint ht (List.getElem_mem _) m
  · intro ge
    have : (allParties t)[p] = t.receiverList[p - t.partyList.length]'(by simp [allParties] at hp; omega) := by
      simp [allParties, List.getElem_append_right ge]
    rw [this]; exact List.getElem_mem _

@[step] theorem quorum_number_spec (ok : G.Ok) (ht : t.Ok) (hn : NewPoints t) (h : QuorumIs c t) (p : Usize)
    (hp : p.val < (allParties t).length) : c.number p ⦃ r => r.val = t.number (allParties t)[p.val] ⦄ := by
  have le := (ok.1 (allParties t)[p.val]).2
  have e := party_new_iff ht hp
  unfold Quorum.number Task.number
  step with quorum_point_spec ok hn h p hp as ⟨q, hq⟩
  step as ⟨q16, h16⟩
  step with quorum_is_new_spec h p as ⟨b, hb⟩
  split
  · have m : (allParties t)[p.val] ∈ t.receivers := e.2 (by simp_all)
    rw [if_pos m]
    step*
  · have m : (allParties t)[p.val] ∉ t.receivers := fun m => by simp_all
    rw [if_neg m]
    simp only [spec_ok]
    scalar_tac

theorem byte_low (n : U16) : byte (UScalar.cast .U8 n) = Fin.ofNat 256 (n.val / 256 ^ 0) := by
  apply Fin.ext; simp [byte, UScalar.cast_val_eq]
theorem byte_high (n i1 : U16) (h : i1.val = n.val >>> 8) :
    byte (UScalar.cast .U8 i1) = Fin.ofNat 256 (n.val / 256 ^ 1) := by
  apply Fin.ext; simp [byte, UScalar.cast_val_eq, h, Nat.shiftRight_eq_div_pow]
theorem with_capacity_val (n : Usize) : (alloc.vec.Vec.with_capacity U8 n).val = [] := rfl

@[step] theorem quorum_wide_spec (ok : G.Ok) (ht : t.Ok) (hn : NewPoints t) (h : QuorumIs c t) (p : Usize)
    (hp : p.val < (allParties t).length) : c.wide p ⦃ r => bytes r.val = MoulinMajority.le 2 (t.number (allParties t)[p.val]) ⦄ := by
  unfold Quorum.wide
  step with quorum_number_spec ok ht hn h p hp as ⟨n, hn'⟩
  step*
  show bytes [i, i2] = _
  rw [← hn', i_post, i2_post]
  simp only [bytes, MoulinMajority.le, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
    byte_low, byte_high n i1 i1_post]

@[step] theorem quorum_part_spec (ok : G.Ok) (ht : t.Ok) (hn : NewPoints t) (h : QuorumIs c t) (p : Usize)
    (hp : p.val < (allParties t).length) : c.part p ⦃ r => bytes r.val = t.part (allParties t)[p.val] ⦄ := by
  unfold Quorum.part Task.part
  have k := h.kind
  step with quorum_number_spec ok ht hn h p hp as ⟨n, hn'⟩
  have w := with_capacity_val 2#usize
  have e : ∀ m, MoulinMajority.le m (t.number (allParties t)[p.val]) = MoulinMajority.le m n.val := fun m => by rw [hn']
  cases t with
  | reshare S key ρ =>
    have ne := reshare_new ht ⟨S, key, ρ, rfl⟩
    simp only [kindOf] at k
    rw [k, if_neg ne, e]
    step*
    rw [r_post, part1_post, w, i_post, i2_post]
    simp only [bytes, MoulinMajority.le, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, byte_low, byte_high n i1 i1_post]
  | keygen ρ =>
    simp only [kindOf] at k
    rw [k, if_pos (by simp [Task.receivers]), e]
    step*
    rw [part1_post, w, i_post]
    simp only [bytes, MoulinMajority.le, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, byte_low]
  | batch S key K =>
    simp only [kindOf] at k
    split at k
    all_goals
      rw [k, if_pos (by simp [Task.receivers]), e]
      step*
      rw [part1_post, w, i_post]
      simp only [bytes, MoulinMajority.le, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, byte_low]

end Refine.MoulinMajorityFull
