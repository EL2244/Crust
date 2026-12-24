import ExactSeeds.SlotRuns.Witness.ControlsFewer
/-! # Control: one slot more than `f + 1`

A bundle completes at honest message number `n_h - κ + 1`. With `κ ≤ f + 1` this is more than half of the honest parties, so a bundle
completes on one view only. With `κ = f + 2` among `3f + 2` parties, two halves of the honest parties can each complete a bundle of Fetch, on two
replies to Top. The mask is the same on both views. Beside fill the two values then differ by an entry of `(c - c') s₂` modulo `p`. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u u' : G.Sight} {c : Rg}
  {n n' : Fin G.room} {C P P' O : Finset G.H} {a a' : Fin G.most} {x : Seat Γ.σ} {h : Fin x.1.height} {ι : ℕ}

/-- The points that the coordinator holds for a bundle: the messages of honest parties, and for corrupt parties the honest code on their
named points and known streams. -/
def gathered (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (C : Finset G.H) (hid known : G.Streams) (u : G.Sight) (c : Rg) (n : Fin G.room)
    (j : G.H) : G.P c := if j ∈ C then packet A t₀ (d.named j) known u j c n else (speech A t₀ d (hid.mix C known) u j).2.2 c n
/-- What the corrupt parties and the honest parties of `P` give at the home of the place `y`, if the other slots hold fill. -/
def partly (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (C P : Finset G.H) (hid known : G.Streams) (u : G.Sight) (c : Rg) (n : Fin G.room)
    (y : Fin G.most × Place Γ.σ c) : G.P c := early c (C ∪ P) (gathered A t₀ d C hid known u c n) (u.home c y)
variable (t₀ C P u n a x h) in
/-- The view `u` has a bundle with one place of Fetch, and the corrupt parties with those of `P` are all but `κ - 1` online parties. -/
structure Half : Prop where
  alone : u.bundle t₀ .short n = {(a, .fetch x h)}
  online : C ∪ P ⊆ u.req.O
  room : 2 * Γ.f + G.kappa ≤ #u.req.O
  many : #u.req.O < #(C ∪ P) + G.kappa
theorem net_fetch (a : ℕ) : net A d t u a .short (.fetch x h) =
    (u.seen a).inner d.plain x h - ∑ U, t.mask (u.seen a).tag U (.plain .short (.fetch x h)) :=
  congrArg (· - _) ((add_zero _).trans (add_zero _))
section Two
variable (hC : C ⊆ G.plus.1) (p : ∀ x, G.packs .short x → Packable Γ .short x) (key : ∀ B ∈ G.family, #B = G.kappa + 1)
include hC p key
/-- Such a set of parties gets the true reply, the form less the mask. -/
theorem half_shows (k : Half t₀ u n C P a x h) (hid known : G.Streams) :
    partly A t₀ d C P hid known u .short n (a, .fetch x h) = (u.seen a).inner d.plain x h -
      ∑ U, (hid.mix C known).mask (u.seen a).tag U (.plain .short (.fetch x h)) := by
  have e := early_eq (A := A) (d := d) (t := hid.mix C known) (lies_joined_two (t₀ := t₀) (n := n) p) key k.room k.online k.many
    (s := u.home .short (a, .fetch x h)) fun y hy => by rw [k.alone, mem_singleton] at hy; rw [hy]
  rw [joinedAt_none, joined_single k.alone, if_pos rfl, net_fetch] at e
  refine Eq.trans (sum_congr rfl ?_) e
  rintro (i | i) hi
  · rfl
  · refine congrArg (· * _) (ite_eq_iff'.2 ⟨fun z => (point_known hC z ..).symm, fun _ => ?_⟩)
    exact speech_point (k.online (inr_mem_disjSum.1 hi)) (k.alone ▸ singleton_nonempty _)
/-- **Contrast, one view.** One such value is uniform over the hidden streams, whatever the values are. -/
theorem half_alone (k : Half t₀ u n C P a x h) (known : G.Streams) :
    (unif G.Streams).map (fun hid => partly A t₀ d C P hid known u .short n (a, .fetch x h)) = unif Fp := by
  let z : G.Spot := .plain .short (.fetch x h)
  refine unif_of_shift (Y := Fp) _ (fun y => shift ⟨fun _ _ => Pi.single z (-y), 0, 0, 0, 0, 0⟩) fun y hid => ?_
  rw [half_shows hC p key k, half_shows hC p key k, sub_add, ← sum_erase_add _ _ (mem_univ G.plus), ← sum_erase_add _ _ (mem_univ G.plus),
    add_sub_assoc]
  refine congrArg _ (congrArg₂ _ (sum_congr rfl fun U hU => ?_) ?_)
  · simp only [Streams.mix, if_neg (ne_of_mem_erase hU)]
  · simp [Streams.mix, shift, z, sub_eq_add_neg]
variable (k : Half t₀ u n C P a x h) (k' : Half t₀ u' n' C P' a' x h) (e : (u.seen a).tag = (u'.seen a').tag)
include k k' e
/-- **Control.** Two views of one attempt, each completed by its own set of honest parties: the mask cancels in the difference of the two
values. The right side reads no stream. -/
theorem halves_complete (hid known : G.Streams) :
    partly A t₀ d C P hid known u .short n (a, .fetch x h) - partly A t₀ d C P' hid known u' .short n' (a', .fetch x h) =
      (u.seen a).inner d.plain x h - (u'.seen a').inner d.plain x h := by
  rw [half_shows hC p key k, half_shows hC p key k', e, sub_sub_sub_cancel_right]
end Two
/-- **The control on the key.** At a test slot of the low part whose vector `b` has its 1 at `ι`, the difference is entry `(h, ι)` of
`(c - c') s₂` modulo `p`, where `c` and `c'` are the challenges of the two views. -/
theorem halves_key {j : Fin (Γ.σ.count .low)} {h : Fin 24} (hC : C ⊆ G.plus.1) (p : ∀ x, G.packs .short x → Packable Γ .short x)
    (key : ∀ B ∈ G.family, #B = G.kappa + 1) (k : Half t₀ u n C P a ⟨.low, j⟩ h) (k' : Half t₀ u' n' C P' a' ⟨.low, j⟩ h)
    (e : (u.seen a).tag = (u'.seen a').tag) (e' : (u.seen a).name = (u'.seen a').name) (i : ι < 64) (s : Pair) (held : Held ρ) (named)
    (b : (held.slot (u.seen a).name .low j).b = unit (some ι)) (hid known : G.Streams) :
    let d : Dealt G := ⟨Wire.value A s held, named⟩
    partly A t₀ d C P hid known u .short n (a, .fetch ⟨.low, j⟩ h) - partly A t₀ d C P' hid known u' .short n' (a', .fetch ⟨.low, j⟩ h) =
      entry (scale ((u.seen a).c - (u'.seen a').c) s.2) 64 h ι := by
  intro d
  have one (v : G.Seen) (z : (u.seen a).name = v.name) : v.inner d.plain ⟨.low, j⟩ h = entry (scale v.c s.2) 64 h ι := by
    rw [inner_unit v _ 1 (x := ⟨.low, j⟩) i fun k => (congrFun (z ▸ b) k).trans (if_congr (by simp [eq_comm]) rfl rfl), one_mul, shifts_true]
    rfl
  rw [halves_complete hC p key k k' e, one _ rfl, one _ e', sub_scale]
  unfold entry; split_ifs
  · rw [Pi.sub_apply, Int.cast_sub]
  · exact sub_zero _
/-- **Two halves exist.** With `κ = f + 2` slots and `3f + 2` online parties, of which `f` are corrupt, two disjoint sets of honest parties are each
large enough. -/
theorem halves_exist (k : G.kappa = Γ.f + 2) (o : #O = 3 * Γ.f + 2) (hC : C ⊆ O) (c : #C = Γ.f) :
    ∃ P P', Disjoint P P' ∧ P ⊆ O \ C ∧ P' ⊆ O \ C ∧ 2 * Γ.f + G.kappa ≤ #O ∧ #O < #(C ∪ P) + G.kappa ∧ #O < #(C ∪ P') + G.kappa := by
  have := card_sdiff_add_card_eq_card hC
  obtain ⟨P, hP, cP⟩ := exists_subset_card_eq (s := O \ C) (n := Γ.f + 1) (by omega)
  have := card_sdiff_add_card_eq_card hP
  have one {Q : Finset G.H} (hQ : Q ⊆ O \ C) : #(C ∪ Q) = #C + #Q := card_union_of_disjoint (disjoint_of_subset_right hQ disjoint_sdiff)
  refine ⟨P, (O \ C) \ P, disjoint_sdiff, hP, sdiff_subset, by omega, ?_, ?_⟩
  · rw [one hP]; omega
  · rw [one sdiff_subset]; omega
/-- **Contrast.** Under the rules for packed places, with `T` online parties and at most `f` corrupt holders, two sets of more than `n_h - κ`
honest online parties share a member. -/
theorem halves_meet (sp : G.Spare) (o : #O = Γ.T) (c : #C ≤ Γ.f) (hP : P ⊆ O \ C) (hP' : P' ⊆ O \ C)
    (m : #(O \ C) < #P + G.kappa) (m' : #(O \ C) < #P' + G.kappa) : ¬ Disjoint P P' := fun z => by
  have := card_le_card (union_subset hP hP')
  rw [card_union_of_disjoint z] at this
  have := le_card_sdiff C O
  have := sp.all; have := sp.room; have := sp.few
  omega
end ExactSeeds.SlotRuns.Witness
