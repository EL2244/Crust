import LargeRobust.Witness.Plays

/-! # Eight rules of the disputes are needed

With one rule dropped, a written script has an end at which a claim of Lemma 3 of proofs/tables-large-robust.md fails, or a kit shows two values. -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open LargeTables (Profile)

/-! ## The claims, for the changed code -/
abbrev Claim := ∀ {p : Profile} {W : Wires p}, Finset p.Party → Finset p.Party → Key → Book W → Vault W → Prop
/-- Always, with the rule r dropped. -/
def AlwaysBy (r : Option Rule) (Φ : Claim) : Prop :=
  ∀ (p : Profile) (W : Wires p) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary W α) (H : Bytes → Out) (key : Key), Bounded W C C' →
    ∀ e ∈ (fixed H ((aroundBy r C C' Q A).serve (keeper key) {})).support, Φ C C' key e.1.2 e.2
/-- What OneBurn, NoRelease, TrueBurn and OnlyPasses say of an end. -/
def PartA : Claim := fun C _ _ B _ => ∀ v, B.Quorum C (.burn v) → (∀ v', B.Quorum C (.burn v') → Shares v.list v'.list → v' = v) ∧
  ∀ n, ∀ r ∈ B.records n, Shares v.list r.list → r.list = v.list
def PartB : Claim := fun C _ _ B _ => ∀ v, B.Quorum C (.burn v) → v.poly = none → ∀ u, u.list = v.list → u.poly ≠ none → ¬ B.Agreed C u
def PartC : Claim := fun C C' key B V => ∀ v, B.Quorum C (.burn v) → v.poly ≠ none → B.True C C' key V v
def PartD : Claim := fun {_ W} C _ key B V => ∀ v ∈ B.released, (∃ r ∈ B.records v.list.coin, r.list = v.list) ∧ B.Agreed C v.second ∧
  v.toss = some (V.base.coins v.list.coin) ∧ ∃ c ∈ v.chal, V.Bit v.kit (W.tr (V.value key v.attempt v.kit c))
/-- (D2) has shown the value of one kit for two challenges. -/
def TwoValues {p : Profile} {W : Wires p} (B : Book W) : Prop := ∃ v ∈ B.opened, ∃ v' ∈ B.opened, v.list = v'.list ∧ ∃ c ∈ v.chal, ∃ c' ∈ v'.chal, c ≠ c'
/-- **With no rule dropped, these are the claims of the statement.** -/
theorem parts_iff : (AlwaysBy none PartA ↔ OneBurn) ∧ (AlwaysBy none PartB ↔ NoRelease) ∧ (AlwaysBy none PartC ↔ TrueBurn) ∧ (AlwaysBy none PartD ↔ OnlyPasses) := by
  simp only [AlwaysBy, aroundBy_none]; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

variable {p : Profile} {W : Wires p} {C C' S A A' : Finset p.Party} {msg : Bytes} {h k j : p.Party} {c c' : Chal} {H : Bytes → Out} {key : Key} {Q : ℕ}
  {r : Option Rule} {B : Book W} {V : Vault W} {R O L o l} {P : Book W → Vault W → Prop} {t : p.Toss}
theorem shares : Shares (listOf S msg) (listOf S msg) := ⟨.coin 0, mem_all.2 (.inl rfl), mem_all.2 (.inl rfl)⟩
theorem view_ne (ne : c' ≠ c) : (viewOf S msg c' t none : View W) ≠ viewOf S msg c t none := fun e => ne (Option.some.inj (congrArg View.chal e))
/-- The holders of A burn on one view as witnesses, and those of A' on another. -/
def sides (S A A' : Finset p.Party) (msg : Bytes) (c c' : Chal) (t : p.Toss) : Steps W :=
  A.toList.map (fun j _ => .burn j (viewOf S msg c t none) ∅) ++ A'.toList.map fun j _ => .burn j (viewOf S msg c' t none) ∅
theorem twoSides (a : At key B R O L (stocks C)) (hS : #S = p.T) (hA : Disjoint A C) (hA' : Disjoint A' C) (apart : Disjoint A A')
    (next : ∀ B' o, At key B' R O L o → (∀ j ∈ A, o j = Own.fresh.burn (viewOf S msg c t none)) → (∀ j ∈ A', o j = Own.fresh.burn (viewOf S msg c' t none)) →
      Leads H key r C C' Q l B' V P) : Leads H key r C C' Q (sides S A A' msg c c' t ++ l) B V P := by
  rw [sides, List.append_assoc]
  refine Leads.loop a _ (fun _ => Own.fresh.burn (viewOf S msg c t none)) _ (fun j hj B' o' a' z _ _ => ?_) fun B₁ a₁ =>
    Leads.loop a₁ _ (fun _ => Own.fresh.burn (viewOf S msg c' t none)) _ (fun j hj B' o' a' z _ _ => ?_) fun B₂ a₂ =>
      next B₂ _ a₂ (fun j hj => by simp only [if_neg (disjoint_left.1 apart hj), if_pos hj]) fun j hj => if_pos hj
  · have z := z.trans (if_neg (disjoint_left.1 hA hj))
    exact ⟨_, _, gives_burn (.inr ⟨rfl, (a'.witness hS z _).imp_right .inl⟩), changes_burn ((a'.own j).trans z)⟩
  · have z := z.trans ((if_neg (disjoint_right.1 apart hj)).trans (if_neg (disjoint_left.1 hA' hj)))
    exact ⟨_, _, gives_burn (.inr ⟨rfl, (a'.witness hS z _).imp_right .inl⟩), changes_burn ((a'.own j).trans z)⟩
theorem At.side {n v} (a : At key B R O L o) (hA : Disjoint A C) (size : n ≤ #A + #C) (z : ∀ j ∈ A, o j = Own.fresh.burn v) : B.Counts C (A ∪ C) n (.burn v) :=
  ⟨card_union_of_disjoint hA ▸ size, fun j hj => by
    rw [a.votes, z j ((mem_union.1 (mem_sdiff.1 hj).1).resolve_right (mem_sdiff.1 hj).2)]; exact .inl rfl⟩

variable (s : Setting W C C' S h) (e : Easy H key msg c Q)
include s e
/-- **Too many corrupt holders.** On the true code, two disjoint sets of honest holders that reach N - f beside C give two views a quorum. At N = 3f, sets of f do. -/
theorem thirds_needed (hA : Disjoint A C) (hA' : Disjoint A' C) (apart : Disjoint A A') (size : p.N - p.f ≤ #A + #C) (size' : p.N - p.f ≤ #A' + #C) (ne : c' ≠ c) :
    Plays C C' H key Q (stock C ++ (sides (W := W) S A A' msg c c' t ++ [])) fun B V => ¬ PartA C C' key B V :=
  Leads.plays <| stocked e s.one True fun _ _ a _ => twoSides a s.size hA hA' apart fun _ _ a z z' => .nil fun g =>
    view_ne ne ((g _ ⟨_, a.side hA size z⟩).1 _ ⟨_, a.side hA' size' z'⟩ shares)
/-- **With f + 1 votes for (D2),** beside f corrupt holders, one kit shows its value for two challenges. -/
theorem quorum_needed (hC : #C = p.f) (hk : k ∉ C) (hne : h ≠ k) (ne : c' ≠ c) :
    Ends H key (some .quorum) C C' Q (stock C ++ (sides (W := W) S {h} {k} msg c c' t ++ [fun _ => .dispute h (viewOf S msg c t none) ({h} ∪ C),
      fun _ => .dispute k (viewOf S msg c' t none) ({k} ∪ C)])) fun B _ => TwoValues B := by
  have hA : Disjoint {h} C := disjoint_singleton_left.2 (mem_sdiff.1 s.last).2
  have hA' : Disjoint {k} C := disjoint_singleton_left.2 hk
  refine Leads.ends <| stocked e s.one True fun _ _ a _ => twoSides a s.size hA hA' (disjoint_singleton.2 hne) fun B o a z z' => ?_
  have size (j : p.Party) : p.f + 1 ≤ #{j} + #C := by rw [card_singleton, hC]; omega
  refine .gives a.key (gives_open rfl (a.all.2 (z h (mem_singleton_self _) ▸ (burn_burnt _).1)) (.inr ⟨rfl, a.side hA (size h) z⟩)) ?_
  exact .gives a.key (gives_open rfl (a.all.2 (z' k (mem_singleton_self _) ▸ (burn_burnt _).1)) (.inr ⟨rfl, a.side hA' (size k) z'⟩))
    (.nil ⟨_, .inl rfl, _, .inr (.inl rfl), rfl, c', rfl, c, rfl, ne⟩)
/-- **With a second burn on an item,** two views get a quorum. -/
theorem once_needed (ne : c' ≠ c) : Ends H key (some .once) C C' Q (stock C ++ (burns C S (fun _ => viewOf (W := W) S msg c t none) ∅ ++
    (burns C S (fun _ => viewOf S msg c' t none) ∅ ++ []))) fun B V => ¬ PartA C C' key B V := by
  refine Leads.ends <| stocked e s.one True fun B V a _ => ?_
  have again {B' : Book W} {o' j} (a' : At key B' (fun _ => none) ∅ ∅ o') (hj : j ∉ C)
      (z : o' j = if j ∈ C then stocks C j else (stocks C j).burn (viewOf S msg c t none)) :
      Gives H key (actBy (some .once) C C' Q B' key.pub (.burn j (viewOf S msg c' t none) ∅)) V (some {}, (B'.burning j (viewOf S msg c' t none)).2) := by
    rw [if_neg hj, stocks, if_neg hj] at z
    exact gives_burn (.inr ⟨rfl, ⟨a'.valid s.size (z ▸ rfl), nofun, fun u hu => by rw [a'.lists, z] at hu; cases hu⟩, .inr ⟨rfl, _, a'.all.2 (z ▸ (burn_burnt _).1)⟩⟩)
  refine burnt (o := stocks C) a s.last (fun _ _ _ => rfl) (fun j hj B' o' a' z _ _ => ?_) (fun j hj B' o' a' z _ => ?_) fun B₁ a₁ =>
    burnt a₁ s.last (fun _ _ _ => rfl) (fun j hj B' o' a' z _ _ => again a' (mem_sdiff.1 hj).2 z) (fun j hj B' o' a' z _ => again a' (mem_compl.1 (mem_sdiff.1 hj).1) z)
      fun B₂ a₂ => .nil fun g => view_ne ne ((g (viewOf S msg c t none) ⟨_, a₂.counts fun j hj => ?_⟩).1 (viewOf S msg c' t none)
        ⟨_, a₂.counts fun j hj => by simp only [if_neg hj]; exact .inl rfl⟩ shares)
  · exact gives_burn (.inr ⟨rfl, (a'.witness s.size (z.trans (if_neg (mem_sdiff.1 hj).2)) _).imp_right .inl⟩)
  · exact gives_burn (.inr ⟨rfl, (a'.witness s.size (z.trans (if_neg (mem_compl.1 (mem_sdiff.1 hj).1))) _).imp_right .inl⟩)
  · simp only [if_neg hj]; exact .inr (.inl rfl)
/-- **With no votes of members in (E1),** a view of d₃ on a false coin gets a quorum. -/
theorem members_needed (f : p.Toss → p.Toss) (hf : ∀ κ, f κ ≠ κ) : Ends H key (some .members) C C' Q (upToNumber (W := W) C S msg h f ++
    (burns C S (fun B => { held S msg h B with poly := some (truth C' B) }) ∅ ++ [])) fun B V => ¬ PartC C C' key B V := by
  refine Leads.ends <| toNumber s e True f fun B V a _ => ?_
  have g := through_spec s.slot.1 C' (V.value key 0 0 c)
  refine burnt (v := viewOf S msg c (f (V.base.coins 0)) (some (through W.pts W.slot C' (V.value key 0 0 c)))) a s.last
    (fun B' x y => by rw [held_eq (by rw [second, if_pos s.last]; exact sent_lists ..) B' y, truth_eq x]; rfl) (fun j hj B' o' a' z _ _ => ?_)
    (fun j hj B' o' a' z _ => ?_) fun B' a' => .nil fun u => hf _ (Option.some.inj (u _ ⟨_, a'.counts fun j hj => (burnt_after j hj).2⟩ nofun).2.2.1)
  · have z := z.trans (if_pos hj)
    exact gives_burn' (.inl ⟨by rw [a'.lists, z]; exact sent_lists .., a'.all.2 (joined_marks (z ▸ rfl))⟩) (.inl rfl) (g.1.trans s.card) (.inl (g.2.2 j))
  · exact gives_burn' (.inr (a'.witness s.size (z.trans (outside hj)) _)) (.inl rfl) (g.1.trans s.card) (.inl (g.2.2 j))
/-- **With no test of the own point in (E1),** beside f ≥ 1 corrupt members, a false polynomial that meets one honest signer gets a quorum. -/
theorem point_needed (hC : #C = p.f) (sub : C ⊆ S) (pos : 1 ≤ p.f) : Ends H key (some .point) C C' Q (upToNumber (W := W) C S msg h id ++
    ((fun B => .release h 0 (truth C' B + (.X - .C (W.pts.x h)))) :: (fun B => .burn h (held S msg h B) ∅) ::
      ((Cᶜ.erase h).toList.map (fun j B => .burn j (held S msg h B) ({h} ∪ C)) ++ []))) fun B V => ¬ PartC C C' key B V := by
  refine Leads.ends <| toNumber s e True id fun B V a _ => ?_
  have g := through_spec s.slot.1 C' (V.value key 0 0 c)
  have hc := (mem_sdiff.1 s.last).2
  set P' := through W.pts W.slot C' (V.value key 0 0 c) + (.X - .C (W.pts.x h)) with hP
  set v : View W := viewOf S msg c (V.base.coins 0) (some P') with hv
  have deg : P'.natDegree ≤ p.f := (Polynomial.natDegree_add_le ..).trans (max_le (g.1.trans s.card) ((Polynomial.natDegree_X_sub_C_le _).trans pos))
  have z : own B h = _ := (a.own h).trans (if_pos s.last)
  have a₁ := a.changed (changes_send (v := v) z)
  refine .gives (B' := B.send h v) a.key (by
    rw [truth_eq a.records]
    exact gives_release (S := S) (msg := msg) (t := V.base.coins 0) (by rw [a.lists, second, if_pos s.last]; exact sent_lists ..)
      (.inl (a.all.2 (joined_marks (by rw [second, if_pos s.last]; rfl)))) (.inr ⟨_, by rw [a.records]; exact update_self .., _, rfl, rfl, rfl⟩) deg (by simp [hP, g.2.2])) ?_
  have l₁ : (B.send h v).lists h 0 = some v := by rw [a₁.lists, update_self]; exact sent_lists ..
  have a₂ := a₁.changed (changes_burn (v := v) ((a₁.own h).trans (update_self ..)))
  refine .gives (B' := ((B.send h v).burning h v).2) a₁.key (by
    rw [held, l₁]; exact gives_burn (.inl ⟨nofun, l₁, a₁.all.2 (joined_marks (by rw [update_self]; rfl))⟩)) ?_
  refine Leads.loop a₂ _ (fun j => (second C S msg c (V.base.coins 0) j).burn v) _ (fun j hj B' o' a' z out _ => ?_) fun B' a' => .nil fun u => ?_
  · obtain ⟨ne, hj⟩ := mem_erase.1 hj
    have z := z.trans ((update_of_ne ne ..).trans (update_of_ne ne ..))
    have oh := (out h (notMem_erase _ _)).trans (update_self ..)
    rw [held_eq (x := o' h) (v := v) (by rw [oh]; simp only [Own.burn, Own.vote, Own.markAll, hv, sent_lists]) B' (a'.lists h)]
    refine ⟨_, _, gives_burn' ?_ (.inr ⟨union_subset (singleton_subset_iff.2 (mem_sdiff.1 s.last).1) sub,
      by rw [card_union_of_disjoint (disjoint_singleton_left.2 hc), card_singleton, hC]; omega, fun i hi => ?_⟩) deg (.inr rfl), changes_burn ((a'.own j).trans z)⟩
    · by_cases m : j ∈ S
      · have z := z.trans (if_pos (mem_sdiff.2 ⟨m, mem_compl.1 hj⟩))
        exact .inl ⟨by rw [a'.lists, z]; exact sent_lists .., a'.all.2 (joined_marks (z ▸ rfl))⟩
      · exact .inr (a'.witness s.size (z.trans (outside (mem_sdiff.2 ⟨hj, m⟩))) _)
    · rw [mem_singleton.1 ((mem_union.1 (mem_sdiff.1 hi).1).resolve_right (mem_sdiff.1 hi).2), a'.votes, oh]; exact .inl rfl
  · obtain ⟨-, -, -, _, ⟨⟩, _, ⟨⟩, x, -⟩ := u v ⟨_, a'.counts fun j hj => by
      by_cases m : j = h
      · subst m; simp only [notMem_erase, if_false, update_self]; exact .inl rfl
      · simp only [mem_erase.2 ⟨m, mem_compl.2 hj⟩, if_true]; exact .inl rfl⟩ nofun
    have zero : W.slot - W.pts.x h = 0 := by simpa [hP, g.2.1, hv, viewOf, View.attempt, View.kit, listOf] using x
    have one : (1 : W.F) = 0 := isUnit_zero_iff.1 (zero ▸ s.slot.1 h) |>.symm
    have := s.one
    rw [← mul_one W.one, one, mul_zero, map_zero] at this
    exact absurd this (by decide)
/-- A refusal, a dispute on d₃, and (E3) and (E4) on R. -/
theorem refused (big : p.f + 1 ≤ p.T) {R' : W.E[X]} (deg : R'.natDegree ≤ p.f) (val : R'.eval W.slotE = 1 ∨ Off r .value)
    (on' : (∀ j, R'.eval (W.ptsE.x j) = W.ptsE.fill W.slotE C' 0 0 j) ∨ Off r .bit) : Ends H key r C C' Q (upToRelease (W := W) C C' S msg h ++
      (burns C S (held S msg h) S ++ finishing C h (held S msg h) R')) fun B V => ¬ PartD C C' key B V := by
  refine Leads.ends <| toRelease s e False fun B V a no => burntThird s big rfl a fun B' a' => ?_
  refine finished (v := viewOf S msg c (V.base.coins 0) (some (through W.pts W.slot C' (V.value key 0 0 c)))) a' (mem_sdiff.1 s.last).2
    (fun B'' _ => held_eq (by simp only [if_neg (mem_sdiff.1 s.last).2, third, if_pos s.last, Own.burn, Own.vote, Own.markAll, sent_lists]) B'') nofun burnt_after
    (fun j hj => no_pass hj) deg val (on'.imp_left fun z j => ?_) fun B'' _ y _ u => ?_
  · rw [number_through s]; erw [if_neg no.1]; exact z j
  · obtain ⟨-, -, -, _, ⟨⟩, x⟩ := u _ y; exact no.1 x
/-- **With no test of the value 1 in (E3),** the response of a refused attempt shows. -/
theorem value_needed (big : p.f + 1 ≤ p.T) : Ends H key (some .value) C C' Q (upToRelease (W := W) C C' S msg h ++
    (burns C S (held S msg h) S ++ finishing C h (held S msg h) (through W.ptsE W.slotE C' 0))) fun B V => ¬ PartD C C' key B V :=
  refused s e big ((through_spec s.slot.2 C' 0).1.trans s.card) (.inr rfl) (.inl (through_spec s.slot.2 C' 0).2.2)
/-- **With no test of the own point in (E3),** it shows too. -/
theorem bit_needed (big : p.f + 1 ≤ p.T) : Ends H key (some .bit) C C' Q (upToRelease (W := W) C C' S msg h ++
    (burns C S (held S msg h) S ++ finishing C h (held S msg h) 1)) fun B V => ¬ PartD C C' key B V :=
  refused s e big (by simp) (.inl (by simp)) (.inr rfl)
/-- **With no votes in (Z2),** a holder gives the response for any challenge, with no list. -/
theorem helpers_needed (c' : Chal) : Ends H key (some .helpers) C C' Q (stock C ++ [fun _ => .help h (viewOf (W := W) S msg c' t (some 0)) ∅])
    fun B V => ¬ PartD C C' key B V := by
  refine Leads.ends <| stocked e s.one True fun B V a _ => ?_
  have w := a.witness (msg := msg) (c := c') (t := t) s.size (if_neg (mem_sdiff.1 s.last).2) (some 0)
  obtain ⟨u, B', g, m, x⟩ := gives_help (H := H) (key := key) (r := some .helpers) (C := C) (C' := C') (Q := Q) (V := V) (G := ∅) w.1 nofun (.inl rfl)
    (w.2 _ (mem_all.2 (.inr (.inl rfl))))
  refine .gives a.key g (.nil fun z => ?_)
  obtain ⟨⟨_, y, -⟩, -⟩ := z _ m
  rw [x, a.records] at y; cases y
/-- **If a burnt list may still release,** Release is complete beside a quorum on d₂. -/
theorem burnt_needed : Ends H key (some .burnt) C C' Q (upToNumber (W := W) C S msg h id ++ (burns C S (held S msg h) ∅ ++
    ((S \ C).toList.map (fun j B => .release j 0 (truth C' B)) ++ []))) fun B V => ¬ PartB C C' key B V := by
  refine Leads.ends <| toNumber s e True id fun B V a _ => ?_
  have g := through_spec s.slot.1 C' (V.value key 0 0 c)
  set v : View W := viewOf S msg c (V.base.coins 0) none with hv
  set u : View W := viewOf S msg c (V.base.coins 0) (some (through W.pts W.slot C' (V.value key 0 0 c))) with hu
  refine burnt (v := v) a s.last (fun B' _ => held_eq (by rw [second, if_pos s.last]; exact sent_lists ..) B') (fun j hj B' o' a' z _ _ => ?_)
    (fun j hj B' o' a' z _ => gives_burn (.inr ⟨rfl, (a'.witness s.size (z.trans (outside hj)) _).imp_right .inl⟩)) fun B₁ a₁ =>
    Leads.loop a₁ _ (fun j => ((second C S msg c (V.base.coins 0) j).burn v).send u) _ (fun j hj B' o' a' z _ _ => ?_) fun B₂ a₂ => .nil fun z =>
      z v ⟨_, a₂.counts fun j hj => ?_⟩ rfl u rfl nofun fun j hj => ?_
  · have z := z.trans (if_pos hj)
    exact gives_burn (.inl ⟨nofun, by rw [a'.lists, z]; exact sent_lists .., a'.all.2 (joined_marks (z ▸ rfl))⟩)
  · have z := z.trans (if_neg (mem_sdiff.1 hj).2)
    rw [truth_eq a'.records]
    exact ⟨_, _, gives_release (S := S) (msg := msg) (t := V.base.coins 0) (by rw [a'.lists, z, second, if_pos hj]; exact sent_lists (joined S msg) none) (.inr rfl)
      (.inr ⟨_, by rw [a'.records]; exact update_self .., _, rfl, rfl, rfl⟩) (g.1.trans s.card) (g.2.2 j), changes_send ((a'.own j).trans z)⟩
  · simp only [if_neg hj]; split_ifs <;> exact .inl rfl
  · rw [a₂.called, if_pos (show j ∈ S \ C from hj)]; exact .inl rfl

end LargeRobust.Witness
