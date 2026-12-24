import SeedEngine.Proof.Game.SumsWire
import SeedEngine.Proof.Spare
/-! Packed places: their roles, the polynomial behind the messages of a bundle, and hidden covers. -/
noncomputable section
namespace SeedEngine.Proof.Game.Pack
open Common Finset Function Classical Setting
open scoped ENNReal Polynomial
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {y : G.Spot} {i j : G.H} {p : G.Place} {b : G.Bundle}

theorem padding_plain (hy : ¬ y.IsBundle) (t : G.Table) (v : G.View) (j : G.H) (w : G.H → Prop) : padding P t v j w y =
    ∑ l ∈ (P.senders y).erase j with w l, signed j l (t.pad (v.len + 1 : ℕ) v.now s(j, l) y) := if_neg hy

theorem padding_bundle (t : G.Table) (v : G.View) (j : G.H) (w : G.H → Prop) :
    padding P t v j w (.bundle b) = covering P t v j (.bundle b) := if_pos ⟨b, rfl⟩

theorem prog_not_bundle (p : G.Place) : ¬ (Spot.prog p : G.Spot).IsBundle := nofun

theorem senders_bundled (h : P.Bundled y) : P.senders y = ∅ := by
  obtain ⟨p, rfl, ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩, k⟩ := h <;> simp only [Program.senders, e, k, if_true]

theorem owner_bundled (h : P.Bundled y) : P.owner y = none := by
  obtain ⟨p, rfl, ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩, -⟩ := h <;> simp only [Program.owner, e]

theorem not_bundled_of_sender (hj : j ∈ P.senders y) : ¬ P.Bundled y := fun h => by
  rw [senders_bundled h] at hj; exact notMem_empty _ hj

theorem not_bundled_of_owner (ho : P.owner y = some j) : ¬ P.Bundled y := fun h => by
  rw [owner_bundled h] at ho; cases ho

theorem not_bundled_of_sum (hs : P.IsSum y) : ¬ P.Bundled y := by
  rintro ⟨p, rfl, ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩, -⟩ <;> obtain ⟨_, _, _, _, _, _, ⟨⟩, e'⟩ := hs <;> rw [e] at e' <;> cases e'

theorem not_bundled_of_loose (hl : P.Loose p) : ¬ P.Bundled (.prog p) := by
  rintro ⟨p, ⟨⟩, ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩, -⟩ <;> obtain ⟨_, _, _, e'⟩ := hl <;> rw [e] at e' <;> cases e'

theorem not_given_of_bundled (h : P.Bundled y) : ¬ P.Given y := by
  obtain ⟨p, rfl, ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩, -⟩ := h <;>
    rintro ⟨_, ⟨⟩, ⟨_, _, e'⟩ | ⟨_, _, e', -⟩⟩ <;> rw [e] at e' <;> cases e'

theorem not_bundle_of_bundled (h : P.Bundled y) : ¬ y.IsBundle := by
  obtain ⟨p, rfl, -⟩ := h; exact prog_not_bundle p

theorem formed_of_bundled (h : P.Bundled (.prog p)) : P.Formed p := by
  obtain ⟨p, ⟨⟩, ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩, -⟩ := h <;> simp only [Program.Formed, e]

theorem recorded_of_bundled (h : P.Bundled y) (h0 : P.when y ≠ 0) : P.Recorded y :=
  ⟨h0, fun s => not_bundled_of_sum s h, not_given_of_bundled h, fun _ e => absurd h (not_bundled_of_owner e),
    not_bundle_of_bundled h⟩

/-- The senders of a kept or open place that is not packed. -/
theorem senders_plain (np : ¬ P.Bundled (.prog p)) {S φ} (e : P.role p = .kept S φ ∨ ∃ how, P.role p = .opened S φ how) :
    P.senders (.prog p) = S := by
  have : ¬ (P.bundle p).isSome := fun k => np ⟨p, rfl, e.imp (fun e => ⟨S, φ, e⟩) fun ⟨how, e⟩ => ⟨how, S, φ, e⟩, k⟩
  rcases e with e | ⟨how, e⟩ <;> simp only [Program.senders, e, if_neg this]

theorem ends_sender (hj : j ∈ P.senders y) {s : G.H → Option G.Msg} : P.Ends y j s ↔ Others (P.senders y) j s :=
  ⟨fun h => h.elim (·.2) fun k => absurd k.1 (not_bundled_of_sender hj), fun h => .inl ⟨hj, h⟩⟩

theorem ends_bundled (h : P.Bundled y) {s : G.H → Option G.Msg} :
    P.Ends y j s ↔ #(P.earlier s) + Fintype.card G.σ = #(P.preparers \ G.corrupt) :=
  ⟨fun k => k.elim (fun k => absurd h (not_bundled_of_sender k.1)) (·.2), fun k => .inr ⟨h, k⟩⟩

theorem sender_of_ends (np : ¬ P.Bundled y) {s : G.H → Option G.Msg} (h : P.Ends y j s) :
    j ∈ P.senders y ∧ Others (P.senders y) j s := h.resolve_right fun k => np k.1

theorem earlier_sub {β : Type} (s : G.H → Option β) : P.earlier s ⊆ P.preparers \ G.corrupt := filter_subset _ _

theorem mem_earlier {β : Type} {s : G.H → Option β} : j ∈ P.earlier s ↔ j ∈ P.preparers \ G.corrupt ∧ (s j).isSome := mem_filter

theorem slots_pos : 1 ≤ Fintype.card G.σ := Fintype.card_pos_iff.2 ⟨G.base⟩

/-- A place of a bundle is packed and has the round of its bundle. -/
theorem bundled_of (hP : P.Shape X) (h : P.bundle p = some b) :
    P.Bundled (.prog p) ∧ P.when (.prog p) = P.when (.bundle b) ∧ P.round p = P.when (.bundle b) := by
  have k := (hP.packs p b h).2
  have s : (P.bundle p).isSome := by rw [h]; rfl
  unfold Program.Packs at k
  cases e : P.role p with
  | kept S φ =>
    have w : P.when (.prog p) = P.round p := by simp only [Program.when, e]
    rw [e] at k
    exact ⟨⟨p, rfl, .inl ⟨S, φ, e⟩, s⟩, w.trans k.1, k.1⟩
  | opened S φ how =>
    have w : P.when (.prog p) = P.round p := by simp only [Program.when, e]
    rw [e] at k
    exact ⟨⟨p, rfl, .inr ⟨how, S, φ, e⟩, s⟩, w.trans k.1, k.1⟩
  | _ => rw [e] at k; exact k.elim

theorem spare_of_bundled (hP : P.Shape X) (h : P.Bundled y) : P.Spare := by
  obtain ⟨p, -, -, k⟩ := h
  obtain ⟨b, k⟩ := Option.isSome_iff_exists.1 k
  exact (hP.packs p b k).1

theorem spare_of_when (hP : P.Shape X) (h : P.when (.bundle b) ≠ 0) : P.Spare := by
  by_contra n
  exact h (Nat.eq_zero_of_le_zero (Finset.sup_le fun p hp => absurd (hP.packs p b (mem_filter.1 hp).2).1 n))

theorem when_bundle_le (hP : P.Shape X) (b : G.Bundle) : P.when (.bundle b) ≤ P.depth :=
  Finset.sup_le fun p hp => hP.round_depth fun ⟨_, _, _, e⟩ => by
    have k := (hP.packs p b (mem_filter.1 hp).2).2
    simp only [Program.Packs, e] at k

section Shares
variable {W : G.World} {D : G.H → G.World} {S : Set G.H}

/-- A form whose wires lie in one slot is shared there with degree 2f. -/
theorem form_shares (h : Spread P W D S) {k : Kind G.H G.σ} {φ : G.Form k} {s : G.σ} {lasting : Prop}
    (hw : φ.All (P.Placed lasting)) (hl : Lasts P W D S) (hs : φ.All (·.slot = s)) (e : G.Replies) :
    k.pts.Shares (k.slot s) S (2 * G.f) (fun j => P.form φ 1 (some j) (D j).toHand e) (P.form φ 1 none W.toHand e) := by
  unfold Program.form Program.linear
  refine (Points.Shares.list_sum _ fun t ht => ?_).add (Points.Shares.list_sum _ fun w hm => ?_)
  · have a := wire_shares_of h (hw.1 t ht).1 (fun _ => hl) e
    have c := wire_shares_of h (hw.1 t ht).2.1 (fun _ => hl) e
    rw [(hs.1 t ht).1] at a
    rw [(hs.1 t ht).2.1] at c
    exact (a.mul_two c).const_mul _
  · have a := wire_shares_of h (hw.2 w hm) (fun _ => hl) e
    rw [hs.2 w hm] at a
    exact (a.mono (by omega)).const_mul _

/-- The image of a packed form less its mask shares the image of the true reply. -/
theorem net_shares (hP : P.Shape X) (h : Spread P W D S) (hl : Lasts P W D S) (hb : P.bundle p = some b) (v : G.Seen) :
    (G.carrier b).pts.Shares ((G.carrier b).slots.a (P.maskSlot p)) S (2 * G.f)
      (fun j => (P.pack p b).map (P.net p (some j) (D j).toHand (P.replies v)))
      ((P.pack p b).map ((G.kind _).up (P.term none W v (.prog p)))) := by
  have k := (hP.packs p b hb).2
  have hf := (hP.places p).1
  have key : ∀ φ : G.Form (G.kind (G.sort p)), φ.All (P.Placed (P.Sealed ∧ ¬ P.Opens p .fixed)) →
      φ.All (·.slot = P.maskSlot p) →
      (G.carrier b).pts.Shares ((G.carrier b).slots.a (P.maskSlot p)) S (2 * G.f)
        (fun j => (P.pack p b).map (P.form φ 1 (some j) (D j).toHand (P.before (P.round p) (P.replies v)) -
          P.masked p (some j) (D j).toHand))
        ((P.pack p b).map ((G.kind _).up ((G.kind _).pr (P.form φ 1 none W.toHand (P.before (P.round p) (P.replies v)) -
          1 * P.masked p none W.toHand)))) := fun φ a c => by
    refine (Points.Shares.map_add (P.pack p b).map (P.pack p b).point ((P.pack p b).slot _)
      ((form_shares h a hl c _).sub ((masked_shares h p).mono (by omega)))).congr (fun _ _ => rfl) ?_
    rw [one_mul, ← sub_eq_zero, ← map_sub]
    refine (P.pack p b).zero _ (sub_mem (sub_mem (form_mem h.values φ _) (masked_mem _ p)) ((G.kind _).up_mem _)) ?_
    rw [map_sub, (G.kind _).pr_up, sub_self]
  unfold Program.Packs at k
  unfold Program.Fitted at hf
  simp only [Program.net, Program.term]
  cases e : P.role p with
  | kept A φ => rw [e] at k hf; exact key φ hf.2.2.1 k.2
  | opened A φ how => rw [e] at k hf; exact key φ hf.2.2.1 k.2
  | _ => rw [e] at k; exact k.elim
end Shares

theorem family_card (sp : P.Spare) : ∀ B ∈ ({B ∈ G.family | B ⊆ P.preparers} : Finset (Finset G.H)),
    B ⊆ P.preparers ∧ #B = Fintype.card G.σ + 1 := fun B hB => ⟨(mem_filter.1 hB).2, sp.2.2.1 B (mem_filter.1 hB).1⟩

/-- The terms and covers of a bundle lie on one polynomial of degree under the number of preparers, whose values on the slots
join the true replies. -/
theorem bundle_poly (hP : P.Shape X) {W : G.World} {D : G.H → G.World} {S : Set G.H} (h : Spread P W D S)
    (hl : Lasts P W D S) (hb : P.when (.bundle b) ≠ 0) (v : G.Seen) (w : Finset G.H → (G.carrier b).T) :
    ∃ g : (G.carrier b).T[X], g.natDegree < #P.preparers ∧
      (∀ s, g.eval ((G.carrier b).slots.a s) = P.joined b (fun p => (G.kind _).up (P.term none W v (.prog p))) s) ∧
      ∀ j ∈ S, j ∈ P.preparers → g.eval ((G.carrier b).pts.x j) = P.term (some j) (D j) v (.bundle b) +
        (G.carrier b).slots.cover P.preparers {B ∈ G.family | B ⊆ P.preparers} w j := by
  have sp := spare_of_when hP hb
  have one : ∀ s, (G.carrier b).pts.Shares ((G.carrier b).slots.a s) S (2 * G.f)
      (fun j => P.joined b (P.net · (some j) (D j).toHand (P.replies v)) s)
      (P.joined b (fun p => (G.kind _).up (P.term none W v (.prog p))) s) := fun s =>
    Points.Shares.sum _ fun p hp => by
      obtain ⟨a, rfl⟩ := (mem_filter.1 hp).2
      exact net_shares hP h hl a v
  choose g hg hτ hy using one
  have pos := slots_pos (G := G)
  have big := sp.1
  let c := (G.carrier b).slots.cover P.preparers {B ∈ G.family | B ⊆ P.preparers} w
  let I (s : G.σ) := Interp.zeros (G.carrier b).slots.a ((G.carrier b).slots.a s) (univ.erase s)
  have eI : ∀ s z, (I s).eval z = (G.carrier b).slots.basis s z := fun s z => Interp.eval_zeros _ _ _ _
  refine ⟨∑ s, I s * g s + Interp.through (G.carrier b).pts.x P.preparers c, ?_, fun s => ?_, fun j hj hp => ?_⟩
  · refine lt_of_le_of_lt (Polynomial.natDegree_add_le_of_degree_le (n := #P.preparers - 1)
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ => ?_) (Interp.natDegree_through _ _ _)) (by omega)
    have : (I s).natDegree ≤ Fintype.card G.σ - 1 :=
      (Interp.natDegree_zeros _ _ _).trans (card_erase_of_mem (mem_univ s)).le
    have := hg s
    exact Polynomial.natDegree_mul_le.trans (by omega)
  · have z : (Interp.through (G.carrier b).pts.x P.preparers c).eval ((G.carrier b).slots.a s) = 0 :=
      (Interp.eval_through _ _ _ _).trans (by
        have := congrFun (Cover.decode_cover (G.carrier b).slots (family_card sp) w) s
        simp only [Slots.decode, Points.weight, Pi.zero_apply] at this
        convert this)
    rw [Polynomial.eval_add, z, add_zero, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, eI, Packing.basis_slot, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, hτ]
  · rw [Polynomial.eval_add, Interp.eval_through_node _ _ ((G.carrier b).pts.apart_on _) c hp, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, eI, hy _ j hj]
    rfl

theorem honest_many (ok : G.Ok) : #P.preparers ≤ #(P.preparers \ G.corrupt) + G.f := by
  have a := (card_le_card ok.within).trans G.plus.2.le
  have := le_card_sdiff G.corrupt P.preparers
  omega

/-- Hidden keys can move the cover of an honest preparer alone, beside fewer than n_h - κ others. -/
theorem cover_unit (ok : G.Ok) (sp : P.Spare) {E : Finset G.H} (hE : E ⊆ P.preparers \ G.corrupt)
    (hj : j ∈ P.preparers \ G.corrupt) (hn : j ∉ E) (lt : #E + Fintype.card G.σ < #(P.preparers \ G.corrupt)) (b : G.Bundle) :
    ∃ d : Finset G.H → (G.carrier b).T, (∀ B, ¬ Disjoint B G.corrupt → d B = 0) ∧
      (G.carrier b).slots.cover P.preparers {B ∈ G.family | B ⊆ P.preparers} d j = 1 ∧
      ∀ l ∈ E, (G.carrier b).slots.cover P.preparers {B ∈ G.family | B ⊆ P.preparers} d l = 0 := by
  obtain ⟨O, hO, cO, key⟩ := sp.2.2.2 _ sdiff_subset (honest_many ok)
  obtain ⟨B, hjB, hB, hc⟩ := exists_subsuperset_card_eq (s := {j}) (t := (P.preparers \ G.corrupt) \ E)
    (n := Fintype.card G.σ + 1) (singleton_subset_iff.2 (mem_sdiff.2 ⟨hj, hn⟩)) (by simp)
    (by have := le_card_sdiff E (P.preparers \ G.corrupt); omega)
  have BM : B ⊆ P.preparers := hB.trans (sdiff_subset.trans sdiff_subset)
  let S := (G.carrier b).slots
  let F : Finset (Finset G.H) := {A ∈ ({B ∈ G.family | B ⊆ P.preparers} : Finset (Finset G.H)) | Disjoint A G.corrupt}
  obtain ⟨d, hd⟩ := Cover.covers_span S (M := P.preparers) (F := F) (fun A hA => family_card sp A (mem_filter.1 hA).1) cO
    (T := (P.preparers \ G.corrupt) \ O) (fun l hl => by
      obtain ⟨a, c⟩ := mem_sdiff.1 hl
      have sub : insert l O ⊆ P.preparers \ G.corrupt := insert_subset a hO
      have : insert l O ∈ F := mem_filter.2 ⟨mem_filter.2 ⟨key l (mem_sdiff.1 a).1 c, sub.trans sdiff_subset⟩,
        disjoint_of_subset_left sub sdiff_disjoint⟩
      exact ⟨c, by convert this⟩)
    (Cover.decode_word S BM hc) fun l hl a c => Cover.word_zero S hl fun k => c (mem_sdiff.2 ⟨(mem_sdiff.1 (hB k)).1, a⟩)
  have eq : ∀ l ∈ P.preparers, S.cover P.preparers {B ∈ G.family | B ⊆ P.preparers}
      (fun A => if Disjoint A G.corrupt then Ring.inverse (S.word P.preparers B j) * d A else 0) l =
      Ring.inverse (S.word P.preparers B j) * S.word P.preparers B l := fun l hl => by
    rw [← hd l hl, Cover.cover_eq S _ hl, Cover.cover_eq S _ hl, sum_filter (p := fun A => Disjoint A G.corrupt), mul_sum]
    exact sum_congr rfl fun A _ => by split_ifs <;> simp [mul_assoc]
  refine ⟨fun A => if Disjoint A G.corrupt then Ring.inverse (S.word P.preparers B j) * d A else 0, fun A hA => if_neg hA, ?_,
    fun l hl => ?_⟩
  · rw [eq j (mem_sdiff.1 hj).1, Ring.inverse_mul_cancel _ (Cover.word_unit S (hjB (mem_singleton_self j)))]
  · have m := (mem_sdiff.1 (hE hl)).1
    rw [eq l m, Cover.word_zero S m fun k => (mem_sdiff.1 (hB k)).2 hl, mul_zero]

/-- One digest at most gets more than n_h - κ honest messages. -/
theorem one_label (ok : G.Ok) (sp : P.Spare) {A B : Finset G.H} (hA : A ⊆ P.preparers \ G.corrupt)
    (hB : B ⊆ P.preparers \ G.corrupt) (hi : i ∈ P.preparers \ G.corrupt) (iA : i ∉ A) (iB : i ∉ B) (apart : Disjoint A B)
    (more : #(P.preparers \ G.corrupt) < #A + Fintype.card G.σ) : #B + Fintype.card G.σ < #(P.preparers \ G.corrupt) := by
  have a := card_le_card (insert_subset hi (union_subset hA hB))
  rw [card_insert_of_notMem (by simp [iA, iB]), card_union_of_disjoint apart] at a
  have := honest_many (P := P) ok
  have := sp.1
  have := sp.2.1
  omega

/-- If all honest preparers have sent, more than n_h - κ have. -/
theorem earlier_all {β : Type} {s : G.H → Option β} (h : ∀ l ∈ P.preparers \ G.corrupt, (s l).isSome) :
    #(P.preparers \ G.corrupt) < #(P.earlier s) + Fintype.card G.σ := by
  rw [show P.earlier s = P.preparers \ G.corrupt from filter_true_of_mem h]
  have := slots_pos (G := G)
  omega

end SeedEngine.Proof.Game.Pack
