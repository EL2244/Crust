import MoulinMajority.Proof.Selection.List
import MoulinMajority.Proof.Selection.Plan
noncomputable section
namespace MoulinMajority
open Classical Finset
variable {G : Setup}

def pickHead (ρ : ℕ) (p : Selector G) : Selector G :=
  let e : ℤ := #(G.members ρ) - G.threshold ρ; let marked := (p.blamed ++ p.queue ++ p.suspects).toFinset
  let p := if p.suspects ≠ [] ∧ min (G.f ρ : ℤ) e / 2 < #marked + (apart (among p.disputes marked)).length then
    { p with wide := true, suspects := [] } else p
  { p with wide := p.wide ∧ 2 * p.blamed.length < G.f ρ }
def pickY (ρ : ℕ) (z : Search G) (p : Selector G) (out : Finset (Party G)) : Option (List (Finset (Party G)) × List (Party G)) :=
  let e : ℤ := #(G.members ρ) - G.threshold ρ; let pairs := among p.disputes out
  (List.range ((apart pairs).length + 1)).reverse.findSome? fun j =>
    let whole := (apart pairs).take j; let ends := whole.foldr (· ∪ ·) ∅; let rest := among pairs ends
    (z.cover rest (e - #out - 2 * j)).map fun U => (whole ++ z.pairs U rest, (G.members ρ \ (out ∪ U ∪ ends)).sort (· ≤ ·))
def pickTail (ρ : ℕ) (z : Search G) (p : Selector G) : Selector G × Option (List (Party G)) :=
  let e : ℤ := #(G.members ρ) - G.threshold ρ
  let out := leave p z e p.queue.reverse (p.blamed ++ p.suspects).toFinset
  ((pickY ρ z p out).filter fun _ => ¬ p.stuck).elim (p, none) fun y =>
    ({ p with matched := y.1, allowed := y.2 }, some (if p.wide then y.2 else y.2.take (G.threshold ρ)))
theorem pick_eq_bound (ρ : ℕ) (z : Search G) (p : Selector G) : p.pick ρ z = pickTail ρ z (pickHead ρ p) := rfl

theorem pickHead_keeps (ρ : ℕ) (p : Selector G) : (pickHead ρ p).blamed = p.blamed ∧ (pickHead ρ p).disputes = p.disputes ∧
    (pickHead ρ p).matched = p.matched ∧ (pickHead ρ p).queue = p.queue := by
  unfold pickHead; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem leave_mono (p : Selector G) (z : Search G) (e : ℤ) : ∀ (l : List (Party G)) (out : Finset (Party G)),
    out ⊆ leave p z e l out := by
  intro l
  induction l with
  | nil => intro out; simp [leave]
  | cons i l ih =>
    intro out
    simp only [leave]
    split_ifs
    · exact (Finset.subset_insert i out).trans (ih _)
    · exact subset_rfl

theorem subset_foldr_union {l : List (Finset (Party G))} {a : Finset (Party G)} (ha : a ∈ l) : a ⊆ l.foldr (· ∪ ·) ∅ := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Finset.subset_union_left
    · exact (ih ha).trans Finset.subset_union_right

theorem pickY_some {ρ : ℕ} {z : Search G} {p : Selector G} {out : Finset (Party G)} {m : List (Finset (Party G))}
    {S : List (Party G)} (h : pickY ρ z p out = some (m, S)) : ∃ j U, let pairs := among p.disputes out
      let whole := (apart pairs).take j; let ends := whole.foldr (· ∪ ·) ∅; let rest := among pairs ends
      z.cover rest (#(G.members ρ) - G.threshold ρ - #out - 2 * j) = some U ∧ m = whole ++ z.pairs U rest ∧
        S = (G.members ρ \ (out ∪ U ∪ ends)).sort (· ≤ ·) := by
  unfold pickY at h
  obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨U, hU, hUe⟩ := Option.map_eq_some_iff.mp hj
  exact ⟨j, U, hU, (Prod.mk.inj hUe).1.symm, (Prod.mk.inj hUe).2.symm⟩
theorem picked_sublist {ρ : ℕ} {p : Selector G} {S T : List (Party G)} (h : Picked ρ p S) (hs : T.Sublist S) :
    Picked ρ p T :=
  ⟨h.1.sublist hs, fun i hi => h.2.1 i (hs.subset hi), fun e he hse =>
    h.2.2 e he (hse.trans fun _i hi => List.mem_toFinset.2 (hs.subset (List.mem_toFinset.1 hi)))⟩
theorem pickTail_inv {ρ : ℕ} {L : Finset (Party G)} {z : Search G} {q : Selector G} (h : q.Inv ρ L) :
    (pickTail ρ z q).1.Inv ρ L ∧
      (∀ S ∈ (pickTail ρ z q).2, Picked ρ (pickTail ρ z q).1 (pickTail ρ z q).1.allowed ∧ S <+: (pickTail ρ z q).1.allowed) ∧
      (pickTail ρ z q).1.blamed = q.blamed ∧ (pickTail ρ z q).1.disputes = q.disputes := by
  unfold pickTail
  dsimp only
  set out := leave q z (#(G.members ρ) - G.threshold ρ) q.queue.reverse (q.blamed ++ q.suspects).toFinset with hout
  rcases hy : pickY ρ z q out with _ | ⟨m, S'⟩
  · simp [h]
  by_cases hs : q.stuck = true
  · simp [Option.filter, hs, h]
  obtain ⟨j, U, hU, rfl, rfl⟩ := pickY_some hy
  simp only [Option.filter, hs, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, Option.elim,
    Option.mem_def, Option.some.injEq, forall_eq']
  set pairs := among q.disputes out
  set whole := (apart pairs).take j
  set ends := whole.foldr (· ∪ ·) ∅
  set rest := among pairs ends
  have hrest : ∀ e ∈ rest, e ∈ q.disputes ∧ Disjoint e out ∧ Disjoint e ends := fun e he => by
    obtain ⟨he1, he2⟩ := mem_among.mp he
    obtain ⟨he3, he4⟩ := mem_among.mp he1
    exact ⟨he3, he4, he2⟩
  have hleast := (z.least rest _).1 U hU
  have hholds := z.holds rest U (fun e he => (h.pairs e (hrest e he).1).1) hleast.1
  have hwhole : ∀ e ∈ whole, e ∈ q.disputes := fun e he =>
    (mem_among.mp ((apart_sublist pairs).subset ((List.take_sublist j _).subset he))).1
  have hnamed : q.blamed.toFinset ⊆ out := fun i hi =>
    leave_mono q z _ _ _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hi)))
  refine ⟨⟨h.named, h.nodup, h.pairs, h.pairsNodup, fun e he => ?_, ?_⟩, ?_, trivial, trivial⟩
  · rcases List.mem_append.mp he with he | he
    · exact hwhole e he
    · exact (hrest e (hholds.1 he)).1
  · rw [List.pairwise_append]
    refine ⟨(apart_pairwise pairs).sublist (List.take_sublist j _), hholds.2.1, fun a ha b hb => ?_⟩
    exact Finset.disjoint_of_subset_left (subset_foldr_union ha) (hrest b (hholds.1 hb)).2.2.symm
  · have hsorted : ∀ i ∈ (G.members ρ \ (out ∪ U ∪ ends)).sort (· ≤ ·), i ∈ G.members ρ ∧ i ∉ out ∧ i ∉ U ∧ i ∉ ends := fun i hi => by
      simp only [Finset.mem_sort, Finset.mem_sdiff, Finset.mem_union, not_or] at hi
      exact ⟨hi.1, hi.2.1.1, hi.2.1.2, hi.2.2⟩
    have hpre : (if q.wide = true then (G.members ρ \ (out ∪ U ∪ ends)).sort (· ≤ ·)
        else ((G.members ρ \ (out ∪ U ∪ ends)).sort (· ≤ ·)).take (G.threshold ρ)) <+: (G.members ρ \ (out ∪ U ∪ ends)).sort (· ≤ ·) := by
      split_ifs
      · exact List.prefix_refl _
      · exact List.take_prefix _ _
    refine ⟨⟨Finset.sort_nodup _ _, fun i hi => ?_, fun e he hse => ?_⟩, hpre⟩
    · have := hsorted i hi
      exact ⟨this.1, fun hn => this.2.1 (hnamed (List.mem_toFinset.mpr hn))⟩
    · have hin : ∀ i ∈ e, i ∈ G.members ρ ∧ i ∉ out ∧ i ∉ U ∧ i ∉ ends := fun i hi =>
        hsorted i (List.mem_toFinset.mp (hse hi))
      have heout : Disjoint e out := Finset.disjoint_left.mpr fun i hi => (hin i hi).2.1
      have heends : Disjoint e ends := Finset.disjoint_left.mpr fun i hi => (hin i hi).2.2.2
      have herest : e ∈ rest := mem_among.mpr ⟨mem_among.mpr ⟨he, heout⟩, heends⟩
      obtain ⟨i, hi⟩ := hleast.1.1 e (List.mem_toFinset.mpr herest)
      exact (hin i (Finset.mem_inter.mp hi).1).2.2.1 (Finset.mem_inter.mp hi).2

theorem pickInv : PickInv := by
  intro G ρ L p z h
  rw [pick_eq_bound]
  obtain ⟨h1, h2, h3, -⟩ := pickHead_keeps ρ p
  have hq : (pickHead ρ p).Inv ρ L := ⟨h1 ▸ h.named, h1 ▸ h.nodup, h2 ▸ h.pairs, h2 ▸ h.pairsNodup,
    h3 ▸ h2 ▸ h.matched, h3 ▸ h.apart⟩
  obtain ⟨a, b, c, d⟩ := pickTail_inv (z := z) hq
  exact ⟨a, fun S hS => picked_sublist (b S hS).1 (b S hS).2.sublist, c.trans h1, d.trans h2⟩

theorem pick_allowed {ρ : ℕ} {L : Finset (Party G)} {z : Search G} {p : Selector G} (h : p.Inv ρ L) {S : List (Party G)}
    (hS : (p.pick ρ z).2 = some S) : Picked ρ (p.pick ρ z).1 (p.pick ρ z).1.allowed ∧ S <+: (p.pick ρ z).1.allowed := by
  rw [pick_eq_bound] at hS ⊢
  obtain ⟨h1, h2, h3, -⟩ := pickHead_keeps ρ p
  have hq : (pickHead ρ p).Inv ρ L := ⟨h1 ▸ h.named, h1 ▸ h.nodup, h2 ▸ h.pairs, h2 ▸ h.pairsNodup,
    h3 ▸ h2 ▸ h.matched, h3 ▸ h.apart⟩
  exact (pickTail_inv (z := z) hq).2.1 S hS

theorem drawn_of {ρ : ℕ} {z : Search G} {p : Selector G} {W S : List (Party G)} {y : Finding G}
    (hW : (p.pick ρ z).2 = some W) (hWS : W <+: S) (hSA : S <+: (p.pick ρ z).1.allowed) (hm : y.misfit.isSome → S = W) :
    FailSeats ρ z p S y :=
  ⟨⟨W, hW, hWS⟩, hSA, fun h => by rw [hm h]; exact hW⟩
theorem FailSeats.picked {ρ : ℕ} {L : Finset (Party G)} {z : Search G} {p : Selector G} {S : List (Party G)} {y : Finding G}
    (h : p.Inv ρ L) (hD : FailSeats ρ z p S y) : Picked ρ (p.pick ρ z).1 S := by
  obtain ⟨⟨W, hW, -⟩, hA, -⟩ := hD
  exact picked_sublist (pick_allowed h hW).1 hA.sublist
theorem drawn_on {ρ : ℕ} {z : Search G} {p : Selector G} {W S : List (Party G)} (hW : (p.pick ρ z).2 = some W) (hWS : W <+: S)
    (hSA : S <+: (p.pick ρ z).1.allowed) : FailOn ρ z p W S :=
  ⟨hW, hWS, hSA⟩
theorem FailOn.picked {ρ : ℕ} {L : Finset (Party G)} {z : Search G} {p : Selector G} {W S : List (Party G)} (h : p.Inv ρ L)
    (hD : FailOn ρ z p W S) : Picked ρ (p.pick ρ z).1 S :=
  picked_sublist (pick_allowed h hD.1).1 hD.2.2.sublist
theorem Finding.FairOn.on {ρ : ℕ} {L K : Finset (Party G)} {W S : List (Party G)} {y : Finding G} (h : y.FairOn ρ L K W S) :
    y.TrueOn ρ L K W S ∧ y.Nonempty := by
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, -, -, h4⟩, h5⟩ := h
  exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
end MoulinMajority
