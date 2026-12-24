import MoulinHelped.Adaptive.Proof.PlainBase
import MoulinHelped.Adaptive.Static.Proof.AlgShift
import MoulinHelped.Adaptive.Static.Proof.Redraw.Agree
/-! # The move of the deals, seen with D corrupt -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {D : Finset (Party G)} {j : Party G}

/-- What party i holds, seen with D corrupt. -/
abbrev view (D : Finset (Party G)) (S : SessionView G) (T : Table G) (i : Party G) : PartyState G := letI := Bad.of D; S.holds T i
/-- The session in which the streams with j are named as T gives them. -/
def naming (D : Finset (Party G)) (j : Party G) (S : SessionView G) (T : Table G) : SessionView G := ⟨S.t, S.P, fun i =>
  ({ (S.own i).1 with named := fun k => if k = j then some ((view D S T i).streams j) else (S.own i).1.named k }, (S.own i).2)⟩
theorem view_naming (S : SessionView G) (T Δ : Table G) {i : Party G} (h : Δ i j = 0 ∧ Δ j i = 0) :
    view (insert j D) (naming D j S T) (T + Δ) i = view D S (T + Δ) i := by
  simp only [view, SessionView.holds, naming, corrupt_of, PartyState.mk.injEq, and_true]
  funext k
  by_cases e : k = j
  · subst e; simp [h.1, h.2]
  · simp [e]
theorem view_same (S : SessionView G) (T Δ : Table G) {i : Party G} (h : ∀ k, Δ i k = 0 ∧ Δ k i = 0) :
    view D S (T + Δ) i = view D S T i := by
  simp only [view, SessionView.holds, Pi.add_apply, (h _).1, (h _).2, add_zero]
theorem keyed_naming {S : SessionView G} {s s' : Finset (Party G)} (h : letI := Bad.of D; S.Keyed s s') (T : Table G) :
    letI := Bad.of (insert j D); (naming D j S T).Keyed s s' := by
  intro a ha b hb hab
  rw [corrupt_of] at ha hb
  simp only [mem_sdiff, mem_insert, not_or] at ha hb
  have := h a (by rw [corrupt_of]; exact mem_sdiff.2 ⟨ha.1, ha.2.2⟩) b (by rw [corrupt_of]; exact mem_sdiff.2 ⟨hb.1, hb.2.2⟩) hab
  simpa [naming, ha.2.1, hb.2.1] using this

variable {X : Scene G} (h : Due D j X) (hk : X.d.task.slots = 0)
include h hk in
theorem Due.plain : letI := Bad.of D; X.Ended := h.ended.resolve_right fun p => letI := Bad.of D; p.ok.packed hk
include h hk in
theorem Due.task : X.d.task.Ok := letI := Bad.of D; (h.plain hk).ok
include h hk in
theorem Due.fits : X.P.Fits X.d.task := letI := Bad.of D; (h.plain hk).fits
include h in
theorem Due.member : j ∈ G.members X.d.task.committee := by simp [Setup.members, h.fit.2.2.2]
include h hk in
theorem carriers_plain : carriers D j X.d ⊆ X.d.task.dealers.toFinset \ insert j D ∧ #(carriers D j X.d) = X.d.task.width := by
  simp only [carriers, if_pos hk]
  refine ⟨fun a ha => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 ha)), ?_⟩
  let := Bad.of (insert j D)
  have := dealers_honest h.okE (h.task hk)
  rw [corrupt_of] at this
  rw [List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, length_sort]
  omega
/-- The move of deal b by the polynomial that is 0 on E. -/
abbrev moveAt (D : Finset (Party G)) (j : Party G) (X : Scene G) (E : Finset (Party G)) (b : Bool) (δ : Vals) : Table G :=
  let := Bad.of E; shiftL X.d.task b (carriers D j X.d) δ
include h hk in
theorem moveAt_off {E : Finset (Party G)} (hE : @Setup.Ok (Bad.of E) G) (hD : D ⊆ E) (b : Bool) (δ : Vals) {a c : Party G}
    (hc : ¬ (a ∈ X.d.task.parties \ D ∧ c ∈ X.d.task.parties \ D)) : moveAt D j X E b δ a c = 0 := by
  let := Bad.of E
  have ok := h.task hk
  by_cases ha : a ∈ carriers D j X.d
  swap
  · exact shift_of_not δ ha c
  have ha' := mem_sdiff.1 ((carriers_plain h hk).1 ha)
  by_cases hh : c ∈ X.d.task.dealtTo b
  · refine shift_of_mv (mv_corrupt hE ok _ δ hh ?_ a)
    rw [corrupt_of]
    refine hD (by_contra fun n => hc ⟨mem_sdiff.2 ⟨dealers_subset _ ha'.1, fun m => ha'.2 (mem_insert_of_mem m)⟩,
      mem_sdiff.2 ⟨seats_subset_old h.plan.2 b (List.mem_toFinset.2 hh), n⟩⟩)
  · funext u
    have h1 : c ∉ X.d.task.seeded b a := fun m =>
      hh (List.mem_toFinset.1 (seeded_subset hE ok b (List.mem_toFinset.1 ha'.1) (List.mem_toFinset.2 m)))
    have h2 : ¬ X.d.task.Unseeded b a c := fun m => hh m.2.1
    simp [moveAt, shiftL_apply, shiftArc, h1, h2]
include h hk in
theorem shift_plain (δ : Bool → Vals) : shift D j X.d δ = moveAt D j X D false (δ false) + moveAt D j X D true (δ true) -
    (moveAt D j X (insert j D) false (δ false) + moveAt D j X (insert j D) true (δ true)) := by
  funext a c
  simp only [shift, within, shiftAt, if_pos hk]
  split_ifs with e
  · rfl
  · simp only [Pi.sub_apply, Pi.add_apply, moveAt_off h hk h.okD subset_rfl _ _ e, moveAt_off h hk h.okE (subset_insert _ _) _ _ e]
    simp
include h hk in
theorem shift_at (T : Table G) (δ : Bool → Vals) (b : Bool) {u : Use} (hu : u = .point b ∨ u = .deal b) :
    SameAt u (T + moveAt D j X D b (δ b) + moveAt D j X (insert j D) b (-δ b)) (T + shift D j X.d δ) := fun a c => by
  have e (E) : moveAt D j X E (!b) (δ !b) a c u = 0 := letI := Bad.of E
    shift_other _ _ _ _ _ (by rcases hu with rfl | rfl <;> simp) (by rcases hu with rfl | rfl <;> simp)
  have n : moveAt D j X (insert j D) b (-δ b) = -moveAt D j X (insert j D) b (δ b) := letI := Bad.of D; lin_neg _ _
  cases b <;> simp only [Bool.not_false, Bool.not_true] at e <;>
    simp only [shift_plain h hk, n, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, e] <;> abel
include h hk in
theorem moveAt_fallen (b : Bool) (δ : Vals) (k : Party G) :
    moveAt D j X (insert j D) b δ j k = 0 ∧ moveAt D j X (insert j D) b δ k j = 0 := by
  let := Bad.of (insert j D)
  refine ⟨shift_of_not δ (fun m => (mem_sdiff.1 ((carriers_plain h hk).1 m)).2 (mem_insert_self _ _)) k, shift_of_mv (funext fun g => ?_)⟩
  rw [mv, land_home (h.task hk) h.plan.2, Z_corrupt h.okE (mem_inter.2 ⟨h.member, by rw [corrupt_of]; exact mem_insert_self _ _⟩), mul_zero]
  rfl
include h in
theorem zeroOn_fallen : zeroOn (insert j D) X.d.task.committee j = 0 := letI := Bad.of (insert j D)
  Z_corrupt h.okE (mem_inter.2 ⟨h.member, by rw [corrupt_of]; exact mem_insert_self _ _⟩)
include h hk in
theorem move_new (U : Table G) (b : Bool) (δ : Vals) {i : Party G} (hi : i ∉ D) : let U' := U + moveAt D j X (insert j D) b δ
    X.P.entry X.d.task i (view D X.crew U' i) b = X.P.entry X.d.task i (view D X.crew U i) b ∧ (i ∈ X.d.task.dealtTo b →
      X.P.points X.d.task i (view D X.crew U' i) b = X.P.points X.d.task i (view D X.crew U i) b +
        zeroOn (insert j D) X.d.task.committee i • cut (X.P.count X.d.task b) δ) := by
  intro U'
  by_cases e : i = j
  · subst e
    rw [view_same _ _ _ (moveAt_fallen h hk b δ), zeroOn_fallen h]; simp
  have E := h.plain hk
  have kS : letI := Bad.of D; X.crew.Keyed X.d.task.dealers.toFinset (X.d.task.dealtTo b).toFinset :=
    letI := Bad.of D; E.keyed.mono (dealers_subset _) (seats_subset_old h.plan.2 b)
  have a : view D X.crew U i = view (insert j D) (naming D j X.crew U) U i := by
    simpa using (view_naming (D := D) (j := j) X.crew U 0 (i := i) ⟨rfl, rfl⟩).symm
  rw [a, ← view_naming (j := j) _ _ _ ⟨(moveAt_fallen h hk b δ i).2, (moveAt_fallen h hk b δ i).1⟩]
  let := Bad.of (insert j D)
  have hi' : i ∉ G.corrupt := by rw [corrupt_of]; simp [e, hi]
  refine ⟨entry_shift h.okE (h.task hk) (.inr h.plan.2) _ _ (keyed_naming kS U) U δ hi', fun hb => ?_⟩
  have := points_shift h.okE (h.task hk) (.inr h.plan.2) (by rw [corrupt_of]; exact (carriers_plain h hk).1) (carriers_plain h hk).2 (h.fits hk) (keyed_naming kS U) U δ hi' hb
  rwa [land_home (h.task hk) h.plan.2] at this
include h hk in
/-- The move keeps the deals' messages, and moves each point by the old polynomial less the new one. -/
theorem shift_moves (T : Table G) (δ : Bool → Vals) (b : Bool) {i : Party G} (hi : i ∉ D) : let T' := T + shift D j X.d δ
    X.P.entry X.d.task i (view D X.crew T' i) b = X.P.entry X.d.task i (view D X.crew T i) b ∧ (i ∈ X.d.task.dealtTo b →
      X.P.points X.d.task i (view D X.crew T' i) b = X.P.points X.d.task i (view D X.crew T i) b +
        (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) • cut (X.P.count X.d.task b) (δ b)) := by
  intro T'
  let := Bad.of D
  have E := h.plain hk
  have kS := E.keyed.mono (dealers_subset _) (seats_subset_old h.plan.2 b)
  have hi' : i ∉ G.corrupt := by rwa [corrupt_of]
  have s1 := shift_at h hk T δ b (.inl rfl); have s2 := shift_at h hk T δ b (.inr rfl)
  have n := move_new h hk (T + moveAt D j X D b (δ b)) b (-δ b) hi
  refine ⟨((s1.entry s2 _ _ _ _).trans n.1).trans (entry_shift h.okD E.ok (.inr h.plan.2) _ _ kS T _ hi'), fun hb => ?_⟩
  have := points_shift h.okD E.ok (.inr h.plan.2) ((carriers_plain h hk).1.trans (by
    rw [corrupt_of]; exact sdiff_subset_sdiff subset_rfl (subset_insert _ _))) (carriers_plain h hk).2 E.fits kS T (δ b) hi' hb
  rw [land_home E.ok h.plan.2] at this
  rw [s1.points s2, n.2 hb, this, ← cutL_apply _ (-δ b), map_neg, cutL_apply, sub_smul, smul_neg]
  simp only [zeroOn]; abel
end MoulinHelped.Adaptive.Patch
