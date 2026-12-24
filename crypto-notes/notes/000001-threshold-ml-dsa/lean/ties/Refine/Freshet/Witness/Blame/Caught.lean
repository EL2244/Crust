import Refine.Freshet.Statement.Prepare.Caught
import Refine.Freshet.Witness.Blame.Clears
/-! # What passed tests give -/
noncomputable section
namespace Refine.Freshet.Prepare.Caught
open Common Rust Spec Classical Honest Blame Polynomial
open Refine.RangeKeys (range_map_get cut_get cut_length lagrange_length append_get!)
open Refine.RangeKeys.Bridge (points_get)
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Honest (length_flatMap map_at)
open Refine.RangeKeys.Spec (Vals cut lagrange points inner)
open Refine.Nilas (byteList)
open Check (set_get)
open Judges (turn settle_eq)
open Sharing
variable {O : Oracles} {g : Group}

/-! ## Round 4 -/

theorem agree (hs : g.s.Ok) : Agree O g := by
  intro sh sid i header H pc seed z h v
  by_cases ne : H = []
  · subst ne
    exact ⟨nofun, fun _ _ => ⟨0, by simp, nofun, nofun⟩, fun _ _ => ⟨0, by simp, nofun, nofun⟩⟩
  obtain ⟨l₀, h₀⟩ := List.exists_mem_of_ne_nil H ne
  obtain ⟨t, -, ht, -⟩ := received (h l₀ h₀)
  have key : ∀ l ∈ H, ((z l).low.length = sh.low g ∧ (z l).high.length = sh.high g) ∧ scores O g sh sid i header (v l) =
      claimed (t.take (16 * (g.s.f + 1))) (g.lowBase i) 16 l ++ claimed (t.drop (16 * (g.s.f + 1))) (g.highBase i) 10 l := fun l hl => by
    obtain ⟨t', all, ht', -, len, e, test, -⟩ := received (h l hl)
    obtain rfl : t' = t := Except.ok.inj (ht'.symm.trans ht)
    simp only [v, e, List.take_append_drop, List.length_take, List.length_drop, len]
    exact ⟨⟨by omega, by omega⟩, test⟩
  have len (a base : Vals) (n l : ℕ) : (claimed a base n l).length = n := by simp [claimed, Refine.RangeKeys.Spec.blend]
  refine ⟨fun l hl => (key l hl).1, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨L, a, -, b⟩ := blend_poly (lowBase_facts hs i).1 (lowBase_facts hs i).2
      ((List.range (g.lowBase i).length).map fun j => cut (t.take (16 * (g.s.f + 1))) (16 * j) 16) r
    refine ⟨L, a, nofun, fun l hl => ?_⟩
    dsimp only
    rw [(key l hl).2, append_get!, if_pos (by rwa [len])]
    exact (b l 0 r 16 hr (Nat.zero_add _)).symm
  · obtain ⟨L, a, -, b⟩ := blend_poly (highBase_facts hs i).1 (highBase_facts hs i).2
      ((List.range (g.highBase i).length).map fun j => cut (t.drop (16 * (g.s.f + 1))) (10 * j) 10) r
    refine ⟨L, a, nofun, fun l hl => ?_⟩
    dsimp only
    rw [(key l hl).2, append_get!, if_neg (by rw [len]; omega), len, Nat.add_sub_cancel_left]
    exact (b l 0 r 10 hr (Nat.zero_add _)).symm

theorem kept {x : Dealt} (ok : x.Ok g) (i : ℕ) (front pc : Bytes) : Kept O g x i front pc (x.take O g i front pc) := by
  intro n x' e
  obtain ⟨_, -, e⟩ := Laying.bind_ok e
  split at e
  · cases e
  have hi := mem_parties.1 (not_not.1 ‹¬ i ∉ g.s.parties›)
  split at e
  · exact absurd (Fin.ext (congrArg Prod.fst (Except.ok.inj e))) n
  split at e
  · rename_i z hz
    cases e
    exact ⟨z, hz, (set_get _ _ _ (by rw [ok.2.1.1]; omega)).trans (if_pos rfl), (set_get _ _ _ (by rw [ok.2.1.2.1]; omega)).trans (if_pos rfl)⟩
  · cases e

/-! ## Examine -/

/-- The values that meet the test lie on one polynomial of degree e through the values at the slots. -/
theorem meets_curve (hs : g.s.Ok) {x : List ℕ} (hx : g.s.Rising x) (y : Vals) (z : ℕ → Fq) : ∃ Q : Fq[X], Q.natDegree ≤ g.s.degree ∧
    (∀ u < g.s.slots, Q.eval (slot u) = z u) ∧
      ∀ m < x.length, Meets g x y ((List.range g.s.slots).map z) m → Q.eval ((x[m]! : ℕ) : Fq) = y[m]! := by
  obtain ⟨f1, -, -, -, -, s1, -, -, dg, -⟩ := hs.sizes
  have n1 := (List.nodup_append.1 (slots_nodup hs List.nodup_nil nofun)).1
  obtain ⟨L, l1, l2, l3⟩ := Refine.RangeKeys.interpolant (slotPoints g.s) ((List.range g.s.slots).map z) n1
    (g.s.slots - 1) (by rw [slotPoints_length]; omega)
  have atL : ∀ u < g.s.slots, L.eval (slot u) = z u := fun u hu => by
    have := l2 u (by omega)
    rwa [show (slotPoints g.s)[u]! = slot u from range_map_get _ hu, range_map_get _ hu] at this
  unfold Meets
  dsimp only
  generalize hr : ((List.range x.length).map fun j => (y[j]! - inner ((List.range g.s.slots).map z) (lagrange (slotPoints g.s) (points x)[j]!)) *
    (∏ u ∈ Finset.range g.s.slots, ((points x)[j]! - slot u))⁻¹) = rest
  rcases hp : nearest x rest (g.s.f - 1) with _ | p
  · exact ⟨L, by omega, atL, fun m _ ⟨_, c, _⟩ => by cases c⟩
  have deg : p.natDegree ≤ g.s.f - 1 := by
    unfold nearest at hp
    dsimp only at hp
    split at hp <;> cases hp
    exact ‹_ ∧ _›.2
  refine ⟨L + (∏ u ∈ Finset.range g.s.slots, (X - C (slot u))) * p, (natDegree_add_le ..).trans (max_le (by omega) (natDegree_mul_le.trans ?_)),
    fun u hu => ?_, fun m hm ⟨p', c, e⟩ => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  · rw [eval_add, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_range.2 hu) (by simp), zero_mul, add_zero, atL u hu]
  · obtain rfl : p = p' := Option.some.inj c
    have hm' := hx.2 _ (Laying.pick_mem hm)
    have ne := ((quotient hs (Q := 0) (by simp)).choose_spec.2 x[m]! ⟨hm'.1, hm'.2.trans hs.2⟩).1
    rw [← hr, range_map_get _ hm, points_get,
      inner_comm (by rw [lagrange_length, slotPoints_length, List.length_map, List.length_range]), l3] at e
    rw [eval_add, eval_mul, eval_prod, e]
    simp only [eval_sub, eval_X, eval_C]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ ne]
    ring

theorem fitted (hs : g.s.Ok) {j : Judging} (ok : j.Ok g) (k : ℕ) : Fitted O g j k (j.examine O g k) := by
  refine ⟨fun m hm c bad => ?_, fun r hr => ?_, ?_⟩
  · have caught : (j.examine O g k).caught = true := decide_eq_true fun good => bad ((good m (List.mem_range.2 hm)).2 c).2
    refine ⟨caught, decide_eq_false fun p => of_decide_eq_true caught p.1, fun es he => mem_notes.2 (.inr ?_)⟩
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨he, caught⟩, rfl⟩
  · obtain ⟨Q, a, b, c⟩ := meets_curve hs ok.2.2.1 (j.sums.map (·[2 * k + r]!)) fun u =>
      (spotSums O g j.counted.dealt.shape j.counted.deal j.counted.dealers[k]! (atSlot O g j k u))[r]!
    refine ⟨Q, a, b, fun l hl => ?_⟩
    obtain ⟨m, n⟩ := List.mem_filter.1 hl
    have lt := List.idxOf_lt_length_of_mem m
    have := c _ lt (by_contra fun h => of_decide_eq_true n (List.mem_map.2
      ⟨_, List.mem_filter.2 ⟨List.mem_range.2 lt, decide_eq_true fun all => h (all r hr)⟩, at_idxOf m⟩))
    rwa [at_idxOf m, map_at _ (ok.2.2.2.1 ▸ lt)] at this
  · have := hs.sizes.1
    have many (a b : ℕ) : 2 * g.s.f ≤ a - b ↔ b + 2 * g.s.f ≤ a := by omega
    exact ⟨fun p => have p := of_decide_eq_true p; ⟨decide_eq_false (not_not.2 p.1), (many ..).1 p.2⟩,
      fun p => decide_eq_true ⟨not_not.1 (of_decide_eq_false p.1), (many ..).2 p.2⟩⟩

/-! ## The hearing -/

/-- The state and results r differ from j and es in more names and in failed dealers alone. -/
def Near (j : Judging) (es : List Examined) (r : Judging × List Examined) : Prop :=
  (∃ N, r.1 = { j with counted := j.counted.noted N }) ∧ r.2.length = es.length ∧
    ∀ k : ℕ, r.2[k]! = es[k]! ∨ r.2[k]! = { es[k]! with passes := false }
variable {j : Judging} {es : List Examined} {r r' : Judging × List Examined}
theorem Near.refl : Near j es (j, es) := ⟨⟨[], rfl⟩, rfl, fun _ => .inl rfl⟩
theorem Near.trans (a : Near j es r) (b : Near r.1 r.2 r') : Near j es r' := by
  obtain ⟨⟨N, e⟩, l, h⟩ := a
  obtain ⟨⟨N', e'⟩, l', h'⟩ := b
  refine ⟨⟨N ++ N', by rw [e', e]; simp only [Counted.noted, List.foldl_append]⟩, l'.trans l, fun k => ?_⟩
  rcases h' k with c | c <;> rcases h k with d | d <;> rw [c, d] <;> simp
theorem settle_near (j : Judging) (es : List Examined) (l : ℕ) (D : List ℕ) (w : Bytes) : Near j es (j.settle O g es l D w) := by
  rw [settle_eq]
  split
  · exact .refl
  refine ⟨⟨_, rfl⟩, ?_⟩
  suffices ∀ T : List ℕ, ∀ F : Bool × List ℕ × List Examined, Near j es (j, F.2.2) → Near j es (j, (T.foldl (turn O g j l D w) F).2.2) from
    (this _ _ .refl).2
  intro T
  induction T with
  | nil => exact fun _ h => h
  | cons a T ih =>
    refine fun F h => ih _ (h.trans ?_)
    unfold turn
    dsimp only
    split_ifs
    · refine ⟨⟨[], rfl⟩, List.length_set, fun k => ?_⟩
      by_cases c : a < F.2.2.length
      · rw [set_get _ _ _ c]
        split
        · subst k; exact .inr rfl
        · exact .inl rfl
      · rw [List.set_eq_of_length_le (by omega)]; exact .inl rfl
    all_goals exact .refl
theorem fold_near (L : List (ℕ × List ℕ × Bytes)) (r : Judging × List Examined) :
    Near r.1 r.2 (L.foldl (fun r a => r.1.settle O g r.2 a.1 a.2.1 a.2.2) r) := by
  induction L generalizing r with
  | nil => exact .refl
  | cons a L ih => exact (settle_near ..).trans (ih _)
theorem notes_nodup {S N : List ℕ} (h : N.Nodup) : (S.foldl note N).Nodup := by
  induction S generalizing N with
  | nil => exact h
  | cons a S ih =>
    refine ih ?_
    unfold note
    split
    · exact h
    · exact List.nodup_append.2 ⟨h, List.nodup_singleton _, fun b hb c hc e => ‹a ∉ N› (List.mem_singleton.1 hc ▸ e ▸ hb)⟩
theorem Near.ok (h : Near j es r) (ok : j.Ok g) : r.1.Ok g := by
  obtain ⟨N, e⟩ := h.1
  obtain ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, b⟩, c⟩ := ok
  exact e ▸ ⟨⟨⟨a1, a2, a3, a4, a5, a6, notes_nodup a7, a8⟩, b⟩, c⟩
theorem Near.opens (h : Near j es r) {c req replies} (o : Blame.Opens O g c req replies j) : Blame.Opens O g c req replies r.1 := by
  obtain ⟨N, e⟩ := h.1
  obtain ⟨salt, k, seed, j₀, more, a, b, d, rfl⟩ := o
  exact ⟨salt, k, seed, j₀, more ++ N, a, b, d, by rw [e]; simp only [Counted.noted, List.foldl_append]⟩
theorem Near.dealers (h : Near j es r) : r.1.counted.dealers = j.counted.dealers ∧ r.2.map (·.dealer) = es.map (·.dealer) := by
  obtain ⟨⟨N, e⟩, l, a⟩ := h
  refine ⟨by rw [e]; rfl, Refine.RangeKeys.list_ext! (by simp [l]) fun k hk => ?_⟩
  rw [List.length_map] at hk
  rw [map_at _ hk, map_at _ (l ▸ hk)]
  rcases a k with c | c <;> rw [c]
theorem results_at {k : ℕ} (hk : k < j.counted.dealers.length) : (results O g j)[k]! = j.examine O g k := range_map_get _ hk
theorem results_dealers : (results O g j).map (·.dealer) = j.counted.dealers :=
  Refine.RangeKeys.list_ext! (by simp [results]) fun k hk => by
    have hk : k < j.counted.dealers.length := by simpa [results] using hk
    rw [map_at _ (by simpa [results] using hk), results_at hk]; rfl

/-- The showing of an honest misfit fails the dealer, whenever it is heard. -/
theorem shown_fails (hs : g.s.Ok) (hL : Lengths O.toRange) (ok : j.Ok g) {c req replies y out x s D w k} (o : Blame.Opens O g c req replies j)
    (f : Facing O g y out c x) (e : Sends O g x req replies s) (hk : k < j.counted.dealers.length) (mis : me y ∈ (j.examine O g k).misfits)
    (sub : D.Sublist j.counted.dealers) (hD : j.counted.dealers[k]! ∈ D) (sh : s.show O g (byteList D) = .ok w) {L : List (ℕ × List ℕ × Bytes)}
    (hl : (me y, D, w) ∈ L) (n : Near j (results O g j) r) :
    (L.foldl (fun r a => r.1.settle O g r.2 a.1 a.2.1 a.2.2) r).2[k]!.passes = false := by
  induction L generalizing r with
  | nil => cases hl
  | cons a L ih =>
    rcases List.mem_cons.1 hl with rfl | hl
    swap
    · exact ih hl (n.trans (settle_near ..))
    obtain ⟨w', a, -, b⟩ := (settled hs hL (n.ok ok) (n.dealers.2.trans (results_dealers.trans n.dealers.1.symm)) (me y) D w).stands
      y out c x req replies s f (n.opens o) e rfl (n.dealers.1 ▸ sub)
    have lt : k < r.2.length := by rw [n.2.1]; simpa [results] using hk
    have hit : r.2[k]!.dealer ∈ D ∧ me y ∈ r.2[k]!.misfits := by
      rcases n.2.2 k with c | c <;> rw [c, results_at hk] <;> exact ⟨hD, mis⟩
    have first : (r.1.settle O g r.2 (me y) D w).2[k]!.passes = false := by
      rw [(b (Except.ok.inj (sh.symm.trans a))).1, map_at _ lt, if_pos hit]
    rw [List.foldl_cons]
    rcases (fold_near (O := O) (g := g) L (r.1.settle O g r.2 (me y) D w)).2.2 k with c | c <;> rw [c]
    exact first

theorem sifted (hs : g.s.Ok) (hL : Lengths O.toRange) (ok : j.Ok g) (L : List (ℕ × List ℕ × Bytes)) :
    Sifted O g j L (hearing O g j L).2 := by
  intro c req replies H s o rep k hk shown pass n
  have rd := read_of o
  obtain ⟨N, dealt⟩ := rd.dealt
  have hi : j.counted.dealers[k]! ∈ j.counted.dealers := Laying.pick_mem hk
  have tok : j.counted.sorted[j.counted.dealers[k]! - 1]!.Ok g c.shape := by
    have := ok.1.2.2.2.2.2 _ hi
    rwa [dealt] at this
  have sent : ∀ l ∈ H, Sent O g c j l (s l) ∧ l ∉ (j.examine O g k).misfits := fun l hl => by
    obtain ⟨y, out, x, f, rfl, e⟩ := rep l hl
    refine ⟨sent_of hs (inv hs hL f) rd e, fun mis => ?_⟩
    obtain ⟨D, w, a, b, d, sh⟩ := shown _ hl mis
    exact Bool.false_ne_true ((shown_fails hs hL ok o f e hk mis b d sh a .refl).symm.trans pass)
  refine ⟨fun r hr => ?_, fun u => ?_, fun l hl => ?_⟩
  · obtain ⟨Q, a, b, d⟩ := (fitted (O := O) hs ok k).fits r hr
    refine ⟨Q, a, b, fun l hl => (d l (List.mem_filter.2 ⟨(sent l hl).1.sender, decide_eq_true (sent l hl).2⟩)).trans ?_⟩
    exact (cut_get _ _ 2 _ hr).symm.trans (congrArg (·[r]!) ((sent l hl).1.gave k hk))
  · rw [atSlot, length_flatMap fun _ _ => atSlot_length .., List.length_range, tok.2.1]
  · rw [heldBy, gather, length_flatMap fun a ha => ?_, tok.2.1]
    have := lot_room (spare_lt tok a ha)
    rw [cut_length, ((sent l hl).1.rooted _ hi).1]; omega

theorem tests : Tests := fun _ _ hs hL => ⟨agree hs, fun _ => kept, fun _ ok => ⟨fun k _ => fitted hs ok k, sifted hs hL ok⟩⟩

end Refine.Freshet.Prepare.Caught
