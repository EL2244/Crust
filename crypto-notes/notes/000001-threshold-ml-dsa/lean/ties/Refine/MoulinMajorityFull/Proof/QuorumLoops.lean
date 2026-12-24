import Refine.MoulinMajorityFull.Proof.KeyShareMath
import Refine.MoulinMajorityFull.Proof.QuorumCalls
open MoulinMajority
open _root_.Rust moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} {c : Quorum} {t : MoulinMajority.Task G}

theorem cut_succ {α} (l : List α) {a q : ℕ} (haq : a ≤ q) (hq : q < l.length) :
    (l.drop a).take (q + 1 - a) = (l.drop a).take (q - a) ++ [l[q]] := by
  rw [show q + 1 - a = q - a + 1 by omega, List.take_add_one, List.getElem?_drop, show a + (q - a) = q by omega,
    List.getElem?_eq_getElem hq]
  rfl

@[step] theorem quorum_points_spec (ok : G.Ok) (hn : NewPoints t) (h : QuorumIs c t) (hs : Small t) (s : Side) :
    c.points s ⦃ r => nats r.val = (sideParties t s).map G.point ⦄ := by
  unfold Quorum.points
  step with quorum_places_spec h hs s as ⟨r, h1, h2⟩
  have hle := placesOf_le t s
  have hlen := placesOf_le_length t s
  have cut : ((allParties t).drop (placesOf t s).1).take ((placesOf t s).2 - (placesOf t s).1) = sideParties t s :=
    placesOf_parties t s
  unfold Quorum.points_loop
  refine loop.spec_decr_nat (fun x => r.end.val - x.2.val) (fun x => r.start.val ≤ x.2.val ∧ x.2.val ≤ r.end.val ∧
    nats x.1.val = (((allParties t).drop r.start.val).take (x.2.val - r.start.val)).map G.point) _ _ _ ?_
    ⟨le_rfl, by dsimp only; omega, by simp [alloc.vec.Vec.new, nats]⟩
  rintro ⟨pts, pl⟩ ⟨a1, a2, a3⟩
  unfold Quorum.points_loop.body
  dsimp only at *
  split
  · rename_i lt
    have lt' : pl.val < (allParties t).length := by scalar_tac
    step with quorum_point_spec ok hn h pl lt' as ⟨q, hq⟩
    step as ⟨pts', hp'⟩
    · have := congrArg List.length a3
      simp only [nats_length, List.length_map, List.length_take, List.length_drop] at this
      scalar_tac
    step as ⟨pl', hpl⟩
    refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    rw [hp', nats_append, a3, hpl, cut_succ _ (by scalar_tac) lt']
    simp [nats, hq]
  · rename_i ge
    have e : pl.val = r.end.val := by scalar_tac
    simp only [spec_ok]
    rw [a3, e, h1, h2, cut]

theorem range'_succ_end {a q : ℕ} (h : a ≤ q) : List.range' a (q + 1 - a) = List.range' a (q - a) ++ [q] := by
  rw [show q + 1 - a = q - a + 1 by omega, List.range'_concat]
  simp; omega

theorem quorum_partners_loop_spec (place e : Usize) (pts : alloc.vec.Vec Usize) (other : Usize) {a : ℕ} (ha : a ≤ other.val)
    (he : other.val ≤ e.val) (hpts : nats pts.val = (List.range' a (other.val - a)).filter (· ≠ place.val)) :
    Quorum.partners_loop place e pts other ⦃ r => nats r.val = (List.range' a (e.val - a)).filter (· ≠ place.val) ⦄ := by
  unfold Quorum.partners_loop
  refine loop.spec_decr_nat (fun x => e.val - x.2.val) (fun x => a ≤ x.2.val ∧ x.2.val ≤ e.val ∧
    nats x.1.val = (List.range' a (x.2.val - a)).filter (· ≠ place.val)) _ _ _ ?_ ⟨ha, he, hpts⟩
  rintro ⟨ps, o⟩ ⟨a1, a2, a3⟩
  unfold Quorum.partners_loop.body
  dsimp only at *
  have hl : ps.val.length ≤ o.val - a := by
    have := congrArg List.length a3; simp only [nats_length] at this; rw [this]
    exact (List.length_filter_le _ _).trans (by simp)
  split
  · rename_i lt
    split
    · rename_i ne
      step as ⟨ps', hps⟩
      step as ⟨o', ho⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [hps, nats_append, a3, ho, range'_succ_end a1, List.filter_append]
      have ne' : o.val ≠ place.val := by
        intro e; simp only [bne_iff_ne, ne_eq] at ne; exact ne (by scalar_tac)
      simp [nats, ne']
    · rename_i eq
      step as ⟨o', ho⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [a3, ho, range'_succ_end a1, List.filter_append]
      simp at eq; simp [eq]
  · have : o.val = e.val := by scalar_tac
    simp only [spec_ok]; rw [a3, this]

@[step] theorem quorum_partners_spec (h : QuorumIs c t) (hs : Small t) (p : Usize) :
    c.partners p ⦃ r => nats r.val = partnersOf t p.val ⦄ := by
  unfold Quorum.partners partnersOf
  step with quorum_is_dealer_spec h hs p as ⟨b, hb⟩
  subst hb
  have pk := h.kind ▸ kindOf_packed (t := t)
  by_cases e : p.val < dealersEnd t <;> by_cases z : t.slots = 0 <;> cases hk : c.kind <;>
    simp only [hk, z, ne_eq, not_true, not_false_iff, reduceCtorEq, iff_false, iff_true] at pk
  all_goals
    simp only [e, z, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, bind_tc_ok, Aeneas.Std.uncurry_apply_pair,
      ne_eq, not_true, not_false_iff, or_true, true_or, or_false, ← hk]
    step with quorum_places_spec h hs _ as ⟨r, h1, h2⟩
    have hle := placesOf_le t .All
    have hle' := placesOf_le t .Dealers
    refine spec_mono (quorum_partners_loop_spec p r.end _ r.start le_rfl (by omega) (by simp [nats, alloc.vec.Vec.new])) ?_
    intro v hv
    rw [hv, h1, h2, (List.nodup_range' ..).erase_eq_filter]
    congr 1; funext x; by_cases hx : x = p.val <;> simp [hx]

theorem allParties_length_le (ok : G.Ok) (ht : t.Ok) : (allParties t).length ≤ 256 := by
  have a : t.partyList.length ≤ 128 := by
    rw [show t.partyList.length = t.parties.card from Finset.length_sort _]
    exact (Finset.card_le_card ht.1).trans (card_on_le ok _)
  have b : t.receiverList.length ≤ 128 := by
    rw [news_length]
    cases t with
    | reshare S k ρ => exact card_on_le ok ρ
    | keygen ρ => simp [Task.receivers]
    | batch S k K => simp [Task.receivers]
  simp [allParties]; omega

theorem quorum_seeded_loop_spec (i : Usize) (circle : core.ops.range.Range Usize) (count : Usize) (s : alloc.vec.Vec Usize)
    (k : Usize) (hw : circle.start.val < circle.end.val) (hb : i.val + count.val + circle.end.val ≤ 1024)
    (hk : 1 ≤ k.val) (hk' : k.val ≤ count.val + 1)
    (hs : nats s.val = (List.range' 1 (k.val - 1)).map fun q => circle.start.val + (i.val + q) % (circle.end.val - circle.start.val)) :
    Quorum.seeded_loop i circle count s k ⦃ r => nats r.val =
      (List.range' 1 count.val).map fun q => circle.start.val + (i.val + q) % (circle.end.val - circle.start.val) ⦄ := by
  unfold Quorum.seeded_loop
  refine loop.spec_decr_nat (fun x => count.val + 1 - x.2.val) (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ count.val + 1 ∧
    nats x.1.val = (List.range' 1 (x.2.val - 1)).map fun q => circle.start.val + (i.val + q) % (circle.end.val - circle.start.val))
    _ _ _ ?_ ⟨hk, hk', hs⟩
  rintro ⟨ss, kk⟩ ⟨a1, a2, a3⟩
  unfold Quorum.seeded_loop.body
  dsimp only at *
  have hl : ss.val.length = kk.val - 1 := by have := congrArg List.length a3; simpa using this
  split
  · have hm := Nat.mod_lt (i.val + kk.val) (show 0 < circle.end.val - circle.start.val by omega)
    step*
    refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    rw [seeded1_post, nats_append, a3, k1_post, show kk.val + 1 - 1 = kk.val - 1 + 1 by omega, List.range'_concat]
    simp only [List.map_append, List.map_cons, List.map_nil, nats, i4_post, i3_post, i1_post, i2_post]
    congr 4; omega
  · have : kk.val = count.val + 1 := by scalar_tac
    simp only [spec_ok]; rw [a3, this]; rfl

@[step] theorem quorum_seeded_spec (ok : G.Ok) (ht : t.Ok) (h : QuorumIs c t) (hs : Small t) (b : Bool) (i : Usize)
    (hi : i.val < (allParties t).length) : c.seeded (dealSide t b) i ⦃ r => nats r.val = seededOf t (dealSide t b) i.val ⦄ := by
  unfold Quorum.seeded seededOf
  have hw := width_ge ok ht b
  have hl := allParties_length_le ok ht
  have hle := placesOf_le_length t (circleSide (dealSide t b))
  step with quorum_circle_spec h hs _ as ⟨r, h1, h2⟩
  step with quorum_degree_spec h _ as ⟨d, hd⟩
  step as ⟨cnt, hc⟩
  · scalar_tac
  refine spec_mono (quorum_seeded_loop_spec i r cnt (alloc.vec.Vec.with_capacity Usize cnt) 1#usize (by omega) (by omega)
    (by simp) (by simp) (by simp [nats])) ?_
  intro v hv; rw [hv, hc, hd, h1, h2]

theorem quorum_is_seeded_loop_spec (i j : Usize) (circle : core.ops.range.Range Usize) (count : Usize) (sd : Bool) (k : Usize)
    (hw : circle.start.val < circle.end.val) (hb : i.val + count.val + circle.end.val ≤ 1024) (hk : 1 ≤ k.val)
    (hk' : k.val ≤ count.val + 1) (hs : sd = decide (j.val ∈ (List.range' 1 (k.val - 1)).map fun q =>
      circle.start.val + (i.val + q) % (circle.end.val - circle.start.val))) :
    Quorum.is_seeded_loop i j circle count sd k ⦃ r => r = decide (j.val ∈ (List.range' 1 count.val).map fun q =>
      circle.start.val + (i.val + q) % (circle.end.val - circle.start.val)) ⦄ := by
  unfold Quorum.is_seeded_loop
  refine loop.spec_decr_nat (fun x => count.val + 1 - x.2.2.val) (fun x => x.1 = circle ∧ 1 ≤ x.2.2.val ∧
    x.2.2.val ≤ count.val + 1 ∧ x.2.1 = decide (j.val ∈ (List.range' 1 (x.2.2.val - 1)).map fun q =>
      circle.start.val + (i.val + q) % (circle.end.val - circle.start.val))) _ _ _ ?_ ⟨rfl, hk, hk', hs⟩
  rintro ⟨cc, ss, kk⟩ ⟨e0, a1, a2, a3⟩
  dsimp only at e0 a1 a2 a3
  subst e0
  unfold Quorum.is_seeded_loop.body
  dsimp only
  split
  · have hm := Nat.mod_lt (i.val + kk.val) (show 0 < cc.end.val - cc.start.val by omega)
    have ek : kk.val + 1 - 1 = kk.val - 1 + 1 := by omega
    split
    · rename_i hss
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [eq_comm, decide_eq_true_iff, hk1, ek, List.range'_concat, List.map_append]
      exact List.mem_append_left _ (by simpa [hss] using a3)
    · rename_i hss
      have hA := a3
      simp only [hss, Bool.false_eq, decide_eq_false_iff_not] at hA
      step as ⟨s1, hs1⟩
      step as ⟨w1, hw1, hw1'⟩
      step as ⟨m1, hm1⟩
      step as ⟨x, hx⟩
      step as ⟨k1, k1_post⟩
      have e1 : x.val = cc.start.val + (i.val + kk.val) % (cc.end.val - cc.start.val) := by rw [hx, hm1, hs1, hw1]
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [k1_post, ek, List.range'_concat, List.map_append]
      rw [decide_eq_decide, List.mem_append, or_iff_right hA]
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      rw [show 1 + 1 * (kk.val - 1) = kk.val by omega, ← e1]
      constructor
      · intro e; rw [e]
      · intro e; scalar_tac
  · have : kk.val = count.val + 1 := by scalar_tac
    simp only [spec_ok]; rw [a3, this]; rfl

@[step] theorem quorum_is_seeded_spec (ok : G.Ok) (ht : t.Ok) (h : QuorumIs c t) (hs : Small t) (b : Bool) (i j : Usize)
    (hi : i.val < (allParties t).length) :
    c.is_seeded (dealSide t b) i j ⦃ r => r = decide (j.val ∈ seededOf t (dealSide t b) i.val) ⦄ := by
  unfold Quorum.is_seeded seededOf
  have hw := width_ge ok ht b
  have hl := allParties_length_le ok ht
  have hle := placesOf_le_length t (circleSide (dealSide t b))
  step with quorum_circle_spec h hs _ as ⟨r, h1, h2⟩
  step with quorum_degree_spec h _ as ⟨d, hd⟩
  step as ⟨cnt, hc⟩
  · scalar_tac
  refine spec_mono (quorum_is_seeded_loop_spec i j r cnt false 1#usize (by omega) (by omega) (by simp) (by simp) (by simp)) ?_
  intro v hv; rw [hv, hc, hd, h1, h2]

@[step] theorem quorum_deals_spec (ok : G.Ok) (ht : t.Ok) (h : QuorumIs c t) (hs : Small t) (b : Bool) (i j : Usize)
    (hi : i.val < (allParties t).length) :
    c.deals (dealSide t b) i j ⦃ r => r = decide (i.val < dealersEnd t ∧ inSide t (dealSide t b) j.val ∧ i.val ≠ j.val ∧
      j.val ∉ seededOf t (dealSide t b) i.val) ⦄ := by
  unfold Quorum.deals
  step with quorum_is_dealer_spec h hs i as ⟨d, hd⟩
  split
  · rename_i hd'
    have a : i.val < dealersEnd t := by simpa [hd] using hd'
    step with quorum_has_spec h hs _ j as ⟨e, he⟩
    split
    · rename_i he'
      have m : inSide t (dealSide t b) j.val := by simpa [he] using he'
      split
      · rename_i ne
        have ne' : i.val ≠ j.val := by intro x; simp only [bne_iff_ne, ne_eq] at ne; exact ne (by scalar_tac)
        step with quorum_is_seeded_spec ok ht h hs b i j hi as ⟨q, hq⟩
        simp [hq, a, m, ne']
      · rename_i eq
        have eq' : i.val = j.val := by simp only [bne_iff_ne, ne_eq, not_not] at eq; rw [eq]
        simp [eq']
    · rename_i he'
      have m : ¬ inSide t (dealSide t b) j.val := by simpa [he] using he'
      simp [m]
  · rename_i hd'
    have a : ¬ i.val < dealersEnd t := by simpa [hd] using hd'
    simp [a]

end Refine.MoulinMajorityFull
