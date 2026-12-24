import Rime.Estimates.Repair.Proof.MoveZeroGift
open Common.Hop Rime.Estimates.Repair.Moves.Lidded
noncomputable section
namespace Rime.Estimates.Repair.Moves.Zeroed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Moves.Lidded (Fix Wd Tb hostL KL mix sdOf Calm unit val_bind val_pure val_map val_bl side_old side_new avg_slack avg_add)
open Rime.Estimates.Keygen (Asks asks_bind)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps]

omit M in
omit M in
theorem common_pos (wide : G.t < G.n) (i q : Party G) : 0 < (common i q).length := by
  have card : G.t - 1 ≤ ((univ.erase i).erase q).card := by
    have a := Finset.pred_card_le_card_erase (s := univ.erase i) (a := q)
    have b := Finset.pred_card_le_card_erase (s := (univ : Finset (Party G))) (a := i)
    simp only [Finset.card_univ, Fintype.card_fin] at b
    omega
  obtain ⟨C, hC, c⟩ := exists_subset_card_eq card
  refine List.length_pos_of_mem (a := ⟨C, c⟩) (List.mem_filter.2 ⟨Lidded.mem_held.2 fun m => ?_, ?_⟩)
  · have := hC m; simp at this
  · simp only [decide_eq_true_eq]; intro m; have := hC m; simp at this
omit M in
theorem spare_eq (g : Lidded.Fix T) (n : ℕ) (o : Option ℕ) (q : Party G) (t : Still.State T) :
    hostL g (.spare n o q) t = PMF.pure (t.spared True n o q, t) := by
  rw [hostL, openHost_spare]; rfl
omit M in
theorem side_le {g : Lidded.Fix T} {t : Still.State T} {z : Spot G} (pz : padded z = false) {k : z.Ans → Mid T α}
    {k' : z.Ans → Mid T β} {U U' : Tb G} (hU : ∀ z', padded z' = false → U z' = U' z') {F : α → Wd T → ℝ≥0∞}
    {F' : β → Wd T → ℝ≥0∞} {d : ℝ≥0∞}
    (h : ∀ v X X', Calm padded U U' X X' → Hop.val (KL g) F (k v) (t, X) ≤ Hop.val (KL g) F' (k' v) (t, X') + d) :
    Hop.val (KL g) F (side z >>= k) (t, U) ≤ Hop.val (KL g) F' (side z >>= k') (t, U') + d := by
  rw [val_bind, val_bind]
  rcases hz : U z with _ | v
  · rw [side_new hz, side_new ((hU z pz) ▸ hz)]
    refine avg_slack fun v _ => h v _ _ ⟨fun y hy => ?_, fun y hy => ?_⟩
    · by_cases n : y = z
      · subst n; simp only [update_self]
      · simp only [update_of_ne n, hU y hy]
    · have n : y ≠ z := by rintro rfl; simp [pz] at hy
      simp only [update_of_ne n, and_self]
  · rw [side_old hz, side_old ((hU z pz) ▸ hz)]
    exact h v U U' ⟨hU, fun _ _ => ⟨rfl, rfl⟩⟩
theorem tied_new {s : Over G} {t : Still.State T} {U U' X X' : Tb G} (h : Tied s t U U') (c : Calm padded U U' X X')
    {l : List (Gift G)} {hm : Home G} {gid : Dig} {i q : Party G} {ek : G.W.kem.EK} (hl : addGift s.gifts (hm, gid, i, q, ek) = some l)
    (hq : Honest q) {n' : ℕ} {a : Group G × Held G} (ha : t.signers[n']? = some a) (ag : a.1.gid = gid) (ai : a.2.i = i)
    (hnew : ∀ o ∈ s.sent, o.m ≠ l.idxOf (hm, gid, i, q, ek)) (k : ℕ) (ct : G.W.kem.CT) (y5 : Fin G.width → Key)
    (live : Live (xorPad y5 fun j : Fin G.width => ((common i q).map a.2.seed).getD j 0) (common i q).length) :
    Tied { s with gifts := l, sent := s.sent ++ [⟨l.idxOf (hm, gid, i, q, ek), k, gid, i, q, ct, n'⟩] } t
      (update X (.pad (l.idxOf (hm, gid, i, q, ek))) (some (xorPad y5 fun j : Fin G.width => ((common i q).map a.2.seed).getD j 0)))
      (update X' (.pad (l.idxOf (hm, gid, i, q, ek))) (some y5)) := by
  set m := l.idxOf (hm, gid, i, q, ek) with hmd
  have lg := h.1.gift hl
  have lm : m < M.messages := (idxOf_lt (addGift_some hl h.1.small.len).2).trans_le (addGift_some hl h.1.small.len).1
  obtain ⟨a', ha', e1, e2, e3⟩ := idx_gift (addGift_some hl h.1.small.len).2
  have mk : maskOf t ⟨m, k, gid, i, q, ct, n'⟩ = fun j : Fin G.width => ((common i q).map a.2.seed).getD j 0 := by
    unfold maskOf sdOf; rw [ha]; rfl
  refine ⟨⟨lg.params, lg.vk, lg.away, lg.count, lg.signers, fun o ho => ?_, ?_, ⟨lg.small.len, fun o ho => ?_⟩⟩,
    ⟨fun z hz => ?_, fun m' hm' => ?_, fun o ho => ?_⟩⟩
  · rcases List.mem_append.1 ho with ho | ho
    · exact lg.sent o ho
    · obtain rfl := List.mem_singleton.1 ho
      refine ⟨hq, ⟨a, ha, ag, ai⟩, a'.1, a'.2.2.2.2, ?_⟩
      rw [ha']; dsimp only at e1 e2 e3 ⊢; rw [← e1, ← e2, ← e3]
  · rw [List.map_append, List.nodup_append]
    exact ⟨h.1.nodup, List.nodup_singleton _, fun x hx y hy => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx; obtain rfl := List.mem_singleton.1 hy; exact hnew o ho⟩
  · rcases List.mem_append.1 ho with ho | ho
    · exact h.1.small.sent o ho
    · obtain rfl := List.mem_singleton.1 ho; exact lm
  · have n : z ≠ .pad m := by rintro rfl; simp [padded] at hz
    simp only [update_of_ne n]; exact c.1 z hz
  · have n : (Spot.pad m' : Spot G) ≠ Spot.pad m := fun e => by
      injection e with e; exact hm' ⟨m, k, gid, i, q, ct, n'⟩ (List.mem_append_right _ (List.mem_singleton_self _)) e.symm
    simp only [update_of_ne n]
    rw [(c.2 _ rfl).1, (c.2 _ rfl).2]
    exact h.2.none m' fun o ho => hm' o (List.mem_append_left _ ho)
  · rcases List.mem_append.1 ho with ho | ho
    · have n : (Spot.pad o.m : Spot G) ≠ Spot.pad m := fun e => by injection e with e; exact hnew o ho e
      simp only [update_of_ne n]
      rw [(c.2 _ rfl).1, (c.2 _ rfl).2]
      exact h.2.some o ho
    · obtain rfl := List.mem_singleton.1 ho
      refine ⟨y5, update_self .., ?_, ?_⟩
      · rw [update_self, mk]
      · rw [mk]; exact live
theorem rest_new {s : Over G} {t : Still.State T} (h : Link s t) {m : ℕ} (lm : m < M.messages) (hnew : ∀ o ∈ s.sent, o.m ≠ m)
    (o : Sent G) (l : List (Gift G)) : rest s = rest { s with gifts := l, sent := s.sent ++ [o] } + unit := by
  have nd : (m :: s.sent.map (·.m)).Nodup :=
    List.nodup_cons.2 ⟨fun hm => by obtain ⟨o, ho, e⟩ := List.mem_map.1 hm; exact hnew o ho e, h.nodup⟩
  have sub : m :: s.sent.map (·.m) ⊆ List.range M.messages := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_range.2 lm
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (h.small.sent o ho)
  have le := nd.length_le_of_subset sub
  simp only [List.length_cons, List.length_map, List.length_range] at le
  simp only [rest, List.length_append, List.length_singleton]
  rw [show M.messages - s.sent.length = M.messages - (s.sent.length + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul]
theorem give_le (g : Lidded.Fix T) {s : Over G} {t : Still.State T} {U U' : Tb G} {F F' : Option (Parcel G) × Over G → Wd T → ℝ≥0∞}
    (wide : G.t < G.n) (n : Next F F') (h : Tied s t U U') {n' : ℕ} {hm : Home G} {gid : Dig} {i q : Party G} {ek : G.W.kem.EK}
    {l : List (Gift G)} (hsig : (n', hm, gid, i) ∈ s.signers) (hq : Honest q) (hl : addGift s.gifts (hm, gid, i, q, ek) = some l)
    (k : ℕ) :
    Hop.val (KL g) F (give 4 { s with gifts := l } n' hm gid i q ek (l.idxOf (hm, gid, i, q, ek)) k) (t, U) ≤
      Hop.val (KL g) F' (give 5 { s with gifts := l } n' hm gid i q ek (l.idxOf (hm, gid, i, q, ek)) k) (t, U') + rest s := by
  have h₁ : Tied { s with gifts := l } t U U' := ⟨h.1.gift hl, h.2⟩
  obtain ⟨a, ha, ag, ai⟩ := h.1.signers _ hsig
  have x4 : t.spared True n' none q = some ((common i q).map a.2.seed) := by rw [spared_none ha, ai]
  unfold give
  by_cases hv : G.W.kem.valid ek
  swap
  · simp only [hv, Bool.false_eq_true, if_false, val_pure]; exact n.tied _ _ _ _ _ h₁
  simp only [hq, hv, Nat.reduceLeDiff, true_and, and_true, if_true, if_false, streamOf]
  refine side_le rfl h.2.off fun coin X X' c => ?_
  rcases hold : List.find? (fun x => decide (x.m = l.idxOf (hm, gid, i, q, ek))) s.sent with _ | o
  · have hnew : ∀ o ∈ s.sent, o.m ≠ l.idxOf (hm, gid, i, q, ek) := fun o ho e => by
      have := List.find?_eq_none.1 hold o ho; simp [e] at this
    have n4 : X (.pad (l.idxOf (hm, gid, i, q, ek))) = none := (c.2 _ rfl).1.trans (h.2.none _ hnew).1
    have n5 : X' (.pad (l.idxOf (hm, gid, i, q, ek))) = none := (c.2 _ rfl).2.trans (h.2.none _ hnew).2
    rw [hold]
    dsimp only [Option.getD_none, Option.isSome_none, Option.isNone_none]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [val_bind, val_bl, spare_eq, avg_pure, x4]
    dsimp only [Option.getD_some]
    rw [val_bind, side_new n4, val_bind, side_new n5]
    simp only [val_pure, val_bind]
    change avg (unif (Fin G.width → Key)) _ ≤ avg (unif (Fin G.width → Key)) _ + rest s
    have lm : l.idxOf (hm, gid, i, q, ek) < M.messages :=
      (idxOf_lt (addGift_some hl h.1.small.len).2).trans_le (addGift_some hl h.1.small.len).1
    have rn := rest_new h.1 lm hnew ⟨l.idxOf (hm, gid, i, q, ek), k, gid, i, q, (G.W.kem.enc ek coin).1, n'⟩ l
    have hx4 : (List.map a.2.seed (common i q)).length ≤ G.width := by rw [List.length_map]; exact common_le i q
    have cp := common_pos wide i q
    rw [← avg_xorPad fun j : Fin G.width => ((common i q).map a.2.seed).getD j 0]
    refine (avg_le_avg (F' := fun y5 => F' (some ((G.W.kem.enc ek coin).1, (List.ofFn y5).take (common i q).length),
        { s with gifts := l, sent := s.sent ++ [⟨l.idxOf (hm, gid, i, q, ek), k, gid, i, q, (G.W.kem.enc ek coin).1, n'⟩] })
        (t, update X' (.pad (l.idxOf (hm, gid, i, q, ek))) (some y5)) +
        rest { s with gifts := l, sent := s.sent ++ [⟨l.idxOf (hm, gid, i, q, ek), k, gid, i, q, (G.W.kem.enc ek coin).1, n'⟩] } +
        (if Live (xorPad y5 fun j : Fin G.width => ((common i q).map a.2.seed).getD j 0) (common i q).length then 0 else 1))
      fun y5 _ => ?_).trans ?_
    · by_cases lv : Live (xorPad y5 fun j : Fin G.width => ((common i q).map a.2.seed).getD j 0) (common i q).length
      · have nz : hide (List.map a.2.seed (common i q)) (xorPad y5 fun j : Fin G.width => ((common i q).map a.2.seed).getD j 0) ≠
            List.map a.2.seed (common i q) := by rw [Ne, hide_self hx4, List.length_map, not_not]; exact lv
        rw [if_neg nz, if_pos lv, add_zero, parcel_first (common i q) (common_le i q) a.2.seed y5]
        exact n.tied _ _ _ _ _ (tied_new h c hl hq ha ag ai hnew k _ y5 lv)
      · rw [if_neg lv]; exact (n.one _ _).trans le_add_self
    · rw [avg_add, avg_add, avg_const, rn, ← add_assoc]
      refine add_le_add le_rfl ?_
      rw [avg_xorPad (fun j : Fin G.width => ((common i q).map a.2.seed).getD j 0)
        fun p => if Live p (common i q).length then (0 : ℝ≥0∞) else 1]
      exact dead_rare (cp.trans_le (common_le i q)) cp
  · have ho := List.mem_of_find?_eq_some hold
    have hom : o.m = l.idxOf (hm, gid, i, q, ek) := by simpa using List.find?_some hold
    obtain ⟨og, oi, oq⟩ := sent_match h.1 hl ho hom
    obtain ⟨-, ⟨b, hb, bg, bi⟩, -⟩ := h.1.sent o ho
    obtain ⟨y5, e5, e4, live⟩ := h.2.some o ho
    rw [hold]
    dsimp only [Option.getD_some, Option.isSome_some, Option.isNone_some]
    simp only [if_true, Bool.false_eq_true, if_false]
    dsimp only at og oi oq
    have e4' : X (.pad o.m) = some (xorPad y5 (maskOf t o)) := (c.2 _ rfl).1.trans e4
    have e5' : X' (.pad (l.idxOf (hm, gid, i, q, ek))) = some y5 := hom ▸ (c.2 _ rfl).2.trans e5
    have x5 : t.spared True n' (some o.n) q = some ((common i q).map fun C => xor (a.2.seed C) (b.2.seed C)) := by
      rw [spared_some ha hb (bg.trans (og.trans ag.symm)) (bi.trans (oi.trans ai.symm)), ai]
    rw [val_bind, val_bl, spare_eq, avg_pure]
    rw [x4]
    dsimp only [Option.getD_some]
    rw [if_pos oi.symm, val_bind, side_old e4', val_pure]
    rw [val_bind, side_old e5', val_bind, val_map, val_bl, spare_eq, avg_pure]
    rw [x5]
    dsimp only [Option.getD_some]
    rw [val_pure]
    have hx4 : (List.map a.2.seed (common i q)).length ≤ G.width := by rw [List.length_map]; exact common_le i q
    rw [oi, oq] at live
    have nz : hide (List.map a.2.seed (common i q)) (xorPad y5 (maskOf t o)) ≠ List.map a.2.seed (common i q) := by
      rw [Ne, hide_self hx4, List.length_map, not_not]; exact live
    have mk : maskOf t o = fun k : Fin G.width => ((common i q).map b.2.seed).getD k 0 := by
      unfold maskOf sdOf; rw [hb, oi, oq]; rfl
    rw [if_neg nz, mk, parcel_repeat (common i q) (common_le i q) a.2.seed b.2.seed y5]
    exact n.tied _ _ _ _ _ (h₁.move c h₁.1 ⟨[], by simp⟩ rfl)

omit M in
theorem give_dishonest {lv : ℕ} (s : Over G) (n' : ℕ) (hm : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (hq : ¬ Honest q) :
    Asks Quiet (give (T := T) lv s n' hm gid i q ek 0 0) ∧ Asks NoJoin (give (T := T) lv s n' hm gid i q ek 0 0) ∧
      Leaves (fun a => a.2 = s) (give (T := T) lv s n' hm gid i q ek 0 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold give <;> simp only [hq, and_false, false_and, if_false, plain]
  · repeat' first
      | exact trivial
      | exact asks_text _ _
      | (refine asks_bind ?_ fun _ => ?_)
      | (refine ⟨trivial, fun _ => ?_⟩)
      | (split)
      | (intro)
  · repeat' first
      | exact trivial
      | exact asks_text' _ _
      | (refine asks_bind ?_ fun _ => ?_)
      | (refine ⟨trivial, fun _ => ?_⟩)
      | (split)
      | (intro)
  · repeat' first
      | exact rfl
      | (refine leaves_bind (leaves_true _) fun _ _ => ?_)
      | (refine leaves_map _ fun _ => ?_)
      | (split)
      | (intro)
theorem step_give (wide : G.t < G.n) (nn : ℕ) (q : Party G) (ek : G.W.kem.EK) : Step (T := T) (.give nn q ek) :=
  fun g s t U U' F F' n h => by
  unfold act; dsimp only
  rcases hsg : s.signers[nn]? with _ | ⟨n', hm, gid, i⟩
  · rw [val_pure, val_pure]; exact n.tied _ _ _ _ _ h
  have hmem : (n', hm, gid, i) ∈ s.signers := List.mem_of_getElem? hsg
  dsimp only
  by_cases hq : Honest q
  · rw [if_pos hq, if_pos hq]
    rcases hl : addGift s.gifts (hm, gid, i, q, ek) with _ | l
    · rw [val_pure, val_pure]; exact n.tied _ _ _ _ _ h
    rcases hy : s.shown.reverse.find? (fun y => decide ((y.1, y.2.1, y.2.2.1) = (gid, q, ek))) with _ | y
    · rw [hy, val_pure, val_pure]; exact n.tied _ _ _ _ _ h
    · rw [hy]; exact give_le g wide n h hmem hq hl y.2.2.2
  · rw [if_neg hq, if_neg hq]
    have e : give (T := T) 4 s n' hm gid i q ek 0 0 = give 5 s n' hm gid i q ek 0 0 := by
      simp only [give, hq, and_false, false_and, if_false]
    rw [e]
    obtain ⟨a1, a2, a3⟩ := give_dishonest (lv := 5) (T := T) s n' hm gid i q ek hq
    refine follow_le a1 (follow_and (follow_stays g a2 t t ⟨rfl, rfl, rfl, rfl⟩) a3) h.2.off fun ⟨r, s'⟩ t' X X' ⟨ek', sa⟩ c => ?_
    dsimp only at sa
    subst sa
    exact n.tied r s' t' X X' (h.same c ek' ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩)
end Rime.Estimates.Repair.Moves.Zeroed
