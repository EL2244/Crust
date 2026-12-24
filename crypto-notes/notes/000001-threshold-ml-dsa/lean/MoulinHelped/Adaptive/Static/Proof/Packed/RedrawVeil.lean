-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.RedrawVeil`.
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawHide
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawMoved
open Common MoulinMajority MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}
theorem Packed.Redraw.deg_pi {F : ℕ} {g : ℕ → Vals} (h : ∀ n, Deg F fun e => g e n) : Deg F g := by
  choose c hc using h
  exact ⟨fun k n => c n k, fun e => funext fun n => (hc n e).trans (by simp [curve, Finset.sum_apply])⟩
namespace Packed.Redraw
variable {t : Task G} {γ : ℕ → Broadcast G}
theorem mem_places {p : ℕ × ℕ} : p ∈ ((List.range' 3 9).flatMap fun m => (List.range (openedIn t m)).map (m, ·)) ↔
    p.1 ∈ Icc 3 11 ∧ p.2 < openedIn t p.1 := by
  simp only [List.mem_flatMap, List.mem_range'_1, List.mem_map, List.mem_range, mem_Icc]
  exact ⟨fun ⟨m, hm, j, hj, e⟩ => e ▸ ⟨⟨hm.1, by have := hm.2; dsimp only; omega⟩, hj⟩, fun h => ⟨p.1, ⟨h.1.1, by have := h.1.2; omega⟩, p.2, h.2, rfl⟩⟩
theorem under_cases (n : ℕ) : (¬ (∃ p : ℕ × ℕ, p.1 ∈ Icc 3 11 ∧ p.2 < openedIn t p.1 ∧ coverOf t (γ 3) p.1 p.2 = n) ∧ under t γ n = ([], 0)) ∨
    ∃ p : ℕ × ℕ, (p.1 ∈ Icc 3 11 ∧ p.2 < openedIn t p.1 ∧ coverOf t (γ 3) p.1 p.2 = n) ∧
      under t γ n = (showsAt t (γ 3) p.1)[p.2]?.elim ([], 0) fun x => (x.pairs, x.l) := by
  unfold under
  rcases e : List.find? _ _ with _ | p
  · exact .inl ⟨fun ⟨p, h1, h2, h3⟩ => List.find?_eq_none.1 e p (mem_places.2 ⟨h1, h2⟩) (decide_eq_true h3), rfl⟩
  · have h := mem_places.1 (List.mem_of_find?_eq_some e)
    have h' := List.find?_some e
    exact .inr ⟨p, ⟨h.1, h.2, of_decide_eq_true h'⟩, rfl⟩
theorem under_none {n : ℕ} (h : ¬ ∃ p : ℕ × ℕ, p.1 ∈ Icc 3 11 ∧ p.2 < openedIn t p.1 ∧ coverOf t (γ 3) p.1 p.2 = n) : under t γ n = ([], 0) :=
  (under_cases n).elim (·.2) fun ⟨p, hp, _⟩ => absurd ⟨p, hp⟩ h
theorem under_plain (sh : Shaped t γ) (n : ℕ) : ∃ m, (∀ p ∈ (under t γ n).1, Plain t m p.1 ∧ Plain t m p.2) ∧ Plain t m (under t γ n).2 := by
  have none : (∀ p ∈ ([] : List (Affine × Affine)), Plain t 0 p.1 ∧ Plain t 0 p.2) ∧ Plain t 0 0 := ⟨by simp, fun _ _ _ => rfl⟩
  rcases under_cases (t := t) (γ := γ) n with ⟨-, u⟩ | ⟨p, h, u⟩ <;> rw [u]
  · exact ⟨0, none⟩
  · rcases e : (showsAt t (γ 3) p.1)[p.2]? with _ | x
    · exact ⟨0, none⟩
    · have := sh.shows _ h.1 x (List.mem_of_getElem? e)
      exact ⟨_, this.2, this.1⟩
theorem under_cover (sh : Shaped t γ) {n j : ℕ} (hn : n ∈ Icc 3 11) {x : SlotRelation} (hx : (showsAt t (γ 3) n)[j]? = some x) :
    under t γ (coverOf t (γ 3) n j) = (x.pairs, x.l) := by
  have lt : j < openedIn t n := sh.lengths.1 n hn ▸ (List.getElem?_eq_some_iff.1 hx).1
  rcases under_cases (t := t) (γ := γ) (coverOf t (γ 3) n j) with ⟨h, -⟩ | ⟨p, h, u⟩
  · exact absurd ⟨(n, j), hn, lt, rfl⟩ h
  · have e := (sh.once n hn j lt).2 _ h.1 _ h.2.1 h.2.2.symm
    rw [u, ← e.1, ← e.2, hx]; rfl
theorem onPoints_congr {a a' : Affine → Moulin.Fp} {c : List (Affine × Affine) × Affine} (h : ∀ p ∈ c.1, a' p.1 = a p.1 ∧ a' p.2 = a p.2)
    (h' : a' c.2 = a c.2) : onPoints a' c = onPoints a c := by
  rw [onPoints, onPoints, h', List.map_congr_left fun p hp => by rw [(h p hp).1, (h p hp).2]]
theorem points_high (i : Party G) (o : PartyState G) (b : Bool) {n : ℕ} (h : place t b 11 ≤ n) : (points t i o b n).1 = 0 := by
  unfold points; split_ifs
  · simp only [cut, if_neg (not_lt.2 h)]
  · rfl
end Packed.Redraw
namespace Scene
variable {X : Scene G} {ω ω' : Draw G} {δ : Bool → Vals} {π : Table G} {ε : Party G → Vals} {j : Party G}
structure FairK (X : Scene G) (ω ω' : Draw G) (δ : Bool → Vals) (ε : Party G → Vals) : Prop where
  shows : Shows X.d.task (course X.d.task X.d.reply) (X.values ω) (X.values ω')
  met : Packed.Met X.d.task (X.values ω') (checked X.d.task X.d.reply) (spent X.d.task X.d.reply)
  coins : (∀ n < 32, (δ true (top X.d.task true + n)).1 = 0) ∧ ∀ n, (δ true (2816 * X.d.task.candidates + X.d.task.macCount.2 + 16 + n)).2 = 0
  kept : fitSum ((count X.d.task true).1 - 8, (count X.d.task true).2 - 32) (course X.d.task X.d.reply).r₀
    (cut (count X.d.task true) (δ true)) = 0
  plain : ∀ s < X.d.task.slots, fitSum ((count X.d.task false).1 - 8, 0) (course X.d.task X.d.reply).r₀
    (cut (count X.d.task false) fun n => δ false (X.d.task.slots * n + s)) = 0
  idle : (∀ n, n / X.d.task.slots < rest X.d.task false → ¬ Free X.d.task (X.d.reply 3) false n → (δ false n).1 = 0) ∧
    ∀ n < rest X.d.task true, ¬ Free X.d.task (X.d.reply 3) true n → (δ true n).1 = 0
  audited : ∀ c ∈ (X.d.reply 3).audited, (∀ g < 2816, Redraw.cxMove X.d.task (δ true) (2816 * c + g) = 0) ∧
    ∀ j, ω'.dith j c = ω.dith j c
  field : ∀ j ∈ X.d.task.rounders \ G.corrupt, ∀ n < 2816 * X.d.task.candidates, ((flat (X.P.roundedShare X.d.task j (X.holds ω' j) (n / 2816)) (n % 2816) : ℤ) : Fq) -
    (flat (X.P.roundedShare X.d.task j (X.holds ω j) (n / 2816)) (n % 2816) : ℤ) = (if j = X.h then (Redraw.cxMove X.d.task (δ true) n).2 else 0) - (X.lean ε j n).2
structure Known (X : Scene G) : Prop where
  sized : Sized X.d.task
  shaped : Shaped X.d.task X.d.reply
  lists : Packed.Lists X.d.task (course X.d.task X.d.reply)
  splits : ∀ V, Packed.Met X.d.task V (checked X.d.task X.d.reply) (spent X.d.task X.d.reply) →
    Rooted X.d.task V ∧ Masked X.d.task X.d.reply V ∧ Good X.d.task X.d.reply V
variable (hX : X.Packed) (hK : X.Known) (hM : X.Turned δ π ε ω.1 ω'.1) (hs : X.Sound ω) (hF : X.FairK ω ω' δ ε)
include hX hs
theorem met_values : Packed.Met X.d.task (X.values ω) (checked X.d.task X.d.reply) (spent X.d.task X.d.reply) := (hs.2 hX.ok.packed).2
theorem vals_along {b : Bool} (hj : j ∈ X.d.task.parties \ G.corrupt) (hb : j ∈ dealtTo X.d.task b) :
    vals X.d.task j (X.holds ω j) b = X.along ω (G.point j) b := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ hj
  funext n
  rw [vals, pointsK_eq hh]
  by_cases lt : n < place X.d.task b 11
  · refine (along_point hX.ok.setup hX.ok (fun b => ?_) hb (mem_sdiff.1 hj).2 lt).symm
    obtain ⟨c, hc⟩ := (hs.2 hX.ok.packed).1 b
    exact ⟨c, fun i hi hC => by
      rw [← hc i hi hC, pointsK, pointsK_eq (honestK hX ▸ mem_sdiff.2 ⟨seats_sub b (List.mem_toFinset.2 hi), hC⟩)]⟩
  · simp only [Packed.along, through, Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, smul_eq_mul, Prod.fst_mul,
      Redraw.points_high _ _ _ (not_lt.1 lt), mul_zero, sum_const_zero]
include hM hF
theorem sound_moveK : X.Sound ω' := ⟨fun k => absurd k hX.ok.packed, fun _ => ⟨fun b => by
    obtain ⟨c, hc⟩ := (hs.2 hX.ok.packed).1 b
    obtain ⟨c', e⟩ := (Deg.of_curve _ c).add ((moveAt_deg hX.ok.setup hX.ok δ b).map (cutL (place X.d.task b 11, (count X.d.task b).2 - 16)))
    refine ⟨c', fun i hi hC => ?_⟩
    have ho := mem_sdiff.2 ⟨seats_sub b (List.mem_toFinset.2 hi), hC⟩
    have hh : i ∈ X.d.task.honest := honestK hX ▸ ho
    rw [← e, Pi.add_apply, ← hc i hi hC, pointsK, pointsK, pointsK_eq hh, pointsK_eq hh, hM.points i ho b hi, ← cutL_apply, map_add]
    rfl, hF.met⟩⟩
omit hs hF in
theorem stepK : Redraw.Step X.d.task δ (X.values ω) (X.values ω') := by
  have := Redraw.top_false (t := X.d.task); have := Redraw.top_true (t := X.d.task)
  have r : rest X.d.task true ≤ top X.d.task true := by simp only [top, if_true]; omega
  refine ⟨fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_⟩
  · rw [(values_move hX hM n).2, if_neg (by omega), add_zero]
  · rw [(values_move hX hM n).1, cut, if_neg (by omega), add_zero]
  · rw [(values_move hX hM n).2, if_pos (by omega), add_sub_cancel_left]
  · rw [(values_move hX hM n).1, cut, if_pos (by omega), add_sub_cancel_left]
include hK
theorem covers_move (hj : j ∈ X.d.task.parties \ G.corrupt) :
    toldCovers X.d.task j (X.crew.holds ω'.1 j) = toldCovers X.d.task j (X.crew.holds ω.1 j) ∧
      ∀ n < width X.d.task * coverDealings X.d.task, covers X.d.task j (X.crew.holds ω'.1 j) n =
        covers X.d.task j (X.crew.holds ω.1 j) n + (X.veilMove ω.1 ω'.1 (G.point j) n).1 := by
  have hG := hX.ok.setup
  refine hM.covers (Redraw.deg_pi fun n => ?_) (fun c hc => ?_) (fun s hk n _ => ?_) j hj
  · obtain ⟨m, hm⟩ := Redraw.under_plain hK.shaped n
    have one (ω : Draw G) := (claim_along hG hX.ok (curvesK hX ω) hm).1
    refine (((one ω').sub (one ω)).mono (by have := hK.sized.sizes; omega)).of_eq fun e => ?_
    simp only [veilMove, ofP, Pi.sub_apply, Prod.mk_sub_mk, sub_zero]
  · funext n
    simp only [veilMove, ofP, along_corrupt hX hM hc, sub_self]; rfl
  · obtain ⟨m, hm⟩ := Redraw.under_plain hK.shaped n
    have one (ω : Draw G) : onPoints (read (X.along ω (slotAt s))) (Redraw.under X.d.task X.d.reply n) =
        onPoints (read (atSlot X.d.task (X.values ω) s)) (Redraw.under X.d.task X.d.reply n) :=
      Redraw.onPoints_congr (fun p hp => ⟨(plain_along (curvesK hX ω) (hm.1 p hp).1).2 s hk,
        (plain_along (curvesK hX ω) (hm.1 p hp).2).2 s hk⟩) ((plain_along (curvesK hX ω) hm.2).2 s hk)
    simp only [veilMove, ofP, one]
    by_cases h : ∃ p : ℕ × ℕ, p.1 ∈ Icc 3 11 ∧ p.2 < openedIn X.d.task p.1 ∧ coverOf X.d.task (X.d.reply 3) p.1 p.2 = n
    · obtain ⟨⟨f, i⟩, hf, lt, rfl⟩ := h
      have hx := List.getElem?_eq_getElem (l := showsAt X.d.task (X.d.reply 3) f) (i := i) (by rwa [hK.shaped.lengths.1 f hf])
      obtain ⟨r, m, g⟩ := hK.splits _ (met_values hX hs); obtain ⟨r', m', g'⟩ := hK.splits _ hF.met
      rw [Redraw.under_cover hK.shaped hf hx]
      exact Redraw.hides hK.sized hK.shaped (hX.goes 3 (by omega)) (stepK hX hM) r m g r' m' g' hf hx hk
    · rw [Redraw.idle hK.sized _ hF.idle.1 hF.idle.2 (fun f hf i hi e => h ⟨(f, i), hf, hi, e⟩) hk, Redraw.under_none h]
      simp [onPoints, read]
theorem showing_move (hj : j ∈ X.d.task.parties \ G.corrupt) {n : ℕ} (hn : n ∈ Icc 3 11) :
    covered X.d.task j (X.d.reply 3) n (showsAt X.d.task (X.d.reply 3) n) (X.holds ω j) =
      covered X.d.task j (X.d.reply 3) n (showsAt X.d.task (X.d.reply 3) n) (X.holds ω' j) := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ hj
  have seat : j ∈ dealtTo X.d.task false := Redraw.mem_seats.2 (mem_sdiff.1 hj).1
  funext i
  simp only [covered, ofP, Prod.mk.injEq, and_true]
  rcases hx : (showsAt X.d.task (X.d.reply 3) n)[i]? with _ | x
  · simp only [Option.elim]
  have lt : i < openedIn X.d.task n := hK.shaped.lengths.1 n hn ▸ (List.getElem?_eq_some_iff.1 hx).1
  have r := hK.shaped.shows n hn x (List.mem_of_getElem? hx)
  have cov (ω : Draw G) : covers X.d.task j (X.holds ω j) = covers X.d.task j (X.crew.holds ω.1 j) := by rw [holds, if_pos hh]; rfl
  have one (ω : Draw G) (hs : X.Sound ω) : onPoints (eval X.d.task j (X.holds ω j)) (x.pairs, x.l) =
      onPoints (read (X.along ω (G.point j))) (x.pairs, x.l) := by
    have e {m : ℕ} {z : Affine} (hz : Packed.Plain X.d.task m z) : eval X.d.task j (X.holds ω j) z = read (X.along ω (G.point j)) z :=
      hz _ (vals X.d.task j (X.holds ω j)) fun e _ _ => congrFun (vals_along hX hs hj seat) e
    exact Redraw.onPoints_congr (fun p hp => ⟨e (r.2 p hp).1, e (r.2 p hp).2⟩) (e r.1)
  simp only [Option.elim, one ω hs, one ω' (sound_moveK hX hM hs hF), cov,
    (covers_move hX hK hM hs hF hj).2 _ (hK.shaped.once n hn i lt).1, veilMove, ofP, Redraw.under_cover hK.shaped hn hx]
  ring
end Scene
end MoulinHelped.Adaptive
