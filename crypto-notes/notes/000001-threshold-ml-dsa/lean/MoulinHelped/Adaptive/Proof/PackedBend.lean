import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawAgree
/-! # Points that move by polynomials that are 0 at the corrupt parties and in the slots -/
open MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Scene
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {X : Scene G} {ω ω' : Draw G} {M : Bool → ℕ → Vals} {j : Party G}

/-- The honest points move by the polynomials M, which keep the corrupt points and all secrets. -/
structure Bends (X : Scene G) (M : Bool → ℕ → Vals) (T T' : Table G) : Prop where
  points : ∀ j ∈ X.d.task.parties \ G.corrupt, ∀ b, j ∈ dealtTo X.d.task b → X.on T' b j = X.on T b j + M b (G.point j)
  deg : ∀ b, Deg (degree X.d.task b) (M b)
  fallen : ∀ b, ∀ c ∈ X.d.task.parties ∩ G.corrupt, M b (G.point c) = 0
  slot : ∀ b s, s = 0 ∨ b = false ∧ s < X.d.task.slots → M b (slotAt s) = 0
variable (hX : X.Packed) (hK : X.Known) (hM : X.Bends M ω.1 ω'.1)
include hX hM
theorem dealtK_bend (b : Bool) (e : ℕ) : X.dealtK ω' b e = X.dealtK ω b e + M b e := by
  have c := core_facts hX.ok b
  have inj := (point_injOn_old hX.ok).mono (coe_subset.2 fun j hj => (mem_sdiff.1 (coreK hX b hj).2).1)
  rw [← through_deg inj (fun j _ => (point_le hX.ok.setup j).2) c.2.ge (hM.deg b) e,
    dealtK, dealtK, through, through, through, ← sum_add_distrib]
  exact sum_congr rfl fun j hj => by rw [hM.points j (coreK hX b hj).2 b (coreK hX b hj).1, smul_add]
theorem along_bend (e : ℕ) (b : Bool) (n : ℕ) : X.along ω' e b n = X.along ω e b n + (M b e n).1 :=
  congrArg (fun v : Vals => (v n).1) (dealtK_bend hX hM b e)
theorem along_fallen {c : Party G} (hc : c ∈ X.d.task.parties ∩ G.corrupt) : X.along ω' (G.point c) = X.along ω (G.point c) := by
  funext b n
  rw [along_bend hX hM, hM.fallen b c hc]
  exact add_zero _
theorem values_bend : X.values ω' = X.values ω := by
  funext b n
  have k : n % X.d.task.slots < X.d.task.slots := Nat.mod_lt _ (Nat.pos_of_ne_zero hX.ok.packed)
  cases b
  · have e (ω : Draw G) : X.values ω false n = X.along ω (slotAt (n % X.d.task.slots)) false (n / X.d.task.slots) := by
      rw [values_eq hX]; rfl
    rw [e, e, along_bend hX hM, hM.slot false _ (.inr ⟨rfl, k⟩)]
    exact add_zero _
  · rw [values_true hX, values_true hX, dealtK_bend hX hM, show M true 0 = 0 from hM.slot true 0 (.inl rfl), add_zero]
theorem sound_bend (hs : X.Sound ω) : X.Sound ω' := ⟨fun k => absurd k hX.ok.packed, fun _ => ⟨fun b => by
    obtain ⟨c, hc⟩ := (hs.2 hX.ok.packed).1 b
    obtain ⟨c', e⟩ := (Deg.of_curve _ c).add ((hM.deg b).map (cutL (place X.d.task b 11, (count X.d.task b).2 - 16)))
    refine ⟨c', fun i hi hC => ?_⟩
    have ho := mem_sdiff.2 ⟨seats_sub b (List.mem_toFinset.2 hi), hC⟩
    have hh : i ∈ X.d.task.honest := honestK hX ▸ ho
    rw [← e, Pi.add_apply, ← hc i hi hC, pointsK, pointsK, pointsK_eq hh, pointsK_eq hh, hM.points i ho b hi, ← cutL_apply, map_add]
    rfl, by
    have := met_values hX hs
    rwa [← values_bend hX hM] at this⟩⟩
include hK
theorem veil_deg : Deg (#X.d.task.parties - 1) (X.veilMove ω.1 ω'.1) := Redraw.deg_pi fun n => by
  obtain ⟨m, hm⟩ := Redraw.under_plain hK.shaped n
  have one (ω : Draw G) := (claim_along hX.ok.setup hX.ok (curvesK hX ω) hm).1
  refine (((one ω').sub (one ω)).mono (by have := hK.sized.sizes; omega)).of_eq fun e => ?_
  simp only [veilMove, ofP, Pi.sub_apply, Prod.mk_sub_mk, sub_zero]
omit hK in
theorem veil_fallen {c : Party G} (hc : c ∈ X.d.task.parties ∩ G.corrupt) : X.veilMove ω.1 ω'.1 (G.point c) = 0 := by
  funext n
  simp only [veilMove, ofP, along_fallen hX hM hc, sub_self]; rfl
theorem veil_slot {s : ℕ} (hk : s < X.d.task.slots) (n : ℕ) : (X.veilMove ω.1 ω'.1 (slotAt s) n).1 = 0 := by
  obtain ⟨m, hm⟩ := Redraw.under_plain hK.shaped n
  have one (ω : Draw G) : onPoints (read (X.along ω (slotAt s))) (Redraw.under X.d.task X.d.reply n) =
      onPoints (read (atSlot X.d.task (X.values ω) s)) (Redraw.under X.d.task X.d.reply n) :=
    Redraw.onPoints_congr (fun p hp => ⟨(plain_along (curvesK hX ω) (hm.1 p hp).1).2 s hk,
      (plain_along (curvesK hX ω) (hm.1 p hp).2).2 s hk⟩) ((plain_along (curvesK hX ω) hm.2).2 s hk)
  simp only [veilMove, ofP, one, values_bend hX hM, sub_self]
variable (hs : X.Sound ω)
include hs
theorem showing_bend (hj : j ∈ X.d.task.parties \ G.corrupt)
    (hc : ∀ n < width X.d.task * coverDealings X.d.task, covers X.d.task j (X.crew.holds ω'.1 j) n =
      covers X.d.task j (X.crew.holds ω.1 j) n + (X.veilMove ω.1 ω'.1 (G.point j) n).1) {n : ℕ} (hn : n ∈ Icc 3 11) :
    covered X.d.task j (X.d.reply 3) n (showsAt X.d.task (X.d.reply 3) n) (X.crew.holds ω'.1 j) =
      covered X.d.task j (X.d.reply 3) n (showsAt X.d.task (X.d.reply 3) n) (X.crew.holds ω.1 j) := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ hj
  have seat : j ∈ dealtTo X.d.task false := Redraw.mem_seats.2 (mem_sdiff.1 hj).1
  funext i
  simp only [covered, ofP, Prod.mk.injEq, and_true]
  rcases hx : (showsAt X.d.task (X.d.reply 3) n)[i]? with _ | x
  · simp only [Option.elim]
  have lt : i < openedIn X.d.task n := hK.shaped.lengths.1 n hn ▸ (List.getElem?_eq_some_iff.1 hx).1
  have r := hK.shaped.shows n hn x (List.mem_of_getElem? hx)
  have one (ω : Draw G) (hs : X.Sound ω) : onPoints (eval X.d.task j (X.crew.holds ω.1 j)) (x.pairs, x.l) =
      onPoints (read (X.along ω (G.point j))) (x.pairs, x.l) := by
    have e {m : ℕ} {z : Affine} (hz : Packed.Plain X.d.task m z) : eval X.d.task j (X.crew.holds ω.1 j) z = read (X.along ω (G.point j)) z :=
      hz _ (vals X.d.task j (X.crew.holds ω.1 j)) fun e _ _ => by rw [← valsK_eq hh]; exact congrFun (vals_along hX hs hj seat) e
    exact Redraw.onPoints_congr (fun p hp => ⟨e (r.2 p hp).1, e (r.2 p hp).2⟩) (e r.1)
  simp only [Option.elim, one ω hs, one ω' (sound_bend hX hM hs), hc _ (hK.shaped.once n hn i lt).1, veilMove, ofP,
    Redraw.under_cover hK.shaped hn hx]
  ring
theorem term_bend (hsum : Summed) (m k : ℕ) :
    ∑ i ∈ Redraw.padded X.d.task m \ G.corrupt, Redraw.term X.d.task X.d.reply m i (vals X.d.task i (X.crew.holds ω'.1 i)) k =
      ∑ i ∈ Redraw.padded X.d.task m \ G.corrupt, Redraw.term X.d.task X.d.reply m i (vals X.d.task i (X.crew.holds ω.1 i)) k := by
  have sub : Redraw.padded X.d.task m ⊆ X.d.task.parties := by unfold Redraw.padded; split_ifs; exacts [dealers_subset _, subset_rfl]
  have all (ω : Draw G) (hs : X.Sound ω) :
      ∑ i ∈ Redraw.padded X.d.task m ∩ G.corrupt, Redraw.term X.d.task X.d.reply m i (X.along ω (G.point i)) k +
      ∑ i ∈ Redraw.padded X.d.task m \ G.corrupt, Redraw.term X.d.task X.d.reply m i (vals X.d.task i (X.crew.holds ω.1 i)) k =
        Redraw.summed X.d.task X.d.reply m (X.values ω) k := by
    rw [← Redraw.term_sum hsum hX.ok hK.shaped hK.lists (curvesK hX ω) m k, ← sum_inter_add_sum_sdiff (Redraw.padded X.d.task m) G.corrupt]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    have ho := sdiff_subset_sdiff sub subset_rfl hi
    rw [← valsK_eq (honestK hX ▸ ho)]
    exact Redraw.term_congr hK.sized hK.lists (vals_along hX hs ho (Redraw.mem_seats.2 (mem_sdiff.1 ho).1))
      (fun hD => vals_along hX hs ho (Redraw.mem_seats.2 (hK.sized.sizes.2.2.2.2.2.2.2.1 hD))) m k
  have e₀ := all ω hs
  rw [← values_bend hX hM] at e₀
  have e := (all ω' (sound_bend hX hM hs)).trans e₀.symm
  rwa [sum_congr rfl fun i hi => by
    rw [along_fallen hX hM (mem_inter.2 ⟨sub (mem_inter.1 hi).1, (mem_inter.1 hi).2⟩)], add_right_inj] at e
end MoulinHelped.Adaptive.Scene
