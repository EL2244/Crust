import MoulinHelped.Proof.Packed.AlgCovers
import MoulinHelped.Proof.Packed.SizeAll
import MoulinHelped.Witness.Packed.Lucky2
open Common Moulin.Engine MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass.Val
open Classical Finset MoulinHelped Moulin.Proof Shared.Games
open MoulinHelped.Packed MoulinHelped.Packed.Wit
variable {G : Setup} {t : Task G}

theorem packedShiftP (ht : Ok t) {H : Finset (Party G)} (hH : H ⊆ t.parties \ G.corrupt) (hw : #H = width t) :
    ∀ δ, Find.Untied t δ → Find.Blind t (shiftP t H δ) ∧ ∀ S : SessionView G, S.Keyed t.parties t.parties → ∀ T b n,
      (if b then n else n / t.slots) < (count t b).1 →
      Find.totalsOf t (S.holds (T + shiftP t H δ)) b n = Find.totalsOf t (S.holds T) b n + (δ b n).1 := by
  have hk := ht.packed
  have st (S : SessionView G) (hS : S.Keyed t.parties t.parties) : Setting t H S := ⟨ht, sizes G t ht, hH, hw, hS⟩
  intro δ hδ
  refine ⟨fun S hS T j hj => ?_, fun S hS T b n hn => ?_⟩
  · have := (covers_move G t H S (st S hS) T δ j hj 0 (Deg.zero _) (fun _ _ => rfl)
      (fun s hs n _ => (hδ.tie ht hs n).symm)).1
    rw [show T + shiftP t H δ + veilP t H 0 = T + shiftP t H δ by
      rw [(veilP t H).map_zero]; funext i j u n; exact add_zero _] at this
    simp only [Find.dealSent, hk, if_false, this, fun b => (points_move G t H S (st S hS) T δ j hj b).1]
  · have move (e : ℕ) : MoulinMajority.through G.point (core t b) (pointsOf t (S.holds (T + shiftP t H δ)) b) e =
        MoulinMajority.through G.point (core t b) (pointsOf t (S.holds T) b) e + moveAt t δ b e := by
      have inj : Set.InjOn G.point (core t b : Set (Party G)) :=
        (point_injOn_old ht).mono fun j hj => (mem_sdiff.1 (Find.core_mem hj).2).1
      rw [← through_deg inj (fun j _ => (ht.setup.1 j).2) (core_facts ht b).2.ge (moveAt_deg ht.setup ht δ b) e,
        ← Find.through_add']
      exact Finset.sum_congr rfl fun j hj => by
        rw [pointsOf, (points_move G t H S (st S hS) T δ j (Find.core_mem hj).2 b).2 (Find.core_mem hj).1]; rfl
    simp only [Find.totalsOf, hk, if_false, values]
    cases b
    · simp only [Bool.false_eq_true, if_false] at hn ⊢
      rw [move, moveAt_slot ht.setup ht δ (Nat.mod_lt _ (by omega))]
      simp only [Pi.add_apply, Prod.fst_add, MoulinMajority.cut, if_pos hn, Nat.div_add_mod]
    · simp only [if_true] at hn ⊢
      rw [move, moveAt_zero]
      simp only [Pi.add_apply, Prod.fst_add, MoulinMajority.cut, if_pos hn]
theorem shiftP_support (H : Finset (Party G)) (δ' : Bool → Vals) (i j : Party G) (u : Use) (h : shiftP t H δ' i j u ≠ 0) :
    i ≠ j ∧ ∃ b, u = .point b := by
  change shiftArcP t H δ' i j u ≠ 0 at h
  cases u with
  | point b => refine ⟨fun e => h ?_, b, rfl⟩; subst e; simp [shiftArcP]
  | _ => exact absurd rfl h
theorem luckyP_at (ht : Ok t) (hs : Sized t) (r : ℕ → Broadcast G) (δ : Party G → ℕ → Pair)
    (tgt : ℕ → ℕ → Moulin.Fp) (htgt : ∀ g s, tgt g s ≠ 0) : ∃ T', (∀ i j u, T' i j u ≠ 0 → i ≠ j ∧ ∃ b, u = .point b) ∧
    ¬ Unlucky t (values t (pointsOf t (oOf t r T' δ))) := by
  have hk := ht.packed
  obtain ⟨H, hH, hw⟩ := exists_honest ht
  have hsh := packedShiftP ht hH hw
  obtain ⟨y, hy⟩ := exists_avoid hs
  let S := crewOf t r 0 δ
  let V₀ := values t (pointsOf t (S.holds 0))
  obtain ⟨hblind, hmove⟩ := hsh (Wit.lift t V₀ y tgt) (Wit.lift_untied V₀ y tgt)
  have body : ∀ i ∈ t.parties, (Find.dealSent t i).body (own₀ 0 δ i) =
      (Find.dealSent t i).body (own₀ (0 + shiftP t H (Wit.lift t V₀ y tgt)) δ i) := by
    intro i hi
    by_cases hc : i ∈ G.corrupt
    · exact dealSent_keys (funext fun x => by simp [own₀, honestT, hc])
    · rw [dealSent_keys (keys_honest (r := r) (T := 0) hc 0), dealSent_keys (keys_honest (r := r) (T := 0) hc _),
        hblind S (crewOf_keyed 0) 0 i (mem_sdiff.2 ⟨hi, hc⟩)]
  have hsame : ∀ j ∈ t.parties \ G.corrupt, Find.SameDeal t (oOf t r (0 + shiftP t H (Wit.lift t V₀ y tgt)) δ j)
      (S.holds (0 + shiftP t H (Wit.lift t V₀ y tgt)) j) := fun j hj => ⟨by rw [oOf, build_keys, keys_honest (mem_sdiff.1 hj).2],
    reply2_of ht body j⟩
  have hV : ∀ b n, (if b then n else n / t.slots) < (count t b).1 →
      values t (pointsOf t (S.holds (0 + shiftP t H (Wit.lift t V₀ y tgt)))) b n = V₀ b n + (Wit.lift t V₀ y tgt b n).1 := fun b n hn => by
    have := hmove S (crewOf_keyed 0) 0 b n hn
    simpa [Find.totalsOf, hk] using this
  have htop := top_true t
  have hcount : (count t true).1 = rest t true + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 + t.macCount.1 := rfl
  have hkp : 0 < t.slots := Nat.pos_of_ne_zero hk
  have hroots := Find.start_le t
  have hcf : (count t false).1 = rest t false + start t 11 + 24 := rfl
  have hat : ∀ g < roots t, ∀ s < t.slots, values t (pointsOf t (S.holds (0 + shiftP t H (Wit.lift t V₀ y tgt)))) false
      (t.slots * (rest t false + g) + s) = tgt g s := by
    intro g hg s hs'
    have e1 : t.slots * (rest t false + g) + s = t.slots * rest t false + t.slots * g + s := by rw [mul_add]
    have e2 : t.slots * (rest t false + roots t) = t.slots * rest t false + t.slots * roots t := mul_add _ _ _
    have e3 : t.slots * (g + 1) ≤ t.slots * roots t := Nat.mul_le_mul_left _ hg
    have e4 : t.slots * (g + 1) = t.slots * g + t.slots := by ring
    have hdiv : (t.slots * (rest t false + g) + s) / t.slots = rest t false + g := by
      rw [Nat.mul_add_div hkp, Nat.div_eq_of_lt hs', add_zero]
    have hmod : (t.slots * (rest t false + g) + s) % t.slots = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs']
    rw [hV false _ (by simp only [Bool.false_eq_true, if_false]; rw [hdiv, hcf]; omega)]
    simp only [Wit.lift, Bool.false_eq_true, if_false]
    rw [if_pos (by omega), hdiv, hmod, Nat.add_sub_cancel_left]
    simp
  refine ⟨0 + shiftP t H (Wit.lift t V₀ y tgt), fun i j u hu => ?_, fun hun => ?_⟩
  · have z : (0 : Table G) + shiftP t H (Wit.lift t V₀ y tgt) = shiftP t H (Wit.lift t V₀ y tgt) := by
      funext i j u n; exact zero_add _
    rw [z] at hu
    exact shiftP_support H _ i j u hu
  have hS : Unlucky t (values t (pointsOf t (S.holds (0 + shiftP t H (Wit.lift t V₀ y tgt))))) := by
    have := Find.badOf_congr (Task.new_packed hk) (o := oOf t r (0 + shiftP t H (Wit.lift t V₀ y tgt)) δ)
      (o' := S.holds (0 + shiftP t H (Wit.lift t V₀ y tgt))) hsame (by simpa [Find.BadOf, Find.totalsOf, hk] using hun)
    simpa [Find.BadOf, Find.totalsOf, hk] using this
  rcases hS with ⟨g, hg, s, hs', h0⟩ | hσ | ⟨e, he, hr⟩
  · rw [hat g hg s hs'] at h0; exact htgt g s h0
  · have hc : ∀ c : Fin 8, values t (pointsOf t (S.holds (0 + shiftP t H (Wit.lift t V₀ y tgt)))) true (top t true + 8 + c) =
        nth ![1, 0, 0, 0, 0, 0, 0, 0] c.val := fun c => by
      have := c.2
      rw [hV true _ (by rw [if_pos rfl]; omega)]
      simp only [Wit.lift]
      rw [if_true, if_pos (by omega)]
      simp [show top t true + 8 + c.val - (top t true + 8) = c.val by omega]
    have : ofCoords ![1, 0, 0, 0, 0, 0, 0, 0] = 0 := by
      rw [← elem4_nth]; unfold ch at hσ; simpa only [hc] using hσ
    have h1 := congrArg (fun z => coords z 0) this
    simp [show ∀ w, coords (ofCoords w) = w from coords.apply_symm_apply] at h1
  · have hc : ∀ c : Fin 8, values t (pointsOf t (S.holds (0 + shiftP t H (Wit.lift t V₀ y tgt)))) true (top t true + 24 + c) =
        nth (coords y) c.val := fun c => by
      have := c.2
      rw [hV true _ (by rw [if_pos rfl]; omega)]
      simp only [Wit.lift]
      rw [if_true, if_neg (by omega), if_pos (by omega)]
      simp [show top t true + 24 + c.val - (top t true + 24) = c.val by omega]
    have : y = (e : Kp) := by
      rw [← hr]; unfold ch; simp only [hc]; rw [elem4_nth]; exact (coords.symm_apply_apply y).symm
    exact hy e he this

theorem luckyP (ht : Ok t) (r : ℕ → Broadcast G) (δ : Party G → ℕ → Pair) : ∃ T' : Table G, (∀ j u, T' j j u = 0) ∧
    (∀ i j u, (∀ b, u ≠ .point b) → T' i j u = 0) ∧ ¬ Unlucky t (values t (pointsOf t (oOf t r T' δ))) := by
  obtain ⟨T', hT, hu⟩ := luckyP_at ht (sizes G t ht) r δ (fun _ _ => 1) (fun _ _ => one_ne_zero)
  refine ⟨T', fun j u => by_contra fun h => (hT j j u h).1 rfl, fun i j u hp => by_contra fun h => ?_, hu⟩
  obtain ⟨b, rfl⟩ := (hT i j u h).2
  exact hp b rfl
end MoulinHelped.ByteMove.PkWit.Pass.Val
