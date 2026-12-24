import MoulinMajority.Proof.Packed.AlgAll
import MoulinMajority.Proof.Packed.FindRunAll
import MoulinMajority.Witness.Packed.Bits
import MoulinMajority.Witness.Packed.Calm2
import MoulinMajority.Witness.Packed.Five
import MoulinMajority.Witness.Packed.Lucky2
import MoulinMajority.Witness.Packed.Rounds
import MoulinMajority.Witness.Runs.HandsLate2
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}

def hubK (t : Task G) (L : ℕ) : ℕ → Broadcast G := fun n =>
  if n = 0 ∨ n = 1 then { nonces := fun j => if j ∈ hon t then .inl (numberedC t L j) else .inr 0 }
  else if n = 3 then { audited := range t.audits } else {}

theorem hubK_ok (t : Task G) (L : ℕ) : HubOk (hubK t L) := by
  refine ⟨by simp [hubK], ?_, ?_, ?_⟩ <;> simp [hubK]

theorem hubK_aud (t : Task G) (L : ℕ) : #((hubK t L) 3).audited = t.audits ∧ ((hubK t L) 3).audited ⊆ range t.candidates := by
  refine ⟨by simp [hubK], fun x hx => ?_⟩
  simp only [hubK, show ¬ ((3 : ℕ) = 0 ∨ (3 : ℕ) = 1) by omega, if_false, if_true, mem_range] at hx ⊢
  unfold Task.candidates; omega

theorem vw_nonces (t : Task G) (L : ℕ) (T : Table G) (δ : Row → ℕ → Pair) :
    ((vw t (hubK t L) T δ) 0).broadcast.nonces = (hubK t L 1).nonces := by
  show (γOf t (hubK t L) T (dithOf t δ) 1).nonces = _
  rw [γOf, build_fst_le t _ T _ (m := 1) (n := 1) le_rfl (by omega), build_fst_new]
  rfl

theorem lookup_none' {α β : Type} [BEq α] [LawfulBEq α] (a : α) : ∀ (l : List (α × β)), (∀ p ∈ l, p.1 ≠ a) → l.lookup a = none
  | [], _ => rfl
  | p :: l, h => by
    have hb : (a == p.1) = false := by simpa using Ne.symm (h p List.mem_cons_self)
    simp only [List.lookup, hb]
    exact lookup_none' a l fun q hq => h q (List.mem_cons_of_mem _ hq)

variable {g : Oracles} {z : Play five} {key : KeyInfo}

abbrev tk (key : KeyInfo) : Task five := tp key 4

theorem hon_tp (h : key.committee = 0) : hon (tk key) = univ \ five.corrupt := by
  show five.members key.committee \ five.corrupt = _; rw [h, five_on0]
theorem hon_tp_card (h : key.committee = 0) : #(hon (tk key)) = 4 := by rw [hon_tp h]; decide

theorem early_five (hk : KeyFive g five z key) : ∃ (T : Table five) (δ : Row → ℕ → Pair) (ys : List (Move five))
    (w₂ : World five), (∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support) ∧
    Goes (tk key) (γOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)) 17 ∧
    TrueUpTo (tk key) (γOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ))
      (oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)) 17 ∧
    ¬ Unlucky (tk key) (values (tk key) (pointsOf (tk key)
      (oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)))) ∧
    (∀ e < roots (tk key), ∀ s < (tk key).slots, values (tk key) (pointsOf (tk key)
      (oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ))) false
      ((tk key).slots * (rest (tk key) false + e) + s) = ctgt (tk key) e s) ∧
    Witness.Path Task.plan g z ys (w₂, z.2) ∧
    HalfK (tk key) T δ (vw (tk key) (hubK (tk key) z.1.runs.length) T δ) (numberedC (tk key) z.1.runs.length) 17 ∅ w₂ ∧
    w₂.runs.length = z.1.runs.length + 4 ∧ w₂.committed = z.1.committed ∧ ∀ i < z.1.runs.length, w₂.runs[i]? = z.1.runs[i]? := by
  obtain ⟨h5, hhome, -, hst, hrep, hfit, ⟨hroom1, hroom2, hroom3⟩, hnamed, -, -⟩ := hk
  have ht : Ok (tk key) := tp_pack hhome
  have hs : Sized (tk key) := sizes _ _ ht
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT, hA⟩ := lucky_at ht hs (shifts sizes) (hubK (tk key) z.1.runs.length) (dithOf (tk key) δ)
    (ctgt (tk key)) (ctgt_ne _)
  have hg := goes_all ht causal trueRun hs (hubK_aud _ _) hT 17 le_rfl
  have htrue := true_all ht causal trueRun hs (hubK_aud _ _) hT
  have hold : (tk key).parties = univ := by show five.members key.committee = _; rw [hhome, five_on0]
  have htakes : ∀ j ∈ hon (tk key), (later five g).takes (tk key) j z.2 = true := by
    intro j hj
    obtain ⟨v, hv⟩ := hst j (by rw [five_on0]; exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hj).2⟩)
    show (z.2.1.share (.batch (five.members key.committee) key ⟨4, 2, 3⟩) j).isSome = true
    simp only [State.share]
    rw [if_pos (by rw [hhome, five_on0]; exact mem_univ _), Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have hcard := hon_tp_card hhome
  have hoc : #((tk key).parties ∪ (tk key).receivers) = 5 := by
    rw [hold]; show #(univ ∪ ∅ : Finset (Fin 5)) = 5; simp
  obtain ⟨w₁, hp₁, hr₁, -, htb₁, hpa₁⟩ := startsK g (tk key) T δ (vw (tk key) (hubK (tk key) z.1.runs.length) T δ)
    pins hδ (tp_ok hhome) z.2 htakes ((hon (tk key)).sort (· ≤ ·)) z.1 (sort_nodup _ _) (fun j hj => (mem_sort _).1 hj)
    (by rw [length_sort, hcard]; rw [hoc] at hroom1; omega)
    (fun j _ _ => by rw [hroom2]; show 0 < five.maxBatches; decide)
  have hun : w₁.tables.lookup (ridK (tk key) (vw (tk key) (hubK (tk key) z.1.runs.length) T δ)) = none := by
    rw [htb₁]
    exact lookup_none' _ _ fun p hp he => hroom3 p.1 (List.mem_map_of_mem hp) (by rw [he]; rfl)
  have hw₁ := first_halfK (tk key) T δ _ z.1 w₁ hr₁ hnamed hun
  have hlen₁ : w₁.runs.length = z.1.runs.length + 4 := by rw [hr₁]; simp [hcard]
  obtain ⟨xs, w₂, hp₂, hw₂, hl₂, hq₂, hk₂⟩ := roundsK g (tk key) T δ _ pins hδ (viewK_honest _ _ _ _)
    (numberedC (tk key) z.1.runs.length) (numberedC_inj _ _) (card_pos.1 (by rw [hcard]; norm_num))
    (calmK ht (hubK_ok _ _) hg) z.2 17 0 w₁ (by omega) hw₁
    (fun m _ hm j _ => let ⟨k, hk⟩ := after_runK ht (hubK_ok _ _) (show m + 1 < 18 by omega) (hg.mono (by omega)) j; ⟨_, k, hk⟩)
    (fun _ _ j hj => by
      rw [vw_nonces]
      refine ⟨by simp [hubK, hj], fun j' i h => ?_⟩
      by_cases hj' : j' ∈ hon (tk key)
      · simp [hubK, hj'] at h
        subst h
        have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj')
        rw [length_sort, hcard] at this
        rw [hlen₁]; simp only [numberedC]; omega
      · simp [hubK, hj'] at h)
  refine ⟨T, δ, _, w₂, hδ, hg, htrue, hT, hA, Path.append g hp₁ hp₂, by simpa using hw₂, by rw [hl₂, hlen₁], by rw [hq₂, hpa₁],
    fun i hi => ?_⟩
  rw [hk₂ i fun j hj h => ?_, hr₁, List.getElem?_append_left hi]
  simp only [numberedC] at h; omega
end MoulinMajority.Packed.Wit
