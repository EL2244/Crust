import MoulinHelped.Threshold.Proof.Unnamed.FastPath
import MoulinHelped.Witness.Fast.DuoPathStart
import MoulinHelped.Witness.NonzeroKey.KeyGeneration
import MoulinHelped.Witness.Packed.KeyNLate
import MoulinHelped.Witness.Packed.KeyNPass
import MoulinHelped.Witness.Runs.MoreKey
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed MoulinHelped.Packed.Wit
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {s : Pair}

theorem table_for (hG : G.Ok) {ρ : ℕ} (ht : (Task.keygen ρ : Task G).Ok) (δ : Row → ℕ → Pair) (s : Pair) : let t : Task G := .keygen ρ
    ∃ T : Table G, (∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) ∧ (∀ i j, T i j .online = 0) ∧ ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧
      ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sgKey s n := by
  intro t
  have hsig : t.plan.signs = 30984 := rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, h1, h2, hT⟩ := exists_totalsC shifts hG t ht rfl (planned G hG t ht rfl) δ fun n => if n < t.plan.signs then sgKey s n else 0
  obtain ⟨T', a, b, -, d, e⟩ := exists_kept shifts hG t ht rfl (planned G hG t ht rfl) δ T h1 fun k =>
    sgKey s (30984 + (k - 33)) - Find.totals t (own' t T δ) true k
  have hc : 5665 ≤ (t.plan.count t true).1 := by show 5665 ≤ 13171 + _; omega
  refine ⟨T', a, fun i j => (b i j .online nofun nofun).trans (h2 i j), not_bad_of t ht _ (fun n hn => ?_) fun c hc => ?_, fun n hn => ?_⟩
  · rw [d, hT n (by omega), if_pos hn]; exact sgKey_ne n
  · rw [d, hT _ (by omega), if_neg (by omega)]
  · by_cases l : n < 30984
    · rw [seen_sign _ l, d, hT n (by omega), if_pos (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 30984 + j := ⟨n - 30984, by omega⟩
      rw [seen_cube, e _ (by omega), Nat.add_sub_cancel_left, add_sub_cancel]

theorem key_start (hG : G.Ok) {ρ : ℕ} (ht : (Task.keygen ρ : Task G).Ok) (hne : (hon (Task.keygen ρ : Task G)).Nonempty)
    (hnb : 2 * #(hon (Task.keygen ρ : Task G)) ≤ G.maxRuns) (hR : 0 < G.maxKeys) (hB : 0 < G.maxBatches) (g : Oracles) (hs : InRange s)
    (hb' : bits (G.params ρ).row s = (true, true)) (K : Size) :
    ∃ (xs : List (Move G)) (key : KeyInfo) (w : World G) (z : State G) (c : ℕ → Vals), (PathN g Play.init xs (w, (z, false)) ∧ ∀ x ∈ xs, Threshold.Unnamed x) ∧
      Start (.batch (G.members ρ) key K) key w z ∧ (∀ y ∈ w.committed, y.2 = 0) ∧ key.committee = ρ ∧ Common.image (g (Ora.a key.rho)) s = key.t ∧
      cut (2944, 1280) (c 0) = keyAndGram (G.params ρ).row s ∧ TrueTags (c 0) ∧
      (∀ j ∈ G.members ρ \ G.corrupt, (j, key, curve (G.f ρ) c (G.point j)) ∈ z.stored ∧ (j, key) ∈ z.reports) ∧
      ∀ x ∈ z.stored, x.2.2 = curve (G.f ρ) c (G.point x.1) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT, hlate, hb, hsg⟩ := table_for hG ht δ s
  generalize htm : (Task.keygen ρ : Task G) = t at ht hne hnb hb hsg
  replace htm := htm.symm
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  set r := firstReplies t with hr
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by rw [htr]; exact ⟨rfl, empty_subset _⟩
  obtain ⟨N, κ, hN, -, hd, hmin⟩ := first_new planned hG t ht hn T δ r haud hb (program_sure_key t ρ htm _ hsg)
  have hcalm := calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1)
    (fun n hn' j hj => hmin n hn' j (mem_sdiff.1 hj).1)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, hi⟩ := hne
  let own (j : Party G) : OutputShares := (entryAt t T δ r [] n j κ).out + Pi.single .wideMask 0
  have hown : ∀ j, own j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j (t.padSet j) (own' t T δ j).streams .online) := fun j => by
    simp only [own, entryAt, own_ge_twoC t T δ r hT hN j, passed_zero (P := []) (by simp), Pi.zero_apply, add_zero,
      Pi.single_zero]
  have hz : KeyKeep t own s := key_out hG htm ht (agree_ownOf t T (dithOf t δ)) (replies_true t (own' t T δ) r fun _ => haud)
    (hd i (mem_sdiff.1 hi).1) hs (by rw [htm]; exact hb') hsg
    (sum_eq_zero fun j _ => padOver_late j _ _ fun i => ⟨hlate j i, hlate i j⟩) fun j _ => hown j
  obtain ⟨hnf, key, hhome, hT0, hst, hrep⟩ := key_stored g t (hon t) own (D t T δ r (n + 1)) hG ht hn hk ⟨i, hi⟩ hs hz
  obtain ⟨c, hc0, htt, hc⟩ := key_shared g t (hon t) own (D t T δ r (n + 1)) hG ht hn hk hs hz
  have hlc := lcalm_keyX t g _ sdiff_subset (hon_union _) own (D t T δ r (n + 1)) 9
    fun m hm j _ => fly_of_nofail t g _ _ _ hm j (hnf m hm j)
  subst htm
  have hen := enters_listG g ρ T δ r n (fun _ => κ) (fun _ => 0) (fun _ => Witness.wide_zero g)
    ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)) GameState.init.2
  obtain ⟨w, hy, hw, hl, hpw⟩ := Walks.early_walk g (.keygen ρ) T δ r (fun n => by simp only [r, firstReplies]; split_ifs <;> rfl) pins hδ ht ⟨i, hi⟩ hN
    hcalm (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1) World.empty GameState.init.2 false _ (fun j _ => rfl)
    (by simp only [World.empty, List.length_nil]; omega) (fun _ _ _ => hR) (by simp [World.empty]) (by simp [World.empty])
    (by simpa [World.empty] using firstReplies_nonce (.keygen ρ : Task G)) hen
  replace hl : w.runs.length = #(hon (Task.keygen ρ : Task G)) := by simpa [World.empty] using hl
  replace hpw : w.committed = [(rid₀ (.keygen ρ) T δ r, 0)] := by simpa [World.empty, passedAfter] using hpw
  obtain ⟨z', hp, hs', hf⟩ := Walks.late_rounds_walk g (.keygen ρ) (hon (.keygen ρ)) own (fun _ => 0) (D (.keygen ρ) T δ r (n + 1))
    (keyQ (.keygen ρ) (D (.keygen ρ) T δ r (n + 1))) [] (fun j => ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).idxOf j)
    (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hlc w false 9 0 _ le_rfl
    (lhalf_zeroG g ρ _ own _ { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r (n + 1)) (own j) j) } (List.nil_append _))
    (fun x hx => absurd hx List.not_mem_nil)
  have hrec : ∀ j ∈ hon (Task.keygen ρ : Task G), (j, key, curve (G.f ρ) c (G.point j)) ∈ z'.stored := fun j hj => by
    obtain ⟨sh, h⟩ := hst j
    have := hs'.recs j hj 8 (by simp) key _ h
    rwa [store_share g _ _ _ _ h, hc j (mem_sdiff.1 hj).1] at this
  obtain ⟨xs, hall⟩ := hy.trans g hp
  refine ⟨_, key, w, z', c, hall, ⟨fun j hj => ⟨_, hrec j hj⟩, ?_, hB, fun a ha => ?_, hw.named, tables_runs hall.1.1⟩,
    fun y hy => ?_, hhome, hT0, hc0, htt, fun j hj => ⟨hrec j hj, hs'.reports j hj 9 (by simp) key (hrep j)⟩, fun x hx => ?_⟩
  · show w.runs.length + #(hon (Task.keygen ρ : Task G)) ≤ _
    omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hsub : (hon (Task.keygen ρ : Task G)).image (numberedC (.keygen ρ) 0) ⊆ range #(hon (Task.keygen ρ : Task G)) := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj)
      rw [length_sort] at this
      simpa [numberedC] using this
    have heq := eq_of_subset_of_card_le hsub (by rw [card_range, card_image_of_injOn (numberedC_inj _ 0)])
    obtain ⟨j, hjm, hidx⟩ := mem_image.1 (heq ▸ mem_range.2 (hl ▸ hi))
    have := hw.runs j hjm
    rw [show numberedC (.keygen ρ) (World.empty : World G).runs.length j = i from hidx, List.getElem?_eq_getElem hi, Option.some_inj] at this
    rw [this, runAt_dg]
    simp [D, Task.cap]
  · rw [hpw] at hy; rw [List.mem_singleton.1 hy]
  · obtain h | ⟨hx1, m, sh, hm, e⟩ := hf x hx
    · exact absurd h List.not_mem_nil
    · rw [e, store_share g _ _ _ _ hm, hc _ (mem_sdiff.1 hx1).1]; rfl
end MoulinHelped.Fast.Witness
