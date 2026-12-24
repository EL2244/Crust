import MoulinHelped.Threshold.Proof.Unnamed.FastPath
import MoulinHelped.Witness.Packed.KeyN
/-! # Key generation by moves whose replies name no message -/
open Moulin.Engine
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness.Walks
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open MoulinHelped.Witness MoulinHelped.Witness.More
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem key_walk_of (hG : G.Ok) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hne : (hon t).Nonempty)
    (hnb : #(hon t) ≤ G.maxRuns) (hR : 0 < G.maxKeys) (T : Table G) (δ : Row → ℕ → Pair)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hlate : ∀ i j, T i j .online = 0)
    (hb : ¬ Find.Bad t (Find.totals t (own' t T δ))) (hsg : ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg0 n)
    (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) :
    ∃ (n : ℕ) (key : KeyInfo) (w : World G) (s : State G),
      Walk g Play.init (w, (s, false)) ∧ More.Keyed g t T δ n key w s := by
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  set r := firstReplies t with hr
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by rw [htr]; exact ⟨rfl, empty_subset _⟩
  obtain ⟨N, κ, hN, -, hd, hmin⟩ := first_new planned hG t ht hn T δ r haud hb
    (program_sure_make t ρ htm _ fun n h1 h2 => (hsg n h2).trans (sg0_gate n h1))
  have hcalm := calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1)
    (fun n hn' j hj => hmin n hn' j (mem_sdiff.1 hj).1)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, hi⟩ := hne
  let own (j : Party G) : OutputShares := (entryAt t T δ r [] n j κ).out + Pi.single .wideMask 0
  have hown : ∀ j, own j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j (t.padSet j) (own' t T δ j).streams .online) := fun j => by
    simp only [own, entryAt, own_ge_twoC t T δ r hT hN j, passed_zero (P := []) (by simp), Pi.zero_apply, add_zero,
      Pi.single_zero]
  have hz : ZeroKeep t own := zero_out G t ρ _ _ i κ _ own hG htm ht (agree_ownOf t T (dithOf t δ))
    (replies_true t (own' t T δ) r fun _ => haud) (hd i (mem_sdiff.1 hi).1) hsg
    (sum_eq_zero fun j _ => padOver_late j _ _ fun i => ⟨hlate j i, hlate i j⟩) fun j _ => hown j
  have hnf := (late_goes G g t (hon t) own (D t T δ r (n + 1)) hG ht hn hk ⟨i, hi⟩ hA hz).nofail
  obtain ⟨key, hhome, hno, hT0, hst, hrep⟩ := store_T g t (hon t) own (D t T δ r (n + 1)) hG ht hn ⟨i, hi⟩ hA hz
  obtain ⟨c, hc0, htt, hc⟩ := share_zero g t (hon t) own (D t T δ r (n + 1)) hG ht hn hz
  have hlc := lcalm_keyX t g _ sdiff_subset (hon_union _) own (D t T δ r (n + 1)) 9
    fun m hm j _ => fly_of_nofail t g _ _ _ hm j (hnf m hm j)
  subst htm
  have hen := enters_listG g ρ T δ r n (fun _ => κ) (fun _ => 0) (fun _ => Witness.wide_zero g)
    ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)) GameState.init.2
  obtain ⟨w, hy, hw, hl, hpw⟩ := early_walk g (.keygen ρ) T δ r (fun n => by simp only [r, firstReplies]; split_ifs <;> rfl) pins hδ ht ⟨i, hi⟩ hN
    hcalm (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1) World.empty GameState.init.2 false _ (fun j _ => rfl) (by simpa [World.empty] using hnb)
    (fun _ _ _ => hR) (by simp [World.empty]) (by simp [World.empty])
    (by simpa [World.empty] using firstReplies_nonce (.keygen ρ : Task G)) hen
  replace hl : w.runs.length = #(hon (Task.keygen ρ : Task G)) := by simpa [World.empty] using hl
  replace hpw : w.committed = [(rid₀ (.keygen ρ) T δ r, 0)] := by simpa [World.empty, passedAfter] using hpw
  obtain ⟨s, hp, hs, hf⟩ := late_rounds_walk g (.keygen ρ) (hon (.keygen ρ)) own (fun _ => 0) (D (.keygen ρ) T δ r (n + 1))
    (keyQ (.keygen ρ) (D (.keygen ρ) T δ r (n + 1))) [] (fun j => ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).idxOf j)
    (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hlc w false 9 0 _ le_rfl
    (lhalf_zeroG g ρ _ own _ { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r (n + 1)) (own j) j) } (List.nil_append _))
    (fun x hx => absurd hx List.not_mem_nil)
  have hrec : ∀ j ∈ hon (Task.keygen ρ : Task G), (j, key, curve (G.f ρ) c (G.point j)) ∈ s.stored := fun j hj => by
    have := hs.recs j hj 8 (by simp) key _ (hst j)
    rwa [hc j (mem_sdiff.1 hj).1] at this
  have hh : key.committee = ρ := hhome
  have hnames : ∀ w : World G, w.committed = [(rid₀ (.keygen ρ) T δ r, 0)] → ∀ j ∈ hon (Task.keygen ρ : Task G),
      MadeBy w key (runAt (.keygen ρ) T δ r (n + 1) j) := fun w hw j hj =>
    ⟨by rw [runAt_dg, hh]; rfl, by rw [runAt_kept (hd j (mem_sdiff.1 hj).1)]; rfl, _, rid_at (by omega) j, by rw [hw, hno]; rfl⟩
  have h2 : 2 ≤ n := (sound_at hG ht hn hT haud hw hl (hd i (mem_sdiff.1 hi).1)).1
  refine ⟨n, key, w, s, hy.trans g hp,
    h2, hw, hl, hpw, fun j hj => ?_, hnames _ hpw, hhome, hno, hT0,
      ⟨by rw [hh]; exact ⟨i, hi⟩, fun j hj => ?_,
      whole_tag _ hT0 hc0 htt (by rw [hh]; exact hrec)⟩, c, ⟨hc0, htt⟩, hrec, fun x hx => ?_⟩
  · rw [hh] at hj
    exact ⟨_, List.mem_of_getElem? (by simpa [show j ∈ hon (.keygen ρ) from hj] using hw.runs j hj), runAt_seat ..,
      hnames _ hpw j hj⟩
  · rw [hh] at hj
    exact hs.reports j hj 9 (by simp) key (hrep j)
  · obtain h | ⟨hx1, m, sh, hm, e⟩ := hf x hx
    · exact absurd h List.not_mem_nil
    · exact ⟨hx1, by rw [e, store_share g _ _ _ _ hm, hc _ (mem_sdiff.1 hx1).1]⟩
theorem key_walk (hG : G.Ok) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hne : (hon t).Nonempty)
    (hnb : #(hon t) ≤ G.maxRuns) (hR : 0 < G.maxKeys) {T : Table G} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (hT : Fit t δ T) :
    ∃ (n : ℕ) (key : KeyInfo) (w : World G) (s : State G),
      Walk Chain.table Play.init (w, (s, false)) ∧ More.Keyed Chain.table t T δ n key w s := by
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  refine key_walk_of hG t htm ht hne hnb hR T δ hδ hT.apart hT.late (not_bad_of t ht _ (fun n hn => ?_) fun c hc => ?_)
    (fun n hn => ?_) _ fun _ _ _ _ => rfl
  · rw [hT.signs n (by omega), if_pos hn]; exact sg0_ne n
  · rw [hT.signs _ (by omega), if_neg (by omega)]
  · exact hT.seen hsig (by omega) n hn
end MoulinHelped.Fast.Witness.Walks
