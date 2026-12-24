import MoulinHelped.Adaptive.Witness.InBatchCut
import MoulinHelped.Proof.Blame.EarlyBase
import MoulinHelped.Witness.NonzeroKeyFast.All
/-! # A key and a batch of the static game, with the places of their runs -/
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed MoulinHelped.Packed.Wit
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {s : Pair}

theorem table_flat (hG : G.Ok) (hC : G.corrupt = ∅) {ρ : ℕ} (ht : (Task.keygen ρ : Task G).Ok) (δ : Row → ℕ → Pair) (s : Pair) : let t : Task G := .keygen ρ
    ∃ T : Table G, (∀ i j, T i j .online = 0) ∧ ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧
      (∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sgKey s n) ∧
      ∃ v, ∀ j ∈ t.parties, t.plan.points t j (own' t T δ j) true = cut (t.plan.count t true) v := by
  intro t
  have hsig : t.plan.signs = 30984 := rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by show _ ≤ _ + _ + 32 + _ + _; omega
  have hF := planned G hG t ht rfl
  obtain ⟨T, h1, -, hT⟩ := exists_plainC shifts hG t ht rfl hF δ fun n => if n < t.plan.signs then sgKey s n else 0
  let v : Vals := fun k => (sgKey s (30984 + (k - 33)), 0)
  obtain ⟨T', a, d, e⟩ := exists_flat' shifts hG hC t ht hF δ h1 v
  have hp (j) (hj : j ∈ t.parties) := e j ((mem_sort _).2 hj)
  have hk (n) : Find.totals t (own' t T' δ) true n = (cut (t.plan.count t true) v n).1 := by
    have sub : ∀ j ∈ t.core true, j ∈ G.members ρ := fun j hj =>
      (mem_sort _).1 (List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))).1
    have := through_Z_smul hG (ρ := ρ) (s := t.core true) sub (Find.core_card hG ht rfl true).ge (cut (t.plan.count t true) v)
    simp only [vanishing, hC, inter_empty, prod_empty, one_smul] at this
    rw [← congrArg (fun x : Vals => (x n).1) this, Find.totals]
    exact congrArg (fun x : Vals => (x n).1) (sum_congr rfl fun j hj => congrArg _ (hp j (sub j hj)))
  have hc : 5665 ≤ (t.plan.count t true).1 := by show 5665 ≤ 13171 + _; omega
  refine ⟨T', fun i j => (a i j).2, not_bad_of t ht _ (fun n hn => ?_) fun c hc => ?_, fun n hn => ?_, v, hp⟩
  · rw [d, hT n (by omega), if_pos hn]; exact sgKey_ne n
  · rw [d, hT _ (by omega), if_neg (by omega)]
  · by_cases l : n < 30984
    · rw [seen_sign _ l, d, hT n (by omega), if_pos (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 30984 + j := ⟨n - 30984, by omega⟩
      rw [seen_cube, hk, cut_fst, if_pos (by omega)]; simp only [v, Nat.add_sub_cancel_left]

theorem numbered_lt {t : Task G} {m : ℕ} (h : m + #(hon t) ≤ G.maxRuns) (j) :
    (if j ∈ hon t then .inl (numberedC t m j) else .inr 0 : ℕ ⊕ ℕ).elim (· < G.maxRuns) (· = 0) := by
  split_ifs with u
  exacts [(Nat.add_lt_add_left ((List.idxOf_lt_length_of_mem ((mem_sort _).2 u)).trans_eq (length_sort _)) m).trans_le h, rfl]
theorem key_placed (hG : G.Ok) (hC : G.corrupt = ∅) {ρ : ℕ} (ht : (Task.keygen ρ : Task G).Ok) (hne : (hon (Task.keygen ρ : Task G)).Nonempty)
    (hnb : 2 * #(hon (Task.keygen ρ : Task G)) ≤ G.maxRuns) (hR : 0 < G.maxKeys) (hB : 0 < G.maxBatches) (g : Oracles) (hs : InRange s)
    (hb' : bits (G.params ρ).row s = (true, true)) (K : Size) :
    ∃ (key : KeyInfo) (w : World G) (z : State G) (c : ℕ → Vals), Road g (40 * #(hon (Task.keygen ρ : Task G))) Play.init (w, (z, false)) ∧
      Start (.batch (G.members ρ) key K) key w z ∧ (∀ y ∈ w.committed, y.2 = 0) ∧ key.committee = ρ ∧ Common.image (g (Ora.a key.rho)) s = key.t ∧
      cut (2944, 1280) (c 0) = keyAndGram (G.params ρ).row s ∧ TrueTags (c 0) ∧
      (∀ j ∈ G.members ρ \ G.corrupt, (j, key, curve (G.f ρ) c (G.point j)) ∈ z.stored ∧ (j, key) ∈ z.reports) ∧
      (∀ x ∈ z.stored, x.2.2 = curve (G.f ρ) c (G.point x.1)) ∧ w.runs.length = #(G.members ρ \ G.corrupt) ∧
      (∀ a ∈ w.runs, a.wait = none ∧ a.transcript.task = .keygen ρ) ∧
      (∀ j ∈ G.members ρ \ G.corrupt, ∃ a ∈ w.runs[((G.members ρ \ G.corrupt).sort (· ≤ ·)).idxOf j]?, a.party = j) ∧
      ∀ i ∈ G.members ρ, ∀ j ∈ G.members ρ, ∀ k < 1280, (curve (G.f ρ) c (G.point i) k).2 = (curve (G.f ρ) c (G.point j) k).2 := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hlate, hb, hsg, v, hflat⟩ := table_flat hG hC ht δ s
  have hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0 := fun _ c h => absurd (hC ▸ h) (notMem_empty c)
  generalize htm : (Task.keygen ρ : Task G) = t at ht hne hnb hb hsg hflat
  replace htm := htm.symm
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  set r := firstReplies t with hr
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by rw [htr]; exact ⟨rfl, empty_subset _⟩
  obtain ⟨N, κ, hN, h30, hd, hmin⟩ := first_new planned hG t ht hn T δ r haud hb (program_sure_key t ρ htm _ hsg)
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
  have whole (i) (hi : i ∈ t.parties) (j) (hj : j ∈ t.parties) (k) (lt : k < 1280) : (curve t.f c (G.point i) k).2 = (curve t.f c (G.point j) k).2 := by
    obtain ⟨r₂, out, -, hκ, -⟩ := pass_sem planned hG ht hn (agree_ownOf t T (dithOf t δ)) (replies_true t (own' t T δ) r fun _ => haud) (hd i hi)
    have e (i) (hi : i ∈ t.parties) : (own i .tieMask k).2 = (cut (t.plan.count t true) v k).2 := by
      rw [hown, Pi.add_apply, Pi.single_eq_of_ne (show Output.tieMask ≠ .pad from nofun), add_zero, hκ]
      simp only [Plan.ended, htr, true_and, if_pos (show k < 1301 by omega), hflat i hi]
    rw [← hc i hi, ← hc j hj]
    simp only [shareOf, keyTagged, keyWithMasks, cut, cat, Pi.add_apply, Prod.snd_add, if_pos lt, if_pos (show k < 2608 by omega), if_pos (show k < 1312 by omega),
      e i hi, e j hj]
  subst htm
  have hen := enters_listG g ρ T δ r n (fun _ => κ) (fun _ => 0) (fun _ => Witness.wide_zero g)
    ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)) GameState.init.2
  obtain ⟨w, -, hy, hw, hl, hpw, -⟩ := early_cut g (.keygen ρ) T δ r (fun n => by
      simp only [r, firstReplies]; split_ifs
      exacts [⟨rfl, empty_subset _, numbered_lt (by omega)⟩, ⟨rfl, empty_subset _, fun _ => rfl⟩]) rfl hG hδ ht ⟨i, hi⟩
    hcalm (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1) World.empty GameState.init.2 false _ (fun j _ => rfl)
    (by simp only [World.empty, List.length_nil]; omega) (fun _ _ _ => hR) (by simp [World.empty]) (by simp [World.empty])
    (by simpa [World.empty] using firstReplies_nonce (.keygen ρ : Task G)) hen
  replace hl : w.runs.length = #(hon (Task.keygen ρ : Task G)) := by simpa [World.empty] using hl
  replace hpw : w.committed = [(rid₀ (.keygen ρ) T δ r, 0)] := by simpa [World.empty, passedAfter] using hpw
  obtain ⟨z', hp, hs', hf⟩ := late_rounds_road g (.keygen ρ) (hon (.keygen ρ)) own (fun _ => 0) (D (.keygen ρ) T δ r (n + 1))
    (keyQ (.keygen ρ) (D (.keygen ρ) T δ r (n + 1))) [] ht (fun _ j => ⟨i, _, κ, j, _, 0, _, hd i (mem_sdiff.1 hi).1, .inl (hown j)⟩) ⟨_, .inl rfl⟩ (fun j => ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).idxOf j)
    (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hlc w false 9 0 _ le_rfl
    (lhalf_zeroG g ρ _ own _ { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r (n + 1)) (own j) j) } (List.nil_append _))
    (fun x hx => absurd hx List.not_mem_nil)
  have hrec : ∀ j ∈ hon (Task.keygen ρ : Task G), (j, key, curve (G.f ρ) c (G.point j)) ∈ z'.stored := fun j hj => by
    obtain ⟨sh, h⟩ := hst j
    have := hs'.recs j hj 8 (by simp) key _ h
    rwa [store_share g _ _ _ _ h, hc j (mem_sdiff.1 hj).1] at this
  obtain ⟨xs, hall⟩ := (hy.trans hp).le (show _ ≤ 40 * #(hon (Task.keygen ρ : Task G)) from (add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  have each : ∀ a ∈ w.runs, a.wait = none ∧ a.transcript.task = .keygen ρ := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hsub : (hon (Task.keygen ρ : Task G)).image (numberedC (.keygen ρ) 0) ⊆ range #(hon (Task.keygen ρ : Task G)) := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj)
      rw [length_sort] at this
      simpa [numberedC] using this
    have heq := eq_of_subset_of_card_le hsub (by rw [card_range, card_image_of_injOn (numberedC_inj _ 0)])
    obtain ⟨j, hjm, hidx⟩ := mem_image.1 (heq ▸ mem_range.2 (hl ▸ hi))
    have := hw.runs j hjm
    rw [show numberedC (.keygen ρ) (World.empty : World G).runs.length j = i from hidx, List.getElem?_eq_getElem hi, Option.some_inj] at this
    rw [this, if_pos hjm]
    exact ⟨by simp only [Nat.add_sub_cancel, runAt, hd j (mem_sdiff.1 hjm).1]; rfl, by rw [runAt_dg]; rfl⟩
  refine ⟨key, w, z', c, ⟨xs, hall⟩, ⟨fun j hj => ⟨_, hrec j hj⟩, ?_, hB, fun a ha => by rw [(each a ha).2]; simp [Task.cap], hw.named, tables_runs hall.1.1⟩,
    fun y hy => ?_, hhome, hT0, hc0, htt, fun j hj => ⟨hrec j hj, hs'.reports j hj 9 (by simp) key (hrep j)⟩, fun x hx => ?_, hl, each,
    fun j hj => ⟨_, (congrArg (w.runs[·]?) (Nat.zero_add _).symm).trans (hw.runs j hj), runAt_seat ..⟩, whole⟩
  · show w.runs.length + #(hon (Task.keygen ρ : Task G)) ≤ _
    omega
  · rw [hpw] at hy; rw [List.mem_singleton.1 hy]
  · obtain h | ⟨hx1, m, sh, hm, e⟩ := hf x hx
    · exact absurd h List.not_mem_nil
    · rw [e, store_share g _ _ _ _ hm, hc _ (mem_sdiff.1 hx1).1]; rfl

variable (g : Oracles)
attribute [local irreducible] batchProgram in
theorem ready_placed {S : Finset (Party G)} {key : KeyInfo} {K : Size} {w₀ : World G} {s₀ : State G} {u : ℕ → Vals} {t : Task G}
    (htb : t = .batch S key K) (hne : (hon t).Nonempty) (hG : G.Ok) (ht : t.Ok) (hk : K.slots = 0) (hs : Start t key w₀ s₀)
    (hline : ∀ x ∈ s₀.stored, x.2.1 = key → x.2.2 = curve (G.f key.committee) u (G.point x.1)) (hP0 : ∀ y ∈ w₀.committed, y.2 = 0)
    {T : Table G} {δ : Row → ℕ → Pair} {N : ℕ} {κ : PrepResult G} (hδ : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support)
    (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hN : 1 < N) {r : ℕ → Broadcast G} (hr : r = batchRepliesC t w₀.runs.length)
    (hcalm : CalmC t T δ r N) (hd : ∀ j ∈ t.parties, Witness.after t j (L t T δ r N) = .done κ) :
    ∃ (w : World G) (s : State G) (Dr : Transcript G) (no : ℕ) (o : Party G → OutputShares) (c : ℕ → OutputShares) (p : ReadyBatch),
      Road g ((N + 3) * #(hon t)) (w₀, (s₀, false)) (w, (s, false)) ∧ Dr.task = t ∧ (w.committed.map (·.1))[no]? = some (rid₀ t T δ r) ∧
      (w.runs.length = w₀.runs.length + #(hon t) ∧ ∀ j ∈ hon t, w.runs[numberedC t w₀.runs.length j]? = some (runAt t T δ r N j)) ∧
      (w.tables.lookup (rid₀ t T δ r) = some T ∧ (G.corrupt = ∅ → (∃ xs, PathN g Play.init xs (w₀, (s₀, false))) → (∀ a ∈ w₀.runs, a.wait = none) →
        ∃ M, Cut g t (w₀, (s₀, false)) M (w, (s, false)) (rid₀ t T δ r) T)) ∧ (D t T δ r N).past <:+ Dr.past ∧
      (p.key = key ∧ p.A = g (Ora.a key.rho) ∧ (p.maskedKey = fun k => (cut (2816, 0) (c 0 .key - c 0 .keyMask) k).1) ∧
        p.image = fun τ => (κ.revealed τ).map fun x (k : Fin (6 * 256)) =>
          (((D t T δ r N).reply 4).word (1536 * τ + k)).2 + Common.image (g (Ora.a key.rho)) (rounded t x 0) k) ∧
      ∀ j ∈ hon t, update (o j) .pad 0 = curve t.f c (G.point j) ∧ o j .key = cut (2944, 1280) (curve t.f u (G.point j)) ∧
        (∀ x, x ≠ .key → o j x = (κ.out j (own' t T δ j) + Pi.single .pad (padOver j (t.padSet j) (own' t T δ j).streams .online) : OutputShares) x) ∧
        ∃ (i : ℕ) (a : OnlineRun G), s.runs[i]? = some a ∧ a.party = j ∧ a.transcript = Dr ∧ a.own = (no, keeperKeep t p o j) ∧ a.result = some (some p) := by
  subst htb
  have htk : (Task.batch S key K : Task G).slots = 0 := hk
  have hdg : ∀ j, (entryAt (.batch S key K) T δ r w₀.committed (N - 1) j κ).transcript = D (.batch S key K) T δ r N := by
    intro j
    have e : (entryAt (.batch S key K) T δ r w₀.committed (N - 1) j κ).transcript = (D (.batch S key K) T δ r (N - 1 + 1)).afterCommit := rfl
    rw [e, D_after (t := .batch S key K) htk, show N - 1 + 1 = N by omega]
  have hS : ∀ j, (entryAt (.batch S key K) T δ r w₀.committed (N - 1) j ((fun _ => κ) j)).transcript.task = .batch S key K :=
    fun j => by rw [hdg j]; rfl
  set l := (hon (Task.batch S key K)).sort (· ≤ ·) with hl
  set s₁ := enterAll T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ l s₀ with hs₁
  have hen := enters_batch g T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ hS l s₀ rfl
  have htakes : ∀ j ∈ hon (Task.batch S key K), (later G g).takes (.batch S key K) j (s₀, false) = true := by
    intro j hj
    obtain ⟨v, hv⟩ := hs.stored j hj
    have hjo : j ∈ (Task.batch S key K : Task G).parties := (mem_sdiff.1 hj).1
    simp only [later, State.share, if_pos hjo, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have hun : w₀.tables.lookup (rid₀ (.batch S key K) T δ r) = none := by
    apply lookup_none
    intro q hq hqe
    obtain ⟨a, ha, hrid⟩ := hs.tables q.1 (List.mem_map_of_mem hq)
    rw [hqe] at hrid
    simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
    obtain ⟨_, _, hrid⟩ := hrid
    have h1 := congrArg (·.1) hrid
    have hc := hs.kinds a ha
    simp only [rid₀] at h1
    rw [h1] at hc; exact hc rfl
  obtain ⟨w', mid, hp₁, hhalf, hlen', hpassed, hcut⟩ := early_cut g _ T δ r (fun n => by
      rw [hr, batchRepliesC]; split_ifs
      exacts [⟨rfl, empty_subset _, numbered_lt hs.room⟩, ⟨rfl, range_subset_range.2 (by decide), fun _ => rfl⟩, ⟨rfl, empty_subset _, fun _ => rfl⟩]) rfl hG hδ ht hne hcalm (fun _ => κ)
    (fun j hj => hd j (mem_sdiff.1 hj).1) w₀ s₀ false s₁ htakes hs.room
    (fun j _ _ => by
      rw [List.countP_eq_zero.2 fun a ha h => hs.kinds a ha (by have h' := of_decide_eq_true h; rw [h'.2]; rfl)]
      exact hs.batches)
    hs.named hun (hr ▸ batchRepliesC_nonce _ _) hen
  have hsh := share_curveC (t := .batch S key K) rfl hs.stored hline
  obtain ⟨c, hc⟩ := keep_linedC hG (.batch S key K) rfl ht hk hT hN hd hP0 hsh
  set own := ownC (keepB T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀) (Task.batch S key K : Task G).f c with hown
  have hA := ownC_key_m (.batch S key K) hc
  have hownH : ∀ j ∈ hon (Task.batch S key K), own j = keepB T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ j :=
    fun j hj => if_neg (mem_sdiff.1 hj).2
  set D₀ := D (.batch S key K) T δ r N with hD₀
  set q₀ : Party G → PostCommit G (Option ReadyBatch) := fun j => batchQ (.batch S key K) key D₀ κ.revealed j with hq₀
  have hcard : (Task.batch S key K : Task G).f + 1 ≤ #(Task.batch S key K : Task G).parties := by
    have h1 := ht.2.2.1.1
    have h2 : 2 * G.f key.committee + 1 ≤ G.minBatch key.committee := le_max_right _ _
    show G.f key.committee + 1 ≤ #S; omega
  have hne' : ∃ j ∈ hon (Task.batch S key K), True := ⟨hne.choose, hne.choose_spec, trivial⟩
  obtain ⟨hcalmL, -⟩ := batch_lateC g (.batch S key K) (hon (.batch S key K)) own hG key ht sdiff_subset
    (hon_union _) hne' hcard D₀ κ.revealed hA
  obtain ⟨p, hall, hpool⟩ := load_done g (.batch S key K) (hon (.batch S key K)) own key D₀ κ.revealed hG ht hcard hne' hA
  set no : Party G → ℕ := fun j => (entryAt (.batch S key K) T δ r w₀.committed (N - 1) j κ).runNo with hno
  set d : Party G → ℕ := fun j => s₀.runs.length + l.idxOf j with hd'
  have hdi : Set.InjOn d (hon (Task.batch S key K)) := fun a ha b hb h =>
    (List.idxOf_inj ((mem_sort _).2 ha)).1 (by simpa [d] using h)
  obtain ⟨-, -, hruns1, -, hnew1⟩ := enterAll_facts T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ l s₀ rfl
  have hq0 : ∀ j, lq g (.batch S key K) (hon (.batch S key K)) own q₀ 0 j = q₀ j ∧
      (lateAt g (.batch S key K) (hon (.batch S key K)) own q₀ 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -⟩ := batchQ_fly (.batch S key K) key D₀ κ.revealed j
    simp only [lq, lateAt, q₀, hf]; exact ⟨rfl, rfl⟩
  have hs0 : LHalf g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ d 0 ∅ s₁ := by
    refine ⟨fun j hj => ?_, fun i hi m hm f k hf hie => ?_, fun i _ m hm key' sh h => ?_, fun i _ m hm key' h => ?_⟩
    · have hidx : l.idxOf j < l.length := List.idxOf_lt_length_of_mem ((mem_sort _).2 hj)
      simp only [notMem_empty, if_false]
      rw [hruns1, List.getElem?_append_right (by simp [d]), show d j - s₀.runs.length = l.idxOf j by simp [d],
        List.getElem?_map, List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
      simp only [Option.map_some, lrun, (hq0 j).1, hdg, hownH j hj]; rfl
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hq0 i).1] at hf
      have := hnew1 i ((mem_sort _).2 hi) ((i, D₀, (f.body (own i)).entry))
      apply this
      simp only [batchTags, hdg, show batchQ (.batch S key K) key D₀ κ.revealed i = .send f k from hf, if_pos hie,
        hownH i hi]
      exact List.mem_singleton_self _
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hq0 i).2] at h; simp at h
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hq0 i).2] at h; simp at h
  have hkeep : ∀ j, keepB T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ j = update
      (κ.out j (own' (.batch S key K) T δ j) + Pi.single .pad (padOver j ((Task.batch S key K : Task G).padSet j)
        (own' (.batch S key K) T δ j).streams .online)) .key (cut (2944, 1280) ((s₀.share (.batch S key K) j).getD 0)) := fun j => by
    simp only [keepB, entryAt, own_ge_twoC _ T δ r hT (show 2 ≤ N - 1 + 1 by omega) j htk,
      passed_zero hP0, Pi.zero_apply, add_zero]
  obtain ⟨s₃, hp₂, hs₄, -⟩ := late_rounds_road g _ _ own no D₀ q₀ s₁.stored ht
    (fun e j => ⟨_, _, κ, j, _, _, _, hd _ (mem_sdiff.1 hne.choose_spec).1, .inr ((if_neg (e ▸ notMem_empty j)).trans (hkeep j))⟩) ⟨_, .inr ⟨_, _, rfl⟩⟩
    d hdi hcalmL w' false 2 0 s₁ le_rfl hs0 fun _ => .inl
  obtain ⟨i₀, hi₀⟩ := hne
  refine ⟨w', s₃, Dl g (.batch S key K) (hon (.batch S key K)) own D₀ q₀ 2, no i₀, own, c, p,
    (hp₁.trans hp₂).le (add_mul ..).ge, by rw [Dl_t]; rfl, ?_, ⟨hlen', fun j hj => ?_⟩,
    ⟨hhalf.table (.inr ⟨i₀, hi₀⟩), fun a b c => ⟨mid, (hcut a b c).more hp₂.choose_spec.1 rfl⟩⟩, More.Dl_suffix g _ _ own D₀ q₀ 2, hpool, fun j hj => ⟨by rw [hownH j hj]; exact hc j hj,
      by rw [hownH j hj, hkeep, update_self, hsh j hj]; rfl,
      fun x h1 => by rw [hownH j hj, hkeep, update_of_ne h1],
      d j, lrun g _ _ own no D₀ q₀ 2 j, by simpa using hs₄.runs j hj, (lrun_seat g _ _ own no D₀ q₀ 2 j).1,
      (lrun_seat g _ _ own no D₀ q₀ 2 j).2.2, lrun_ready (no := no) (D₀ := D₀) (M := 2)
        (fun m hm => by obtain ⟨f', k', h', -⟩ := hcalmL.fly m hm j hj; exact ⟨f', k', h'⟩) (hall j), ?_⟩⟩
  · rw [hpassed]
    refine List.getElem?_idxOf ?_
    unfold passedAfter; split_ifs with h
    exacts [lookup_isSome_iff.1 h, by simp]
  · have h := hhalf.runs j hj
    rw [if_pos hj, show N - 1 + 1 = N by omega] at h
    exact h
  · have h : lq g (.batch S key K) (hon (.batch S key K)) own q₀ 2 j = _ := hall j
    simp only [lrun, h, settleRun]; rfl
end MoulinHelped.Fast.Witness
