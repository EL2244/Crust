import MoulinHelped.Threshold.Proof.Unnamed.FastPath
import MoulinHelped.Witness.Correct.FullReady
import MoulinHelped.Witness.Fast.DuoPathCalm
import MoulinHelped.Witness.Fast.DuoPathN
import MoulinHelped.Witness.Fast.DuoPathOwn
import MoulinHelped.Witness.Fast.DuoPathVal
import MoulinHelped.Witness.Fast.Ready
import MoulinHelped.Witness.Fast.VerLoad
import MoulinHelped.Witness.Fast.VerPlain
import MoulinHelped.Witness.NonzeroKeyOnBytes.Values
open Common MoulinMajority MoulinMajority.Check MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem load_done (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (key : KeyInfo) (D₀ : Transcript G)
    (told : ℕ → Option (ℕ → Moulin.Fp)) (hG : G.Ok) (ht : t.Ok) (hcard : t.f + 1 ≤ #t.parties) (hS : ∃ j ∈ S, True) {A : ℕ → Vals}
    (hA : ∀ j ∈ t.parties, own j .key - own j .keyMask = curve t.f A (G.point j)) :
    ∃ p, (∀ j, lq g t S own (fun j => batchQ t key D₀ told j) 2 j = .done (some p)) ∧ p.key = key ∧ p.A = g (Ora.a key.rho) ∧
      (p.maskedKey = fun k => (cut (2816, 0) (A 0) k).1) ∧ p.image = fun τ => (told τ).map fun x (k : Fin (6 * 256)) =>
        ((D₀.reply 4).word (1536 * τ + k)).2 + Common.image (g (Ora.a key.rho)) (rounded t x 0) k := by
  obtain ⟨p, hp, h1', h2', -⟩ := load_doneA g t S own key D₀ told hG ht hcard hS hA
  choose c k hc hL h1 hk using load_oneC g t S own key D₀ told hS hA
  obtain ⟨j, -⟩ := hS
  have hinj : Set.InjOn G.point (t.parties : Set (Party G)) := (point_injOn hG t.committee).mono ht.1
  have hle : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (point_le hG a).2
  have hnsp : ¬ lateSpread S (lq g t S own (fun j => batchQ t key D₀ told j) 1) := by
    rintro ⟨i, -, m, k', hm, hs⟩
    rw [h1 i] at hm; obtain ⟨rfl, -⟩ := PartySteps.send.inj hm; exact absurd hs (by simp [Witness.listSent])
  have hc0 : ∀ i, c i 0 = codeword t.f (cut (2816, 0) (A 0)) (G.point i) := fun i =>
    spread_own hinj hle (hc i) (K := t.parties) subset_rfl hcard (2816, 0) A (G.point i) (fun j' hj' => hL i j' hj')
  have hL2 : ∀ i ∈ t.parties, lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 1) j i =
      cat (ceilDiv 2816 (t.f + 1), ceilDiv 0 (t.f + 1))
        (codeword t.f (cut (2816, 0) (A 0)) (G.point i)) (curve t.f (fun _ => (0 : Vals)) (G.point i)) := fun i hi => by
    simp only [lateGot, if_neg hnsp, lateView, honest, formReply, decide_eq_false hnsp, h1 i, Witness.listSent, curve_zero_vals]
    simp [hc0 i, hi]
  obtain ⟨c₂, hc₂⟩ := fit_of_curve fun i hi => (hL2 i hi).trans (by rw [symbols_eq, cat_curve])
  have hd := (spread_list hinj hle hc₂ subset_rfl hcard (2816, 0) (cut (2816, 0) (A 0)) (fun _ => 0) hL2).1
  have hj := hp j
  rw [lq_succ_of_fly g _ _ _ _ (h1 j), hk j] at hj
  refine ⟨p, hp, h1', h2', ?_, tail_image g t key _ told _ _ hj⟩
  rw [tail_d g t key _ told _ _ hj, hc₂, Option.getD_some]
  refine funext fun k => (congrArg (fun v : Vals => (v k).1) hd).trans ?_
  rw [cut_cut, min_self, min_self]

attribute [local irreducible] batchProgram Block.nonce in
theorem out₂ {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4) (hv : ∀ n < 27336, v true n = 0)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = sign₁ n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    (out.revealed 0).isSome ∧ read v (out.shared (.noise 0) 0) = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ (∀ j, read v (out.shared (.noise 0) (1 + j)) = hotOf 0 j) ∧
      (∀ g < 2816, read v (out.shared (.nonce 0) g) = ((30 : ℤ) : Moulin.Fp)) ∧ (∀ g, read v (out.shared (.cross 0) g) = 0) ∧
      (∀ g, read v (out.shared .keyMask g) = 0) ∧ (∀ g, read v (out.shared .pad g) = 0) ∧
      ∀ g < 4 + 1284 * 4, read v (out.shared .macKeys g) = v true (27336 + g) := by
  obtain ⟨ys, P, hP, hl⟩ := h _ (Prog.semBatch_of Prog.semCoins' r y 4 live v le_rfl (by norm_num) dvd_rfl hl)
  have hE : ∀ n < 62716 * 4, progSignAt y v n = if bit₁ n then 1 else -1 := fun n hn => progSign₁ (hy n hn).1 (hy n hn).2
  obtain ⟨-, htold, hcond, hval⟩ := hl fun n hn => by rw [hE n hn]; split <;> simp
  obtain ⟨hc, hg⟩ := coinOf₁ hE
  have hgood : goodOf ys 0 = 1 := by rw [(hcond.1 hP).2 0 (by norm_num), hg, if_pos (by norm_num)]
  have hsel : selOf ys 0 = some 0 := by simp [selOf, hgood]
  have ht : toldOf 4 ys 0 := ⟨by norm_num, by rw [hsel]; rfl⟩
  have hz : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).2 (.ofNat 4 0) = (coinC, 0) := by
    show (coinOf 4 (progSignAt y v) 0, (((selOf ys 0).elim 0 (gateVal 4 (progSignAt y v)) : ℕ) : Moulin.Fp)) = _
    rw [hc, hsel, Option.elim_some, hg, Nat.cast_zero]
  have hn : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).1.nonce = fun _ => 30 := funext (nonce₁ hE)
  have hm : mOf 4 v = 0 := funext fun k => by
    simp only [mOf, below, Pi.zero_apply]; split_ifs
    exacts [hv _ (by omega), rfl]
  have s (b k) : slot (0 : ℕ → Moulin.Fp) b k = 0 := by simp [slot, ntt]
  refine ⟨(htold 0).2 ht, ?_, fun j => ?_, fun g hg => ?_, fun g => ?_, fun g => ?_, fun g => ?_, fun g hg => ?_⟩
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hz, gn_coinC, add_zero]
  · rw [hval hP, add_comm 1 j]; simp only [withSpare, batchFirst, if_pos ht, hz]
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hn, flat, modP, Moulin.Proof.slice, nth_eq]
    split_ifs <;> first | rfl | omega
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hm, s, mul_zero, sum_const_zero, below, ite_self]
  · rw [hval hP]; simp only [withSpare, batchFirst, hm, Pi.zero_apply]
  · rw [hval hP]; rfl
  · rw [hval hP]; simp only [withSpare, spareOf, below, if_pos hg]

abbrev tD (key : KeyInfo) : Task duo0 := .batch (duo0.members 0) key sizeD
def vD : Vals := fun n => (if n < 27336 ∨ 27341 ≤ n ∧ n ≤ 27343 then 0 else 1, if n < 22528 then (v₁ n).2 else 1)
theorem on0 (j : Party duo0) : j ∈ duo0.members 0 := by rw [duo0_on0]; exact mem_univ j
theorem honD (key : KeyInfo) (j : Party duo0) : j ∈ hon (tD key) := mem_sdiff.2 ⟨on0 j, notMem_empty j⟩
theorem tD_rounders (key : KeyInfo) : (tD key).rounders = univ := by
  simp only [Task.rounders, show (tD key).holders = univ from duo0_on0, Fin.sort_univ]
  rw [List.take_of_length_le (by simp [Task.f, duo0])]
  exact List.toFinset_finRange _
section
variable {key : KeyInfo} {T : Table duo0} (hr : ∀ i j, T i j .rounding = 0)
  (hp : ∀ j, (tD key).plan.points (tD key) j (own' (tD key) T δ₁ j) true = cut ((tD key).plan.count (tD key) true) vD)
include hr hp
omit hp in
theorem pad_round (j : Party duo0) : padOver j (tD key).rounders (own' (tD key) T δ₁ j).streams .rounding = 0 := by
  simp [padOver, own', ownOf, hr, Witness.nth_zero']
theorem share_low (i : Party duo0) {n : ℕ} (hn : n < 27336) : (tD key).plan.additiveShare (tD key) i (own' (tD key) T δ₁ i) n = 0 := by
  rw [Plan.additiveShare, Plan.weightedMask, Plan.cx_plain rfl, hp, pad_round hr]
  simp [cut, vD, hn]
theorem fields_sum (n : ℕ) :
    ∑ i ∈ (tD key).rounders, ((tD key).plan.roundingMessage (tD key) i (own' (tD key) T δ₁ i) n).2 = 0 := by
  by_cases hn : n < 2816 * 8
  swap
  · refine sum_eq_zero fun i hi => ?_
    rw [Plan.roundingMessage, if_pos hi]
    exact if_neg hn
  have one : ∑ i ∈ (tD key).rounders, (weightIn (tD key).rounders i).2 = 1 := by
    have := congrArg Prod.snd (sum_weightIn_deg (g := fun _ => (1 : Twin)) (F := 0) (s := (tD key).rounders) (ρ := 0) duo0_ok
      (fun j _ => on0 j) (by rw [tD_rounders, Finset.card_fin]; decide) ⟨fun m => if m = 0 then 1 else 0, fun e => by simp [curve]⟩)
    simpa only [smul_eq_mul, mul_one, Prod.snd_sum, Prod.snd_one] using this
  have e (i) (hi : i ∈ (tD key).rounders) : ((tD key).plan.roundingMessage (tD key) i (own' (tD key) T δ₁ i) n).2 =
      (if n % 2816 = 512 then 1 else 0) - (weightIn (tD key).rounders i).2 * if n % 2816 = 512 then 3 else 0 := by
    have d : (own' (tD key) T δ₁ i).dither (n / 2816) = dith (tD key).roundingRow := by
      show dithOf (tD key) δ₁ i _ = _
      rw [dithOf, if_pos ⟨hi, by show 4 ≠ 0; norm_num⟩, δ₁, nth_eq, dif_pos (by omega)]
    have b : both (after (2816 * (n / 2816)) ((tD key).plan.additiveShare (tD key) i (own' (tD key) T δ₁ i))) = both 0 :=
      Prod.ext (funext fun k => share_low hr hp i (by have := k.2; omega)) (funext fun k => share_low hr hp i (by have := k.2; omega))
    rw [Plan.roundingMessage, if_pos hi, pad_round hr, add_zero, Plan.weightedMask, Plan.cx_plain rfl, hp]
    refine (if_pos hn).trans ?_
    show ((flat ((tD key).plan.roundedShare _ _ _ _) _ : ℤ) : Fq) - _ * (if n < 5632 * 4 + (tD key).macCount.2 + 16 then (vD n).2 else _) = _
    rw [if_pos (by omega), Plan.roundedShare, rounded, b, d, ← rounded_dith key, vD]
    dsimp only
    rw [if_pos (show n < 22528 by omega)]
    rfl
  rw [sum_congr rfl e, sum_sub_distrib, ← sum_mul, one, one_mul, sum_const, tD_rounders, Finset.card_fin]
  split_ifs
  · show (3 : ℕ) • (1 : Fq) - 3 = 0; simp
  · simp
end

attribute [local irreducible] batchProgram in
theorem batch_ready (g : Oracles) {key : KeyInfo} (hkey : key.committee = 0) {w₀ : World duo0} {s₀ : State duo0} {u : ℕ → Vals}
    (hs : Start (tD key) key w₀ s₀) (hline : ∀ x ∈ s₀.stored, x.2.2 = curve 1 u (duo0.point x.1)) (hP0 : ∀ y ∈ w₀.committed, y.2 = 0) :
    ∃ (xs : List (Move duo0)) (w : World duo0) (s : State duo0) (Dr : Transcript duo0) (T : Table duo0) (r : ℕ → Broadcast duo0) (N no : ℕ)
      (κ : PrepResult duo0) (x : ℕ → Moulin.Fp) (pool : ReadyBatch) (V : OutputShares) (o : Party duo0 → OutputShares) (d : Party duo0 → ℕ) (a : Party duo0 → OnlineRun duo0),
      (PathN g (w₀, (s₀, false)) xs (w, (s, false)) ∧ ∀ x ∈ xs, Threshold.Unnamed x) ∧ Dr.task = tD key ∧ (D (tD key) T δ₁ r N).past <:+ Dr.past ∧ (∀ n, (r n).word = 0) ∧ 3 ≤ N ∧
      (w.committed.map (·.1))[no]? = some (rid₀ (tD key) T δ₁ r) ∧ w.tables.lookup (rid₀ (tD key) T δ₁ r) = some T ∧
      (∀ j, runAt (tD key) T δ₁ r N j ∈ w.runs ∧ (runAt (tD key) T δ₁ r N j).result = some κ) ∧ κ.revealed 0 = some x ∧ (∀ k < 2816, x k = 30) ∧
      (∀ j, s.runs[d j]? = some (a j) ∧ (a j).party = j ∧ (a j).transcript = Dr ∧ (a j).result = some (some pool) ∧
        (a j).own = (no, keeperKeep (tD key) pool o j)) ∧
      pool.key = key ∧ pool.A = g (Ora.a key.rho) ∧ (pool.maskedKey = fun k => (cut (2816, 0) (cut (2944, 1280) (u 0) - V .keyMask) k).1) ∧
      (pool.image = fun τ => (κ.revealed τ).map fun x (k : Fin (6 * 256)) =>
        (((D (tD key) T δ₁ r N).reply 4).word (1536 * τ + k)).2 + Common.image (g (Ora.a key.rho)) (rounded (tD key) x 0) k) ∧
      (∀ j, o j .key = cut (2944, 1280) (curve 1 u (duo0.point j)) ∧ ∀ y, y ≠ .key → y ≠ .pad → o j y = V y) ∧ (∀ j, o j .pad = 0) ∧
      (∀ k < 4 + 1284 * 4, (V .macKeys k).1 = if 5 ≤ k ∧ k ≤ 7 then 0 else 1) ∧
      (∀ k, (V (.cross 0) k).1 = 0) ∧ (∀ k, (V .keyMask k).1 = 0) ∧ (∀ k < 2816, V (.nonce 0) k = (30, ((flat μ₁ k : ℤ) : Fq))) ∧
      (V (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ (∀ j, (V (.noise 0) (1 + j)).1 = hotOf 0 j) ∧
      (∀ n, ∑ i ∈ (tD key).rounders, ((tD key).plan.roundingMessage (tD key) i (own' (tD key) T δ₁ i) n).2 = 0) ∧
      ∀ i, ∀ n < 27336, (tD key).plan.additiveShare (tD key) i (own' (tD key) T δ₁ i) n = 0 := by
  have hG := duo0_ok
  have ht : (tD key).Ok := duo0_tb_ok key hkey
  have hne : (hon (tD key)).Nonempty := duo0_hon_ne
  have hF := planned _ hG _ ht rfl
  have hlen : (tD key).plan.signs + (tD key).plan.masks + 24 ≤ ((tD key).plan.count (tD key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T₀, hplain, -, hT₀⟩ := exists_plainC shifts hG (tD key) ht rfl hF δ₁ fun n => if n < (tD key).plan.signs then sign₁ n else 0
  obtain ⟨T, hrl, hsame, hkept⟩ := exists_flat' shifts hG rfl (tD key) ht hF δ₁ hplain vD
  have hr (i j) := (hrl i j).1
  have hlate (i j) := (hrl i j).2
  have hp (j) := hkept j ((mem_sort _).2 (on0 j))
  have hT : ∀ j c, c ∈ duo0.corrupt → T j c = 0 ∧ T c j = 0 := fun _ c h => absurd h (notMem_empty c)
  have htot : ∀ n < (tD key).plan.signs, Find.totals (tD key) (own' (tD key) T δ₁) false n = sign₁ n := fun n hn => by
    rw [hsame, hT₀ n (by omega), if_pos hn]
  have hk (n) : Find.totals (tD key) (own' (tD key) T δ₁) true n = (cut ((tD key).plan.count (tD key) true) vD n).1 := by
    have := through_Z_smul hG (ρ := 0) (s := (tD key).core true) (fun j _ => on0 j) (Find.core_card hG ht rfl true).ge
      (cut ((tD key).plan.count (tD key) true) vD)
    simp only [vanishing, show duo0.corrupt = ∅ from rfl, inter_empty, prod_empty, one_smul] at this
    simp only [Find.totals, hp, this]
  have hk0 (n) (hn : n < 27336) : Find.totals (tD key) (own' (tD key) T δ₁) true n = 0 := by rw [hk]; simp [cut, vD, hn]
  have hb : ¬ Find.Bad (tD key) (Find.totals (tD key) (own' (tD key) T δ₁)) :=
    not_bad_of _ ht _ (fun n hn => by rw [htot n hn]; exact sign₁_ne n) fun c hc => by rw [hsame, hT₀ _ (by omega), if_neg (by omega)]
  set r := batchRepliesC (tD key) w₀.runs.length with hr'
  obtain ⟨N, κ, hN, -, hcalm, hd, -⟩ := batch_earlyC hG _ ht (show 0 < 4 by norm_num) rfl T δ₁ r hT (batchRepliesC_audit _ _ rfl) hb rfl
  have hdg : ∀ j, (entryAt (tD key) T δ₁ r w₀.committed (N - 1) j κ).transcript = D (tD key) T δ₁ r N := fun j => by
    have e : (entryAt (tD key) T δ₁ r w₀.committed (N - 1) j κ).transcript = (D (tD key) T δ₁ r (N - 1 + 1)).afterCommit := rfl
    rw [e, D_after (t := tD key) rfl, show N - 1 + 1 = N by omega]
  set l := (hon (tD key)).sort (· ≤ ·) with hl
  set s₁ := enterAll T δ₁ r (duo0.members 0) key sizeD w₀.committed (N - 1) (fun _ => κ) s₀ l s₀ with hs₁
  have hen := enters_batch g T δ₁ r (duo0.members 0) key sizeD w₀.committed (N - 1) (fun _ => κ) s₀ (fun j => by rw [hdg j]; rfl) l s₀ rfl
  have htakes : ∀ j ∈ hon (tD key), (later duo0 g).takes (tD key) j (s₀, false) = true := fun j hj => by
    obtain ⟨v, hv⟩ := hs.stored j hj
    simp only [later, State.share, if_pos (show j ∈ (tD key).parties from on0 j), Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have hun : w₀.tables.lookup (rid₀ (tD key) T δ₁ r) = none := by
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
  obtain ⟨w', hp₁, hhalf, -, hpassed⟩ := Walks.early_walk g _ T δ₁ r (fun n => by simp only [r, batchRepliesC]; split_ifs <;> rfl) pins δ₁_mem ht hne hN hcalm (fun _ => κ)
    (fun j hj => hd j (mem_sdiff.1 hj).1) w₀ s₀ false s₁ htakes hs.room
    (fun j _ _ => by
      rw [List.countP_eq_zero.2 fun a ha h => hs.kinds a ha (by have h' := of_decide_eq_true h; rw [h'.2]; rfl)]
      exact hs.batches)
    hs.named hun (batchRepliesC_nonce _ _) hen
  let i₀ : Party duo0 := ⟨0, by decide⟩
  have hA := agree_ownOf (tD key) T (dithOf (tD key) δ₁)
  obtain ⟨r₂, out, h2, hκ, hsq, hB, hgives, hsem⟩ := pass_sem planned hG ht rfl hA
    (replies_true (tD key) _ r (N := N) fun _ => batchRepliesC_audit _ _ rfl) (hd i₀ (on0 _))
  rw [show ∀ e live, (tD key).plan.program e live = batchProgram (tD key).row (cell true) e 4 live from fun _ _ => rfl] at hsem hgives
  have hlive : ∀ i, candidateOf (tD key) r₂ i < 2 * 4 := fun i => live_lt (tD key) r₂ (show 0 < 4 by norm_num) i rfl
  obtain ⟨htold, h0, hj, hnx, hu, hm, hpd, hgd⟩ := out₂ (r := (tD key).row) hlive hk0 (fun n hn => ⟨(hsq n hn).1, htot n hn⟩) hsem
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  have held (j y k) : (tD key).plan.eval (tD key) j (own' (tD key) T δ₁ j) (out.shared y k) =
      read (Find.totals (tD key) (own' (tD key) T δ₁)) (out.shared y k) := by
    unfold Plan.eval read
    refine hB y k _ _ fun b n hn => ?_
    cases b
    · simp at hn
    · rw [hp, hk]
  let V : OutputShares := κ.out i₀ (own' (tD key) T δ₁ i₀)
  have same (j) : κ.out j (own' (tD key) T δ₁ j) = V := by
    funext y k
    simp only [V, hκ, Plan.ended, held, hp]
  have V1 (y k) : (V y k).1 = read (Find.totals (tD key) (own' (tD key) T δ₁)) (out.shared y k) := by simp only [V, hκ, Plan.ended, held]
  set own := keepB T δ₁ r (duo0.members 0) key sizeD w₀.committed (N - 1) (fun _ => κ) s₀ with hown
  have hsh := share_curveC (t := tD key) rfl hs.stored fun x hx _ => hline x hx
  have hkeep (j) : own j = update (V + Pi.single .pad (padOver j univ (own' (tD key) T δ₁ j).streams .online)) .key
      (cut (2944, 1280) (curve 1 u (duo0.point j))) := by
    simp only [own, keepB, entryAt, own_ge_twoC (tD key) T δ₁ r hT (show 2 ≤ N - 1 + 1 by omega) j rfl, passed_zero hP0, Pi.zero_apply, add_zero,
      same, hsh j (honD key j), show (tD key).padSet j = univ from duo0_on0]
  have off (j y) (h1 : y ≠ .key) (h2 : y ≠ .pad) : own j y = V y := by
    rw [hkeep, update_of_ne h1, Pi.add_apply, Pi.single_eq_of_ne h2, add_zero]
  have hAk : ∀ j ∈ (tD key).parties, own j .key - own j .keyMask =
      curve (tD key).f (fun m => cut (2944, 1280) (u m) - if m = 0 then V .keyMask else 0) (duo0.point j) := fun j _ => by
    rw [off j .keyMask nofun nofun, hkeep, update_self, cut_curveC]
    show _ = curve 1 _ _
    simp [curve, sum_range_succ, smul_sub]
  set D₀ := D (tD key) T δ₁ r N with hD₀
  set q₀ : Party duo0 → PostCommit duo0 (Option ReadyBatch) := fun j => batchQ (tD key) key D₀ κ.revealed j with hq₀
  have hcard : (tD key).f + 1 ≤ #(tD key).parties := by
    rw [show (tD key).parties = univ from duo0_on0, Finset.card_fin]; exact show 1 + 1 ≤ 3 by norm_num
  have hne' : ∃ j ∈ hon (tD key), True := ⟨i₀, honD key _, trivial⟩
  obtain ⟨hcalmL, -⟩ := batch_lateC g (tD key) (hon (tD key)) own hG key ht sdiff_subset (hon_union _) hne' hcard D₀ κ.revealed hAk
  obtain ⟨p, hall, hpk, hpA, hpd', hpim⟩ := load_done g (tD key) (hon (tD key)) own key D₀ κ.revealed hG ht hcard hne' hAk
  set no : Party duo0 → ℕ := fun j => (entryAt (tD key) T δ₁ r w₀.committed (N - 1) j κ).runNo with hno
  set d : Party duo0 → ℕ := fun j => s₀.runs.length + l.idxOf j with hd'
  have hdi : Set.InjOn d (hon (tD key)) := fun a ha b hb h => (List.idxOf_inj ((mem_sort _).2 ha)).1 (by simpa [d] using h)
  obtain ⟨-, -, hruns1, -, hnew1⟩ := enterAll_facts T δ₁ r (duo0.members 0) key sizeD w₀.committed (N - 1) (fun _ => κ) s₀ l s₀ rfl
  have hq0 : ∀ j, lq g (tD key) (hon (tD key)) own q₀ 0 j = q₀ j ∧ (lateAt g (tD key) (hon (tD key)) own q₀ 0 j).1 = [] := fun j => by
    obtain ⟨f, k, hf, -⟩ := batchQ_fly (tD key) key D₀ κ.revealed j
    simp only [lq, lateAt, q₀, hf]; exact ⟨rfl, rfl⟩
  have hs0 : LHalf g (tD key) (hon (tD key)) own no D₀ q₀ d 0 ∅ s₁ := by
    refine ⟨fun j hj => ?_, fun i hi m hm f k hf hie => ?_, fun i _ m hm key' sh h => ?_, fun i _ m hm key' h => ?_⟩
    · have hidx : l.idxOf j < l.length := List.idxOf_lt_length_of_mem ((mem_sort _).2 hj)
      simp only [notMem_empty, if_false]
      rw [hruns1, List.getElem?_append_right (by simp [d]), show d j - s₀.runs.length = l.idxOf j by simp [d],
        List.getElem?_map, List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
      simp only [Option.map_some, lrun, (hq0 j).1, hdg]; rfl
    all_goals simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    · rw [(hq0 i).1] at hf
      apply hnew1 i ((mem_sort _).2 hi) ((i, D₀, (f.body (own i)).entry))
      simp only [batchTags, hdg, show batchQ (tD key) key D₀ κ.revealed i = .send f k from hf, if_pos hie]
      exact List.mem_singleton_self _
    · rw [(hq0 i).2] at h; simp at h
    · rw [(hq0 i).2] at h; simp at h
  obtain ⟨s₃, hp₂, hs₃, -⟩ := Walks.late_rounds_walk g _ _ own no D₀ q₀ s₁.stored d hdi hcalmL w' false 2 0 s₁ le_rfl hs0 fun _ => .inl
  obtain ⟨xs, hall'⟩ := hp₁.trans g hp₂
  have hkept (j) : (lrun g (tD key) (hon (tD key)) own no D₀ q₀ 2 j).result = some (some p) := by
    have h : lq g (tD key) (hon (tD key)) own q₀ 2 j = .done (some p) := hall j
    simp only [lrun, h, settleRun]; rfl
  have hN3 : 3 ≤ N := by
    have : 2 < (L (tD key) T δ₁ r N).length := (List.getElem?_eq_some_iff.1 h2).1
    rwa [L_length] at this
  refine ⟨_, w', s₃, Dl g _ _ own D₀ q₀ 2, T, r, N, no i₀, κ, x, p, V, own, d, fun j => lrun g _ _ own no D₀ q₀ 2 j,
    hall', by rw [Dl_t]; rfl, Dl_suffix g _ _ own D₀ q₀ 2,
    fun n => by simp only [r, batchRepliesC]; split_ifs <;> rfl, hN3, ?_, hhalf.table (.inr hne), fun j => ⟨?_, ?_⟩, by rw [hκ]; exact hx,
    fun k hk => ?_, fun j => ⟨by simpa using hs₃.runs j (honD key j), (lrun_seat g _ _ own no D₀ q₀ 2 j).1,
      (lrun_seat g _ _ own no D₀ q₀ 2 j).2.2, hkept j, lrun_ready (no := no) (D₀ := D₀) (M := 2)
        (fun m hm => by obtain ⟨f', k', h', -⟩ := hcalmL.fly m hm j (honD key j); exact ⟨f', k', h'⟩) (hall j)⟩,
    hpk, hpA, hpd', hpim, fun j => ⟨by rw [hkeep, update_self], off j⟩, fun j => ?_, fun k c => ?_, fun k => (V1 ..).trans (hu k), fun k => (V1 ..).trans (hm k),
    fun k hk => Prod.ext ((V1 ..).trans ((hnx k hk).trans (by norm_num))) ?_, (V1 ..).trans h0, fun j => (V1 ..).trans (hj j),
    fields_sum hr hp, fun i n => share_low hr hp i⟩
  · rw [hpassed]
    refine List.getElem?_idxOf ?_
    unfold passedAfter; split_ifs with h
    exacts [lookup_isSome_iff.1 h, by simp]
  · have h := hhalf.runs j (honD key j)
    rw [if_pos (honD key j), show N - 1 + 1 = N by omega] at h
    exact List.mem_of_getElem? h
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact runAt_kept (hd j (on0 j))
  · have h := hnx k hk
    have := hlive 0
    rw [hgives _ (batching_told _ _ _ _ _) 0 x hx k hk, Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    exact (zero_add _).symm.trans ((congrArg (· + x k) (hk0 _ (by omega)).symm).trans (h.trans (by norm_num)))
  · have z : V .pad = 0 := funext fun k => Prod.ext ((V1 ..).trans (hpd k)) (by simp only [V, hκ, Plan.ended]; rfl)
    rw [hkeep, update_of_ne (show Output.pad ≠ .key from nofun), Pi.add_apply, z, Pi.single_eq_same, zero_add]
    simp [padOver, own', ownOf, hlate, Witness.nth_zero']
  · have e : ((tD key).plan.count (tD key) true).1 = 6130 * 4 + 2816 + (4 + 1284 * 4) + 8 := rfl
    rw [V1, hgd k c, hk, cut_fst, if_pos (by omega)]
    exact if_congr (by omega) rfl rfl
  · have := hlive 0
    simp only [V, hκ, Plan.ended, htold, true_and, hp, flat_μ₁, if_pos hk]
    refine (if_pos (show _ < 5632 * 4 + (tD key).macCount.2 + 16 by omega)).trans ?_
    simp only [vD, v₁, if_pos (show 2816 * candidateOf (tD key) r₂ 0 + k < 22528 by omega), show (2816 * candidateOf (tD key) r₂ 0 + k) % 2816 = k by omega]
    split_ifs <;> simp
end MoulinHelped.Fast.Witness
