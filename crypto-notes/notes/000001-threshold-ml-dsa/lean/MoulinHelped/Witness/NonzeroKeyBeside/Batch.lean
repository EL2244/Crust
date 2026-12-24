import MoulinHelped.Witness.Fast.ReadyDuoC
import MoulinHelped.Witness.NonzeroKeyFast.Batch
/-! # The batch beside a corrupt party

The corrupt party has the point 1 and names streams 0, so its kept points are 0 and each sharing has degree 1. The
streams of the deposit between the two honest parties are 1. -/
open Common MoulinMajority MoulinMajority.Check MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem points_off (t : Task G) (δ : Row → ℕ → Pair) {T T' : Table G} (b : Bool) (h : ∀ i j u, u = .point b ∨ u = .deal b → T i j u = T' i j u)
    (j : Party G) : t.plan.points t j (own' t T δ j) b = t.plan.points t j (own' t T' δ j) b :=
  points_congr' t t.plan j b (fun i u e => ⟨h _ _ u e, h _ _ u e⟩) (funext fun i => congrFun
    (entry_congr' t t.plan i (o := own' t T δ i) (o' := own' t T' δ i) b fun l u e => h _ _ u e) j)
/-- A table moves so that the kept points of the honest parties gain v times the polynomial that vanishes at the corrupt ones. -/
theorem exists_lined (hS : Shifts) (hG : G.Ok) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅) (hF : t.plan.Fits t)
    (δ : Row → ℕ → Pair) (T : Table G) (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (v : Vals) :
    ∃ T' : Table G, (∀ j c, c ∈ G.corrupt → T' j c = 0 ∧ T' c j = 0) ∧ (∀ i j u, u ≠ .point true → u ≠ .deal true → T' i j u = T i j u) ∧
      (∀ j ∈ G.corrupt, t.plan.points t j (own' t T' δ j) true = t.plan.points t j (own' t T δ j) true) ∧ ∀ j ∈ t.dealtTo true, j ∉ G.corrupt → t.plan.points t j (own' t T' δ j) true =
        t.plan.points t j (own' t T δ j) true + vanishing t.committee j • cut (t.plan.count t true) v := by
  obtain ⟨shift, hu, hmove⟩ := hS G t true hG ht
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, (own' t T δ j).received, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) T v
  have same : ∀ i j u, u ≠ .point true → u ≠ .deal true → honestPart (T + shift v) i j u = T i j u := fun i j u h1 h2 => by
    unfold honestPart
    split_ifs with h
    · rcases h with h | h
      · rw [(hT j i h).2]
      · rw [(hT i j h).1]
    · show T i j u + shift v i j u = _
      rw [hu v i j u h1 h2, add_zero]
  have hhon : ∀ j ∉ G.corrupt, (own' t (honestPart (T + shift v)) δ j).streams = (S.holds (T + shift v) j).streams := by
    intro j hj; funext i
    by_cases hi : i ∈ G.corrupt <;> simp [SessionView.holds, own', ownOf, honestPart, S, hi, hj]
  have hbase : ∀ j, (own' t T δ j).streams = (S.holds T j).streams := by
    intro j; funext i
    by_cases hi : i ∈ G.corrupt
    · simp [SessionView.holds, own', ownOf, S, hi, (hT j i hi).1, (hT j i hi).2]
    · simp [SessionView.holds, own', ownOf, S, hi]
  have hcor : ∀ j ∈ G.corrupt, (own' t (honestPart (T + shift v)) δ j).streams = (own' t T δ j).streams := by
    intro j hj; funext i; simp [own', ownOf, honestPart, hj, (hT i j hj).1, (hT i j hj).2]
  have hhand : ∀ j, (own' t (honestPart (T + shift v)) δ j).received true = (own' t T δ j).received true := by
    intro j; funext i
    show t.plan.entry t i (own' t (honestPart (T + shift v)) δ i) true j = t.plan.entry t i (own' t T δ i) true j
    by_cases hi : i ∈ G.corrupt
    · rw [entry_congr t t.plan i (hcor i hi)]
    · rw [entry_congr t t.plan i (hhon i hi), (hpts i hi).1, entry_congr t t.plan i (hbase i)]
  have hland : t.land true = t.committee := by
    cases t with
    | reshare S key ρ => exact absurd hn (nonempty_iff_ne_empty.1 ht.2.2.2.2.2)
    | _ => rfl
  refine ⟨honestPart (T + shift v), fun j c hc => by simp [honestPart, hc], same,
    fun j hj => points_congr' t t.plan j true (fun i u _ => by rw [hcor j hj]; exact ⟨rfl, rfl⟩) (hhand j), fun j hjs hjC => ?_⟩
  rw [points_congr' t t.plan j (o' := S.holds (T + shift v) j) true (fun i u _ => by rw [hhon j hjC]; exact ⟨rfl, rfl⟩) (hhand j),
    (hpts j hjC).2 hjs, hland,
    points_congr' t t.plan j (o := S.holds T j) (o' := own' t T δ j) true (fun i u _ => by rw [hbase j]; exact ⟨rfl, rfl⟩) rfl]
theorem cut_snd (n : ℕ × ℕ) (v : Vals) (k : ℕ) : (cut n v k).2 = if k < n.2 then (v k).2 else 0 := rfl
theorem batching_pad {S : Type} [AddCommGroup S] [Module Moulin.Fp S] [One S] (r : Row) (kept e : ℕ → S) (K live) :
    (batchProgram r kept e K live).Gives fun out => out.shared .pad = 0 := by
  unfold batchProgram
  dsimp only
  exact gives_bind _ fun _ => .done rfl

abbrev tC (key : KeyInfo) : Task duoC := .batch (duoC.members 0) key sizeD
theorem onC (j : Party duoC) : j ∈ duoC.members 0 := by rw [duoC_on0]; exact mem_univ j
theorem honC (key : KeyInfo) {j : Party duoC} (h : j ∉ duoC.corrupt) : j ∈ hon (tC key) := mem_sdiff.2 ⟨onC j, h⟩
theorem bad_iff {j : Party duoC} : j ∈ duoC.corrupt ↔ j.val = 0 := by rw [duoC_C, mem_singleton, Fin.ext_iff]
theorem tC_rounders (key : KeyInfo) : (tC key).rounders = univ := by
  simp only [Task.rounders, show (tC key).holders = univ from duoC_on0, Fin.sort_univ]
  rw [List.take_of_length_le (by simp [Task.f, duoC])]
  exact List.toFinset_finRange _
theorem vanish_at (j : Party duoC) : vanishing 0 j = ((-j.val : ℤ) : Twin) := by
  rw [vanishing, duoC_on0, univ_inter, duoC_C, prod_singleton]
  refine Prod.ext ?_ ?_ <;> simp [duoC]
/-- A rounding party's weight times its value of the vanishing polynomial. -/
def weightC (i : Party duoC) : ℤ := if i.val = 0 then 0 else if i.val = 1 then 3 else -2
theorem weight_vanish (key : KeyInfo) (i : Party duoC) : weightIn (tC key).rounders i * vanishing 0 i = (weightC i : Twin) := by
  have p : (2 : Moulin.Fp) ≠ 0 := by decide +kernel
  have q : (2 : Fq) ≠ 0 := by decide +kernel
  rw [vanish_at, tC_rounders, weightIn, if_pos (mem_univ _), MoulinMajority.weight, ← prod_filter_ne, show ∀ f : Party duoC → Twin, ∏ b, f b = _ from
    fun f => Fin.prod_univ_three (M := Twin) f]
  obtain ⟨i, hi⟩ := i
  have : i < 3 := hi
  interval_cases i <;> refine Prod.ext ?_ ?_ <;> simp [duoC, weightC, Fin.ext_iff] <;> norm_num <;> field_simp <;> norm_num
section
variable {key : KeyInfo} {T : Table duoC} (hr : ∀ i j, T i j .rounding = 0) {i : Party duoC}
  (hp : (tC key).plan.points (tC key) i (own' (tC key) T (fun _ => 0) i) true = vanishing 0 i • cut ((tC key).plan.count (tC key) true) vB)
include hr hp
theorem beside_mask (n : ℕ) : (tC key).plan.weightedMask (tC key) i (own' (tC key) T (fun _ => 0) i) n +
    padOver i (tC key).rounders (own' (tC key) T (fun _ => 0) i).streams .rounding n = weightC i * cut ((tC key).plan.count (tC key) true) vB n := by
  have pad : padOver i (tC key).rounders (own' (tC key) T (fun _ => 0) i).streams .rounding = 0 := by simp [padOver, own', ownOf, hr, Witness.nth_zero']
  rw [pad, Plan.weightedMask, Plan.cx_plain rfl, hp, smul_smul, weight_vanish]
  simp
theorem beside_share {c k : ℕ} (hc : c < 8) (hk : k < 2816) :
    (tC key).plan.additiveShare (tC key) i (own' (tC key) T (fun _ => 0) i) (2816 * c + k) = weightC i * mask₂ k := by
  have e : ((tC key).plan.count (tC key) true).1 = 6130 * 4 + 2816 + (tC key).macCount.1 + 8 := rfl
  rw [Plan.additiveShare, beside_mask hr hp, Prod.fst_mul, cut_fst, if_pos (by omega)]
  simp only [vB, mask₂, show (2816 * c + k) % 2816 = k by omega, show 2816 * c + k < 22528 by omega, if_true]
  split_ifs <;> simp
theorem beside_field (n : ℕ) : ((tC key).plan.roundingMessage (tC key) i (own' (tC key) T (fun _ => 0) i) n).2 = 0 := by
  have hi : i ∈ (tC key).rounders := by rw [tC_rounders]; exact mem_univ _
  by_cases hn : n < 2816 * 8
  swap
  · rw [Plan.roundingMessage, if_pos hi]
    exact if_neg hn
  have d : (own' (tC key) T (fun _ => 0) i).dither = 0 := by simp [own', ownOf, dithOf]
  have e (w : ℤ) (hw : w = 0 ∨ w = 3 ∨ w = -2) :
      (((-(((q : ℕ) : Moulin.Fp) * ((196608 : ℕ) : Moulin.Fp)) * ((w : Moulin.Fp) * 30) - ((0 : ℤ) : Moulin.Fp)).valMinAbs : ℤ) : Fq) = w * 3 := by
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  have y : ((flat ((tC key).plan.roundedShare (tC key) i (own' (tC key) T (fun _ => 0) i) (n / 2816)) (n % 2816) : ℤ) : Fq) =
      weightC i * if n % 2816 = 512 then 3 else 0 := by
    have s (k) (hk : k < 2816) := beside_share hr hp (show n / 2816 < 8 by omega) hk
    have lt : n % 2816 < 2816 := Nat.mod_lt _ (by norm_num)
    generalize n % 2816 = k at lt
    rw [Plan.roundedShare, d]
    simp only [flat, nth_eq, rounded, residue, both, MoulinHelped.after, Pi.zero_apply, zero_add]
    split_ifs with h1 h2 h3 h4 h5
    · rw [s _ lt, mask₂, if_pos h2]; exact e _ (by unfold weightC; split_ifs <;> simp)
    · rw [s _ lt, mask₂, if_neg h2]; simp
    · omega
    · rw [show 1280 + (k - 1280) = k by omega, s _ lt, mask₂, if_neg (by omega)]; simp
    all_goals omega
  have pad : padOver i (tC key).rounders (own' (tC key) T (fun _ => 0) i).streams .rounding = 0 := by simp [padOver, own', ownOf, hr, Witness.nth_zero']
  have m := congrArg Prod.snd (beside_mask hr hp n)
  have e2 : ((tC key).plan.count (tC key) true).2 = 5632 * 4 + (tC key).macCount.2 + 16 := rfl
  rw [pad, Pi.zero_apply, add_zero, Prod.snd_mul, cut_snd, if_pos (by omega)] at m
  rw [Plan.roundingMessage, if_pos hi, pad, add_zero]
  refine (if_pos hn).trans ?_
  show ((flat ((tC key).plan.roundedShare _ _ _ _) _ : ℤ) : Fq) - ((tC key).plan.weightedMask _ _ _ n).2 = _
  rw [m, y]
  simp only [vB, show n < 22528 by omega, if_true]
  split_ifs <;> simp
end

attribute [local irreducible] batchProgram in
theorem batch_beside (g : Oracles) {key : KeyInfo} (hkey : key.committee = 0) {w₀ : World duoC} {s₀ : State duoC} {u : ℕ → Vals}
    (hs : Start (tC key) key w₀ s₀) (hline : ∀ x ∈ s₀.stored, x.2.2 = curve 1 u (duoC.point x.1)) (hP0 : ∀ y ∈ w₀.committed, y.2 = 0) :
    ∃ (xs : List (Move duoC)) (w : World duoC) (s : State duoC) (Dr : Transcript duoC) (T : Table duoC) (r : ℕ → Broadcast duoC) (N no : ℕ)
      (κ : PrepResult duoC) (x : ℕ → Moulin.Fp) (pool : ReadyBatch) (c : ℕ → OutputShares) (o : Party duoC → OutputShares) (d : Party duoC → ℕ)
      (a : Party duoC → OnlineRun duoC), let δ : Row → ℕ → Pair := fun _ => 0
      PathN g (w₀, (s₀, false)) xs (w, (s, false)) ∧ Dr.task = tC key ∧ (D (tC key) T δ r N).past <:+ Dr.past ∧ (∀ n, (r n).word = 0) ∧ 3 ≤ N ∧
      (w.committed.map (·.1))[no]? = some (rid₀ (tC key) T δ r) ∧ w.tables.lookup (rid₀ (tC key) T δ r) = some T ∧
      (∀ j c, c ∈ duoC.corrupt → T j c = 0 ∧ T c j = 0) ∧
      (∀ j ∉ duoC.corrupt, runAt (tC key) T δ r N j ∈ w.runs ∧ (runAt (tC key) T δ r N j).result = some κ) ∧ κ.revealed 0 = some x ∧
      (∀ k < 2816, x k = (flat x₁ k : ℤ) - mask₂ k) ∧
      (∀ j ∉ duoC.corrupt, s.runs[d j]? = some (a j) ∧ (a j).party = j ∧ (a j).transcript = Dr ∧ (a j).result = some (some pool) ∧
        (a j).own = (no, keeperKeep (tC key) pool o j)) ∧
      pool.key = key ∧ pool.A = g (Ora.a key.rho) ∧ (pool.maskedKey = fun k => (cut (2816, 0) (c 0 .key - c 0 .keyMask) k).1) ∧
      (pool.image = fun τ => (κ.revealed τ).map fun x (k : Fin (6 * 256)) =>
        (((D (tC key) T δ r N).reply 4).word (1536 * τ + k)).2 + Common.image (g (Ora.a key.rho)) (rounded (tC key) x 0) k) ∧
      (∀ j y, y ≠ .pad → o j y = curve 1 (c · y) (duoC.point j)) ∧ c 0 .key = cut (2944, 1280) (u 0) ∧
      (∀ j, o j .pad = fun k => if k < 2 ^ 21 then (if j.val = 0 then 0 else if j.val = 1 then 1 else -1) else 0) ∧
      (∀ k, (c 0 (.cross 0) k).1 = 0) ∧ (∀ k, (c 0 .keyMask k).1 = 0) ∧
      (∀ k < 2816, c 0 (.nonce 0) k = (30, ((flat μ₁ k : ℤ) : Fq)) ∧ (c 1 (.nonce 0) k).2 = -((flat μ₁ k : ℤ) : Fq)) ∧
      (c 0 (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ (∀ j, (c 0 (.noise 0) (1 + j)).1 = hotOf 0 j) ∧
      ∀ i, (∀ n, ((tC key).plan.roundingMessage (tC key) i (own' (tC key) T δ i) n).2 = 0) ∧
        ∀ c < 8, ∀ k < 2816, (tC key).plan.additiveShare (tC key) i (own' (tC key) T δ i) (2816 * c + k) = weightC i * mask₂ k := by
  let δ : Row → ℕ → Pair := fun _ => 0
  have hδ : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support := fun row =>
    (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_dither row, Witness.nth_zero'⟩
  have hG := duoC_ok
  have ht : (tC key).Ok := duoC_tb_ok key hkey
  have hne : (hon (tC key)).Nonempty := duoC_hon_ne
  have hF := planned _ hG _ ht rfl
  have hlen : (tC key).plan.signs + (tC key).plan.masks + 24 ≤ ((tC key).plan.count (tC key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T₀, hplain, hT₀C, hT₀⟩ := exists_plainC shifts hG (tC key) ht rfl hF δ fun n => if n < (tC key).plan.signs then sign₁ n else 0
  let T₁ : Table duoC := honestPart fun i j => update (T₀ i j) .online 1
  have off₁ (i j u) (hu : u ≠ .online) : T₁ i j u = T₀ i j u := by
    simp only [T₁, honestPart]; split_ifs with h
    · rcases h with h | h; exacts [by rw [(hT₀C j i h).2], by rw [(hT₀C i j h).1]]
    · exact update_of_ne hu ..
  obtain ⟨T, hT, hsame, hbad, hkept⟩ := exists_lined shifts hG (tC key) ht rfl hF δ T₁ (fun j c hc => by simp [T₁, honestPart, hc]) vB
  have hr (i j) : T i j .rounding = 0 := (hsame i j .rounding nofun nofun).trans ((off₁ i j .rounding nofun).trans (hplain i j .rounding nofun nofun))
  have hon' (i j) (hi : i ∉ duoC.corrupt) (hj : j ∉ duoC.corrupt) : T i j .online = 1 := by
    rw [hsame i j .online nofun nofun]; simp [T₁, honestPart, hi, hj]
  have hp (j) (hj : j ∉ duoC.corrupt) : (tC key).plan.points (tC key) j (own' (tC key) T δ j) true =
      vanishing 0 j • cut ((tC key).plan.count (tC key) true) vB := by
    rw [hkept j ((mem_sort _).2 (onC j)) hj, points_off (tC key) δ true (T' := T₀) (fun i j u e => off₁ i j u (by rcases e with rfl | rfl <;> exact nofun)),
      hplain.kept, zero_add, show (tC key).committee = 0 from hkey]
  have hp' (j) : (tC key).plan.points (tC key) j (own' (tC key) T δ j) true = vanishing 0 j • cut ((tC key).plan.count (tC key) true) vB := by
    by_cases hj : j ∈ duoC.corrupt
    · rw [hbad j hj, points_off (tC key) δ true (T' := T₀) (fun i j u e => off₁ i j u (by rcases e with rfl | rfl <;> exact nofun)),
        hplain.kept, vanish_at, bad_iff.1 hj]
      simp
    · exact hp j hj
  have hfalse (n) : Find.totals (tC key) (own' (tC key) T δ) false n = Find.totals (tC key) (own' (tC key) T₀ δ) false n := by
    simp only [Find.totals, points_off (tC key) δ false (T := T) (T' := T₀) fun i j u e => by
      rcases e with rfl | rfl <;> exact (hsame i j _ (by simp) (by simp)).trans (off₁ i j _ (by simp))]
  have htot : ∀ n < (tC key).plan.signs, Find.totals (tC key) (own' (tC key) T δ) false n = sign₁ n := fun n hn => by
    rw [hfalse, hT₀ n (by omega), if_pos hn]
  have hk (n) : Find.totals (tC key) (own' (tC key) T δ) true n = (cut ((tC key).plan.count (tC key) true) vB n).1 := by
    have := through_Z_smul hG (ρ := 0) (s := (tC key).core true) (fun j _ => onC j) (Find.core_card hG ht rfl true).ge
      (cut ((tC key).plan.count (tC key) true) vB)
    simp only [Find.totals]
    rw [through_congr' duoC.point fun j hj => hp j (mem_sdiff.1 ((Correct.total_fst hG ht rfl 0 .key 0).2.2 hj)).2, this]
  have hb : ¬ Find.Bad (tC key) (Find.totals (tC key) (own' (tC key) T δ)) :=
    not_bad_of _ ht _ (fun n hn => by rw [htot n hn]; exact sign₁_ne n) fun c hc => by rw [hfalse, hT₀ _ (by omega), if_neg (by omega)]
  set r := batchRepliesC (tC key) w₀.runs.length with hr'
  obtain ⟨N, κ, hN, -, hcalm, hd, -⟩ := batch_earlyC hG _ ht (show 0 < 4 by norm_num) rfl T δ r hT (batchRepliesC_audit _ _ rfl) hb rfl
  have hdg : ∀ j, (entryAt (tC key) T δ r w₀.committed (N - 1) j κ).transcript = D (tC key) T δ r N := fun j => by
    have e : (entryAt (tC key) T δ r w₀.committed (N - 1) j κ).transcript = (D (tC key) T δ r (N - 1 + 1)).afterCommit := rfl
    rw [e, D_after (t := tC key) rfl, show N - 1 + 1 = N by omega]
  set l := (hon (tC key)).sort (· ≤ ·) with hl
  set s₁ := enterAll T δ r (duoC.members 0) key sizeD w₀.committed (N - 1) (fun _ => κ) s₀ l s₀ with hs₁
  have hen := enters_batch g T δ r (duoC.members 0) key sizeD w₀.committed (N - 1) (fun _ => κ) s₀ (fun j => by rw [hdg j]; rfl) l s₀ rfl
  have htakes : ∀ j ∈ hon (tC key), (later duoC g).takes (tC key) j (s₀, false) = true := fun j hj => by
    obtain ⟨v, hv⟩ := hs.stored j hj
    simp only [later, State.share, if_pos (show j ∈ (tC key).parties from onC j), Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have hun : w₀.tables.lookup (rid₀ (tC key) T δ r) = none := by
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
  obtain ⟨w', hp₁, hhalf, -, hpassed⟩ := Walks.early_walk g _ T δ r (fun n => by simp only [r, batchRepliesC]; split_ifs <;> rfl) pins hδ ht hne hN hcalm (fun _ => κ)
    (fun j hj => hd j (mem_sdiff.1 hj).1) w₀ s₀ false s₁ htakes hs.room
    (fun j _ _ => by
      rw [List.countP_eq_zero.2 fun a ha h => hs.kinds a ha (by have h' := of_decide_eq_true h; rw [h'.2]; rfl)]
      exact hs.batches)
    hs.named hun (batchRepliesC_nonce _ _) hen
  let j₁ : Party duoC := ⟨1, by decide⟩
  have h₁ : j₁ ∉ duoC.corrupt := by rw [bad_iff]; decide
  have hA := agree_ownOf (tC key) T (dithOf (tC key) δ)
  obtain ⟨r₂, out, h2, hκ, hsq, -, hgives, hsem⟩ := pass_sem planned hG ht rfl hA
    (replies_true (tC key) _ r (N := N) fun _ => batchRepliesC_audit _ _ rfl) (hd j₁ (onC _))
  rw [show ∀ e live, (tC key).plan.program e live = batchProgram (tC key).row (cell true) e 4 live from fun _ _ => rfl] at hsem hgives
  have hlive : ∀ i, candidateOf (tC key) r₂ i < 2 * 4 := fun i => live_lt (tC key) r₂ (show 0 < 4 by norm_num) i rfl
  obtain ⟨htold, h0, hj, hnx, hu, hm, -⟩ := outB (r := (tC key).row) hlive
    (fun k c => (hk _).trans (by simp [cut, vB, show 5632 * 4 + k < 27336 by omega])) (fun n hn => ⟨(hsq n hn).1, htot n hn⟩) hsem
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  choose α hα hα0 using fun y k => held_curve_at (tC key) (own' (tC key) T δ) hG ht rfl hA
    (fun b j hj => by
      cases b
      exacts [List.mem_toFinset.1 ((tC_rounders key).ge (mem_univ j)), (mem_sort (· ≤ ·)).2 hj]) (out.shared y k)
  let Q (y k) : Fq := -(κ.out j₁ (own' (tC key) T δ j₁) y k).2
  have onQ (j) (hj : j ∉ duoC.corrupt) (y k) : (κ.out j (own' (tC key) T δ j) y k).2 = -j.val * Q y k := by
    simp only [Q, hκ, Plan.ended, hp j hj, hp j₁ h₁, vanish_at, j₁]
    cases y <;> dsimp only <;> (try split_ifs) <;> simp
  let c (m : ℕ) : OutputShares := fun y => if y = .key then cut (2944, 1280) (u m) else fun k => (α y k m, if m = 0 then Q y k else -Q y k)
  let own (j : Party duoC) : OutputShares := if j ∈ duoC.corrupt then fun y => if y = .pad then 0 else curve 1 (c · y) (duoC.point j)
    else keepB T δ r (duoC.members 0) key sizeD w₀.committed (N - 1) (fun _ => κ) s₀ j
  have hownH (j) (hj : j ∉ duoC.corrupt) : own j = keepB T δ r (duoC.members 0) key sizeD w₀.committed (N - 1) (fun _ => κ) s₀ j := if_neg hj
  have hsh := share_curveC (t := tC key) rfl hs.stored fun x hx _ => hline x hx
  have hkeep (j) (hj : j ∉ duoC.corrupt) : own j = update (κ.out j (own' (tC key) T δ j) + Pi.single .pad (padOver j univ (own' (tC key) T δ j).streams .online)) .key
      (cut (2944, 1280) (curve 1 u (duoC.point j))) := by
    simp only [hownH j hj, keepB, entryAt, own_ge_twoC (tC key) T δ r hT (show 2 ≤ N - 1 + 1 by omega) j rfl, passed_zero hP0, Pi.zero_apply, add_zero,
      hsh j (honC key hj), show (tC key).padSet j = univ from duoC_on0]
  have onc (j y) (hy : y ≠ .pad) : own j y = curve 1 (c · y) (duoC.point j) := by
    by_cases hj : j ∈ duoC.corrupt
    · simp only [own, if_pos hj, if_neg hy]
    rw [hkeep j hj]
    by_cases e : y = .key
    · subst e; rw [update_self, cut_curveC]; simp only [c, if_true]
    rw [update_of_ne e, Pi.add_apply, Pi.single_eq_of_ne hy, add_zero]
    funext k
    refine Prod.ext ?_ ?_
    · rw [vals_curve_fst]; simp only [c, if_neg e, hκ, Plan.ended]; exact hα y k j (onC j)
    · rw [vals_curve_snd, onQ j hj]; simp [c, if_neg e, sum_range_succ, duoC]; ring
  have hAk : ∀ j ∈ (tC key).parties, own j .key - own j .keyMask =
      curve (tC key).f (fun m => c m .key - c m .keyMask) (duoC.point j) := fun j _ => by
    rw [onc j .key nofun, onc j .keyMask nofun]
    show _ = curve 1 _ _
    simp only [curve, smul_sub, sum_sub_distrib]
  have c1 (y k) (e : y ≠ .key) : (c 0 y k).1 = read (Find.totals (tC key) (own' (tC key) T δ)) (out.shared y k) := by
    simp only [c, if_neg e]; exact hα0 y k
  set D₀ := D (tC key) T δ r N with hD₀
  set q₀ : Party duoC → PostCommit duoC (Option ReadyBatch) := fun j => batchQ (tC key) key D₀ κ.revealed j with hq₀
  have hcard : (tC key).f + 1 ≤ #(tC key).parties := by
    rw [show (tC key).parties = univ from duoC_on0, Finset.card_fin]; exact show 1 + 1 ≤ 3 by norm_num
  have hne' : ∃ j ∈ hon (tC key), True := ⟨j₁, honC key h₁, trivial⟩
  obtain ⟨hcalmL, -⟩ := batch_lateC g (tC key) (hon (tC key)) own hG key ht sdiff_subset (hon_union _) hne' hcard D₀ κ.revealed hAk
  obtain ⟨p, hall, hpk, hpA, hpd', hpim⟩ := load_done g (tC key) (hon (tC key)) own key D₀ κ.revealed hG ht hcard hne' hAk
  set no : Party duoC → ℕ := fun j => (entryAt (tC key) T δ r w₀.committed (N - 1) j κ).runNo with hno
  set d : Party duoC → ℕ := fun j => s₀.runs.length + l.idxOf j with hd'
  have hdi : Set.InjOn d (hon (tC key)) := fun a ha b hb h => (List.idxOf_inj ((mem_sort _).2 ha)).1 (by simpa [d] using h)
  obtain ⟨-, -, hruns1, -, hnew1⟩ := enterAll_facts T δ r (duoC.members 0) key sizeD w₀.committed (N - 1) (fun _ => κ) s₀ l s₀ rfl
  have hq0 : ∀ j, lq g (tC key) (hon (tC key)) own q₀ 0 j = q₀ j ∧ (lateAt g (tC key) (hon (tC key)) own q₀ 0 j).1 = [] := fun j => by
    obtain ⟨f, k, hf, -⟩ := batchQ_fly (tC key) key D₀ κ.revealed j
    simp only [lq, lateAt, q₀, hf]; exact ⟨rfl, rfl⟩
  have hs0 : LHalf g (tC key) (hon (tC key)) own no D₀ q₀ d 0 ∅ s₁ := by
    refine ⟨fun j hj => ?_, fun i hi m hm f k hf hie => ?_, fun i _ m hm key' sh h => ?_, fun i _ m hm key' h => ?_⟩
    · have hidx : l.idxOf j < l.length := List.idxOf_lt_length_of_mem ((mem_sort _).2 hj)
      simp only [notMem_empty, if_false]
      rw [hruns1, List.getElem?_append_right (by simp [d]), show d j - s₀.runs.length = l.idxOf j by simp [d],
        List.getElem?_map, List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
      simp only [Option.map_some, lrun, (hq0 j).1, hdg, hownH j (mem_sdiff.1 hj).2]; rfl
    all_goals simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    · rw [(hq0 i).1] at hf
      apply hnew1 i ((mem_sort _).2 hi) ((i, D₀, (f.body (own i)).entry))
      simp only [batchTags, hdg, show batchQ (tC key) key D₀ κ.revealed i = .send f k from hf, if_pos hie, hownH i (mem_sdiff.1 hi).2]
      exact List.mem_singleton_self _
    · rw [(hq0 i).2] at h; simp at h
    · rw [(hq0 i).2] at h; simp at h
  obtain ⟨s₃, hp₂, hs₃, -⟩ := Walks.late_rounds_walk g _ _ own no D₀ q₀ s₁.stored d hdi hcalmL w' false 2 0 s₁ le_rfl hs0 fun _ => .inl
  obtain ⟨xs, hall'⟩ := hp₁.trans g hp₂
  have hkept (j) : (lrun g (tC key) (hon (tC key)) own no D₀ q₀ 2 j).result = some (some p) := by
    have h : lq g (tC key) (hon (tC key)) own q₀ 2 j = .done (some p) := hall j
    simp only [lrun, h, settleRun]; rfl
  have hN3 : 3 ≤ N := by
    have : 2 < (L (tC key) T δ r N).length := (List.getElem?_eq_some_iff.1 h2).1
    rwa [L_length] at this
  have nq (k) (hk : k < 2816) : Q (.nonce 0) k = ((flat μ₁ k : ℤ) : Fq) := by
    have := hlive 0
    have e2 : ((tC key).plan.count (tC key) true).2 = 5632 * 4 + (tC key).macCount.2 + 16 := rfl
    simp only [Q, hκ, Plan.ended, htold, true_and, hp j₁ h₁, flat_μ₁, if_pos hk, vanish_at, j₁, Pi.smul_apply, smul_eq_mul, Prod.snd_mul]
    rw [cut_snd, if_pos (by omega)]
    simp only [vB, if_pos (show 2816 * candidateOf (tC key) r₂ 0 + k < 22528 by omega), show (2816 * candidateOf (tC key) r₂ 0 + k) % 2816 = k by omega]
    split_ifs <;> simp
  refine ⟨_, w', s₃, Dl g _ _ own D₀ q₀ 2, T, r, N, no j₁, κ, x, p, c, own, d, fun j => lrun g _ _ own no D₀ q₀ 2 j,
    hall'.1, by rw [Dl_t]; rfl, Dl_suffix g _ _ own D₀ q₀ 2,
    fun n => by simp only [r, batchRepliesC]; split_ifs <;> rfl, hN3, ?_, hhalf.table (.inr hne), hT, fun j hj => ⟨?_, ?_⟩, by rw [hκ]; exact hx,
    fun k hk' => ?_, fun j hj => ⟨by simpa using hs₃.runs j (honC key hj), (lrun_seat g _ _ own no D₀ q₀ 2 j).1,
      (lrun_seat g _ _ own no D₀ q₀ 2 j).2.2, hkept j, lrun_ready (no := no) (D₀ := D₀) (M := 2)
        (fun m hm => by obtain ⟨f', k', h', -⟩ := hcalmL.fly m hm j (honC key hj); exact ⟨f', k', h'⟩) (hall j)⟩,
    hpk, hpA, hpd', hpim, onc, by simp only [c, if_true], fun j => ?_, fun k => (c1 (.cross 0) k nofun).trans (hu k), fun k => (c1 .keyMask k nofun).trans (hm k),
    fun k hk' => ⟨Prod.ext ((c1 (.nonce 0) k nofun).trans ((hnx k hk').trans (by norm_num))) (by simp [c, nq k hk']), by simp [c, nq k hk']⟩, (c1 (.noise 0) _ nofun).trans h0,
    fun j => (c1 (.noise 0) _ nofun).trans (hj j), fun i => ⟨beside_field hr (hp' i), fun c hc k hk' => beside_share hr (hp' i) hc hk'⟩⟩
  · rw [hpassed]
    refine List.getElem?_idxOf ?_
    unfold passedAfter; split_ifs with h
    exacts [lookup_isSome_iff.1 h, by simp]
  · have h := hhalf.runs j (honC key hj)
    rw [if_pos (honC key hj), show N - 1 + 1 = N by omega] at h
    exact List.mem_of_getElem? h
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact runAt_kept (hd j (onC j))
  · have h := hnx k hk'
    have := hlive 0
    have e1 : ((tC key).plan.count (tC key) true).1 = 6130 * 4 + 2816 + (tC key).macCount.1 + 8 := rfl
    have e : Find.totals (tC key) (own' (tC key) T δ) true (2816 * candidateOf (tC key) r₂ 0 + k) = mask₂ k := by
      rw [hk, cut_fst, if_pos (by omega)]
      simp only [vB, mask₂, show (2816 * candidateOf (tC key) r₂ 0 + k) % 2816 = k by omega,
        show 2816 * candidateOf (tC key) r₂ 0 + k < 22528 by omega, if_true]
      split_ifs <;> rfl
    rw [hgives _ (batching_told _ _ _ _ _) 0 x hx k hk', Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    rw [flat_x₁ hk']
    exact eq_sub_of_add_eq' ((congrArg (· + x k) e.symm).trans h)
  · by_cases hj : j ∈ duoC.corrupt
    · simp [own, hj, bad_iff.1 hj]; rfl
    have z : κ.out j (own' (tC key) T δ j) .pad = 0 := funext fun k => by
      simp only [hκ, Plan.ended, hgives _ (batching_pad _ _ _ _ _), Plan.eval]; rfl
    rw [hkeep j hj, update_of_ne (show Output.pad ≠ .key from nofun), Pi.add_apply, z, Pi.single_eq_same, zero_add, padOver, if_pos (mem_univ _),
      sum_eq_single_of_mem (⟨3 - j.val, by have := mt bad_iff.2 hj; show _ < 3; omega⟩ : Party duoC)]
    · have hj' := mt bad_iff.2 hj
      have lt : j.val < 3 := j.2
      have o : (⟨3 - j.val, by show _ < 3; omega⟩ : Party duoC) ∉ duoC.corrupt := by rw [bad_iff]; dsimp only; omega
      funext k
      simp only [own', ownOf, hon' _ _ hj o, hon' _ _ o hj, Fin.lt_def, if_neg hj', ite_apply, Pi.neg_apply, Moulin.Engine.nth, Pi.one_apply]
      split_ifs <;> first | rfl | omega | simp
    · have := mt bad_iff.2 hj
      have lt : j.val < 3 := j.2
      exact mem_erase.2 ⟨fun e => by have := congrArg Fin.val e; dsimp only at this; omega, mem_univ _⟩
    · intro i hi ne
      have ci : i ∈ duoC.corrupt := bad_iff.2 (by
        have := mt bad_iff.2 hj; have a : i.val < 3 := i.2; have b : j.val < 3 := j.2
        have := mt Fin.ext (mem_erase.1 hi).1; have := mt Fin.ext ne; dsimp only at this; omega)
      simp [own', ownOf, (hT j i ci).1, (hT j i ci).2, Witness.nth_zero']
end MoulinHelped.Fast.Witness
