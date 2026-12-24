import MoulinHelped.Witness.Fast.VerPlain
import MoulinHelped.Witness.Fast.VerZero
import MoulinHelped.Witness.PhaseBesideCoordinator.All
import MoulinHelped.Witness.PhaseBesideCoordinator.Blame
/-! A batch of four attempts beside the coordinator and one corrupt party that follows its steps. -/
open Moulin.Engine Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Fast.Witness Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
open MoulinHelped.Packed.CoordinatorWitness.Run (walk_afterH)
variable {G : Setup}

attribute [local irreducible] batchProgram Block.nonce in
theorem all_live {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} {K : ℕ} (hK : 4 ≤ K ∧ K ≤ 32 ∧ 4 ∣ K) (hl : ∀ i, live i < 2 * K)
    (hy : ∀ n < 62716 * K, (y n).1 = v false n ^ 2 ∧ v false n = -sqrtLow 1) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) K live).Sem v last → ∃ ys P, P ∧ last ys P out) : ∀ τ < K, (out.revealed τ).isSome := by
  obtain ⟨ys, P, hP, hl⟩ := h _ (Prog.semBatch_of Prog.semCoins' r y K live v hK.1 hK.2.1 hK.2.2 hl)
  have hE : ∀ n < 62716 * K, progSignAt y v n = -1 := fun n hn => by
    unfold progSignAt signsOf
    rw [read_smul]
    show (sqrtLow (y n).1)⁻¹ * v false n = _
    rw [(hy n hn).1, (hy n hn).2, neg_sq, sq, coin_root_sq, mul_neg, inv_mul_cancel₀ coin_root_ne]
  obtain ⟨-, htold, hcond, -⟩ := hl fun n hn => .inr (hE n hn)
  intro τ hτ
  have hb (j : ℕ) (hj : j < 764) : bitAt K (progSignAt y v) τ j = false := by
    rw [bitAt, hE _ (by omega)]; simp [isOne, Prog.neg_one_ne_one']
  have hg : gateVal K (progSignAt y v) (2 * τ) = 0 := by
    unfold gateVal numAt
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    rw [show 2 * τ / 2 = τ by omega, hb _ (by omega)]; rfl
  have hgood : goodOf ys (2 * τ) = 1 := by rw [(hcond.1 hP).2 _ (by omega), hg, if_pos (by norm_num)]
  have hsel : selOf ys τ = some (2 * τ) := by simp [selOf, hgood]
  exact (htold τ).2 ⟨hτ, by rw [hsel]; rfl⟩
theorem follows_all (hG : G.Ok) (g : Oracles) {t : Task G} (ht : t.Ok) (hall : t.parties = univ) {S : Finset (Party G)}
    {key : KeyInfo} {W : Finset ℕ} (htb : t = .batch S key ⟨4, 0, 0, W⟩) (hne : (hon t).Nonempty) {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (c : Party G → ℕ) :
    ∃ T r N κ, (∀ A : ℕ → CorruptReply G, (∀ n < N, (A (n + 2)).mute = ∅ ∧ (A (n + 2)).streams = 0 ∧ (A (n + 2)).spoil = (fun _ => ∅) ∧
        (A (n + 2)).said = fun j => .sent (sentAfter t T δ r n j)) → Follows g t key T δ r c A N κ) ∧
      (∀ τ < 4, (κ.revealed τ).isSome) ∧ ∀ u : ℕ → Vals, ∃ e : ℕ → Vals, ∀ j ∈ hon t,
        MoulinMajority.cut (2816, 0) (curve t.f u (G.point j) - κ.out j (own' t T δ j) .keyMask) = curve t.f e (G.point j) := by
  have hn : t.receivers = ∅ := by rw [htb]; rfl
  have hk : t.slots = 0 := by rw [htb]; rfl
  have hK : 4 ≤ t.attempts ∧ t.attempts ≤ 32 := by subst htb; exact ⟨ht.2.2.2.1, ht.2.2.2.2.1⟩
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htb; show _ ≤ _ + _ + 32 + _ + _; omega
  have hF := planned G hG t ht hk
  obtain ⟨T, hT, -, htot⟩ := exists_totalsC shifts hG t ht hn hF δ fun n => if n < t.plan.signs then -sqrtLow 1 else 0
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := not_bad_of t ht _
    (fun n hn => by rw [htot n (by omega), if_pos hn]; exact neg_ne_zero.2 coin_root_ne) fun c hc => by rw [htot _ (by omega), if_neg (by omega)]
  let u : Finset (Fin 64) := Iio ⟨t.attempts, by omega⟩
  have hu : #u = t.attempts ∧ ∀ c ∈ u, c.val < 2 * t.attempts :=
    ⟨by simp [u], fun c hc => by have : c.val < t.attempts := Fin.lt_def.1 (mem_Iio.1 hc); omega⟩
  let r₀ := hubFields t c u 0
  let r := hubFields t c u (wordOf t (g (Ora.a key.rho)) (V t T δ r₀ 2).broadcast fun n =>
    ∑ i ∈ t.rounders, ((sentAfter t T δ r₀ 2 i).toCoordinator n).2)
  have hL : L t T δ r 2 = L t T δ r₀ 2 := by
    simp only [L, replies]; rfl
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := ⟨by
    show #(u.image (·.val)) = _; rw [card_image_of_injective _ Fin.val_injective, hu.1], fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (show x ∈ u.image (·.val) from hx); exact mem_range.2 (hu.2 y hy)⟩
  obtain ⟨N, κ, -, hd, hmin⟩ := batch_first planned hG t ht (by omega) T δ r haud hb
  have hin : ∀ j, j ∈ t.parties := fun j => hall ▸ mem_univ j
  obtain ⟨i, hi⟩ := id hne
  have h1 : 1 < N := by
    by_contra h
    have hd₀ := hd i (hin i)
    interval_cases N
    · obtain ⟨k, hk1⟩ := after_zero t T δ r i; rw [hk1] at hd₀; cases hd₀
    · obtain ⟨k, hk1⟩ := after_one t T δ r i; rw [hk1] at hd₀; cases hd₀
  refine ⟨T, r, N, κ, fun A hA => ⟨⟨hG, ht⟩, hall, ⟨S, _, rfl, htb⟩, hne, hδ, hT, rfl, rfl, ⟨u, hu, rfl⟩, ?_, fun _ => rfl, h1,
    calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j _ => hd j (hin j)) fun n h j _ => hmin n h j (hin j),
    fun n h j => after_fly_of t T δ r h (hd j (hin j)) (hmin n h j (hin j)), fun j => hd j (hin j), hA⟩, ?_, fun v => ?_⟩
  · simp only [sentAfter, V, hL]; rfl
  · obtain ⟨r₂, out, -, hκ, hsq, -, -, hsem⟩ := pass_sem planned hG ht hn (agree_ownOf t T (dithOf t δ))
      (replies_true t _ r (N := N) fun _ => haud) (hd i (hin i))
    have hz : ∀ n < t.plan.signs, Find.totals t (own' t T δ) false n = -sqrtLow 1 := fun n hn => by rw [htot n (by omega), if_pos hn]
    have e4 : t.plan.signs = 62716 * 4 := by rw [htb]; rfl
    have hy : ∀ n, n < 62716 * 4 → (r₂.sum n).1 = Find.totals t (own' t T δ) false n ^ 2 ∧ Find.totals t (own' t T δ) false n = -sqrtLow 1 :=
      fun n hn => have hn' : n < t.plan.signs := by omega
        ⟨(hsq n hn').1, hz n hn'⟩
    have lv (i) := live_lt t r₂ (by omega) i hk
    subst htb
    rw [run_four] at hsem
    rw [hκ]
    exact all_live (r := (Task.batch S key ⟨4, 0, 0, W⟩ : Task G).row) (K := 4) (by decide) lv hy hsem
  · obtain ⟨out, r₃, hκ, hout⟩ := done_ended hF hn ((member_done hk).1 (hd i (hin i)))
    obtain ⟨a, ha⟩ := Find.points_onCurve hG ht hn (agree_ownOf t T (dithOf t δ))
    obtain ⟨b, hb⟩ := lined_entry hout r₃ (o := own' t T δ) ⟨a true, fun j _ => ha true j (by simp [Task.dealtTo, hn, hin])⟩ 0 v
    refine ⟨fun m => cutL (2816, 0) (v m - b m .keyMask), fun j hj => ?_⟩
    have hm := congrFun (hb j hj) .keyMask
    simp only [update_of_ne (show Output.keyMask ≠ Output.pad by simp), update_of_ne (show Output.keyMask ≠ Output.key by simp),
      Pi.single_zero, Pi.zero_apply, add_zero] at hm
    rw [hκ, hm, ← map_curve]
    show cutL (2816, 0) _ = _
    congr 1
    simp only [curve, Finset.sum_apply, Pi.smul_apply, smul_sub, ← Finset.sum_sub_distrib]

attribute [local irreducible] batchProgram in
theorem follows_plain (hG : G.Ok) (g : Oracles) {t : Task G} (ht : t.Ok) (hall : t.parties = univ) {S : Finset (Party G)}
    {key : KeyInfo} {W : Finset ℕ} (htb : t = .batch S key ⟨4, 0, 0, W⟩) (hne : (hon t).Nonempty) {δ : Row → ℕ → Pair}
    (h0 : δ = fun _ => 0) (hA0 : g (.a key.rho) = (0 : Mat)) (c : Party G → ℕ) :
    ∃ T r N κ, (∀ A : ℕ → CorruptReply G, (∀ n < N, (A (n + 2)).mute = ∅ ∧ (A (n + 2)).streams = 0 ∧ (A (n + 2)).spoil = (fun _ => ∅) ∧
        (A (n + 2)).said = fun j => .sent (sentAfter t T δ r n j)) → Follows g t key T δ r c A N κ) ∧
      ((∃ x ∈ κ.revealed 0, ∀ k < 2816, x k = 0) ∧ (∀ j, κ.out j (own' t T δ j) .macKeys = 0 ∧ κ.out j (own' t T δ j) (.nonce 0) = 0 ∧
        κ.out j (own' t T δ j) .pad = 0 ∧ (κ.out j (own' t T δ j) (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧
        ∀ k, (κ.out j (own' t T δ j) (.noise 0) (1 + k)).1 = hotOf 0 k) ∧ (∀ j s, padOver j s (own' t T δ j).streams .online = 0) ∧ (∀ i, (sentAfter t T δ r 2 i).toCoordinator = 0) ∧ (r 3).word = 0) ∧ ∀ u : ℕ → Vals, ∃ e : ℕ → Vals, ∀ j ∈ hon t,
        MoulinMajority.cut (2816, 0) (curve t.f u (G.point j) - κ.out j (own' t T δ j) .keyMask) = curve t.f e (G.point j) := by
  have hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support := fun row =>
    (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_dither row, h0 ▸ Witness.nth_zero'⟩
  have hn : t.receivers = ∅ := by rw [htb]; rfl
  have hk : t.slots = 0 := by rw [htb]; rfl
  have hK : 4 ≤ t.attempts ∧ t.attempts ≤ 32 := by subst htb; exact ⟨ht.2.2.2.1, ht.2.2.2.2.1⟩
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htb; show _ ≤ _ + _ + 32 + _ + _; omega
  have hF := planned G hG t ht hk
  obtain ⟨T, hP, hT, htot⟩ := exists_plainC shifts hG t ht hn hF δ fun n => if n < t.plan.signs then zeroSign n else 0
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := not_bad_of t ht _
    (fun n hn => by rw [htot n (by omega), if_pos hn]; exact zeroSign_ne n) fun c hc => by rw [htot _ (by omega), if_neg (by omega)]
  let u : Finset (Fin 64) := Iio ⟨t.attempts, by omega⟩
  have hu : #u = t.attempts ∧ ∀ c ∈ u, c.val < 2 * t.attempts :=
    ⟨by simp [u], fun c hc => by have : c.val < t.attempts := Fin.lt_def.1 (mem_Iio.1 hc); omega⟩
  let r₀ := hubFields t c u 0
  let r := hubFields t c u (wordOf t (g (Ora.a key.rho)) (V t T δ r₀ 2).broadcast fun n =>
    ∑ i ∈ t.rounders, ((sentAfter t T δ r₀ 2 i).toCoordinator n).2)
  have hL : L t T δ r 2 = L t T δ r₀ 2 := by
    simp only [L, replies]; rfl
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := ⟨by
    show #(u.image (·.val)) = _; rw [card_image_of_injective _ Fin.val_injective, hu.1], fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (show x ∈ u.image (·.val) from hx); exact mem_range.2 (hu.2 y hy)⟩
  obtain ⟨N, κ, -, hd, hmin⟩ := batch_first planned hG t ht (by omega) T δ r haud hb
  have hin : ∀ j, j ∈ t.parties := fun j => hall ▸ mem_univ j
  obtain ⟨i, hi⟩ := id hne
  have h1 : 1 < N := by
    by_contra h
    have hd₀ := hd i (hin i)
    interval_cases N
    · obtain ⟨k, hk1⟩ := after_zero t T δ r i; rw [hk1] at hd₀; cases hd₀
    · obtain ⟨k, hk1⟩ := after_one t T δ r i; rw [hk1] at hd₀; cases hd₀
  refine ⟨T, r, N, κ, fun A hA => ⟨⟨hG, ht⟩, hall, ⟨S, _, rfl, htb⟩, hne, hδ, hT, rfl, rfl, ⟨u, hu, rfl⟩, ?_, fun _ => rfl, h1,
    calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j _ => hd j (hin j)) fun n h j _ => hmin n h j (hin j),
    fun n h j => after_fly_of t T δ r h (hd j (hin j)) (hmin n h j (hin j)), fun j => hd j (hin j), hA⟩, ?_, fun v => ?_⟩
  · simp only [sentAfter, V, hL]; rfl
  · obtain ⟨r₂, out, -, hκ, hsq, hB, hgives, hsem⟩ := pass_sem planned hG ht hn (agree_ownOf t T (dithOf t δ))
      (replies_true t _ r (N := N) fun _ => haud) (hd i (hin i))
    have hz : ∀ n < t.plan.signs, Find.totals t (own' t T δ) false n = zeroSign n := fun n hn => by rw [htot n (by omega), if_pos hn]
    have e4 : t.plan.signs = 62716 * 4 := by rw [htb]; rfl
    have hy : ∀ n, n < 62716 * 4 → (r₂.sum n).1 = Find.totals t (own' t T δ) false n ^ 2 ∧ Find.totals t (own' t T δ) false n = zeroSign n :=
      fun n hn => have hn' : n < t.plan.signs := by omega
        ⟨(hsq n hn').1, hz n hn'⟩
    have lv (i) := live_lt t r₂ (by omega) i hk
    have long := (Later.stage_length ((member_done hk).1 (hd i (hin i)))).2 hn
    rw [List.length_map, L_length] at long
    have z₂ (r' : ℕ → Broadcast G) (e : L t T δ r' 2 = L t T δ r 2) (l) : (sentAfter t T δ r' 2 l).toCoordinator = 0 := by
      obtain ⟨m, k, e₁⟩ := after_fly_of t T δ r (show 2 < N by omega) (hd l (hin l)) (hmin 2 (by omega) l (hin l))
      obtain ⟨s, a, b⟩ := third_told hn l ((V t T δ r 0).broadcast, (V t T δ r 0).broadcast.list) ((V t T δ r 1).broadcast, (V t T δ r 1).broadcast.list) [] hk
      cases (sent_after _ _ e₁).symm.trans a
      simp only [sentAfter, nextBody, e, e₁, b]; subst h0; exact hP.field t l hk
    have run (e l) : t.plan.program e l = batchProgram t.row (cell true) e 4 l := by subst htb; rfl
    rw [run] at hsem hgives
    obtain ⟨told, hnx, hg, hpt, hpd⟩ := zero_outG (r := t.row) (fun i => by have := lv i; rwa [show t.attempts = 4 by rw [htb]; rfl] at this) hy hsem
    obtain ⟨-, hc0, hc1, -⟩ := More.zero_out (r := t.row) (fun i => by have := lv i; rwa [show t.attempts = 4 by rw [htb]; rfl] at this) hy hsem
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 told
    refine ⟨⟨x, by rw [hκ]; exact hx, fun k hk' => ?_⟩, fun j => ?_, plain_late hP t δ, z₂ r rfl, ?_⟩
    · have h := hnx k
      rw [hgives _ (More.batching_told _ _ _ _ _) 0 x hx k hk', Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
      exact (zero_add _).symm.trans ((congrArg (· + x k) (plain_kept_total hP t δ _).symm).trans h)
    · have := ended_zero hP t δ r₂ hB (fun k => (hg k).trans (spare_plain hP _ _ _ _ _)) hnx hpt hpd j
      have coin (k) : ((t.plan.ended t out r₂).out j (own' t T δ j) (.noise 0) k).1 = read (Find.totals t (own' t T δ)) (out.shared (.noise 0) k) :=
        plain_held hP _ δ j (hB _ k)
      rw [hκ]; exact ⟨this.1, this.2.1, this.2.2.2, (coin 0).trans hc0, fun k => (coin _).trans (hc1 k)⟩
    · funext k
      simp only [r, hubFields, z₂ r₀ hL.symm, Pi.zero_apply, Prod.snd_zero, sum_const_zero, wordOf, imageOf, hA0, Chain.app_zero, zero_add, ofQ, Moulin.Engine.nth]
      split_ifs <;> rfl
  · obtain ⟨out, r₃, hκ, hout⟩ := done_ended hF hn ((member_done hk).1 (hd i (hin i)))
    obtain ⟨a, ha⟩ := Find.points_onCurve hG ht hn (agree_ownOf t T (dithOf t δ))
    obtain ⟨b, hb⟩ := lined_entry hout r₃ (o := own' t T δ) ⟨a true, fun j _ => ha true j (by simp [Task.dealtTo, hn, hin])⟩ 0 v
    refine ⟨fun m => cutL (2816, 0) (v m - b m .keyMask), fun j hj => ?_⟩
    have hm := congrFun (hb j hj) .keyMask
    simp only [update_of_ne (show Output.keyMask ≠ Output.pad by simp), update_of_ne (show Output.keyMask ≠ Output.key by simp),
      Pi.single_zero, Pi.zero_apply, add_zero] at hm
    rw [hκ, hm, ← map_curve]
    show cutL (2816, 0) _ = _
    congr 1
    simp only [curve, Finset.sum_apply, Pi.smul_apply, smul_sub, ← Finset.sum_sub_distrib]

theorem gather_cappedC {g : Oracles} (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ) (hA : (A (e + 1)).mute = ∅) {t : Task G} {i : Party G} (hi : i ∈ hon t) (lead : t.IsLeader i) (w₀ : World G) (s : State G)
    (cap : ∃ a ∈ w₀.runs, a.transcript.task = t ∧ a.party = i) (one : t.cap.2 = 1) (v : View G) (m : CoordRuns G) :
    ∃ w at' m' w', Goes g (listed xs A) (gather t v true fun j => move (.start j t)) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s)) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧ (∀ j ∈ hon t, w j = .quiet ∨ w j = .sent {}) ∧ w i = .quiet := by
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, hC, hQ, -, rfl, -⟩ := Goes.gather2 (g := g) xs A e hA t v true (fun j => move (.start j t))
    (fun _ z => z.2 = s ∧ w₀.runs ⊆ z.1.runs ∧ z.1.committed = w₀.committed ∧ z.1.tables = w₀.tables) (fun j y _ => (y = .quiet ∨ y = .sent {}) ∧ (j = i → y = .quiet))
    (fun j hj ⟨w, s'⟩ ⟨h1, h2, h3⟩ => by
      let y : Response G × World G := if w.Starts j t (s'.share t j).isSome then (Response.sent {}, w.begun Task.plan j t) else (.quiet, w)
      refine ⟨y.1, (y.2, s'), fun m σ => Goes.move _ m σ (Walk.map (fun r : (Response G × World G) × State G => (r.1.1, r.1.2, r.2)) (a := (y, s')) ?_),
        ⟨?_, fun e => ?_⟩, h1, ?_, ?_⟩
      · rw [answer_start]; exact .ret _
      · simp only [y]; split_ifs; exacts [.inr rfl, .inl rfl]
      · subst e
        obtain ⟨a, ma, a1, a2⟩ := cap
        refine congrArg Prod.fst (if_neg fun st => ?_)
        have := st.2.2.2.2 lead
        rw [one, Nat.lt_one_iff, List.countP_eq_zero] at this
        exact this a (h2 ma) (by simp [a1, a2, lead])
      · simp only [y]; split_ifs; exacts [fun _ u => List.mem_append_left _ (h2 u), h2]
      · simp only [y]; split_ifs <;> exact h3)
    (fun _ _ _ h => h) m (w₀, s) ⟨rfl, fun _ => id, rfl, rfl⟩
  exact ⟨w, a, m', w', hg, hC, fun j hj => (hQ j hj).1, (hQ i hi).2 rfl⟩
variable {g : Oracles} (t : Task G) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))
  (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ)
theorem logged_fast (a : OnlineRun G) : ∀ (l : List Ask) (s : State G), ((logged s a l).attemptsSpent, (logged s a l).fast) = (s.attemptsSpent, s.fast) ∧ s.reports ⊆ (logged s a l).reports
  | [], _ => ⟨rfl, fun _ => id⟩
  | x :: l, s => let ⟨u, v⟩ := logged_fast a l (afterAsk s a x)
    ⟨u.trans (by cases x <;> rfl), fun y m => v (by cases x <;> first | exact m | exact List.mem_cons_of_mem _ m)⟩
theorem gather_nextF (hA : (A (e + 1)).mute = ∅) {d : Party G → ℕ} (hdi : Set.InjOn d (hon t)) {N n : ℕ} (hn : n < N)
    (hcalm : LCalmX g t (hon t) own q₀ N) {s : State G} (hs : LHalf g t (hon t) own no D₀ q₀ d n ∅ s) {v : View G}
    (hv : v = lateView t (hon t) own (lq g t (hon t) own q₀ n)) {c : Party G → ℕ} (hc : ∀ j ∈ hon t, c j = d j) (w₀ : World G) (m : CoordRuns G) :
    ∃ w at' m' s', Goes g (listed xs A) (gather t v false fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) m
      ((e + 1 : ℕ), (w₀, s)) (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ LHalf g t (hon t) own no D₀ q₀ d (n + 1) ∅ s' ∧
      (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧ (∀ j ∈ hon t, Tells t own q₀ g (n + 1) j (w j)) ∧ s.reports ⊆ s'.reports ∧
      (s'.attemptsSpent, s'.fast) = (s.attemptsSpent, s.fast) := by
  subst hv
  obtain ⟨w, a, m', ⟨w₁, s₁⟩, hg, hC, hQ, -, rfl, hz2, hz3⟩ := Goes.gather2 (g := g) xs A e hA t _ false
    (fun j => move (.online (.next (c j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast ((lateView t (hon t) own (lq g t (hon t) own q₀ n)).priv j))))
    (fun k z => z.1 = w₀ ∧ LHalf g t (hon t) own no D₀ q₀ d n (More.below t k) z.2 ∧ s.reports ⊆ z.2.reports ∧ (z.2.attemptsSpent, z.2.fast) = (s.attemptsSpent, s.fast))
    (fun j y _ => Tells t own q₀ g (n + 1) j y)
    (fun j hj z ⟨h1, h2, h3, h4⟩ => by
      obtain ⟨said, s', hfix, hs'⟩ := late_halfX g t (hon t) own no D₀ q₀ d hdi hn hcalm h2 hj (not_below t j)
      have e := hfix
      have hc' := h2.runs j hj; rw [if_neg (not_below t j)] at hc'
      obtain ⟨f, k, hf, -, -⟩ := hcalm.fly n hn j hj
      rw [late_one g z.2 (d j) _ hc' _ _ (late_takeX g t (hon t) own no D₀ q₀ hn hcalm d h2 hj hf), ← lq_succ_of_fly g t _ own q₀ hf] at e
      have lt := (List.getElem?_eq_some_iff.1 hc').1
      have lk := (logged_fast (lateHeard (lrun g t (hon t) own no D₀ q₀ n j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast)
        (servedLog g (k (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast (lateGot t (hon t) own (lq g t (hon t) own q₀ n) j))).1
        { z.2 with runs := z.2.runs.set (d j) (lateHeard (lrun g t (hon t) own no D₀ q₀ n j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast) }).symm
      have fin : (z.2.reports ⊆ s'.reports ∧ (s'.attemptsSpent, s'.fast) = (z.2.attemptsSpent, z.2.fast)) ∧ Tells t own q₀ g (n + 1) j said := by
        unfold Tells
        cases hq : lq g t (hon t) own q₀ (n + 1) j with
        | send f' k' =>
          rw [hq, late_fly g _ (d j) _ ((congrArg (·[d j]?) (logged_runs ..).1).trans (List.getElem?_set_self lt)) f' k'] at e
          cases pure_inj e
          refine ⟨lk, fun _ _ e => ?_, nofun⟩
          cases e
          exact congrArg (fun o : ℕ × OutputShares => Response.sent (f'.body o.2)) (lrun_own g t (hon t) own no D₀ q₀ hf)
        | done b => rw [hq, late_done] at e; cases pure_inj e
                    refine ⟨lk, nofun, fun _ _ i => ?_⟩
                    generalize (logged _ _ _).runs[d j]? = x
                    rcases x with _ | x; · nofun
                    simp only [Option.elim, OnlineRun.deposit]; split_ifs <;> nofun
        | fail => rw [hq] at e; cases pure_inj e; exact ⟨lk, nofun, nofun⟩
        | ask x k => exact absurd hq (hcalm.noask (n + 1) hn j hj x k)
      refine ⟨said, (z.1, s'), fun m σ => Goes.move _ m σ ?_, fin.2, h1, by rwa [below_in t hj], fun _ u => fin.1.1 (h3 u), fin.1.2.trans h4⟩
      rw [hc j hj]
      exact walk_afterH g _ z.1 z.2 s' said hfix)
    (fun j hj z ⟨h1, h2, h3⟩ => ⟨h1, by rwa [below_out t hj], h3⟩) m (w₀, s) ⟨rfl, by rwa [below_zero], fun _ => id, rfl⟩
  rw [below_all] at hz2
  exact ⟨w, a, m', s₁, hg, LHalf.nextC g t _ own no D₀ q₀ hz2, hC, hQ, hz3⟩
theorem gather_enterF (hA : (A (e + 1)).mute = ∅) {key : KeyInfo} {K : Size} (hK : K.slots = 0) {T δ r}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) {c c' : Party G → ℕ}
    (hc : ∀ j ∈ hon (.batch univ key K), c' j = c j) {n : ℕ} (hn : 1 ≤ n) (hcalm : CalmC (.batch univ key K) T δ r (n + 1)) {κ : PrepResult G}
    (hd : ∀ j, after (.batch univ key K) j (L (.batch univ key K) T δ r (n + 1)) = .done κ) {w₀ : World G}
    (hw : HalfC (.batch univ key K) T δ r c n ∅ w₀) (s : State G) {v : View G}
    (hv : v.broadcast = (V (.batch univ key K) T δ r n).broadcast ∧ v.priv = (V (.batch univ key K) T δ r n).priv) (m : CoordRuns G)
    (ho : ∀ j ∈ hon (.batch univ key K), own j = keepB T δ r univ key K w₀.committed n (fun _ => κ) s j) :
    let t : Task G := .batch univ key K; let q₀ := fun j => batchQ t key (D t T δ r (n + 1)) κ.revealed j
    ∃ w at' m' w' s', Goes g (listed xs A) (gather t v false fun j => move (.reply (c' j) v.broadcast (v.priv j))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s')) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧
      (∀ j ∈ hon t, Tells t own q₀ g 0 j (w j) ∧ (at' j).2 = More.slot t s.runs.length j) ∧ HalfC t T δ r c n (hon t) w' ∧ s'.reports = s.reports ∧ s'.attemptsSpent = s.attemptsSpent ∧ s'.fast = s.fast ∧
      LHalf g t (hon t) own (fun j => (entryAt t T δ r w₀.committed n j κ).runNo) (D t T δ r (n + 1)) q₀ (More.slot t s.runs.length) 0 ∅ s' := by
  intro t q₀
  choose f k hq he using fun j => batchQ_fly t key (D t T δ r (n + 1)) κ.revealed j
  have dg (P j) : (entryAt t T δ r P n j κ).transcript = D t T δ r (n + 1) := Transcript.after_plain (d := D t T δ r (n + 1)) hK
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, hC, hQ, -, h1, -, -, h4, h5, -, h6⟩ := Goes.gather2 (g := g) xs A e hA t v false
    (fun j => move (.reply (c' j) v.broadcast (v.priv j)))
    (fun i z => HalfC t T δ r c n (More.below t i) z.1 ∧ (z.1.committed = w₀.committed ∨ z.1.committed = passedAfter w₀.committed (rid₀ t T δ r)) ∧
      z.2.stored = s.stored ∧ z.2.reports = s.reports ∧ (z.2.attemptsSpent = s.attemptsSpent ∧ z.2.fast = s.fast) ∧ z.2.runs.length = s.runs.length + #(More.below t i) ∧ ∀ j ∈ More.below t i,
        z.2.runs[More.slot t s.runs.length j]? = some (settleRun ⟨j, D t T δ r (n + 1), ((entryAt t T δ r w₀.committed n j κ).runNo, own j), [], none, none⟩ (q₀ j)) ∧
        (j, D t T δ r (n + 1), ((f j).body (own j)).entry) ∈ z.2.tags)
    (fun j y c => y = .sent ((f j).body (own j)) ∧ c.2 = More.slot t s.runs.length j)
    (fun j hj ⟨w, s'⟩ ⟨hw₁, hpa, hrec, hrep, hmet, len, had⟩ => by
      have en : entryAt t T δ r w.committed n j κ = entryAt t T δ r w₀.committed n j κ := by
        rcases hpa with e | e <;> rw [show w.committed = _ from e]; exact entryAt_idem ..
      have hy := enter_says (g := g) (entryAt t T δ r w₀.committed n j κ) key K (by rw [dg]; rfl) s' (f := f j) (k := k j) (by rw [dg]; exact hq j)
      have ow : update (entryAt t T δ r w₀.committed n j κ).out .key (MoulinMajority.cut (2944, 1280) ((s'.share t (entryAt t T δ r w₀.committed n j κ).party).getD 0)) = own j := by
        simp only [ho j hj, keepB, State.share, t, show s'.stored = s.stored from hrec]; rfl
      dsimp only at hy
      rw [ow] at hy
      obtain ⟨w', hst, hw', -, hp, -⟩ := step_passC g t T δ r (s', false) c (half_inj t T δ r hw) (Nat.lt_succ_self n) hcalm hw₁
        hj (not_below t j) (fun h => absurd h (by omega)) (hd j)
        (.sent ((f j).body (own j)), enteredBatch univ key K (entryAt t T δ r w₀.committed n j κ) (own j) s') (by rw [show (w, s').1.committed = w.committed from rfl, en]; exact hy)
      have tg : s'.tags ⊆ (enteredBatch univ key K (entryAt t T δ r w₀.committed n j κ) (own j) s').tags := fun x u => by
        simp only [enteredBatch, batchTags]; split; split_ifs; exacts [List.mem_cons_of_mem _ u, u, u]
      refine ⟨_, (w', enteredBatch univ key K (entryAt t T δ r w₀.committed n j κ) (own j) s'), fun m σ => Goes.move _ m σ ?_, ⟨rfl, len⟩,
        by rwa [below_in t hj], .inr ?_, hrec, hrep, hmet, ?_, fun i hi => ?_⟩
      · rw [hc j hj, hv.1, hv.2]; exact walk_of_mem g T δ hδ hst
      · rcases hpa with e | e <;> rw [hp, show w.committed = _ from e]; exact passedAfter_idem ..
      · rw [below_in t hj, card_insert_of_notMem (not_below t j), ← add_assoc, ← len]; exact List.length_append
      · rcases mem_insert.1 (below_in t hj ▸ hi) with rfl | hi
        · refine ⟨?_, ?_⟩
          · rw [More.slot, ← len]; simp only [enteredBatch, batchRun0, dg]; exact List.getElem?_concat_length
          · have : batchQ t key (D t T δ r (n + 1)) κ.revealed i = _ := hq i
            simp only [enteredBatch, batchTags, dg, entryAt_fields, t] at this ⊢
            simp only [this, he i]; split_ifs with u; exacts [List.mem_cons_self, (u (mem_univ i)).elim]
        · exact ⟨(List.getElem?_append_left (List.getElem?_eq_some_iff.1 (had i hi).1).1).trans (had i hi).1, tg (had i hi).2⟩)
    (fun j hj z h => by rwa [below_out t hj]) m (w₀, s) ⟨by rwa [below_zero], .inl rfl, rfl, rfl, ⟨rfl, rfl⟩, by simp [below_zero], by simp [below_zero]⟩
  rw [below_all] at h1 h6
  have q0 (j) : lateAt g t (hon t) own q₀ 0 j = ([], .send (f j) (k j)) := by simp only [lateAt, q₀, hq j]; rfl
  refine ⟨w, a, m', w', s', hg, hC, fun j hj => ⟨⟨fun f' k' u => ?_, fun b u => ?_⟩, (hQ j hj).2⟩, h1, h4, h5.1, h5.2,
    fun j hj => ?_, fun i hi m hm f' k' hf _ => ?_, fun i _ m hm key sh u => ?_, fun i _ m hm key u => ?_⟩
  · rw [lq, q0] at u; cases u; exact (hQ j hj).1
  · rw [lq, q0] at u; cases u
  · rw [if_neg (notMem_empty j), (h6 j hj).1, lrun, lq, q0]; exact congrArg _ (congrArg _ (hq j))
  all_goals obtain rfl : m = 0 := by simpa using hm
  · rw [lq, q0] at hf; cases hf; exact (h6 i hi).2
  all_goals rw [q0] at u; cases u
theorem gather_openF (hA : (A (e + 1)).mute = ∅) (hD : D₀.task = t) {p : Party G → ReadyBatch} {c : Party G → ℕ} (inj : Set.InjOn c (hon t)) (τ : ℕ) (msg : Bytes)
    (w₀ : World G) (s : State G) (met : s.attemptsSpent + G.n ≤ G.maxAttempts) (img : ∀ j ∈ hon t, (p j).image τ ≠ none)
    (runs : ∀ j ∈ hon t, ∃ a ∈ s.runs[c j]?, a.party = j ∧ a.transcript = D₀ ∧ a.result = some (some (p j))) (v : View G) (m : CoordRuns G) :
    ∃ w at' m' s', Goes g (listed xs A) (gather t v true fun j => move (.online (.sign (c j) [τ] msg))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧ (∀ j ∈ hon t, ∃ b, w j = .sent b) ∧
      s'.reports = s.reports ∧ (∀ x, (∀ j ∈ hon t, x ≠ c j) → x < s.runs.length → s'.runs[x]? = s.runs[x]?) ∧
      ∀ j ∈ hon t, ∃ a ∈ s'.runs, a.party = j ∧ a.transcript = waveDg D₀ [τ] msg ∧ a.log.length = 1 := by
  subst hD
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, hC, hQ, -, rfl, ⟨h2, h3⟩, -, -, -, h5⟩ := Goes.gather2 (g := g) xs A e hA D₀.task v true
    (fun j => move (.online (.sign (c j) [τ] msg)))
    (fun i z => z.1 = w₀ ∧ (z.2.reports = s.reports ∧ ∀ x, (∀ j ∈ hon D₀.task, x ≠ c j) → x < s.runs.length → z.2.runs[x]? = s.runs[x]?) ∧ z.2.attemptsSpent ≤ s.attemptsSpent + i ∧ (∀ j ∈ hon D₀.task, i ≤ j.val → z.2.runs[c j]? = s.runs[c j]?) ∧
      s.runs.length ≤ z.2.runs.length ∧ ∀ j ∈ More.below D₀.task i, ∃ x, s.runs.length ≤ x ∧ ∃ a ∈ z.2.runs[x]?, a.party = j ∧ a.transcript = waveDg D₀ [τ] msg ∧ a.log.length = 1)
    (fun j y _ => ∃ b, y = .sent b)
    (fun j hj ⟨w, s'⟩ ⟨h1, hrep, hmet, hold', le, had⟩ => by
      obtain ⟨x, hx, x1, x2, x4⟩ := runs j hj
      have hx' : s'.runs[c j]? = some x := (hold' j hj le_rfl).trans hx
      have hts : [τ] ≠ [] ∧ [τ].Pairwise (· < ·) ∧ (∀ τ' ∈ [τ], (p j).image τ' ≠ none) ∧
          s'.attemptsSpent + (if x.transcript.task.IsSpender x.party then [τ].length else 0) ≤ G.maxAttempts := ⟨by simp, by simp, by simpa using img j hj, by
        have : j.val < G.n := j.2
        dsimp only at hmet; split_ifs <;> simp <;> omega⟩
      obtain ⟨y, s₂, hfix, len, -, -, -, rp, -, -, mt, oth, new⟩ := wave_step g s' (c j) x hx' (p j) x4 [τ] msg hts
      obtain ⟨k₀, hq, hk⟩ := signing_start x.transcript.task x.party (p j) [τ] msg
      obtain ⟨f, k, hf, -⟩ := hk (muAt g (p j) msg)
      have sy := wave_says s' (c j) x hx' (p j) x4 [τ] msg hts hfix (f := f) (k := k) (by simp only [waveQ, hq]; exact hf)
      have lt (i) (hi : i ∈ hon D₀.task) : c i < s.runs.length := let ⟨_, u, _⟩ := runs i hi; (List.getElem?_eq_some_iff.1 u).1
      dsimp only at le
      refine ⟨y, (w, s₂), fun m σ => Goes.move _ m σ (walk_afterH g _ w s' s₂ y hfix), ⟨_, sy⟩, h1, ⟨rp.trans hrep.1, fun x u v => (oth x (u j hj) (by omega)).trans (hrep.2 x u v)⟩, ?_, fun i hi u => ?_,
        by dsimp only; omega, fun i hi => ?_⟩
      · dsimp only at hmet ⊢; rw [mt]; split_ifs <;> simp <;> omega
      · exact (oth _ (fun e => by have := inj hi hj e; subst this; omega) (by have := lt i hi; omega)).trans (hold' i hi (by omega))
      · rcases mem_insert.1 (below_in D₀.task hj ▸ hi) with rfl | hi
        · exact ⟨_, le, _, new, (settleRun_fields _ _).1.trans x1, (settleRun_fields _ _).2.2.trans (by rw [x2]; rfl), by
            rw [waveRun, show waveQ _ _ _ _ _ _ = .send f k by simp only [waveQ, hq]; exact hf]; rfl⟩
        · obtain ⟨y, a, b, u, v⟩ := had i hi
          exact ⟨y, a, b, (oth y (by have := lt j hj; omega) (List.getElem?_eq_some_iff.1 u).1).trans u, v⟩)
    (fun j hj z ⟨a, b, c, d, e, f⟩ => ⟨a, b, by omega, fun i hi u => d i hi (by omega), e, by rwa [below_out _ hj]⟩) m (w₀, s)
    ⟨rfl, ⟨rfl, fun _ _ _ => rfl⟩, le_rfl, fun _ _ _ => rfl, le_rfl, by simp [below_zero]⟩
  rw [below_all] at h5
  exact ⟨w, a, m', s', hg, hC, hQ, h2, h3, fun j hj => let ⟨_, _, a, u, v⟩ := h5 j hj; ⟨a, List.mem_of_getElem? u, v⟩⟩
end MoulinHelped.Witness.Beside
