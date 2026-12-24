import Refine.MoulinHelped.Witness.Phase
import Refine.MoulinHelped.Witness.ReadyAt
import MoulinHelped.Witness.NonzeroKey.Run
import MoulinHelped.Witness.NonzeroKeyOnBytes.Values
open Common Shared.Gauss Moulin.Proof MoulinMajority MoulinHelped.Approvals
/-! # An honest six-round phase of the code reaches a signature -/
noncomputable section
namespace Refine.Helped.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte moulin_majority MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open MoulinHelped.ByteMove MoulinHelped.ByteMove.Run MoulinHelped.ByteMove.Run.Sign
open MoulinHelped.Linking (passAt)
open _root_.MoulinHelped (both OutputShares signW gv_true gvPoints lin_signZs)

theorem longReply_words' {o key t} (home : key.committee = 0) (ht : t = tb key) {own : Sit → OutputShares} {p : Sit → MoulinHelped.ReadyBatch} {msg : Bytes} {q₀}
    (V : Keyed.Wv o t own q₀) (hq : ∀ j, q₀ j = waveQ (tb key) j (p j) [0] msg (muAt o (p j) msg)) {n} (u : n < 5) (j : Sit) :
    longReply (G := roomy Tri) (.batch univ key 4) n (fun i => wordOf t n (V.B n i) i) j = (traded V j n).1 := by
  subst ht; exact longReply_words home V hq u j
theorem near_key : MoulinHelped.Correct.Near 5 4 x₁.1 0 (μ₁ + ρ₂).1 ∧ MoulinHelped.Correct.Near 20 4 x₁.2 0 (μ₁ + ρ₂).2 := by
  have a (i) : (μ₁ + ρ₂).1 i = 3 := by simp only [μ₁, ρ₂, Prod.fst_add, Pi.add_apply]; split_ifs <;> rfl
  have b (i) : (μ₁ + ρ₂).2 i = 1 := by simp [μ₁, ρ₂]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [a]; norm_num [x₁, _root_.Moulin.P]
  · rw [b]; norm_num [x₁, _root_.Moulin.P, abs_le]
theorem near_small {n g : ℕ} {y : Fin n → ℤ} (u : 5 ≤ g) (h : MoulinHelped.Correct.Near g 4 (fun _ => 30) 0 y) (i) : |y i| ≤ 6 := by
  have e := h i
  have g5 : (5 : ℝ) ≤ g := by exact_mod_cast u
  have a : (30 : ℝ) / (2 * g) ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
  have a' : (0 : ℝ) ≤ 30 / (2 * g) := by positivity
  have b : (30 : ℝ) / (2 * g * _root_.Moulin.P) ≤ 1 := by
    rw [div_le_iff₀ (by norm_num [_root_.Moulin.P]; linarith)]; norm_num [_root_.Moulin.P]; linarith
  norm_num at e
  rw [abs_le] at e
  have : |(y i : ℝ)| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
  exact_mod_cast this
theorem apart {a b c : ℤ} (u : -12 ≤ a ∧ a ≤ 12) (v : -12 ≤ b ∧ b ≤ 12) (e : 4186112 * a + b = 8380417 * c) : a = 0 ∧ b = 0 := by
  obtain ⟨u, u'⟩ := u
  interval_cases a <;> omega
/-- At the matrix of the run, short vectors with one image are equal. -/
theorem image_inj {y y' : Pair} (a : ∀ i, |y.1 i| ≤ 6) (b : ∀ i, |y.2 i| ≤ 6) (a' : ∀ i, |y'.1 i| ≤ 6) (b' : ∀ i, |y'.2 i| ≤ 6)
    (h : Common.image A₁ y' = Common.image A₁ y) : y' = y := by
  have one (i : Fin (6 * 256)) : Moulin.Engine.nth y'.1 i = Moulin.Engine.nth y.1 i ∧ y'.2 i = y.2 i := by
    have e := congrFun h i
    simp only [Common.image, Pi.add_apply, app_eq] at e
    simp only [modq, ← Int.cast_add] at e
    obtain ⟨c, e⟩ := ((ZMod.intCast_eq_intCast_iff ..).1 e).dvd
    have := abs_le.1 (nth_le a i); have := abs_le.1 (nth_le a' i); have := abs_le.1 (b i); have := abs_le.1 (b' i)
    have := apart (a := Moulin.Engine.nth y.1 i - Moulin.Engine.nth y'.1 i) (b := y.2 i - y'.2 i) (c := c) (by omega) (by omega) (by simp only [q] at e; omega)
    omega
  refine Prod.ext (funext fun i => ?_) (funext fun i => (one i).2)
  have := (one ⟨i.val, by omega⟩).1
  rwa [Moulin.Engine.nth, Moulin.Engine.nth, dif_pos i.2, dif_pos i.2] at this

attribute [local irreducible] pickOffset Moulin.Proof.least Up.Table.pick in
theorem signs_of (room : 768 ≤ kit.m) : Helped.Signs := fun bits => by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  let msg : Bytes := zeros 65
  have lm : msg.length = 65 := List.length_replicate
  obtain ⟨o, forged, hA₁, t1, hver⟩ := verifies_and_wins msg lm
  obtain ⟨sid, hr⟩ : ∃ rid, (keyR 0).sid = rid := ⟨_, rfl⟩
  obtain ⟨T, δ, N, κ₁, wd₁, key, he, hl, hT, Kr, hK0, -, hKy₁⟩ := key_made_at o s₁ rng hbits
  obtain ⟨T', N', κ, hbe, -, ⟨u, hu, hux⟩, ⟨V₀, hV, pad₀, hu0, hm0, hn0, h0, hj⟩, -, -, late₀⟩ := batch_bare key hl.home
  let Ky (m : ℕ) : Vals := cut (2944, 1280) (Kr m)
  change Ky 0 = _ at hK0
  let K (m : ℕ) : OutputShares := match m with | 0 => V₀ | _ => 0
  change ∀ k, (K 0 (.cross 0) k).1 = 0 at hu0
  change ∀ k, (K 0 .keyMask k).1 = 0 at hm0
  change ∀ k < 2816, K 0 (.nonce 0) k = _ at hn0
  obtain ⟨tab, S, hg, L, T₁, T₂, rid₂, wd, p, ν, parts, f, cl, nm', pk, ro, M, F, ht, hN, hkey, hfin, sto, bl, hKy, tied, -, tk, -,
    d, w, m, tl, r, ⟨-, b, A, inj, q⟩, g⟩ := ready_at room bits he hl hKy₁ hbe late₀ (fun j => by rw [hV, pad₀]) hr
  subst hg
  have home := hl.home
  replace q (j) := And.intro (show S.RunAt (L.core m) j 19 (A j) from (q j).1) (q j).2
  have kd : Script.Kind S.t := .inr ⟨_, home, ht⟩
  have pa : passAt S.t = 17 := by rw [ht]; rfl
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  obtain ⟨r1, r2⟩ := rounds₂ key u hux
  rw [hA₁] at hT
  have hA : ∀ j, (p j).A = A₁ := fun j => (tied.pool j).2.1.trans (hA₁ _)
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₂)) : Digits) = wt at pick acc others less
  generalize hP : (⟨Moulin.Proof.least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩ : _root_.Moulin.Proof.Pick) = P at pick acc others less
  have Pc : Live.fineBall = P.c := congrArg (·.c) hP
  let D₀ : MoulinHelped.Transcript Tri := ⟨S.t, S.past 19⟩
  let own (j : Sit) : ℕ × OutputShares := (1, update (S.own j) .part (MoulinHelped.depositShare S.t j (p j) (S.own j)))
  have up (j) (x : MoulinHelped.Output) (u : x ≠ .part) : (own j).2 x = S.own j x := update_of_ne u _ _
  have late (j) : ∃ e, A j = .inr e ∧ ∃ a ∈ (L.core m).2.runs[e]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧ a.result = some (some (p j)) := by
    have := (q j).1
    revert this; rcases A j with c | c <;> intro this
    · exact absurd this.1 (by rw [pa]; exact show ¬ 19 < 17 by decide)
    · obtain ⟨-, -, -, -, a, b1, b2, b3, -, -, b5⟩ := this
      obtain ⟨b5, b4⟩ := b5 (by rw [pa, hN]) (p j) (by rw [hfin]; rfl)
      exact ⟨c, rfl, a, b1, b2, b3, b4.trans (congrArg (·, (own j).2) bl), b5⟩
  choose e he runs using late
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  have hold : D₀.task.parties = univ := kd.old
  have hf : D₀.task.f = 1 := kd.f
  have many : D₀.task.f + 1 ≤ #D₀.task.parties := by rw [hold, hf, Finset.card_fin]; simp [trio]
  have pin : Set.InjOn Tri.point D₀.task.parties := by rw [hold]; exact trio_point_inj
  have onV (j) (x) (h1 : x ≠ MoulinHelped.Output.key) (h2 : x ≠ .pad) : S.own j x = curve 1 (K · x) (Tri.point j) := by
    rw [tied.out j x h1 h2, hV]; simp [K, curve, sum_range_succ]
  have onK (j) (x) (hx : x ∈ [MoulinHelped.Output.cross 0, .nonce 0, .noise 0, .keyMask]) : (own j).2 x = curve 1 (K · x) (Tri.point j) :=
    (up j x (by rintro rfl; simp at hx)).trans (onV j x (by rintro rfl; simp at hx) (by rintro rfl; simp at hx))
  have onc (j) : ∀ x ∈ read4, (own j).2 x = curve 1 (K' · x) (Tri.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [onK j _ (by simp), onK j _ (by simp), onK j _ (by simp), (up j .key nofun).trans (hKy j).1]
  have rho : Common.image A₁ (MoulinHelped.rounded (tb key) u 0) = Common.image A₁ ρ₂ := by simp only [Common.image, r1, r2]
  have img (j) : (p j).image 0 = some (Common.image A₁ ρ₂) := by
    rw [(tied.pool j).2.2]
    simp only [hu, hA₁, Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  have W0 (k : Fin (6 * 256)) : (cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' 0 (.nonce 0)))) k).2 = Common.image A₁ μ₁ k :=
    signW_at A₁ _ μ₁ (fun k hk => congrArg (·.2) (hn0 k hk)) k
  have hdv := tied.d (fun m => Ky m - K m .keyMask) fun j => by rw [(hKy j).1, onV j .keyMask nofun nofun, curve_less]
  have hgo : ∀ j, GoesAt S.g own p D₀ msg P j := fun j => by
    refine wave_fits_at D₀.task univ (fun j => (own j).2) p (fun j => muAt S.g (p j) msg) msg (subset_univ _) pin (fun a _ => trio_point_le a)
      many hA (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [hf]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [hf]; exact onc j _ (by simp [read4])) hdv (fun j c hc => ?_)
      (fun j _ => by rw [hf, ← Pc]; exact lin_keep (MoulinHelped.lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQ₀ S.g p D₀ [0] msg) (fun _ => rfl) j
    · rw [pickW_eq, hc, img, hA, show D₀.task = tb key from ht, ← pick, ← hwt, Keyed.image_sum]
      refine congrArg₂ (Up.Table.pick S.g Class.c32.row A₁) ?_ (congrArg (enc' 14) (funext fun k => congrArg (· + _) (W0 k)))
      rw [muAt, (tied.pool j).1, hA]; rfl
    · have e := gv_true D₀.task x₁ s₁ (m := fun _ => 0) (d := fun k => (cut (2816, 0) (Ky 0 - K 0 .keyMask) k).1) (o := K' 0) (τ := 0)
        (fun k hk => by simp only [cut, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, hK0, sub_zero, zero_add]; exact MoulinHelped.FirstBatch.plain_low _ _ hk)
        (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [MoulinHelped.flat, nth_eq, modP]; split_ifs <;> simp))
        (fun k _ => (hu0 k).trans (by simp [MoulinHelped.slot, ntt])) (fun k hk => by
          show (Ky 0 (2816 + k)).1 = _
          rw [hK0, show D₀.task = tb key from ht]; simp [MoulinHelped.keyAndGram, cut, show 2816 + k < 2944 by omega]; rfl) Live.fineBall
      simp only [gvPoints, ofP, byTry_one, Nat.zero_div, if_true, Option.getD_some]
      rw [e, show (K' 0 (.noise 0) 0).1 = _ from h0, show D₀.task = tb key from ht]
      exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  obtain ⟨V, -, lz⟩ := Keyed.wave_values S.g own p D₀ msg kd hgo
  let ρ := Run.ridOf ν (Ideal.table sid) parts
  have lρ : ρ.length = 64 := hashOf_length ..
  let request := MoulinHelped.encode [ρ, MoulinHelped.counted [0], msg, [2]]
  have dr : MoulinHelped.decodeParts request = some [ρ, MoulinHelped.counted [0], msg, [2]] := Sign.small _ _ lρ (by rw [lm]; norm_num)
  obtain ⟨d₁, ph₁, ⟨⟨lg₁, on₁⟩, none₁⟩, asked, H⟩ := open_all (V := V) (task := MoulinHelped.encode parts) (request := request) (no := 1) (z₀ := L.core m) (e := e) (cl := cl) (ρ := ρ)
    F kd rfl (fun i j u => inj (by rw [he, he, u])) rfl (fun _ => rfl) rfl (by rw [lm]; norm_num) lρ rfl
    (by
      refine (encode_length_le _ fun p u => ?_).trans_lt (by simp [lm, lρ, MoulinHelped.counted])
      refine lt_trans (b := 2 ^ 7) ?_ (Nat.pow_lt_pow_right (by decide) (by decide))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at u
      rcases u with rfl | rfl | rfl | rfl <;> simp [lm, lρ, MoulinHelped.counted]) (by decide) tl r rfl ⟨g.wire.2.2.1, g.wire.2.2.2⟩ b.met
    fun j => by
      obtain ⟨l, hl, W, a, -⟩ := (q j).2
      obtain ⟨a', u1, u2, u3, u4, u5⟩ := runs j
      obtain ⟨x, hx, E⟩ := g.ents j
      exact ⟨⟨x, hx, E.party, E.task, E.live, E.got nofun (by simp [lvl])⟩, ⟨l, hl, W.1, W.2.1, W.2.2.2.1, a.trans (he j), (W.2.2.2.2.2.2.2.1 (show 1 ≤ 19 by decide)).1, W.2.2.2.2.1⟩,
        a', u1, u2, u3, u4, u5, by rw [img]; nofun⟩
  obtain ⟨d₂, ph, w₂, m₂, ⟨⟨lg₂, onw⟩, kept⟩, tl₂, ⟨n, -, T₂'⟩, c2, q₂⟩ := phase_all (V := V) F kd M.next tk (by rw [part, dr]; exact show ([2] : Bytes) ≠ [1] by decide) H
  have lg : d₂.log = ph ++ ph₁ ++ d.log := by rw [lg₂, lg₁, List.append_assoc]
  obtain ⟨n₀, pl, T₀⟩ := r
  have ora : (tablesOf tab).ora = S.g := M.ora
  have gA : (tablesOf tab).ora (.a key.rho) = A₁ := by rw [ora, hA₁]
  have recs₀ {v} (h : v ∈ m.1.2.2.stored) : v.2.1 = key ∧ v.2.2 = curve 1 Kr (Tri.point v.1) := by
    obtain ⟨a, c⟩ := b.recs.1 v (by rw [M.core]; exact h)
    exact ⟨a.trans hkey, c.trans (hKy _).2⟩
  have recs {x y v} (h : (x, y, v) ∈ d₂.w.shares.zip (w₂.stored.zip m₂.1.2.2.stored)) : v.2.1 = key :=
    (recs₀ (by rw [← M.core, ← c2, M.core]; exact (List.of_mem_zip (List.of_mem_zip h).2).2)).1
  have low (k : Fin (5 * 256)) : (K 0 (.nonce 0) k).2 = modq μ₁.1 k := by
    have := k.2
    refine (congrArg (·.2) (hn0 k (by omega))).trans ?_
    show ((MoulinHelped.flat μ₁ k : ℤ) : Fq) = _
    rw [MoulinHelped.flat, if_pos (by omega), nth_fin]; rfl
  have sec : (fun k : Fin (5 * 256) => (K 0 (.nonce 0) k).2) = modq μ₁.1 := funext low
  have pub : modq (μ₁ + ρ₂).1 - modq μ₁.1 = modq ρ₂.1 := funext fun i => by simp [modq]
  have xs : (both fun i => (K 0 (.nonce 0) i).1.valMinAbs) = x₁ := by
    have e (i) (u : i < 2816) : (K 0 (.nonce 0) i).1.valMinAbs = 30 := by rw [hn0 i u, flat_x₁ u]; exact (by decide +kernel : (((30 : ℤ) : _root_.Moulin.Fp)).valMinAbs = 30)
    exact Prod.ext (funext fun i => e i (by omega)) (funext fun i => e (1280 + i) (by omega))
  have opened : (fun k : Fin (5 * 256) => (Keyed.zAt P.c (K' 0) k).2) = modq μ₁.1 + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (K' 0 .key k).2) = modq s₁.1 := funext fun k => by
      show (Ky 0 k).2 = _
      have := k.2
      rw [hK0]; simp [MoulinHelped.keyAndGram, cut, MoulinHelped.flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    funext k
    rw [zAt_at, e, show (K' 0 (.nonce 0) k).2 = _ from low k]; rfl
  have zeq : modq μ₁.1 + scale P.c (modq s₁.1) + modq ρ₂.1 + MoulinHelped.Correct.offset P.k = modq (μ₁ + ρ₂).1 + MoulinHelped.Correct.offset P.k + scale P.c (modq s₁.1) := by
    rw [← pub]; abel
  have len : (ph ++ ph₁ ++ d.log).length ≤ 178 := lg ▸ tl₂.1
  obtain ⟨i₀, hi₀⟩ := List.mem_iff_getElem?.1 (show ((⟨0, by decide⟩ : Sit), S.key, S.v ⟨0, by decide⟩) ∈ m₂.1.2.2.stored by rw [← M.core, c2]; exact b.recs.2 sto _)
  obtain ⟨x₀, y₀, hx₀, mem₀⟩ := T₂'.of_rec hi₀
  have rd₀ := T₂'.reading mem₀
  rw [show ((⟨0, by decide⟩ : Sit), S.key, S.v ⟨0, by decide⟩).2.1 = key from hkey] at rd₀
  have up₀ : d₂.w.up.shares[i₀]? = some x₀.up := by rw [World.up, List.getElem?_map, hx₀]; rfl
  refine ⟨roomy Tri, kitUp kit, ⟨0, fun _ => Classical.arbitrary _, 0, 0⟩, drawnOf tab, d.log.map entryUp, ph₁.map entryUp, ph.map entryUp, d.w.up, d₁.w.up, d₂.w.up, key, s₁, μ₁ + ρ₂, 0, msg, request, Kr, (K · (.nonce 0)),
    fun m => Keyed.zAt P.c (K' m), Common.image A₁ ρ₂, fun n j => wordOf S.t n (V.B n j) j, P, MoulinHelped.Correct.assemble (key.pk A₁) wt P
      (modq (μ₁ + ρ₂).1 + MoulinHelped.Correct.offset P.k + scale P.c (modq s₁.1)), ?_⟩
  intro X A' pk' row at' x secret opened' Near wt' log
  have eA : A' = A₁ := gA
  have epk : pk' = key.pk A₁ := congrArg key.pk eA
  have erow : row = Class.c32.row := rfl
  have eat (c j) : at' c j = curve 1 c (Tri.point j) := congrArg (curve · c _) (tb_f key)
  have ewt : wt' = wt := by rw [← hwt, ← eA]
  have eX : X.ora = S.g := ora
  have ll : log.length = (ph ++ ph₁ ++ d.log).length := by simp [log]
  rw [epk, ewt, eX, eA, show secret = _ from sec, show opened' = _ from opened, pub, zeq, ll]
  refine ⟨⟨kit_ok', ⟨laid.1, laid.2⟩, F.env.sized, by simp only [Reach]; omega, by simp only [MoulinHelped.Clean.Sizes]; exact ⟨by decide, by omega, by omega, by omega⟩,
      fun | .inl z => M.fair (.inl (.inr (.inr z))) | .inr z => M.fair (.inr (.inl z))⟩, ⟨rfl, by rw [home]; exact trio_on_zero, rfl, rfl⟩, ⟨pl.up, on₁.up, onw.up, T₂'.whole⟩,
    ⟨rng, pass, hT, fun h => by simpa [s₁] using congrFun h ⟨768, by decide⟩, s2, hK0⟩, ⟨by rw [part, dr]; rfl, by rw [part, dr]; rfl, by rw [part, dr]; rfl, fun c r y u => ?_⟩, fun j => ?_,
    ⟨by simp only [Near, show x = x₁ from xs]; exact near_key, ?_, fun y' nr e => ?_⟩, ⟨MoulinHelped.Correct.picked_iff.2 pick, Pc ▸ Live.fine_weight, by rw [hpk, ← Pc]; exact t1⟩,
    ⟨rfl, rfl⟩, ⟨acc, others, less⟩, ⟨i₀, ⟨_, up₀, _, reads_up.2 rd₀⟩, fun _ => ⟨_, up₀, _, _, reads_up.2 rd₀, rng, by rw [show X.ora (.a key.rho) = A₁ from gA]; exact hT⟩, ?_⟩, fun no on' won => ?_⟩
  · obtain ⟨⟨x, y'⟩, u, e⟩ := List.mem_map.1 (show _ ∈ (ph ++ ph₁ ++ d.log).map entryUp by rw [List.map_append, List.map_append]; exact u)
    cases x <;> cases e
    exact tl₂.2 _ _ _ (lg ▸ u)
  · obtain ⟨-, g2, -⟩ := q₂ j
    obtain ⟨g1, ⟨es, hs, st, e1⟩, -⟩ := asked j
    obtain ⟨l, hl', -, a, -⟩ := (q j).2
    obtain ⟨a', u1, u2, u3, u4, u5⟩ := runs j
    obtain ⟨τ, hτ, E⟩ := g.ents j
    obtain ⟨eb, hb⟩ : ∃ eb, d.w.sessions[cl j]? = some eb := ⟨_, List.getElem?_eq_getElem (T₀.seen ▸ (List.getElem?_eq_some_iff.1 hτ).1)⟩
    rw [M.core] at u1
    obtain ⟨nk, ⟨z, hz, _, v, mem⟩, bt, a₀, e2, ea, other, at0⟩ := T₀.ready hb hτ E.live hl' (a.trans (he j)) u1 u5 (img j)
    have pj := (T₀.sessions _ eb τ hb hτ).1.symm.trans E.party
    refine ⟨cl j, 6 + j.val, ⟨eb.up, by rw [Option.mem_def, at_up, hb]; rfl, pj, ?_, bt, a₀, e2, ea, ?_, ?_⟩, List.mem_map_of_mem (f := entryUp) g1,
      ⟨es.up, by rw [Option.mem_def, at_up, hs]; rfl, st, e1⟩, ?_, ?_⟩
    · have a := recs₀ (List.of_mem_zip (List.of_mem_zip mem).2).2
      have zj : z.party = j := (pl.own eb (List.mem_of_getElem? hb) z hz fun v => nk (.inr v)).trans pj
      have rd := T₀.reading mem
      rw [a.1, a.2, (T₀.stores _ mem).party.2.1, zj] at rd
      exact ⟨z.up, congrArg (Option.map Owned.up) hz, List.mem_map_of_mem (List.of_mem_zip mem).1, zj, reads_up.2 (eat Kr j ▸ rd)⟩
    · rw [eat, ← onK j _ (by simp), ← u4]; exact at0
    · exact other (by rw [u3, show D₀.task.signers = univ from (congrArg _ ht).trans (tb_keeps _)]; exact mem_univ _)
    · rw [← List.map_append, repliesTo_up, show Log.repliesTo (ph ++ ph₁) (6 + j.val) = ph₁.repliesTo (6 + j.val) ++ ph.repliesTo (6 + j.val) by
        simp only [Log.repliesTo, List.filterMap_append, List.reverse_append], none₁, List.nil_append, g2]
      refine List.map_congr_left fun n u => Prod.ext ?_ rfl
      exact (longReply_words' home ht V (fun _ => by rw [← ht]; rfl) (List.mem_range.1 u) j).symm
    · beta_reduce; rw [wordOf_last, (V.values j).2.2, lz, eat]; exact congrArg _ (lin_keep (lin_signZs _ _) (zAt_reads _) (onc j))
  · have e : (both fun k => (K 0 (.nonce 0) k).2) = (modq μ₁.1, modq μ₁.2) := Prod.ext sec (funext fun i => by
      have := i.2
      show (K 0 (.nonce 0) (1280 + i)).2 = _
      rw [hn0 _ (by omega)]
      show ((MoulinHelped.flat μ₁ (1280 + i) : ℤ) : Fq) = _
      rw [MoulinHelped.flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl)
    rw [Keyed.image_sum, MoulinHelped.imageOf, e, Common.image.eq_def A₁ μ₁]
  · simp only [Near, show x = x₁ from xs] at nr
    exact image_inj (near_small le_rfl near_key.1) (near_small (by decide) near_key.2) (near_small le_rfl nr.1) (near_small (show 5 ≤ 20 by decide) nr.2) e
  · obtain ⟨m', hm⟩ : ∃ m' : Bytes, m' ∉ insert msg (d₂.w.up.signed.map fun e => part e.2 2).toFinset := Infinite.exists_notMem_finset _
    refine ⟨m', ⟨take 48 plainOut, 0, fun _ => false⟩, fun v => hm (v ▸ mem_insert_self ..), _, up₀, _, _, reads_up.2 rd₀, ?_,
      fun e he _ _ _ _ v => hm (mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, v⟩)))⟩
    rw [eX]; exact forged _ _ fun v => hm (v ▸ mem_insert_self ..)
  · obtain ⟨x', hx', key', v', rd', -, no'⟩ := won
    rw [World.up, Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at hx'
    obtain ⟨x', hx', rfl⟩ := hx'
    obtain ⟨y', v'', -, -, mem'⟩ := T₂'.at hx'
    have all (j : Sit) : ∃ e ∈ d₂.w.up.signed, e.1.party = j ∧ e.2 = request :=
      let ⟨_, _, e, a, c⟩ := asked j; ⟨_, List.mem_map_of_mem (f := Prod.map Session.up id) (kept a), c⟩
    obtain ⟨-, -, e', he', -, rq⟩ := asked ⟨0, by decide⟩
    replace he' := kept he'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
    obtain ⟨-, -, -, -, z, hz, _, ⟨yz, vz, memz, -⟩, -⟩ := (List.forall₂_iff_get.1 T₂'.started).2 i hi (T₂'.started.length_eq ▸ hi)
    have same : z.origin = x'.origin := by
      obtain ⟨I, a, c⟩ := (T₂'.stores _ memz).origin
      obtain ⟨I', a', c'⟩ := (T₂'.stores _ mem').origin
      rw [recs memz] at a; rw [recs mem'] at a'
      cases a.symm.trans a'; exact c.symm.trans c'
    have := no' _ (List.mem_map_of_mem (f := Prod.map Session.up id) he') z.up (congrArg (Option.map Owned.up) hz) same fun j _ => rq ▸ all j
    have pm : part request 2 = msg := by rw [part, dr]; rfl
    cases on'
    · exact this (by rw [← pm, ← rq]; rfl)
    · obtain ⟨-, e1, e2, -⟩ := T₂'.reads mem' (reads_up.1 rd')
      refine this vz.2.1 _ (reads_up.2 (T₂'.reading memz)) ?_
      rw [recs mem'] at e1 e2
      rw [recs memz, show (Prod.map Session.up id d₂.w.signed[i]).2 = request from rq, pm]
      simp only [MoulinHelped.KeyInfo.pk, e2]
      rw [e1]
end Refine.Helped.Honest
