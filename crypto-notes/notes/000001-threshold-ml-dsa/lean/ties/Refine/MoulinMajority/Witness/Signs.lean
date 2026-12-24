import Refine.MoulinMajority.Witness.Phase
import Refine.MoulinMajority.Witness.Ready
import MoulinMajority.Witness.NonzeroKey.Run
import MoulinMajority.Witness.NonzeroKeyOnBytes.Values
open Common Shared.Gauss Moulin.Proof MoulinMajority.Approvals
/-! # An honest run of the code reaches a signature -/
noncomputable section
namespace Refine.Moulin.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte moulin_majority MoulinMajority.Witness MoulinMajority.Witness.More MoulinMajority.Witness.Keyed
open MoulinMajority.ByteMove MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.Sign
open MoulinMajority.Linking (passAt)
open _root_.MoulinMajority (curve cut both Vals OutputShares signW gv_true nth_fin nth_eq gvPoints lin_signZs)

/-- A session whose steps keep a batch stands as a ready batch. -/
theorem ready_of {G : MoulinMajority.Setup} {k : MoulinMajority.Kit G} {X Ready Signs n w t s} (T : Tied k X Ready Signs n w t s) {c e r} (he : w.sessions[c]? = some e)
    (hr : t.2[c]? = some r) (nd : r.dropped = false) (kept : ¬ Unkept c s) :
    ∃ b H keep p l, e.stands = .ready b ∧ Ready b H keep p ∧ EndedL s c H keep (some p) ∧ s.1.1.links[c]? = some l ∧ LinkTie w s e r l ∧ ¬ Keying e.task := by
  obtain ⟨-, -, -, -, a⟩ := T.sessions c e r he hr
  have shut (h : r.dropped = true ∨ ShutAt c s.1.1 ∧ Unkept c s) : False := h.elim (by simp [nd]) fun h => kept h.2
  have tr {δ : Type} {ready} {g : Stage G (Last δ)} (h : Tracks X w s ready c e r g) : False := by
    cases g
    exacts [let ⟨_, _, _, _, _, u, _⟩ := h; kept u, let ⟨_, _, _, _, _, u, _⟩ := h; kept u, shut h]
  rw [StandTie] at a
  revert a
  cases e.stands
  case key => rintro ⟨-, _, _, -, -, -, h⟩; exact (tr h).elim
  case move => rintro ⟨-, -, _, _, -, -, -, h⟩; exact (tr h).elim
  case batch => rintro ⟨-, -, _, _, -, -, h, -⟩; exact (tr h).elim
  case confirmKey | confirmMove => rintro ⟨-, _, -, _, -, h, -⟩; exact (tr h).elim
  case ready b => rintro ⟨nk, -, H, keep, p, l, a, b', -, d, e', -⟩; exact ⟨b, H, keep, p, l, rfl, a, b', d, e', nk⟩
  case signs => rintro ⟨-, -, _, _, _, _, -, -, h, -⟩; exact (tr h).elim
  case ended => exact fun h => (shut h).elim
theorem replyTo_words' {o key t} (home : key.committee = 0) (ht : t = tb key) {own : Sit → OutputShares} {p : Sit → MoulinMajority.ReadyBatch} {msg : Bytes} {q₀}
    (V : Keyed.Wv o t own q₀) (hq : ∀ j, q₀ j = waveQ (tb key) j (p j) [0] msg (muAt o (p j) msg)) {n} (u : n < 5) (j : Sit) :
    replyTo (G := roomy Tri) (.batch univ key 4) n (fun i => wordOf t n (V.B n i) i) j = (traded V j n).1 := by
  subst ht; exact replyTo_words home V hq u j
theorem rel_some {α β : Type} {r : α → β → Prop} {a : Option α} {b : β} (h : Option.Rel r a (some b)) : ∃ x, a = some x ∧ r x b := by
  cases h; exact ⟨_, rfl, ‹_›⟩
theorem holds_of {keep pub img a} (h : Sign.AttemptIs .live keep pub 0 img a) : AttemptHolds a (keep (.nonce 0)) img := by
  refine ⟨h.mask nofun, ?_, h.image⟩
  have e := h.statistic nofun
  rw [HoldsP, Rust.nats] at e ⊢
  rw [List.map_take, e, ← List.map_take, List.take_range, show min 2816 3072 = 2816 from rfl]
  exact List.map_congr_left fun i u => by simp only [MoulinMajority.ofP, Gate.gateOf, if_pos (List.mem_range.1 u)]
theorem near_key : MoulinMajority.Correct.Near 5 4 x₁.1 0 (μ₁ + ρ₂).1 ∧ MoulinMajority.Correct.Near 20 4 x₁.2 0 (μ₁ + ρ₂).2 := by
  have a (i) : (μ₁ + ρ₂).1 i = 3 := by simp only [μ₁, ρ₂, Prod.fst_add, Pi.add_apply]; split_ifs <;> rfl
  have b (i) : (μ₁ + ρ₂).2 i = 1 := by simp [μ₁, ρ₂]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [a]; norm_num [x₁, _root_.Moulin.P]
  · rw [b]; norm_num [x₁, _root_.Moulin.P, abs_le]
theorem near_small {n g : ℕ} {y : Fin n → ℤ} (u : 5 ≤ g) (h : MoulinMajority.Correct.Near g 4 (fun _ => 30) 0 y) (i) : |y i| ≤ 6 := by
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
theorem signs_of (room : 768 ≤ kit.m) : Moulin.Signs := fun bits => by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  let msg : Bytes := zeros 65
  have lm : msg.length = 65 := List.length_replicate
  obtain ⟨o, forged, hA₁, t1, hver⟩ := verifies_and_wins msg lm
  obtain ⟨T, δ, N, κ₁, wd₁, key, he, hl, hT, Ky, hK0, hKy₁⟩ := key_made_at o s₁ rng hbits
  obtain ⟨T', N', κ, hbe, -, ⟨u, hu, hux⟩, ⟨K, hK, hu0, hm0, hn0, h0, hj⟩, hfield, -⟩ := batch_bare key hl.home
  obtain ⟨sid, tab, S, hg, L, T₁, T₂, rid₂, wd, p, ν, parts, f, cl, nm', pk, ro, d₀, task, made, M, ht, hN, hkey, hfin, sto, bl, hKy, tied, tk,
    ⟨talk, seen, c3⟩, ⟨ok, Z, sp, first⟩, d, w, m, tl, r, ⟨-, b, A, inj, q⟩, g, kept, hd⟩ := ready_at room bits he hl hKy₁ hbe
  subst hg
  have F := fit_of bits M
  have home := hl.home
  replace q (j) := And.intro (show S.RunAt (L.core m) j 19 (A j) from (q j).1) (q j).2
  have kd : Script.Kind S.t := .inr ⟨_, home, ht⟩
  have pa : passAt S.t = 17 := by rw [ht]; rfl
  have n19 : passAt S.t + S.N = 19 := by rw [pa, hN]
  obtain ⟨drawn, talk', said⟩ := talked_of (cl := cl) (word := wordFor S.t) ok Z sp (fun _ _ => rfl) (fun j => (first j).imp fun _ v => ⟨kept.1 v.1, v.2⟩)
    fun j => n19 ▸ (hd j).2
  rw [n19] at talk' said
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  obtain ⟨r1, r2⟩ := rounds₂ key u hux
  rw [hA₁] at hT
  have hA : ∀ j, (p j).A = A₁ := fun j => (tied.pool j).2.1.trans (hA₁ _)
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₂)) : Digits) = wt at pick acc others less
  generalize hP : (⟨Moulin.Proof.least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩ : _root_.Moulin.Proof.Pick) = P at pick acc others less
  have Pc : Live.fineBall = P.c := congrArg (·.c) hP
  let D₀ : MoulinMajority.Transcript Tri := ⟨S.t, S.past 19⟩
  let own (j : Sit) : ℕ × OutputShares := (1, S.own j)
  have late (j) : ∃ e, A j = .inr e ∧ ∃ a ∈ (L.core m).2.runs[e]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧ a.result = some (some (p j)) := by
    have := (q j).1
    revert this; rcases A j with c | c <;> intro this
    · exact absurd this.1 (by rw [pa]; exact show ¬ 19 < 17 by decide)
    · obtain ⟨-, -, -, -, a, b1, b2, b3, b4, -, b5⟩ := this
      exact ⟨c, rfl, a, b1, b2, b3, b4.trans (congrArg (·, S.own j) bl), b5 (by rw [pa, hN]) _ (by rw [hfin]; rfl)⟩
  choose e he runs using late
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  have hold : D₀.task.parties = univ := kd.old
  have hf : D₀.task.f = 1 := kd.f
  have many : D₀.task.f + 1 ≤ #D₀.task.parties := by rw [hold, hf, Finset.card_fin]; simp [trio]
  have pin : Set.InjOn Tri.point D₀.task.parties := by rw [hold]; exact trio_point_inj
  have onK (j) (x) (hx : x ∈ [MoulinMajority.Output.cross 0, .nonce 0, .noise 0, .keyMask]) : (own j).2 x = curve 1 (K · x) (Tri.point j) :=
    (tied.out j x (by rintro rfl; simp at hx) (by rintro rfl; simp at hx)).trans (hK j x hx)
  have onc (j) : ∀ x ∈ read4, (own j).2 x = curve 1 (K' · x) (Tri.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [onK j _ (by simp), onK j _ (by simp), onK j _ (by simp), (hKy j).1]
  have rho : Common.image A₁ (MoulinMajority.rounded (tb key) u 0) = Common.image A₁ ρ₂ := by simp only [Common.image, r1, r2]
  have img (j) : (p j).image 0 = some (Common.image A₁ ρ₂) := by
    rw [(tied.pool j).2.2]
    simp only [hu, hA₁, Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  have W0 (k : Fin (6 * 256)) : (cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' 0 (.nonce 0)))) k).2 = Common.image A₁ μ₁ k :=
    signW_at A₁ _ μ₁ (fun k hk => congrArg (·.2) (hn0 k hk)) k
  have hdv := tied.d (fun m => Ky m - K m .keyMask) fun j => by rw [(hKy j).1, show S.own j .keyMask = _ from onK j .keyMask (by simp), curve_less]
  have hgo : ∀ j, GoesAt S.g own p D₀ msg P j := fun j => by
    refine wave_fits_at D₀.task univ (fun j => (own j).2) p (fun j => muAt S.g (p j) msg) msg (subset_univ _) pin (fun a _ => trio_point_le a)
      many hA (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [hf]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [hf]; exact onc j _ (by simp [read4])) hdv (fun j c hc => ?_)
      (fun j _ => by rw [hf, ← Pc]; exact lin_keep (MoulinMajority.lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQ₀ S.g p D₀ [0] msg) (fun _ => rfl) j
    · rw [pickW_eq, hc, img, hA, show D₀.task = tb key from ht, ← pick, ← hwt, Keyed.image_sum]
      refine congrArg₂ (Up.Table.pick S.g Class.c32.row A₁) ?_ (congrArg (enc' 14) (funext fun k => congrArg (· + _) (W0 k)))
      rw [muAt, (tied.pool j).1, hA]; rfl
    · have e := gv_true D₀.task x₁ s₁ (m := fun _ => 0) (d := fun k => (cut (2816, 0) (Ky 0 - K 0 .keyMask) k).1) (o := K' 0) (τ := 0)
        (fun k hk => by simp only [cut, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, hK0, sub_zero, zero_add]; exact MoulinMajority.FirstBatch.plain_low _ _ hk)
        (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [MoulinMajority.flat, nth_eq, modP]; split_ifs <;> simp))
        (fun k _ => (hu0 k).trans (by simp [MoulinMajority.slot, ntt])) (fun k hk => by
          show (Ky 0 (2816 + k)).1 = _
          rw [hK0, show D₀.task = tb key from ht]; simp [MoulinMajority.keyAndGram, cut, show 2816 + k < 2944 by omega]; rfl) Live.fineBall
      simp only [gvPoints, MoulinMajority.ofP, byTry_one, Nat.zero_div, if_true, Option.getD_some]
      rw [e, show (K' 0 (.noise 0) 0).1 = _ from h0, show D₀.task = tb key from ht]
      exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  obtain ⟨V, -, lz⟩ := Keyed.wave_values S.g own p D₀ msg kd hgo
  let ρ := Run.ridOf ν (Ideal.table sid) parts
  have lρ : ρ.length = 64 := hashOf_length ..
  let request := MoulinMajority.encode [ρ, MoulinMajority.counted [0], msg]
  have dr : MoulinMajority.decodeParts request = some [ρ, MoulinMajority.counted [0], msg] := Sign.small _ _ lρ (by rw [lm]; norm_num)
  obtain ⟨d₂, ph, w₂, m₂, ⟨⟨lg, onw⟩, lph⟩, tl₂, ⟨n, -, T₂'⟩, c2, q₂⟩ := phase_all (V := V) F kd M.next tk
    (open_all (V := V) (task := MoulinMajority.encode parts) (request := request) (no := 1) (z₀ := L.core m) (e := e) (cl := cl) (ρ := ρ) F kd rfl
      (fun i j u => inj (by rw [he, he, u])) rfl (fun _ => rfl) rfl (by rw [lm]; norm_num) lρ rfl
      (short (by simp) (by simp [lm, lρ, MoulinMajority.counted])) (by decide) tl r rfl ⟨g.wire.2.2.1, g.wire.2.2.2⟩ b.met
      fun j => by
        obtain ⟨l, hl, W, a, -⟩ := (q j).2
        obtain ⟨a', u1, u2, u3, u4, u5⟩ := runs j
        obtain ⟨x, hx, E⟩ := g.ents j
        exact ⟨⟨x, hx, E.party, E.task, E.live, E.got nofun (by simp [lvl])⟩, ⟨l, hl, W.1, W.2.1, W.2.2.2.1, a.trans (he j), (W.2.2.2.2.2.2.2 (show 1 ≤ 19 by decide)).1⟩,
          a', u1, u2, u3, u4, u5, by rw [img]; nofun⟩)
  obtain ⟨n₀, pl, T₀⟩ := r
  have ora : (tablesOf tab).ora = S.g := M.ora
  have gA : (tablesOf tab).ora (.a key.rho) = A₁ := by rw [ora, hA₁]
  have recs₀ {v} (h : v ∈ m.1.2.2.stored) : v.2.1 = key ∧ v.2.2 = curve 1 Ky (Tri.point v.1) := by
    obtain ⟨a, c⟩ := b.recs.1 v (by rw [M.core]; exact h)
    exact ⟨a.trans hkey, c.trans (hKy _).2⟩
  have recs {x y v} (h : (x, y, v) ∈ d₂.w.shares.zip (w₂.stored.zip m₂.1.2.2.stored)) : v.2.1 = key :=
    (recs₀ (by rw [← M.core, ← c2, M.core]; exact (List.of_mem_zip (List.of_mem_zip h).2).2)).1
  have low (k : Fin (5 * 256)) : (K 0 (.nonce 0) k).2 = modq μ₁.1 k := by
    have := k.2
    refine (congrArg (·.2) (hn0 k (by omega))).trans ?_
    show ((MoulinMajority.flat μ₁ k : ℤ) : Fq) = _
    rw [MoulinMajority.flat, if_pos (by omega), nth_fin]; rfl
  have sec : (fun k : Fin (5 * 256) => (K 0 (.nonce 0) k).2) = modq μ₁.1 := funext low
  have pub : modq (μ₁ + ρ₂).1 - modq μ₁.1 = modq ρ₂.1 := funext fun i => by simp [modq]
  have xs : (both fun i => (K 0 (.nonce 0) i).1.valMinAbs) = x₁ := by
    have e (i) (u : i < 2816) : (K 0 (.nonce 0) i).1.valMinAbs = 30 := by rw [hn0 i u, flat_x₁ u]; exact (by decide +kernel : (((30 : ℤ) : _root_.Moulin.Fp)).valMinAbs = 30)
    exact Prod.ext (funext fun i => e i (by omega)) (funext fun i => e (1280 + i) (by omega))
  have opened : (fun k : Fin (5 * 256) => (Keyed.zAt P.c (K' 0) k).2) = modq μ₁.1 + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (K' 0 .key k).2) = modq s₁.1 := funext fun k => by
      show (Ky 0 k).2 = _
      have := k.2
      rw [hK0]; simp [MoulinMajority.keyAndGram, cut, MoulinMajority.flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    funext k
    rw [zAt_at, e, show (K' 0 (.nonce 0) k).2 = _ from low k]; rfl
  have zeq : modq μ₁.1 + scale P.c (modq s₁.1) + modq ρ₂.1 + MoulinMajority.Correct.offset P.k = modq (μ₁ + ρ₂).1 + MoulinMajority.Correct.offset P.k + scale P.c (modq s₁.1) := by
    rw [← pub]; abel
  have len : (ph ++ d.log).length ≤ 166 := lg ▸ tl₂.1
  obtain ⟨i₀, hi₀⟩ := List.mem_iff_getElem?.1 (show ((⟨0, by decide⟩ : Sit), S.key, S.v ⟨0, by decide⟩) ∈ m₂.1.2.2.stored by rw [← M.core, c2]; exact b.recs.2 sto _)
  obtain ⟨x₀, y₀, hx₀, mem₀⟩ := T₂'.of_rec hi₀
  have rd₀ := T₂'.reading mem₀
  rw [show ((⟨0, by decide⟩ : Sit), S.key, S.v ⟨0, by decide⟩).2.1 = key from hkey] at rd₀
  have up₀ : d₂.w.up.shares[i₀]? = some x₀.up := by rw [World.up, List.getElem?_map, hx₀]; rfl
  refine ⟨roomy Tri, kitUp kit, ⟨0, fun _ => Classical.arbitrary _, 0, 0⟩, drawnOf tab, d.log.map entryUp, ph.map entryUp, d.w.up, d₂.w.up, key, s₁, μ₁ + ρ₂, 0, msg, request, Ky, (K · (.nonce 0)),
    fun m => Keyed.zAt P.c (K' m), Common.image A₁ ρ₂, made, drawn, fun n j => wordOf S.t n (V.B n j) j, wordFor S.t, P, MoulinMajority.Correct.assemble (key.pk A₁) wt P
      (modq (μ₁ + ρ₂).1 + MoulinMajority.Correct.offset P.k + scale P.c (modq s₁.1)), ?_⟩
  intro X A' pk' row at' x secret opened' Near wt' log t rounding kept'
  have relay {t₀ : MoulinMajority.Task Tri} {t₁ N task c word y} (e : t₀ = .keygen 0 ∧ t₁ = .keygen 0 ∨ ∃ key, t₀ = tb key ∧ t₁ = .batch univ key 4) {j : Sit}
      (s : ∃ e ∈ d.t.2[c]?, e.party = j ∧ e.task = task) (a : ⟨.start j task, some (y 0 j)⟩ ∈ d.log)
      (v : d.log.repliesTo c = (List.range N).map fun n => (replyIn t₀ n (word n) (y n) j, some (y (n + 1) j))) :
      Relayed (G := roomy Tri) (d.log.map entryUp) d.w.up t₁ N word y c j := by
    obtain ⟨τ, hτ, p, k⟩ := s
    obtain ⟨x, hx⟩ : ∃ x, d.w.sessions[c]? = some x := ⟨_, List.getElem?_eq_getElem (T₀.seen ▸ (List.getElem?_eq_some_iff.1 hτ).1)⟩
    obtain ⟨p', k', -⟩ := T₀.sessions _ x τ hx hτ
    refine ⟨x.up, by rw [Option.mem_def, at_up, hx]; rfl, p'.symm.trans p, ?_, by rw [repliesTo_up, v]; simp only [replyIn_up e]⟩
    rw [show x.up.task = task from k'.symm.trans k]; exact List.mem_map_of_mem (f := entryUp) a
  have eA : A' = A₁ := gA
  have epk : pk' = key.pk A₁ := congrArg key.pk eA
  have erow : row = Class.c32.row := rfl
  have eat (c j) : at' c j = curve 1 c (Tri.point j) := congrArg (curve · c _) (tb_f key)
  have ewt : wt' = wt := by rw [← hwt, ← eA]
  have eX : X.ora = S.g := ora
  have ll : log.length = (ph ++ d.log).length := by simp [log]
  rw [epk, ewt, eX, eA, show secret = _ from sec, show opened' = _ from opened, pub, zeq, ll]
  refine ⟨⟨kit_ok', ⟨laid.1, laid.2⟩, F.env.sized, by simp only [Reach]; omega, by simp only [MoulinMajority.Clean.Sizes]; exact ⟨by decide, by omega, by omega, by omega⟩,
      fun | .inl z => M.fair (.inl (.inr (.inr z))) | .inr z => M.fair (.inr (.inl z))⟩, ⟨rfl, by rw [home]; exact trio_on_zero, rfl, rfl⟩, ⟨pl.up, onw.up, T₂'.whole, by simpa using tl.1, by simpa using lph, by simp [World.up, ← T₀.seen, g.wire.2.2.2]⟩,
    ⟨rng, pass, hT, fun h => by simpa [s₁] using congrFun h ⟨768, by decide⟩, s2, hK0⟩, ⟨by rw [part, dr]; rfl, by rw [part, dr]; rfl, fun c r y u => ?_⟩, ?_, fun j => ?_,
    ⟨by simp only [Near, show x = x₁ from xs]; exact near_key, ?_, fun y' nr e => ?_⟩, ⟨MoulinMajority.Correct.picked_iff.2 pick, Pc ▸ Live.fine_weight, by rw [hpk, ← Pc]; exact t1⟩,
    ⟨rfl, rfl⟩, ⟨acc, others, less⟩, ⟨i₀, ⟨_, up₀, _, reads_up.2 rd₀⟩, fun _ => ⟨_, up₀, _, _, reads_up.2 rd₀, rng, by rw [show X.ora (.a key.rho) = A₁ from gA]; exact hT⟩, ?_⟩, fun no on' won => ?_⟩
  · obtain ⟨⟨x, y'⟩, u, e⟩ := List.mem_map.1 (show _ ∈ (ph ++ d.log).map entryUp by rw [List.map_append]; exact u)
    cases x <;> cases e
    exact tl₂.2 _ _ _ (lg ▸ u)
  · have z : rounding = 0 := funext fun e => sum_eq_zero fun i _ => by
      rw [partsIn_up (.inr ⟨key, ht, rfl⟩), toCoordinator_up]
      exact rounding_zero ht Z (said 2 (by decide) i) (fun n => by rw [tied.field]; exact hfield i n) e
    have i0 : MoulinMajority.imageOf A₁ 0 = 0 := (congrArg (· + _) (Prep.app_zero A₁)).trans (zero_add _)
    rw [z, wordFor, if_pos rfl, ht]
    exact congrArg _ (funext fun e => by rw [MoulinMajority.ofQ, show MoulinMajority.after _ (0 : ℕ → Fq) = 0 from rfl, i0]; simp [Moulin.Engine.nth]; rfl)
  · obtain ⟨-, ⟨⟨g1, ⟨es, hs, st, e1⟩, -⟩, g2⟩, -⟩ := q₂ j
    obtain ⟨l, hl', -, a, -⟩ := (q j).2
    obtain ⟨a', u1, -, u3, u4, u5⟩ := runs j
    obtain ⟨τ, hτ, E⟩ := g.ents j
    obtain ⟨eb, hb⟩ : ∃ eb, d.w.sessions[cl j]? = some eb := ⟨_, List.getElem?_eq_getElem (T₀.seen ▸ (List.getElem?_eq_some_iff.1 hτ).1)⟩
    rw [M.core] at u1
    obtain ⟨bt, H, keep, p', l', e2, ⟨pb, R⟩, ⟨l₁, e₁, a₁, v1, -, -, v4, v5, -, v7, v8, v9, -⟩, hl₂, lt, nk⟩ :=
      ready_of T₀ hb hτ E.live fun un => by simpa [u5] using un l _ a' hl' (a.trans (he j)) u1
    cases hl'.symm.trans v1
    cases (a.trans (he j)).symm.trans v4
    cases u1.symm.trans v5
    obtain rfl : p' = p j := Option.some.inj (Option.some.inj (v9.symm.trans u5))
    have four : 0 < bt.attempts.val.length := by rw [R.count, ← v8, u3, show D₀.task = tb key from ht]; exact Nat.succ_pos 3
    have at0 := R.attempts 0 four
    rw [img] at at0
    obtain ⟨a₀, ea, at0⟩ := rel_some at0
    have pj := (T₀.sessions _ eb τ hb hτ).1.symm.trans E.party
    have kj := kept.2 j.val fun i e => by have := c3 i; have : j.val < 3 := j.2; omega
    refine ⟨j.val, cl j, 6 + j.val, relay (.inl ⟨rfl, congrArg _ home⟩) (kj.2 ▸ seen j) (kept.1 (talk j).1) (kj.1.trans (talk j).2),
      relay (.inr ⟨key, ht, rfl⟩) ⟨τ, hτ, E.party, E.task⟩ (talk' j).1 (talk' j).2, ⟨eb.up, by rw [Option.mem_def, at_up, hb]; rfl, pj, ?_, bt, a₀, e2, by rw [List.getElem?_eq_getElem four, ea], ?_⟩,
      ⟨es.up, by rw [Option.mem_def, at_up, hs]; rfl, st, e1⟩, List.mem_map_of_mem (f := entryUp) g1, ?_, ?_⟩
    · have tt := lt.task.2
      revert tt; rw [Session.up]; rcases hz : eb.base with _ | z
      · exact fun tt => absurd (.inl tt.2) nk
      · rintro ⟨_, ⟨_, v, mem, -⟩, -⟩
        have a := recs₀ (List.of_mem_zip (List.of_mem_zip mem).2).2
        have zj : z.party = j := (pl.own eb (List.mem_of_getElem? hb) z hz fun v => nk (.inr v)).trans pj
        have rd := T₀.reading mem
        rw [a.1, a.2, (T₀.stores _ mem).party.2.1, zj] at rd
        exact ⟨z.up, rfl, List.mem_map_of_mem (List.of_mem_zip mem).1, zj, reads_up.2 (eat Ky j ▸ rd)⟩
    · rw [eat, ← onK j _ (by simp), ← u4, v7]; exact holds_of at0
    · rw [repliesTo_up, g2]
      refine List.map_congr_left fun n u => Prod.ext ?_ rfl
      exact (replyTo_words' home ht V (fun _ => by rw [← ht]; rfl) (List.mem_range.1 u) j).symm
    · beta_reduce; rw [wordOf_last, (V.values j).2.2, lz, eat]; exact congrArg _ (lin_keep (lin_signZs _ _) (zAt_reads _) (onc j))
  · have e : (both fun k => (K 0 (.nonce 0) k).2) = (modq μ₁.1, modq μ₁.2) := Prod.ext sec (funext fun i => by
      have := i.2
      show (K 0 (.nonce 0) (1280 + i)).2 = _
      rw [hn0 _ (by omega)]
      show ((MoulinMajority.flat μ₁ (1280 + i) : ℤ) : Fq) = _
      rw [MoulinMajority.flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl)
    rw [Keyed.image_sum, MoulinMajority.imageOf, e, Common.image.eq_def A₁ μ₁]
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
      let ⟨_, ⟨⟨_, _, e, a, c⟩, _⟩, _⟩ := q₂ j; ⟨_, List.mem_map_of_mem (f := Prod.map Session.up id) a, c⟩
    obtain ⟨-, ⟨⟨-, -, e', he', -, rq⟩, -⟩, -⟩ := q₂ ⟨0, by decide⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
    obtain ⟨-, -, -, z, hz, _, ⟨yz, vz, memz, -⟩, -⟩ := (List.forall₂_iff_get.1 T₂'.started).2 i hi (T₂'.started.length_eq ▸ hi)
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
      simp only [MoulinMajority.KeyInfo.pk, e2]
      rw [e1]
end Refine.Moulin.Honest
