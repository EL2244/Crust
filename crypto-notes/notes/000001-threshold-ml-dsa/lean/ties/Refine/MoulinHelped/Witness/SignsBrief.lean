import Refine.MoulinHelped.Witness.Brief
import Refine.MoulinHelped.Witness.Signs
import MoulinHelped.Witness.NonzeroKeyOnBytes.FastValues
import MoulinHelped.Witness.NonzeroKeyOnBytes.Values
open Common Shared.Gauss Moulin.Proof MoulinMajority MoulinHelped MoulinHelped.Correct
/-! # An honest four-round phase of the code reaches a signature -/
noncomputable section
namespace Refine.Helped.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte moulin_majority MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open MoulinHelped.ByteMove MoulinHelped.ByteMove.Run MoulinHelped.ByteMove.Run.Sign MoulinHelped.ByteMove.Run.Sign.Keyed
open MoulinHelped.Linking (passAt)
open MoulinHelped.Fast.Witness (pickAt chOf muOf keeperKeep trueSum true_sums chOf_at)
open Moulin.Proof.Box (Ora)

theorem not_refused {g pk m σ} (acc : Correct.Accepted g pk m σ) : ¬ Correct.Refused g pk m σ.ct σ.z := fun no => by
  have pure {a b : Prop} (e : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff _ _).1 (e ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
  have e : Common.fixed g (verify MoulinHelped.hash pk m ⟨σ.ct, σ.z, σ.h⟩) = .pure (size (centred σ.z) < 524288 - 196 ∧
    σ.ct = take 48 (g (.h (Up.Table.mu g pk m ++ w1Encode fun i => useHint (σ.h i) (recomputed pk (sampleInBall (g (.h σ.ct))) σ.z i))))) := rfl
  exact (pure (e.symm.trans (no.2 σ.h))).mp (of_eq_true (pure ((Correct.accepts_eq g pk m σ).symm.trans acc))).1
attribute [local irreducible] pickOffset Moulin.Proof.least Up.Table.pick in
theorem signsBrief_of (room : 768 ≤ kit.m) : Helped.SignsBrief := fun bits => by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  obtain ⟨rid, hr⟩ : ∃ rid, (keyR 0).sid = rid := ⟨_, rfl⟩
  obtain ⟨msg, lm, first⟩ : ∃ msg : Bytes, msg.length = 65 ∧ msg.take 1 ≠ [255] := ⟨List.replicate 65 0, List.length_replicate, by decide⟩
  obtain ⟨o, hA₁, t1, hver⟩ := verifies_at msg lm
  obtain ⟨T, δ, N, κ₁, wd₁, key, he, hl, hT, Kr, hK0, -, hKy₁⟩ := key_made_at o s₁ rng hbits
  obtain ⟨T', N', κ, hbe, -, ⟨u, hu, hux⟩, ⟨V₀, hV, pad₀, hu0, hm0, hn0, h0, hj⟩, -, -, late₀⟩ := batch_bare key hl.home
  obtain ⟨tab, S, hg, L, T₁, T₂, rid₂, wd, p, ν, parts, f, cl, nm', pk, ro, M, F, ht, hN, hkey, hfin, sto, bl, hKy, tied, ⟨late0, pad0⟩, tk, low,
    d, w, m, tl, r, ⟨-, b, A, inj, q⟩, g⟩ := ready_at room bits he hl hKy₁ hbe late₀ (fun j => by rw [hV, pad₀]) hr
  subst hg
  have home := hl.home
  replace q (j) := And.intro (show S.RunAt (L.core m) j 19 (A j) from (q j).1) (q j).2
  have kd : Script.Kind S.t := .inr ⟨_, home, ht⟩
  have pa : passAt S.t = 17 := by rw [ht]; rfl
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  obtain ⟨r1, r2⟩ := rounds₂ key u hux
  rw [hA₁] at hT
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₂)) : Digits) = wt at pick acc others less
  generalize hP : (⟨Moulin.Proof.least Class.c32.row A₁ wt 0, take 48 Shared.Gauss.Live.fineOut, Shared.Gauss.Live.fineBall⟩ : _root_.Moulin.Proof.Pick) = P at pick acc others less
  have Pc : Shared.Gauss.Live.fineBall = P.c := congrArg (·.c) hP
  let j₀ : Sit := ⟨0, by decide⟩
  let c (m : ℕ) : MoulinHelped.OutputShares := withKey (match m with | 0 => V₀ | _ => 0) (cut (2944, 1280) (Kr m))
  have onc (j y) (hy : y ≠ .pad) : S.own j y = curve 1 (c · y) (Tri.point j) := by
    by_cases e : y = .key
    · subst e; exact (hKy j).1
    · have off (K v) : withKey K v y = K y := by cases y <;> first | rfl | exact absurd rfl e
      rw [tied.out j y e hy, hV]; simp [c, off, curve, sum_range_succ]
  have cK : c 0 .key = keyAndGram Class.c32.row s₁ := hK0
  have hdv := tied.d (fun m => c m .key - c m .keyMask) fun j => by rw [onc j .key nofun, onc j .keyMask nofun, curve_less]
  obtain ⟨pool, rfl⟩ : ∃ pool : MoulinHelped.ReadyBatch, p = fun _ => pool := ⟨p j₀, funext fun j => by
    obtain ⟨a1, a2, a3⟩ := tied.pool j
    obtain ⟨b1, b2, b3⟩ := tied.pool j₀
    have e (x y : MoulinHelped.ReadyBatch) (h1 : x.key = y.key) (h2 : x.A = y.A) (h3 : x.maskedKey = y.maskedKey) (h4 : x.image = y.image) : x = y := by
      cases x; cases y; cases h1; cases h2; cases h3; cases h4; rfl
    exact e _ _ (a1.trans b1.symm) (a2.trans b2.symm) ((hdv j).trans (hdv j₀).symm) (a3.trans b3.symm)⟩
  obtain ⟨pK, pA, pI⟩ : pool.key = key ∧ pool.A = _ ∧ pool.image = _ := tied.pool j₀
  rw [hA₁] at pA pI
  have pD : pool.maskedKey = _ := hdv j₀
  let D₀ : MoulinHelped.Transcript Tri := ⟨S.t, S.past 19⟩
  let own := keeperKeep S.t pool S.own
  have late (j) : ∃ e, A j = .inr e ∧
      ∃ a ∈ (L.core m).2.runs[e]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = (1, own j) ∧ a.result = some (some pool) := by
    have := (q j).1
    revert this; rcases A j with c | c <;> intro this
    · exact absurd this.1 (by rw [pa]; exact show ¬ 19 < 17 by decide)
    · obtain ⟨-, -, -, -, a, b1, b2, b3, -, -, b5⟩ := this
      obtain ⟨b5, b4⟩ := b5 (by rw [pa, hN]) pool (by rw [hfin]; rfl)
      exact ⟨c, rfl, a, b1, b2, b3, b4.trans (congrArg (·, own j) bl), b5⟩
  choose e he runs using late
  have ks : S.t.signers = univ := ht ▸ tb_keeps _
  have rho : Common.image A₁ (rounded (tb key) u 0) = Common.image A₁ ρ₂ := by simp only [Common.image, r1, r2]
  have img : pool.image 0 = some (Common.image A₁ ρ₂) := by
    rw [pI]
    simp only [hu, Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  let ch : ℕ → Option Shared.Gauss.Chal := fun τ => if τ = 0 then some P.c else none
  have live : [0].filter (ch · ≠ none) = [0] := List.filter_cons_of_pos (by simp [ch])
  obtain ⟨W, eW⟩ : ∃ W, W = trueSum S.t pool S.own j₀ fun _ => sentW pool.A [0] (pool.on [0]) := ⟨_, rfl⟩
  obtain ⟨X, eX⟩ : ∃ X, X = trueSum S.t pool S.own j₀ fun _ => sentGv S.t pool.maskedKey ch [0] [0] W := ⟨_, rfl⟩
  obtain ⟨Y, eY⟩ : ∃ Y, Y = trueSum S.t pool S.own j₀ fun i => sentAcc S.t i ch [0] X := ⟨_, rfl⟩
  obtain ⟨vW, vX, vY, vZ⟩ := true_sums S.t pool S.own j₀ (c := c) (trio_ok 1) kd.ok ⟨_, _, _, ht, rfl⟩ (by rw [ht]; exact show 0 < 4 by norm_num)
    (fun j _ y hy => (onc j y (by rcases hy with rfl | rfl | ⟨τ, rfl | rfl | rfl⟩ <;> exact nofun)).trans (by
      rw [kd.f]; simp only [curve, Finset.sum_apply, Pi.smul_apply]))
    (sum_eq_zero fun j _ => pad0 j) live eW eX eY
  have sums (n) := true_eq (p := pool) (o := S.own) (ch := ch) (W := W) (X := X) (Y := Y) ks j₀ n
  have sW := (sumOf_eq ks (show 0 < 3 by norm_num)).trans ((sums 0).symm.trans eW.symm)
  have sX := (sumOf_eq ks (show 1 < 3 by norm_num)).trans ((sums 1).symm.trans eX.symm)
  have sY := (sumOf_eq ks (show 2 < 3 by norm_num)).trans ((sums 2).symm.trans eY.symm)
  have nq : both (fun k => (c 0 (.nonce 0) k).2) = (modq μ₁.1, modq μ₁.2) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> have := i.2
    · show (V₀ (.nonce 0) i).2 = _; rw [hn0 i (by omega)]; show ((MoulinHelped.flat μ₁ i : ℤ) : Fq) = _; rw [MoulinHelped.flat, if_pos (by omega), nth_fin]; rfl
    · show (V₀ (.nonce 0) (1280 + i)).2 = _; rw [hn0 _ (by omega)]; show ((MoulinHelped.flat μ₁ (1280 + i) : ℤ) : Fq) = _
      rw [MoulinHelped.flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl
  have W0 : (enc' 14 fun k : Fin (6 * 256) => (W (1536 * 0 + k)).2 + Common.image A₁ ρ₂ k : Digits) = wt := by
    rw [← hwt, Keyed.image_sum]
    refine congrArg (enc' 14) (funext fun k => congrArg (· + _) ?_)
    rw [mul_zero, zero_add, vW k k.2, pA]
    simp only [imaged, nth_fin, imageOf, nq]; rfl
  have row : S.t.row = Class.c32.row := by rw [ht]; rfl
  have hch : chOf (pickAt S.g S.t.row pool.A (muOf S.g pool msg) (tildes pool [0] W)) = ch := chOf_at S.g _ _ _ _ _ (by
    simp only [MoulinHelped.ReadyBatch.on, List.mem_singleton, if_true, img, Option.getD_some, W0, muOf, pK, pA, row]; exact pick)
  have adm : Admitted S.t.row (X 0).1 0 := by
    have e := gv_true S.t x₁ s₁ (m := fun _ => 0) (d := pool.maskedKey) (o := c 0) (τ := 0)
      (fun k hk => by
        simp only [pD, cut_fst, if_pos hk, Pi.sub_apply, Prod.fst_sub, show (c 0 .keyMask k).1 = 0 from hm0 k, cK, sub_zero, zero_add]
        exact FirstBatch.plain_low _ _ hk)
      (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [MoulinHelped.flat, nth_eq, modP]; split_ifs <;> simp))
      (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
        rw [cK, row]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]) Shared.Gauss.Live.fineBall
    rw [vX, show (ch 0).getD 0 = P.c from rfl, ← Pc, e, show (c 0 (.noise 0) 0).1 = _ from h0, row]
    exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  have one : ∑ j ∈ range 120 with Admitted S.t.row (X 0).1 j, (c 0 (.noise 0) (1 + j)).1 = 1 := by
    rw [sum_congr rfl fun j _ => show (c 0 (.noise 0) (1 + j)).1 = _ from hj j, sum_eq_single 0]
    · simp [hotOf]
    · intro j _ h; simp [hotOf, Ne.symm h]
    · intro h; exact absurd (mem_filter.2 ⟨by simp, adm⟩) h
  let ρ := Run.ridOf ν (Ideal.table rid) parts
  let V := briefAt (g := S.g) (msg := msg) ρ (decoded S.t (listOf S.t (at' S.t 18) (S.B 18))) rfl sW sX sY hch fun j => vY j (ks ▸ mem_univ j)
  have lρ : ρ.length = 64 := Approvals.hashOf_length ..
  have far := far_dgm rid (n := 203) (.inr rfl)
  let Nn (m : ℕ) : Vals := c m (.nonce 0)
  let Cn (m : ℕ) : Vals := c m (.noise 0)
  obtain ⟨d₂, w₂, m₂, tl₂, ⟨n, pl, Td⟩, -, q₂⟩ := brief_all (V := V) F kd ks M.peek (fun l r p m e y z a b x c d v =>
      M.onward late0 l r p m e y z a b x (c ▸ kd.new) (d ▸ far.1) (d ▸ far.2) v) (fun _ => rfl) tk (by rw [part, small' _ _ lρ (by rw [lm]; norm_num)]; rfl)
    (fun j r y e => ⟨_, congrArg (shortShut S.t j ch [0] X) (e.trans sY)⟩)
    (brief_open (V := V) (task := MoulinHelped.encode parts) (no := 1) (z₀ := L.core m) (e := e) (cl := cl) (ρ := ρ) (D₀ := D₀) (p := fun _ => pool)
      (P := fun j => Carries (tablesOf tab) (cl j) j key (curve 1 Kr (Tri.point j)) (curve 1 Nn (Tri.point j)) (curve 1 Cn (Tri.point j))
        (Common.image A₁ ρ₂)) F kd ks rfl
      (fun i j u => inj (by rw [he, he, u])) rfl (fun l e ts msg m y z a b v =>
        M.brief late0 l e ts msg m y z (a ▸ kd.new) (b ▸ far.1) (b ▸ far.2) v) (fun j => ks ▸ mem_univ j) (fun _ => ⟨rfl, rfl⟩) rfl (by rw [lm]; norm_num) lρ rfl
      (by
        refine (encode_length_le _ fun p u => ?_).trans_lt (by simp [lm, lρ, MoulinHelped.counted])
        refine lt_trans (b := 2 ^ 7) ?_ (Nat.pow_lt_pow_right (by decide) (by decide))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at u
        rcases u with rfl | rfl | rfl | rfl <;> simp [lm, lρ, MoulinHelped.counted]) first tl r rfl ⟨g.wire.2.2.1, g.wire.2.2.2⟩ b.met
      (fun j => by
        obtain ⟨l, hl, W, a, -, -, ow⟩ := (q j).2
        obtain ⟨a', u1, u2, u3, u4, u5⟩ := runs j
        obtain ⟨x, hx, E⟩ := g.ents j
        exact ⟨⟨x, hx, E.party, E.task, E.live, E.got nofun (by simp [lvl])⟩, ⟨l, hl, W.1, W.2.1, W.2.2.2.1, a.trans (he j), (W.2.2.2.2.2.2.2.1 (show 1 ≤ 19 by decide)).1, W.2.2.2.2.1,
          ow (by rw [ht]; exact (by decide : (4 : ℕ) ≠ 0)) rfl⟩,
          a', u1, u2, u3, u4, u5, by rw [img]; nofun⟩)
      fun j d' w' m' ⟨_, pl', U⟩ st e₁ e₂ e₃ ⟨es, hs, bt, rd⟩ => by
        obtain ⟨l, hl, -, a, -⟩ := (q j).2
        obtain ⟨a', u1, -, -, u4, u5⟩ := runs j
        obtain ⟨x, hx, E⟩ := g.ents j
        rw [F.core] at st e₃
        obtain ⟨⟨z, hz, y, v, mem⟩, k1, nk, a₀, k2, k3, k4⟩ := U.batch hs rd (e₁.trans hx) E.live (e₂.trans hl) (a.trans (he j)) (e₃.trans u1) u5 img
        rw [show a'.own.2 = own j from congrArg (·.2) u4] at k1 k3 k4
        have pj := (U.sessions _ es x hs (e₁.trans hx)).1.symm.trans E.party
        have zj : z.party = j := (pl'.own es (List.mem_of_getElem? hs) z hz fun v => nk (.inr v)).trans pj
        obtain ⟨v1, v2⟩ := b.recs.1 v (by rw [← st]; exact (List.of_mem_zip (List.of_mem_zip mem).2).2)
        have reads := U.reading mem
        rw [v1, v2, (U.stores _ mem).party.2.1, zj, hkey, (hKy j).2] at reads
        refine ⟨es, hs, pj, ⟨z, hz, (List.of_mem_zip mem).1, zj, reads⟩, bt, a₀, rd, ?_, k2, ?_, ?_⟩
        · refine Sign.holdsQ_tab.2 ((Sign.holdsQ_tab.1 k1).congr fun i hi => ?_)
          rw [show own j .key = S.own j .key from update_of_ne (by simp) .., (hKy j).1, ← More.cut_line]
          exact if_pos hi
        · rwa [show own j (.nonce 0) = S.own j (.nonce 0) from update_of_ne (by simp) .., onc j (.nonce 0) nofun] at k3
        · rwa [show own j (.noise 0) = S.own j (.noise 0) from update_of_ne (by simp) .., onc j (.noise 0) nofun] at k4)
  have ora : (tablesOf tab).ora = S.g := M.ora
  have gA : (tablesOf tab).ora (Ora.a key.rho) = A₁ := by rw [ora]; exact hA₁ _
  have len : d₂.log.length ≤ 172 := tl₂.1
  have form (n) : sumForm S.t n = briefForm n := by
    have three : #S.t.signers = 3 := by rw [ks, card_univ, Fintype.card_fin]; rfl
    rcases n with _ | _ | _ | n <;> simp only [sumForm, briefForm, three]
  have sW' : ∑ j, (V.B 0 j).sum = W := (sums 0).symm.trans eW.symm
  have es1 : (fun k : Fin (5 * 256) => (c 0 .key k).2) = modq s₁.1 := funext fun k => by
    have := k.2
    rw [cK]; simp [MoulinHelped.keyAndGram, cut, MoulinHelped.flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
  have vz : (fun i : Fin (5 * 256) => (((∑ j, (V.B 3 j).sum) i).1.val : Fq)) = modq μ₁.1 + scale P.c (modq s₁.1) := funext fun k => by
    have z := vZ one k
    rw [es1, show (c 0 (.nonce 0) k).2 = modq μ₁.1 k from congrFun (congrArg (·.1) nq) k] at z
    rw [show ∑ j, (V.B 3 j).sum = _ from (sums 3).symm]
    exact z
  have zz : modq μ₁.1 + scale P.c (modq s₁.1) + modq ρ₂.1 + Correct.offset P.k = modq (μ₁ + ρ₂).1 + Correct.offset P.k + scale P.c (modq s₁.1) := by
    rw [show modq (μ₁ + ρ₂).1 = modq μ₁.1 + modq ρ₂.1 from funext fun _ => Int.cast_add _ _]; abel
  have nz : modq μ₁.1 + scale P.c (modq s₁.1) ≠ 0 := fun v => by
    have no := less [modq μ₁.1, scale P.c (modq s₁.1)] nofun (.cons₂ _ (.cons _ (.cons _ (.cons₂ _ .slnil))))
    rw [List.sum_cons, List.sum_cons, List.sum_nil, add_zero, v, sub_zero] at no
    exact not_refused acc no
  have sX' : ∑ j, (V.B 1 j).sum = X := (sums 1).symm.trans eX.symm
  have sec : (fun k : Fin (5 * 256) => (Nn 0 k).2) = modq μ₁.1 := congrArg (·.1) nq
  have pub : modq (μ₁ + ρ₂).1 - modq μ₁.1 = modq ρ₂.1 := funext fun i => by simp [modq]
  have xs : (both fun i => (Nn 0 i).1.valMinAbs) = x₁ := by
    have e (i) (u : i < 2816) : (Nn 0 i).1.valMinAbs = 30 := by
      rw [show Nn 0 i = _ from hn0 i u, flat_x₁ u]; exact (by decide +kernel : (((30 : ℤ) : _root_.Moulin.Fp)).valMinAbs = 30)
    exact Prod.ext (funext fun i => e i (by omega)) (funext fun i => e (1280 + i) (by omega))
  have im : (MoulinHelped.imageOf A₁ fun i => (Nn 0 i).2) = Common.image A₁ μ₁ := by
    rw [MoulinHelped.imageOf, show (both fun k => (Nn 0 k).2) = _ from nq, Common.image.eq_def A₁ μ₁]
  have sole (y' : Pair) (nr : Correct.Near 5 4 x₁.1 0 y'.1 ∧ Correct.Near 20 4 x₁.2 0 y'.2) (e : Common.image A₁ y' = Common.image A₁ (μ₁ + ρ₂)) : y' = μ₁ + ρ₂ :=
    image_inj (near_small le_rfl near_key.1) (near_small (by decide) near_key.2) (near_small le_rfl nr.1) (near_small (show 5 ≤ 20 by decide) nr.2) e
  refine ⟨roomy Tri, kitUp kit, ⟨0, fun _ => Classical.arbitrary _, 0, 0⟩, drawnOf tab, d₂.log.map entryUp, d₂.w.up, key, msg, ρ, cl, fun j => 6 + j.val, Kr, Nn, Cn,
    fun n j => (V.B n j).sum, s₁, μ₁ + ρ₂, Common.image A₁ ρ₂, P,
    Correct.assemble (key.pk A₁) wt P (modq (μ₁ + ρ₂).1 + Correct.offset P.k + scale P.c (modq s₁.1)), ?_⟩
  dsimp only
  rw [show Tables.of (kitUp kit) ⟨0, fun _ => Classical.arbitrary _, 0, 0⟩ (drawnOf tab) = tablesOf tab from rfl, gA, vz, sW', hwt, sec, pub, xs, im, zz, ora, home]
  refine ⟨⟨kit_ok', ⟨laid.1, laid.2⟩, F.env.sized, by simp only [Reach, List.length_map]; omega,
      by simp only [MoulinHelped.Clean.Sizes, List.length_map]; exact ⟨by decide, by omega, by omega, by omega⟩,
      fun | .inl z => M.fair (.inl (.inr (.inr z))) | .inr z => M.fair (.inr (.inl z))⟩, ⟨rfl, rfl, rfl⟩, ⟨pl.up, Td.whole, fun c r y u => ?_⟩,
    ⟨rng, fun v => absurd (congrFun v ⟨768, by norm_num⟩) (by simp [s₁]), s2, hT, hK0⟩, fun j => ?_,
    ⟨near_key, by rw [Keyed.image_sum], sole⟩, ⟨fun i => ?_, by rw [row, ← sX'] at one; exact one, rfl, nz⟩,
    ⟨Correct.picked_iff.2 pick, Pc ▸ Live.fine_weight, by rw [hpk, ← Pc]; exact t1⟩, rfl, acc, others, less⟩
  · obtain ⟨⟨x, y'⟩, u, e⟩ := List.mem_map.1 u
    cases x <;> cases e
    exact tl₂.2 _ _ _ u
  · obtain ⟨-, ⟨-, g1, g2⟩, -⟩ := q₂ j
    simp only [← form]
    refine ⟨g1.up_sign fun _ h => h.up, fun n u => ⟨replyTo V n j, ?_, (g2 n u).up_reply fun _ h v => (h v).up⟩⟩
    rw [replyTo, show unframe (framed _ _) = _ from Coordinator.unframe_le (brief_short kd ks ⟨laid.ok, kd.ok, bits⟩ (V.B n) u j).1, bf_form u.le]
    simp [commonOf, privateOf, Field.sources, ks]
  · rw [vW i i.2, pA, ← im]
    simp only [imaged, nth_fin]; rfl
end Refine.Helped.Honest
