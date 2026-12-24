import MoulinHelped.Witness.FastSigningOnBytes.All
import MoulinHelped.Witness.NonzeroKeyOnBytes.All
import MoulinHelped.Witness.NonzeroKeyOnBytes.FastValues
import MoulinHelped.Witness.Spec.NonzeroKeyFastOnBytes
open Common MoulinMajority MoulinHelped.ByteMove.Run.Ideal MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign.Keyed
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Approvals MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Run.Ideal (table)
open MoulinHelped.Fast.Witness (pickAt chOf muOf keeperKeep trueSum true_sums chOf_at)
open Moulin.Proof.Box (Ora)

attribute [local irreducible] pickOffset least Up.Table.pick in
theorem _root_.MoulinHelped.ByteMove.Run.Sign.signsNonzeroKeyFast : Wit.SignsNonzeroKeyFast := by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  obtain ⟨rid, hr⟩ : ∃ rid, (keyR 0).sid = rid := ⟨_, rfl⟩
  obtain ⟨o, hA₁, t1, hver⟩ := verifies_at (255 :: dgm rid 203) (by simp [dgm])
  obtain ⟨T, δ, N, κ₁, wd₁, key, he, hl, hT, Kr, hK0, tags, hKy₁⟩ := key_made_at o s₁ rng hbits
  obtain ⟨T', N', κ, hbe, -, ⟨u, hu, hux⟩, ⟨V₀, hV, pad₀, hu0, hm0, hn0, h0, hj⟩, hfield, hshare, late₀⟩ := batch_bare key hl.home
  obtain ⟨tab, S, hg, L, T₁, T₂, rid₂, wd, p, r₀, f₁, f₂, f₃, ν, parts, f, cl, pk, M, ht, hN, hkey, hκ, hfin, sto, bl, word, hKy, tied, ⟨late0, pad0⟩, kp,
    rd, ρ₀, T₀, k2, k3, k4, d, w, m, r, ⟨-, b, A, inj, q⟩, g, rep⟩ := ready_at he hl hKy₁ hbe late₀ (fun j => by rw [hV, pad₀]) hr
  subst hg
  have home := hl.home
  replace q (j) := And.intro (show S.RunAt (L.core m) j 19 (A j) from (q j).1) (q j).2
  have kd : Script.Kind S.t := .inr ⟨_, home, ht⟩
  have pa : passAt S.t = 17 := by rw [ht]; rfl
  let msg := holdsOf (Ideal.table rid) r₀
  rw [show 255 :: dgm rid 203 = msg from (congrArg (fun c => 255 :: List.ofFn (Ideal.mark rid c)) (Ideal.code_holds _)).symm] at hver
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  obtain ⟨r1, r2⟩ := rounds₂ key u hux
  rw [hA₁] at hT
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₂)) : Digits) = wt at pick acc others less
  generalize hP : (⟨least Class.c32.row A₁ wt 0, take 48 Shared.Gauss.Live.fineOut, Shared.Gauss.Live.fineBall⟩ : Pick) = P at pick acc others less
  have Pc : Shared.Gauss.Live.fineBall = P.c := congrArg (·.c) hP
  let j₀ : Sit := ⟨0, by decide⟩
  let c (m : ℕ) : OutputShares := withKey (match m with | 0 => V₀ | _ => 0) (cut (2944, 1280) (Kr m))
  have onc (j y) (hy : y ≠ .pad) : S.own j y = curve 1 (c · y) (Tri.point j) := by
    by_cases e : y = .key
    · subst e; exact (hKy j).1
    · have off (K v) : withKey K v y = K y := by cases y <;> first | rfl | exact absurd rfl e
      rw [tied.out j y e hy, hV]; simp [c, off, curve, sum_range_succ]
  have cK : c 0 .key = keyAndGram Class.c32.row s₁ := hK0
  have hdv := tied.d (fun m => c m .key - c m .keyMask) fun j => by rw [onc j .key nofun, onc j .keyMask nofun, curve_less]
  obtain ⟨pool, rfl⟩ : ∃ pool : ReadyBatch, p = fun _ => pool := ⟨p j₀, funext fun j => by
    obtain ⟨a1, a2, a3⟩ := tied.pool j
    obtain ⟨b1, b2, b3⟩ := tied.pool j₀
    have e (x y : ReadyBatch) (h1 : x.key = y.key) (h2 : x.A = y.A) (h3 : x.maskedKey = y.maskedKey) (h4 : x.image = y.image) : x = y := by
      cases x; cases y; cases h1; cases h2; cases h3; cases h4; rfl
    exact e _ _ (a1.trans b1.symm) (a2.trans b2.symm) ((hdv j).trans (hdv j₀).symm) (a3.trans b3.symm)⟩
  obtain ⟨pK, pA, pI⟩ : pool.key = key ∧ pool.A = _ ∧ pool.image = _ := tied.pool j₀
  rw [hA₁] at pA pI
  have pD : pool.maskedKey = _ := hdv j₀
  let D₀ : Transcript Tri := ⟨S.t, S.past 19⟩
  let own := keeperKeep S.t pool S.own
  have late (j) : ∃ e, A j = .inr e ∧ S.Passed (L.core m) j ∧
      ∃ a ∈ (L.core m).2.runs[e]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = (1, own j) ∧ a.result = some (some pool) := by
    have := (q j).1
    revert this; rcases A j with c | c <;> intro this
    · exact absurd this.1 (by rw [pa]; exact show ¬ 19 < 17 by decide)
    · obtain ⟨-, ps, -, -, a, b1, b2, b3, -, -, b5⟩ := this
      obtain ⟨b5, b4⟩ := b5 (by rw [pa, hN]) pool (by rw [hfin]; rfl)
      exact ⟨c, rfl, ps, a, b1, b2, b3, b4.trans (congrArg (·, own j) bl), b5⟩
  choose e he ps runs using late
  have ks : S.t.signers = univ := ht ▸ tb_keeps _
  have tot (y) (h1 : y ≠ .pad) (h2 : y ≠ .part) : secretOf S.t.parties S.t.f own y = c 0 y := by
    rw [kd.old, kd.f]; exact More.total_line (X := (c · y)) fun j => (update_of_ne h2 ..).trans (onc j y h1)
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
    · show (V₀ (.nonce 0) i).2 = _; rw [hn0 i (by omega)]; show ((flat μ₁ i : ℤ) : Fq) = _; rw [flat, if_pos (by omega), nth_fin]; rfl
    · show (V₀ (.nonce 0) (1280 + i)).2 = _; rw [hn0 _ (by omega)]; show ((flat μ₁ (1280 + i) : ℤ) : Fq) = _
      rw [flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl
  have W0 : (enc' 14 fun k : Fin (6 * 256) => (W (1536 * 0 + k)).2 + Common.image A₁ ρ₂ k : Digits) = wt := by
    rw [← hwt, Keyed.image_sum]
    refine congrArg (enc' 14) (funext fun k => congrArg (· + _) ?_)
    rw [mul_zero, zero_add, vW k k.2, pA]
    simp only [imaged, nth_fin, imageOf, nq]; rfl
  have row : S.t.row = Class.c32.row := by rw [ht]; rfl
  have hch : chOf (pickAt S.g S.t.row pool.A (muOf S.g pool msg) (tildes pool [0] W)) = ch := chOf_at S.g _ _ _ _ _ (by
    simp only [ReadyBatch.on, List.mem_singleton, if_true, img, Option.getD_some, W0, muOf, pK, pA, row]; exact pick)
  have adm : Admitted S.t.row (X 0).1 0 := by
    have e := gv_true S.t x₁ s₁ (m := fun _ => 0) (d := pool.maskedKey) (o := c 0) (τ := 0)
      (fun k hk => by
        simp only [pD, cut_fst, if_pos hk, Pi.sub_apply, Prod.fst_sub, show (c 0 .keyMask k).1 = 0 from hm0 k, cK, sub_zero, zero_add]
        exact FirstBatch.plain_low _ _ hk)
      (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [flat, nth_eq, modP]; split_ifs <;> simp))
      (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
        rw [cK, row]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]) Shared.Gauss.Live.fineBall
    rw [vX, show (ch 0).getD 0 = P.c from rfl, ← Pc, e, show (c 0 (.noise 0) 0).1 = _ from h0, row]
    exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  have one : ∑ j ∈ range 120 with Admitted S.t.row (X 0).1 j, (c 0 (.noise 0) (1 + j)).1 = 1 := by
    rw [sum_congr rfl fun j _ => show (c 0 (.noise 0) (1 + j)).1 = _ from hj j, sum_eq_single 0]
    · simp [hotOf]
    · intro j _ h; simp [hotOf, Ne.symm h]
    · intro h; exact absurd (mem_filter.2 ⟨by simp, adm⟩) h
  let ρ := ridOf ν (Ideal.table rid) parts
  let V := briefAt (g := S.g) (msg := msg) ρ (decoded S.t (listOf S.t (at' S.t 18) (S.B 18))) rfl sW sX sY hch fun j => vY j (ks ▸ mem_univ j)
  let f₄ := chain rid 119 [] fun n => commonOf S.t (bf S.t n) (V.B n) fun _ => zeros 64
  have far := far_dgm rid (n := 203) (.inr rfl)
  let Kn (y : Bytes) : Prop := ((Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) ∨ Tag rid 100 120 f₂ y) ∨ Tag rid 120 125 f₄ y
  obtain ⟨d₁, r₁, y₁, t₁⟩ := vouch_all (L := L) M.sound (K := Kn) r ⟨fun x m => .inl (g.seen x m), fun e m => (g.disk e m).1, fun j => (g.full j nofun).1,
    g.rosters, by simp, by simp⟩ rd ⟨.inl (.inl (.inr k2)), .inl (.inl (.inr k3)), .inl (.inl (.inr k4))⟩ univ
  obtain ⟨d₂, w₂, m₂, r₂, y₂, ⟨c1, c2, c3⟩, q₂⟩ := short_all (V := V) M.sound kd M.peek (fun l r p m e y z a b x c d v =>
      M.onward late0 l r p m e y z a b x (c ▸ kd.new) (d ▸ far.1) (d ▸ far.2) v) (fun _ => rfl)
      (fun n u => .inr (tag_view (by omega) (by omega)))
    (brief_all (L := L) (V := V) (parts := parts) (no := 1) (z₀ := L.core m) (e := e) (cl := cl) (ρ := ρ) (D₀ := D₀) (p := fun _ => pool) M.sound rfl
      (fun i j u => inj (by rw [he, he, u])) rfl (fun l e ts msg m y z a b v =>
        M.brief late0 l e ts msg m y z (a ▸ kd.new) (b ▸ far.1) (b ▸ far.2) v) (fun j => ks ▸ mem_univ j)
      (fun _ => ⟨rfl, rfl⟩) rfl (by simp only [msg, holdsOf, List.length_cons, hashOf_length]; norm_num)
      (hashOf_length ..) kp r₁ y₁ rfl ⟨g.wire.2.2.1, t₁ ▸ g.wire.2.2.2⟩ b.met fun j => by
        obtain ⟨l, hl, W, a, -, -, ow⟩ := (q j).2
        obtain ⟨a', u1, u2, u3, u4, u5⟩ := runs j
        exact ⟨t₁ ▸ g.traces j, ⟨l, hl, W.1, W.2.1, W.2.2.2.1, a.trans (he j), (W.2.2.2.2.2.2.2.1 (show 1 ≤ 19 by decide)).1, W.2.2.2.2.1,
          ow (by rw [ht]; exact (by decide : (4 : ℕ) ≠ 0)) rfl⟩,
          a', u1, u2, u3, u4, u5, by rw [img]; nofun⟩)
  have r0 : (V.r 0).sum = W := sW
  have r1' : (V.r 1).sum = X := sX
  have r2' : (V.r 2).sum = Y := sY
  have all (n) : ∑ j ∈ S.t.signers, (V.B n j).sum = trueSum S.t pool S.own j₀ (flightAt S.t pool ch W X Y n) := by rw [ks]; exact (sums n).symm
  let dw : Transcript Tri := ⟨S.t, { request := ([0], msg), fast := true } :: S.past 19⟩
  let bb : FastPhase Tri := ⟨1, key, dw, 0, κ.revealed, (modq ρ₂.1, modq ρ₂.2), V.r 0, V.r 1, V.r 2, fun j => (V.B 0 j).sum, fun j => (V.B 1 j).sum,
    fun j => (V.B 2 j).sum, fun j => (V.B 3 j).sum, 0, 0, 0, 0⟩
  let v := bb.phase
  have hdt : v.d.task = tb key := ht
  obtain ⟨pd, a, ma, adg, -, akept⟩ := ps j₀
  have arid : a.transcript.sid = some S.I := by rw [adg, pa]; exact S.past_rid 16
  have wd0 : (v.d.reply 4).word = 0 := by
    rw [← word, ← S.past_reply 19 3 (by decide)]
    simp only [v, bb, FastPhase.phase, dw, Transcript.reply, List.reverse_cons, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [S.past_length])]
  have vimg : v.image A₁ 0 = Common.image A₁ ρ₂ := funext fun k => by
    simp only [Phase.image, wd0, show v.told 0 = some u from hu, Option.getD_some, hdt, rho]
    exact zero_add _
  have R : v.Ready (L.core m₂) A₁ a := ⟨⟨by rw [adg]; exact (Task.after_plain kd.k).symm, _, _, ht⟩,
    ⟨j₀, by rw [c3, show v.key = S.key from hkey.symm]; exact rep nofun j₀⟩, ⟨c1 ▸ ma, by rw [arid]; rfl,
      by rw [arid, c1, pd, List.map_append, List.getElem?_append_right (by simp [bl, v, bb, FastPhase.phase])]; simp [bl, v, bb, FastPhase.phase],
      κ, by rw [akept, hκ]; rfl, rfl⟩, vimg⟩
  have dig : v.digits A₁ 0 = some wt := by
    have e : v.digits A₁ 0 = some (enc' 14 fun k => ((V.r 0).sum (1536 * 0 + k)).2 + v.image A₁ 0 k) := by
      simp only [v, bb]; generalize V.r 0 = r₁; generalize V.r 1 = r₂; generalize V.r 2 = r₃; rfl
    rw [e, vimg, r0, W0]
  have gA : S.g (Ora.a v.key.rho) = A₁ := hA₁ _
  have pk' : Correct.picksAt S.g v 0 = some P := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), gA, dig, Option.bind_some, hdt]
    exact pick
  have tk : v.taken (Correct.picksAt S.g v) = [0] := by
    have l : v.attempts.filter (Correct.picksAt S.g v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk'])
    rw [Phase.taken, l]; exact List.filter_cons_of_pos (decide_eq_true rfl)
  have H : Wit.Shown bb (L.core m₂) A₁ (Correct.picksAt S.g v) a own := by
    refine ⟨R, ⟨ks.trans kd.old.symm, rfl⟩, fun j _ => ?_, ⟨r0.trans (eW.trans (all 0).symm), r1'.trans (eX.trans (all 1).symm),
      r2'.trans (eY.trans (all 2).symm)⟩, ?_⟩
    · obtain ⟨-, -, ⟨y, hy, y1, y2, y3, y4, -⟩, -⟩ := q₂ j
      exact ⟨y, List.mem_of_getElem? hy, y1, y2, y3, (List.map_map ..).symm.trans (congrArg (List.map Message.sum) y4)⟩
    · show ∑ j ∈ range 120 with Admitted S.t.row ((V.r 1).sum ((v.taken _).idxOf 0)).1 j, (secretOf S.t.parties S.t.f _ (.noise 0) (1 + j)).1 = 1
      rw [tk, r1', tot (.noise 0) nofun nofun]; exact one
  have y1 : (v.y own).1 = modq μ₁.1 + modq ρ₂.1 := by
    show (both fun k => (secretOf S.t.parties S.t.f own (.nonce 0) k).2).1 + _ = _
    rw [tot (.nonce 0) nofun nofun, nq]; rfl
  have sum1 : modq (μ₁ + ρ₂).1 = modq μ₁.1 + modq ρ₂.1 := funext fun _ => Int.cast_add _ _
  have vz : v.z (Correct.picksAt S.g v) P = modq (μ₁ + ρ₂).1 + Correct.offset P.k + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (c 0 .key k).2) = modq s₁.1 := funext fun k => by
      have := k.2
      rw [cK]; simp [keyAndGram, cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    have cz (i) : (v.cz 0 i).2 = (((∑ j ∈ S.t.signers, (V.B 3 j).sum) i).1.val : Fq) := by
      simp only [v, FastPhase.phase, ofQ, bb, dw, add_zero]
    rw [Phase.z, tk, sum1]
    funext k
    show (v.cz 0 (1280 * 0 + k)).2 + Correct.offset P.k k + modq ρ₂.1 k = _
    have z := vZ one k
    rw [e, show (c 0 (.nonce 0) k).2 = modq μ₁.1 k from congrFun (congrArg (·.1) nq) k] at z
    rw [mul_zero, zero_add, cz, all 3]
    refine (congrArg (· + Correct.offset P.k k + modq ρ₂.1 k) z).trans ?_
    show _ + scale P.c _ k + _ + _ = _
    simp only [Pi.add_apply]; ring
  have hh : Wit.hashAt kit tab = Ideal.table rid := funext M.hash
  refine ⟨Tri, kit, tab, d₂, ((w₂, m₂.1), m₂.2), bb, r₀, kit_ok', M.fair, r₂, hh ▸ clean y₂.seen, hh ▸ rfl, fun j _ => ?_, ?_⟩
  · obtain ⟨-, ⟨l, hl, W, last, op⟩, -, -, mk⟩ := q₂ j
    refine ⟨⟨y₂.has j, by rw [y₂.rosters, Ideal.home_zero]; exact List.mem_singleton.2 rfl, (j, S.key, S.v j), ?_, rfl, congrArg (·.keyNo) hkey,
      hkey ▸ ρ₀.symm, hkey ▸ T₀.symm⟩, (y₂.vouched j (mem_univ _)).1, y₂.opened j (mem_univ _),
      List.mem_map.2 ⟨_, M.core m₂ ▸ Up.lookup_mem mk, rfl⟩, l, List.mem_of_getElem? hl, W.seat, W.task, W.short,
      by rw [W.n', W.start]; rfl, by rw [op]; simp [lvl], by rw [last]; rfl⟩
    show _ ∈ m₂.1.2.2.stored
    rw [← M.core, c2]; exact b.recs.2 sto j
  show fixed _ (Correct.fails v _ (fun z A a o p σ ok => ¬ (v.Tested (Wit.signAt kit tab) z A a o p σ ok ∧ _)) m₂.1.2) = _
  rw [show Wit.signAt kit tab = S.g from M.ora, ← M.core]
  refine fails_at (v := v) (held := Wit.Shown bb) (a := a) (o := own) pk' (gA ▸ dig) (by rw [tk]; exact List.mem_singleton.2 rfl) (gA ▸ H)
    (by rw [gA, vz]; exact acc) ?_
  rw [gA, vz]
  refine not_not.2 ⟨⟨trivial, by rw [show v.key = key from rfl, hpk, ← Pc]; exact t1, Pc ▸ Shared.Gauss.Live.fine_weight, disjoint_empty_right _, ?_, others, s₁,
    ⟨rng, pass, hT, Kr, hK0, tags, fun j _ => ?_⟩, s2, by rw [y1, ← sum1]; rfl, fun l ne hl => less l ne ?_⟩,
    certifies (z := (w₂, m₂)) M.sound y₂ rd (by rw [ρ₀, T₀, hA₁]; exact acc)⟩
  · have mate := mates b (by rw [pa]; decide) (by rw [ht]; nofun) fun j => (show S.Passed (L.core m) j from ps j)
    rw [← adg, ← c1] at mate
    have at' : a.transcript.task = tb key := by rw [adg]; exact ht
    have f0 : roundedSum (L.core m₂).1 a.transcript 0 = 0 := funext fun k => sum_eq_zero fun i _ => by
      obtain ⟨x, e, -, l⟩ := mate i
      obtain ⟨y, e', c⟩ := Option.map_eq_some_iff.1 l
      simp only [e, Option.elim, e', c, tied.field, hfield]
    have m0 (k) (hk : k < 2816) : Correct.mask (L.core m₂).1 a.transcript 0 k = mask₂ k := by
      refine Eq.trans (sum_congr (by rw [at']) fun i _ => ?_) (hshare (roundingPair a.transcript 0) (by
        rw [roundingPair, at']; exact live_lt (tb key) _ (by show 0 < 4; norm_num) 0) k hk)
      obtain ⟨x, e, o, -⟩ := mate i
      rw [e, Option.elim_some, o, at', ht, tied.share]
    obtain ⟨e1, e2⟩ := rounds₂ key (fun k => v.x own k - Correct.mask (L.core m₂).1 a.transcript 0 k) fun k hk => by
      rw [m0 k hk]
      show (secretOf S.t.parties S.t.f own (.nonce 0) k).1 - _ = _
      rw [tot (.nonce 0) nofun nofun]; exact congrArg (·.1 - _) (hn0 k hk)
    show _ = both (roundedSum (L.core m₂).1 a.transcript 0) + _
    rw [f0, at', show v.τ = 0 from rfl, e1, e2]
    exact (zero_add _).symm
  · rw [c2, show Tri.f v.key.committee = 1 from tb_f key, ← (hKy j).2, show v.key = S.key from hkey.symm]; exact b.recs.2 sto j
  · rwa [y1, show v.pub.1 = modq ρ₂.1 from rfl, add_sub_cancel_right] at hl
end MoulinHelped.ByteMove.Run.Sign.Keyed
