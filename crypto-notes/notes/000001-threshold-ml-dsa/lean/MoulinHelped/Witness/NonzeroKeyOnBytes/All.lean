import MoulinHelped.Witness.NonzeroKey.Run
import MoulinHelped.Witness.NonzeroKeyOnBytes.Phase
import MoulinHelped.Witness.NonzeroKeyOnBytes.Ready
import MoulinHelped.Witness.NonzeroKeyOnBytes.Values
import MoulinHelped.Witness.Spec.NonzeroKeyOnBytes
open Common Shared.Gauss MoulinMajority MoulinHelped.ByteMove.Run.Ideal MoulinHelped.Correct MoulinHelped.Witness.Keyed
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign.Keyed
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Approvals MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Run.Ideal (table)
open Moulin.Proof.Box (Ora)

theorem mates {S : Sc} {z} (b : S.Base z) (long : 3 ≤ passAt S.t) (ne : S.t ≠ .keygen 0) (ps : ∀ j, S.Passed z j) (i : Sit) :
    ∃ x, z.1.peerRun ⟨S.t, S.past (passAt S.t)⟩ i = some x ∧ z.1.own x = Run.ownOf S.t S.T 0 S.B i ∧ x.log.reverse[2]?.map (·.2) = some (S.B 2 i) := by
  obtain ⟨-, a, ma, a₁, a₂, -⟩ := ps i
  have rid : (⟨S.t, S.past (passAt S.t)⟩ : Transcript Tri).sid = some S.I := by rw [show passAt S.t = passAt S.t - 1 + 1 by omega, S.past_rid]
  obtain ⟨x, m⟩ := Option.isSome_iff_exists.1 (show (z.1.peerRun ⟨S.t, S.past (passAt S.t)⟩ i).isSome from
    List.find?_isSome.2 ⟨a, ma, decide_eq_true ⟨a₂, by rw [a₁, rid]; rfl, by rw [a₁]⟩⟩)
  have fm := List.find?_some m
  obtain ⟨e₁, -, e₂⟩ := of_decide_eq_true fm
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some m)
  obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 ma
  rw [rid, Transcript.sid, Option.map_eq_some_iff] at e₂
  obtain ⟨_, -, e₂⟩ := e₂
  have p := (b.logs c x hc (congrArg (·.1) e₂) ne).1
  obtain ⟨p', h, -, l⟩ := b.logs c' a hc' (by rw [a₁]) ne
  obtain rfl : c = c' := by rw [e₁] at p; rw [a₂] at p'; omega
  cases hc.symm.trans hc'
  rw [a₁, S.past_length, a₂] at h l
  exact ⟨_, m, h.2 (by omega), l (by omega)⟩
attribute [local irreducible] pickOffset least Up.Table.pick in
theorem _root_.MoulinHelped.ByteMove.Run.Sign.signsNonzeroKey : Wit.SignsNonzeroKey := by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  obtain ⟨rid, hr⟩ : ∃ rid, (keyR 0).sid = rid := ⟨_, rfl⟩
  obtain ⟨o, hA₁, t1, hver⟩ := verifies_at (255 :: dgm rid 203) (by simp [dgm])
  obtain ⟨T, δ, N, κ₁, wd₁, key, he, hl, hT, Kr, hK0, tags, hKy₁⟩ := key_made_at o s₁ rng hbits
  obtain ⟨T', N', κ, hbe, -, ⟨u, hu, hux⟩, ⟨V₀, hV, pad₀, hu0, hm0, hn0, h0, hj⟩, hfield, hshare, late₀⟩ := batch_bare key hl.home
  let Ky (m : ℕ) : Vals := cut (2944, 1280) (Kr m)
  change Ky 0 = _ at hK0
  let K (m : ℕ) : OutputShares := match m with | 0 => V₀ | _ => 0
  change ∀ k, (K 0 (.cross 0) k).1 = 0 at hu0
  change ∀ k, (K 0 .keyMask k).1 = 0 at hm0
  change ∀ k < 2816, K 0 (.nonce 0) k = _ at hn0
  obtain ⟨tab, S, hg, L, T₁, T₂, rid₂, wd, p, r₀, f₁, f₂, f₃, ν, parts, f, cl, pk, M, ht, hN, hkey, hκ, hfin, sto, bl, word, hKy, tied, -, kp, rd, ρ₀, T₀,
    k2, k3, k4, d, w, m, r, ⟨-, b, A, inj, q⟩, g, rep⟩ := ready_at he hl hKy₁ hbe late₀ (fun j => by rw [hV, pad₀]) hr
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
  have hA : ∀ j, (p j).A = A₁ := fun j => (tied.pool j).2.1.trans (hA₁ _)
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₂)) : Digits) = wt at pick acc others less
  generalize hP : (⟨least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩ : Pick) = P at pick acc others less
  have Pc : Live.fineBall = P.c := congrArg (·.c) hP
  let D₀ : Transcript Tri := ⟨S.t, S.past 19⟩
  let own (j : Sit) : ℕ × OutputShares := (1, update (S.own j) .part (depositShare S.t j (p j) (S.own j)))
  have up (j) (x : Output) (u : x ≠ .part) : (own j).2 x = S.own j x := update_of_ne u _ _
  let j₀ : Sit := ⟨0, by decide⟩
  have late (j) : ∃ e, A j = .inr e ∧ S.Passed (L.core m) j ∧ ∃ a ∈ (L.core m).2.runs[e]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧ a.result = some (some (p j)) := by
    have := (q j).1
    revert this; rcases A j with c | c <;> intro this
    · exact absurd this.1 (by rw [pa]; exact show ¬ 19 < 17 by decide)
    · obtain ⟨-, ps, -, -, a, b1, b2, b3, -, -, b5⟩ := this
      obtain ⟨b5, b4⟩ := b5 (by rw [pa, hN]) (p j) (by rw [hfin]; rfl)
      exact ⟨c, rfl, ps, a, b1, b2, b3, b4.trans (congrArg (·, (own j).2) bl), b5⟩
  choose e he ps runs using late
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  have hold : D₀.task.parties = univ := kd.old
  have hf : D₀.task.f = 1 := kd.f
  have many : D₀.task.f + 1 ≤ #D₀.task.parties := by rw [hold, hf, Finset.card_fin]; simp [trio]
  have pin : Set.InjOn Tri.point D₀.task.parties := by rw [hold]; exact trio_point_inj
  have onV (j) (x) (h1 : x ≠ Output.key) (h2 : x ≠ .pad) : S.own j x = curve 1 (K · x) (Tri.point j) := by
    rw [tied.out j x h1 h2, hV]; simp [K, curve, sum_range_succ]
  have onK (j) (x) (hx : x ∈ [Output.cross 0, .nonce 0, .noise 0, .keyMask]) : (own j).2 x = curve 1 (K · x) (Tri.point j) :=
    (up j x (by rintro rfl; simp at hx)).trans (onV j x (by rintro rfl; simp at hx) (by rintro rfl; simp at hx))
  have onY (j) : (own j).2 .key = curve 1 Ky (Tri.point j) := (up j .key nofun).trans (hKy j).1
  have onc (j) : ∀ x ∈ read4, (own j).2 x = curve 1 (K' · x) (Tri.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [onK j _ (by simp), onK j _ (by simp), onK j _ (by simp), onY j]
  have rho : Common.image A₁ (rounded (tb key) u 0) = Common.image A₁ ρ₂ := by simp only [Common.image, r1, r2]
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
      (fun j _ => by rw [hf, ← Pc]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQ₀ S.g p D₀ [0] msg) (fun _ => rfl) j
    · rw [pickW_eq, hc, img, hA, show D₀.task = tb key from ht, ← pick, ← hwt, Keyed.image_sum]
      refine congrArg₂ (Up.Table.pick S.g Class.c32.row A₁) ?_ (congrArg (enc' 14) (funext fun k => congrArg (· + _) (W0 k)))
      rw [muAt, (tied.pool j).1, hA]; rfl
    · have e := gv_true D₀.task x₁ s₁ (m := fun _ => 0) (d := fun k => (cut (2816, 0) (Ky 0 - K 0 .keyMask) k).1) (o := K' 0) (τ := 0)
        (fun k hk => by simp only [cut, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, hK0, sub_zero, zero_add]; exact FirstBatch.plain_low _ _ hk)
        (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [flat, nth_eq, modP]; split_ifs <;> simp))
        (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
          show (Ky 0 (2816 + k)).1 = _
          rw [hK0, show D₀.task = tb key from ht]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]; rfl) Live.fineBall
      simp only [gvPoints, ofP, byTry_one, Nat.zero_div, if_true, Option.getD_some]
      rw [e, show (K' 0 (.noise 0) 0).1 = _ from h0, show D₀.task = tb key from ht]
      exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  obtain ⟨V, lw, lz⟩ := wave_values S.g own p D₀ msg kd hgo
  let f₄ := chain rid 119 [] fun n => commonOf S.t (wf S.t n) (V.B n) fun _ => zeros 64
  let Kn (y : Bytes) : Prop := ((Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) ∨ Tag rid 100 120 f₂ y) ∨ Tag rid 120 125 f₄ y
  obtain ⟨d₁, r₁, y₁, t₁⟩ := vouch_all (L := L) M.sound (K := Kn) r ⟨fun x m => .inl (g.seen x m), fun e m => (g.disk e m).1, fun j => (g.full j nofun).1,
    g.rosters, by simp, by simp⟩ rd ⟨.inl (.inl (.inr k2)), .inl (.inl (.inr k3)), .inl (.inl (.inr k4))⟩ univ
  obtain ⟨d₂, w₂, m₂, r₂, y₂, ⟨c1, c2, c3⟩, q₂⟩ := phase_all (V := V) M.sound kd M.next (fun n u => .inr (tag_view (by omega) (by omega)))
    (open_all (L := L) (V := V) (parts := parts) (no := 1) (z₀ := L.core m) (e := e) (cl := cl) (ρ := ridOf ν (Ideal.table rid) parts) M.sound kd rfl
      (fun i j u => inj (by rw [he, he, u])) rfl (fun _ => rfl) rfl (by simp only [msg, holdsOf, List.length_cons, hashOf_length]; norm_num)
      (hashOf_length ..) kp r₁ y₁ rfl ⟨g.wire.2.2.1, t₁ ▸ g.wire.2.2.2⟩ b.met fun j => by
        obtain ⟨l, hl, W, a, -⟩ := (q j).2
        obtain ⟨a', u1, u2, u3, u4, u5⟩ := runs j
        exact ⟨t₁ ▸ g.traces j, ⟨l, hl, W.1, W.2.1, W.2.2.2.1, a.trans (he j), (W.2.2.2.2.2.2.2.1 (show 1 ≤ 19 by decide)).1, W.2.2.2.2.1⟩,
          a', u1, u2, u3, u4, u5, by rw [img]; nofun⟩)
  have wl (j) (_ : j ∈ D₀.task.parties) : cut (0, 1536 * 1) (signW (p j).A [0] (own j).2) =
      curve D₀.task.f (fun m => cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' m (.nonce 0))))) (Tri.point j) := by
    rw [hA, hf, lin_on_curve (lin_signW A₁ [0]) (.nonce 0) (signW_reads A₁) (onc j _ (by simp [read4]))]
    exact map_curve (cutL _) ..
  obtain ⟨cw, hcw⟩ := fit_of_curve wl
  have cw0 := fit_unique pin (fun a _ => trio_point_le a) many hcw wl 0 (Nat.zero_le _)
  have zl (j) (_ : j ∈ D₀.task.parties) : Keyed.zAt P.c (own j).2 = curve D₀.task.f (fun m => Keyed.zAt P.c (K' m)) (Tri.point j) := by
    rw [hf]; exact lin_keep (lin_signZs _ _) (zAt_reads _) (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have cz0 : cz 0 = Keyed.zAt P.c (K' 0) := fit_unique pin (fun a _ => trio_point_le a) many hcz zl 0 (Nat.zero_le _)
  let v : Correct.Phase Tri := ⟨1, key, waveDg D₀ [0] msg, 0, κ.revealed, V.lw, listOf S.t (wf S.t 4) (V.B 4), V.lz, cw, V.cb, cz, (modq ρ₂.1, modq ρ₂.2)⟩
  have hdt : v.d.task = tb key := ht
  obtain ⟨pd, a, ma, adg, -, akept⟩ := ps j₀
  have arid : a.transcript.sid = some S.I := by rw [adg, pa]; exact S.past_rid 16
  have wd0 : (v.d.reply 4).word = 0 := by
    rw [← word, ← S.past_reply 19 3 (by decide)]
    simp only [v, waveDg, D₀, Transcript.reply, List.reverse_cons, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [S.past_length])]
  have vimg : v.image A₁ 0 = Common.image A₁ ρ₂ := funext fun k => by
    simp only [Phase.image, wd0, show v.told 0 = some u from hu, Option.getD_some, hdt, rho]
    exact zero_add _
  have H (pick) : v.Completed (L.core m₂) A₁ pick a fun j => (own j).2 := ⟨⟨⟨by rw [adg]; exact (Task.after_plain kd.k).symm, _, _, ht⟩,
    ⟨j₀, by rw [c3, show v.key = S.key from hkey.symm]; exact rep nofun j₀⟩, ⟨c1 ▸ ma, by rw [arid]; rfl, by rw [arid, c1, pd, List.map_append, List.getElem?_append_right (by simp [bl, v])]; simp [bl, v],
      κ, by rw [akept, hκ]; rfl, rfl⟩, vimg⟩,
    fun j _ => by
      obtain ⟨-, -, y, hy, y1, y2, y3, y4, y5, _, _, -, y6, -⟩ := q₂ j
      exact ⟨y, List.mem_of_getElem? hy, y1, y2, by rw [y6]; rfl, y3, y4, _, _, _, _, _, _, y5, V.values j⟩,
    ⟨(congrArg _ lw).trans hcw, V.taken.1, (congrArg _ lz).trans hcz⟩⟩
  have dig : v.digits A₁ 0 = some wt := by
    show some (enc' 14 fun k => (cw 0 (1536 * 0 + k)).2 + v.image A₁ 0 k) = _
    rw [vimg, cw0, ← hwt, Keyed.image_sum]
    exact congrArg (some ∘ enc' 14) (funext fun k => congrArg (· + _) (by rw [mul_zero, zero_add]; exact W0 k))
  have gA : S.g (Box.Ora.a v.key.rho) = A₁ := hA₁ _
  have pk' : Correct.picksAt S.g v 0 = some P := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), gA, dig, Option.bind_some, hdt]
    exact pick
  have tk : v.taken (Correct.picksAt S.g v) = [0] := by
    have l : v.attempts.filter (Correct.picksAt S.g v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk'])
    rw [Phase.taken, l]; exact List.filter_cons_of_pos (by simpa using V.taken.2)
  have tot : secretOf v.d.task.parties v.d.task.f (fun j => (own j).2) (.nonce 0) = K 0 (.nonce 0) :=
    (curve_total (trio_ok 1) (hdt ▸ tb_ok key home) (by rw [hdt]; rfl) (Lin.name (.nonce 0)) (c := (K · (.nonce 0)))
      fun j _ => by rw [show v.d.task.f = 1 from hf]; exact onK j _ (by simp)).symm
  have low (k : Fin (5 * 256)) : (K 0 (.nonce 0) k).2 = modq μ₁.1 k := by
    have := k.2
    refine (congrArg (·.2) (hn0 k (by omega))).trans ?_
    show ((flat μ₁ k : ℤ) : Fq) = _
    rw [flat, if_pos (by omega), nth_fin]; rfl
  have y1 : (v.y fun j => (own j).2).1 = modq μ₁.1 + modq ρ₂.1 := funext fun k => by
    show (secretOf v.d.task.parties v.d.task.f (fun j => (own j).2) (.nonce 0) k).2 + _ = _
    rw [tot, low]; rfl
  have sum1 : modq (μ₁ + ρ₂).1 = modq μ₁.1 + modq ρ₂.1 := funext fun _ => Int.cast_add _ _
  have vz : v.z (Correct.picksAt S.g v) P = modq (μ₁ + ρ₂).1 + Correct.offset P.k + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (K' 0 .key k).2) = modq s₁.1 := funext fun k => by
      show (Ky 0 k).2 = _
      have := k.2
      rw [hK0]; simp [keyAndGram, cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    rw [Phase.z, tk, sum1]
    funext k
    show (cz 0 (1280 * 0 + k)).2 + Correct.offset P.k k + modq ρ₂.1 k = _
    rw [mul_zero, zero_add, cz0, zAt_at, e, show (K' 0 (.nonce 0) k).2 = _ from low k]
    simp only [Pi.add_apply]; ring
  have hh : Wit.hashAt kit tab = Ideal.table rid := funext M.hash
  refine ⟨Tri, kit, tab, d₂, ((w₂, m₂.1), m₂.2), v, r₀, kit_ok', M.fair, r₂, hh ▸ clean y₂.seen, hh ▸ rfl, fun j _ => ?_, ?_⟩
  · obtain ⟨-, ⟨l, hl, W, last, op⟩, -⟩ := q₂ j
    refine ⟨⟨y₂.has j, by rw [y₂.rosters, Ideal.home_zero]; exact List.mem_singleton.2 rfl, (j, S.key, S.v j), ?_, rfl, congrArg (·.keyNo) hkey, hkey ▸ ρ₀.symm, hkey ▸ T₀.symm⟩,
      (y₂.vouched j (mem_univ _)).1, y₂.opened j (mem_univ _), l, List.mem_of_getElem? hl, W.seat, W.task, by rw [W.tries]; decide, by rw [W.n', W.start]; rfl,
      by rw [op]; simp [lvl], by rw [last]; exact (V.values j).2.2⟩
    show _ ∈ m₂.1.2.2.stored
    rw [← M.core, c2]; exact b.recs.2 sto j
  show fixed _ (Correct.fails v _ (fun z A a o p σ ok => ¬ (v.Tested (Wit.signAt kit tab) z A a o p σ ok ∧ _)) m₂.1.2) = _
  rw [show Wit.signAt kit tab = S.g from M.ora, ← M.core]
  refine fails_of (a := a) (o := fun j => (own j).2) pk' (gA ▸ dig) (by rw [tk]; simp [v]) (gA ▸ H _) (by rw [gA, vz]; exact acc) ?_
  rw [gA, vz]
  refine not_not.2 ⟨⟨trivial, by rw [show v.key = key from rfl, hpk, ← Pc]; exact t1, Pc ▸ Live.fine_weight, disjoint_empty_right _, ?_, others, s₁,
    ⟨rng, pass, hT, Kr, hK0, tags, fun j _ => ?_⟩, s2, by rw [y1, ← sum1]; rfl, fun l ne hl => less l ne ?_⟩,
    certifies (z := (w₂, m₂)) M.sound y₂ rd (by rw [ρ₀, T₀, hA₁]; exact acc)⟩
  · have mate := mates b (by rw [pa]; decide) (by rw [ht]; nofun) ps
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
    obtain ⟨e1, e2⟩ := rounds₂ key (fun k => v.x (fun j => (own j).2) k - Correct.mask (L.core m₂).1 a.transcript 0 k) fun k hk => by
      rw [m0 k hk, Phase.x, show v.τ = 0 from rfl, tot, hn0 k hk]
    show _ = both (roundedSum (L.core m₂).1 a.transcript 0) + _
    rw [f0, at', show v.τ = 0 from rfl, e1, e2]
    exact (zero_add _).symm
  · rw [c2, show Tri.f v.key.committee = 1 from tb_f key, ← (hKy j).2, show v.key = S.key from hkey.symm]; exact b.recs.2 sto j
  · rwa [y1, show v.pub.1 = modq ρ₂.1 from rfl, add_sub_cancel_right] at hl
end MoulinHelped.ByteMove.Run.Sign.Keyed
