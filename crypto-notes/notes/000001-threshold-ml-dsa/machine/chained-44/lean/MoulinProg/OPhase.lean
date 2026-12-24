import MoulinProg.OPhase1
/-! The entry phase. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem j_phase.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec)
    (hr : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_phase.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have h : pub.toList.headD 0 = 0 := hr.1
  have h0 : rd pub 0 = 0 := by rw [← getD_toList]; cases e : pub.toList <;> simp_all
  have r := idle_of (Rp := Rep eng W U o) (s := (pub.toList, sec.toList)) h hr
  vc_start
  vc_step 1
  · vc
    exact r
  vc_step 2
  · vc
    exact r
  · omega
theorem j_phase.some {o : Ops} (T : Tied O o) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U o P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_phase.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U o) .phase (pub.toList, sec.toList) (call o U P .phase inp.toList msg.toList) tr := by
  obtain ⟨rp, p0⟩ := state_rep h
  by_cases h4 : rd pub 0 = 4
  case neg =>
    rw [(h.still4 h4 _ _).2.1]
    vc_start
    vc_step 1
    · vc
      exact acts_still rp
    vc_step 2
    · vc
      exact acts_still rp
    · omega
  obtain ⟨s4, hs⟩ := h.four h4
  obtain ⟨k, nm, ek, en, hr, -⟩ := s4.key
  have sz := s4.sizes
  have bs := s4.base.bnd.2
  have ok := s4.base.adm.ok
  have sp : 100992 ≤ pub.size ∧ Bnd pub 256 := ⟨s4.base.size.1, s4.base.bnd.1⟩
  have nb : ∀ {a : Vec}, 0 < a.size → ∀ pk, ¬ (wr a 0 6).toList.take 1313 = 5 :: pk := fun g => not_born (by rw [rd_wr_same g]; decide)
  have n4 : ∀ {a : Vec}, rd a 0 = rd pub 0 → ∀ pk, ¬ a.toList.take 1313 = 5 :: pk := fun g => not_born (by rw [g, h4]; decide)
  have kl : ∀ {Q : SP} {a z : Vec}, (∀ n, rd z n = 0) → Q.dead = true → 0 < a.size → Rep eng W U o (Option.some Q) ((wr a 0 6).toList, z.toList) :=
    fun z d g => killed d g z
  /- a hidden end -/
  have hid : ∀ {Q Q' : SP} {V w pub' sec'} {t : Nat} {φ : RPhase}, Q.hd = P.hd → Shown U Q V pub → Q.phases[t]? = Option.some φ →
      W4 pub (100992 + 16416) (1024 * P.hd.K) w → Q'.hd = P.hd →
      PhAfter U Q Q' V (nonces φ.I) (kitsOf V φ.I) [phNo φ.I] pub (wr sec 1184 0) pub' sec' →
      Rep eng W U o (Option.some { P with dead := true }) (pub'.toList, sec'.toList) := fun {Q Q' V w pub' sec' t φ} e sh hφ hw e' a => by
    have s5 := s4.alive (a := 0) (by decide)
    have pl := (sh.place (e ▸ sz.1) sp hφ).2.2.2.2.small
    have z5 : Sizes U Q pub (wr sec 1184 0) := by have := s5.sizes; unfold Sizes at this ⊢; rw [e]; exact this
    have rm := a.room (e ▸ ok) (e ▸ s4.batch.1) z5 pl.1 pl.2.1 (fun n hn => by rw [List.mem_singleton.1 hn]; exact pl.2.2)
    rw [e] at rm
    exact (s5.keep P.phases P.unused P.psk true a.hp a.hs (fun z _ _ => a.head z (by omega)) a.keys rm).hidden rfl
      ((a.keys _ (by omega)).trans (rd_wr_same (by have := s4.base.size.2; omega)))
      ⟨⟨w, hw.keep a.hp.1 fun z _ _ => a.head z (.inr (by have := sz.1; omega))⟩, V, Q'.phases, Q'.unused, a.shown.other ⟨e'.symm, rfl, rfl⟩⟩
  rcases hs with ⟨lv, rid, ky, rdy⟩ | ⟨dd, al, ⟨w, hw⟩, V, ph, un, sh⟩
  case inr =>
    have c := s4.pctx hr hw ph un
    have ed : ({ P with dead := true } : SP) = P := by cases P; cases dd; rfl
    rw [over_of_dead dd]
    refine phase_core O (Q := { P with phases := ph, unused := un, pk := pkAt (ksOf sec) }) T ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8, c.9⟩
      (sh.other ⟨rfl, rfl, rfl⟩) h4 sz (s4.hctx ph un _) bs bi (by omega) (fun _ _ _ => rfl) (fun g => by omega) _ (fun _ => acts_still rp)
      fun φ y _ hφ _ _ _ =>
      ⟨fun _ _ _ _ _ g => by omega, fun _ _ z _ g => acts_of [[0]] (List.prefix_refl _) rfl nofun (kl z dd g) nofun fun pk c => absurd c (nb g pk),
        fun pub' sec' a _ _ ea _ g => acts_of [[0]] (List.prefix_refl _) rfl nofun ?_ nofun fun pk c => absurd c (n4 (g.head 0 (by omega)) pk),
        fun _ _ g => by omega⟩
    rw [bit_neg fun x => by omega] at ea
    subst ea
    have z := fun a b d => hid a b hφ hw d g
    exact ed ▸ z rfl (sh.other ⟨rfl, rfl, rfl⟩) rfl
  obtain ⟨_, cs, k', ec, lc, ek', sh, hw, -⟩ := rdy.batch
  cases ek.symm.trans ek'
  have c : PCtx U P k _ pub (hdOf pub) := s4.pctx hr hw P.phases P.unused
  have ab := at_signers (U := U) s4.batch.1
  have hd : inp.size ≠ 0 → inp.toList.headD 255 = rd inp 0 := fun g => by
    rw [← getD_toList]; cases e : inp.toList with
    | nil => exact absurd (by rw [← length_toList', e]; rfl) g
    | cons => rfl
  have ce : call o U P .phase inp.toList msg.toList = match P.phases[inp.toList.headD 255]? with
      | Option.some φ => if φ.over ∨ 3 ≤ φ.r then Spec.still P else match (phasePlan U P φ).read inp.toList.tail with
        | Option.some y => online o U P cs k (inp.toList.headD 255) φ y.1 y.2.1
        | Option.none => Spec.still P
      | Option.none => Spec.still P := by
    unfold call; dsimp only; rw [if_neg (by rw [lv.alive.1]; nofun), ec, ek, en]
    cases P.phases[inp.toList.headD 255]? <;> rfl
  rw [ce]
  refine phase_core O T c sh h4 sz (s4.hctx P.phases P.unused P.pk) bs bi (Nat.le_of_eq lv.alive.2) (fun j hj => ky.pk j (List.mem_append_left _ hj))
    (fun _ => ⟨⟨rid, s4.fctx lv ky rdy⟩, fun t φ hφ ov => rdy.held s4.base.size.2 ec ⟨hφ, ov⟩⟩) _ (fun g => ?_) fun φ y z hφ ov r3 hy => ?_
  · split
    · next φ hφ =>
      have z : inp.size ≠ 0 := fun z => by
        rw [nil_of_size z] at hφ
        have := sh.place sz.1 sp hφ
        simp at this
      rw [hd z] at hφ
      split
      · exact acts_still rp
      · next ov => rw [g φ z hφ (by simpa using (not_or.1 ov).1) (by omega)]; exact acts_still rp
    · exact acts_still rp
  obtain ⟨-, -, r1, -, et⟩ := sh.place sz.1 sp hφ
  have ft : (phasePlan U P φ).Fits y := by
    unfold Plan.read at hy
    split at hy
    · next g => cases hy; exact (choose_spec g).1
    · cases hy
  rw [hd z, hφ]
  dsimp only
  rw [if_neg (by rw [ov]; simp only [Bool.false_eq_true, false_or]; omega), hy]
  dsimp only
  rw [online_eq (ab.1 ▸ s4.batch.2) ft]
  have ap := sh.apart.shape φ (List.mem_of_getElem? hφ)
  have live := fun {φ' : RPhase} {as ts ns pub' sec'} hI ha ht
      (a : PhAfter U P { P with phases := P.phases.set (rd inp 0) φ' } ((U.par P.hd).valid cs) as ts ns pub sec pub' sec') =>
    s4.live (o := o) lv ky _ P.unused P.psk a.hp a.hs (fun z _ _ => a.head z (by omega)) a.keys
      (a.room ok s4.batch.1 sz (fun x hx => et.small.1 x (ha x hx).1) (fun x hx => et.small.2.1 x (ht.1 x hx))
        fun x hx => by rw [ht.2.1 x hx]; exact et.small.2.2)
      (ready_set (un := P.unused) rdy ok sz ec ⟨hφ, ov⟩ hI (fun _ g => .inl g) ha ht a)
  have k0 : ∀ {s'}, Rep eng W U o (Option.some { P with dead := true }) s' → (∀ pk, ¬ s'.1.take 1313 = 5 :: pk) →
      Acts W (Rep eng W U o) .phase (pub.toList, sec.toList) (refuse P) [.reveal [0], .commit s', .reply [] []] := fun g n =>
    acts_of [[0]] (List.prefix_refl _) rfl nofun g nofun fun pk c => absurd c (n pk)
  refine ⟨fun j l _ _ z _ ow eb g => ?_, fun _ _ z cs g => ?_, fun _ _ a fv en ea eb g => ?_, fun _ _ _ ow eb fv en a => ?_⟩
  · rw [if_neg (not_not_intro ow), eb]
    dsimp only
    unfold Moulin.Spec.refuse
    dsimp only
    rw [if_pos s4.batch.1]
    exact acts_of [[2 + j.val]] (List.prefix_refl _) rfl nofun (kl z rfl g) nofun fun pk c => absurd c (nb g pk)
  · by_cases ow : Mine P (rd inp 0) φ y
    · obtain ⟨eb, fv⟩ := cs.resolve_left (not_not_intro ⟨lv.alive.2, ow⟩)
      rw [if_neg (not_not_intro ow), eb]
      dsimp only
      rw [if_neg fv]; exact k0 (kl z rfl g) (nb g)
    · rw [if_pos ow]; exact k0 (kl z rfl g) (nb g)
  · by_cases ow : Mine P (rd inp 0) φ y
    · rw [bit_pos ⟨lv.alive.2, ow⟩] at ea
      subst ea
      rw [if_neg (not_not_intro ow), eb rfl]
      dsimp only
      rw [if_pos fv, phNext, if_pos en]
      rw [← lv.alive.2, wr_rd] at g
      exact acts_of [[0]] (List.prefix_refl _) rfl nofun (live ⟨rfl, nofun⟩ (fun x hx => ⟨hx, rfl, fun c m l e => ap.2.2.2.2.2.2 ov c m l (e ▸ hx)⟩)
        ⟨fun _ g => g, fun _ g => List.mem_singleton.1 g, .inr (.inl rfl)⟩ g) nofun fun pk c => absurd c (n4 (g.head 0 (by omega)) pk)
    · rw [bit_neg fun x => ow x.2] at ea
      subst ea
      rw [if_pos ow]
      have z := fun d => hid rfl sh hφ hw d g
      exact k0 (z rfl) (n4 (g.head 0 (by omega)))
  · rw [if_neg (not_not_intro ow), eb]
    dsimp only
    rw [if_pos fv, phNext, if_neg en]
    refine acts_of [[1], _] ?_ rfl (fun _ g => nomatch g) (live ?_ (fun _ g => absurd g List.not_mem_nil) ?_ a) ?_ fun pk c => absurd c (n4 (a.head 0 (by omega)) pk)
    · unfold phMsg; dsimp only; split <;> exact List.prefix_refl _
    · unfold phAfter; dsimp only; split
      · exact ⟨rfl, fun _ => Nat.lt_succ_self _⟩
      · exact ⟨rfl, fun _ => r3⟩
    · unfold phAfter; dsimp only; split
      · exact ⟨nofun, nofun, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨fun _ g => g, fun _ g => List.mem_singleton.1 g, .inr (.inr rfl)⟩
    · unfold phMsg; dsimp only; split <;> nofun
end Threshold.JPf
