import Model.AM.ZDefs
set_option linter.unusedSectionVars false
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel E2E.AD.UB E2E.AD.MR
open E2E.PR (ptsP ptsQ)
open E2E.PE (mem_hon Inv step_le IsPass)
attribute [local irreducible] Par.Form Par.test Par.send Par.out XP' XQ' view tab
variable {R : Par} {ω v : Om} {t t' : RunSt} {i : Id} {H G : Id → Sec} {b c : Prop} {κ : Sec} {p : Bool}

theorem LinkZ.weak (L : LinkZ R t' ω v G c) (le : ∀ j, t.tr j <+: t'.tr j) (eS : ∀ j ∈ R.S, 2 ≤ (t.tr j).length → H j = G j)
    (eN : b → c ∧ ∀ j ∈ R.N, (∀ m, m < 3968 → (H j).p m = (G j).p m) ∧ ∀ m, m < 1792 → (H j).q m = (G j).q m) : LinkZ R t ω v H b :=
  ⟨fun j hj J l k k' x y => L.send j hj J l k k' (x.trans (le j)) fun s z => eS j s (Nat.le_trans z x.length_le) ▸ y s z,
   fun x j hj J l => have e := (eN x).2 j (mem_hon.1 hj).1; have M := L.mask (eN x).1 j hj J l
    ⟨fun m hm => by rw [e.1 m hm]; exact M.1 m hm, fun m hm => by rw [e.2 m hm]; exact M.2 m hm⟩⟩
theorem link_short (s : ∀ j, (t.tr j).length < 2) : LinkZ R t ω ω H False :=
  ⟨fun j _ J l k k' x _ => send_key' _ _ _ (.inr (by have := s j; have := x.length_le; omega)), nofun⟩
theorem blank_tr (hi : Inv R ω t) (s : ∀ j, (t.tr j).length < 2) (L : LinkZ R t ω v H b) (y : RunIn) :
    (R.step v (blankT t) y).2.tr = (R.step ω t y).2.tr := by
  have jn : ∀ j, (blankT t).join j = (t.join j).map fun J => { J with key := .nil } := fun _ => rfl
  have a : (blankT t).tr = t.tr ∧ (blankT t).dead = t.dead ∧ (blankT t).tags = t.tags := ⟨rfl, rfl, rfl⟩
  cases y with
  | peek j J => simp only [Par.step]; split <;> rfl
  | join j J => simp only [Par.step, jn, Option.isNone_map]; split <;> simp only [PE.emit_tr, a]
  | fin j => simp only [Par.step, jn, a]; cases t.join j <;> simp only [Option.map] <;> (try split) <;> rfl
  | reply j x =>
    cases e : t.join j with
    | none => rw [reply_none e, reply_none (by rw [jn, e]; rfl)]; rfl
    | some J =>
      have o : R.Own v { J with key := .nil } j (t.tr j) x = R.Own ω J j (t.tr j) x := by
        unfold Par.Own
        rw [view_key, L.send j (mem_hon.2 (hi.hon j J e)) J _ J.key _ List.prefix_rfl fun _ z => by have := s j; omega]
      rw [step_reply e, step_reply (show (blankT t).join j = some { J with key := .nil } by rw [jn, e]; rfl)]
      simp only [a, o, falseTags_key]
      repeat' split
      all_goals first | rfl | simp only [PE.emit_tr, a]
attribute [local irreducible] Par.step
theorem step_Z (k : R.kind = .reshare) (hi : Inv R ω t) (y : RunIn) (L : LinkZ R (R.step ω t y).2 ω v H b) (g : Id → Vec)
    (e : ∀ j J, t.join j = some J → j ∈ R.S → 2 ≤ ((R.step ω t y).2.tr j).length → Less (g j) J.key (H j)) :
    ∃ o, (R.step v (Par.rekey t g) y).1 = PR.setOut (R.step ω t y).1 o := by
  have le := step_le hi ω y
  refine ⟨_, congrArg Prod.fst (PR.step_congr k t g y (fun J hJ _ => L.send _ (mem_hon.2 (hi.hon _ J hJ)) J _ _ _ (le.tr _)
    fun s z => e _ J hJ s (Nat.le_trans z (le.tr _).length_le)) (fun J hJ => L.send _ (mem_hon.2 ((hi.step y).hon _ J hJ)) J _ _ _
    List.prefix_rfl fun s z => e _ J (PR.step_join (ω := ω) k t y (by omega) ▸ hJ) s z) fun j hj J => ?_)⟩
  have := L.send j (PR.hon_places hj) J [] .nil .nil List.nil_prefix fun _ z => nomatch z
  rwa [PR.send0 k rfl (mem_hon.1 hj).1, PR.send0 k rfl (mem_hon.1 hj).1] at this

structure ShapeZ (R : Par) (t : RunSt) (H : Id → Sec) (κ : Sec) (p : Bool) : Prop where
  jn : ∀ j ∈ R.hon R.places, (t.join j).isSome ∧ 0 < (t.tr j).length
  key : FitS R.f (R.hon R.S) (Par.keyAt t) κ
  old : FitS R.f olds H κ ∧ ∀ j ∈ R.cOld, H j = .zero
  new : p = true → FitS R.f' news' H κ.vec.sec ∧ ∀ j ∈ R.cNew, H j = .zero
theorem mem_news {j : Id} : j ∈ news' ↔ 128 ≤ j.val := by simp [news']
theorem ShapeZ.le (s : ShapeZ R t H κ p) (le : PE.Le t t') : ShapeZ R t' H κ p := by
  have e : ∀ j ∈ R.hon R.places, t'.join j = t.join j := fun j hj => by
    obtain ⟨J, z⟩ := Option.isSome_iff_exists.1 (s.jn j hj).1
    rw [z, le.join j J z]
  have f : ∀ j ∈ R.hon R.S, Par.keyAt t' j = Par.keyAt t j := fun j hj => by unfold Par.keyAt; rw [e j (PR.hon_places hj)]
  exact ⟨fun j hj => ⟨e j hj ▸ (s.jn j hj).1, Nat.lt_of_lt_of_le (s.jn j hj).2 (le.tr j).length_le⟩,
    ⟨fun n => (s.key.1 n).congr fun j hj => by rw [f j hj], fun n => (s.key.2 n).congr fun j hj => by rw [f j hj]⟩, s.old, s.new⟩
theorem corruption_fit {f : Nat} {L C C' : List Id} (a : C.length ≤ f) (a' : C'.length ≤ f) (e : ∀ j ∈ L, side R j = C ∧ side (R.addC i) j = C')
    (x : FitS f L H κ) : FitS f L (corruptionH H R i) κ := by
  have key : ∀ {q : Nat} [FermatPrime q] (_ : 256 < q) (u : Id → Zp q) (c d : Zp q), Fit placePt f L u c → Fit placePt f L
      (fun j => u j - (d * ell placePt (side R j) (placePt j) - d * ell placePt (side (R.addC i) j) (placePt j))) c := fun hp u c d z => by
    have := z.sub ((PR.fit_ell (placePt_ne hp) a d).sub (PR.fit_ell (placePt_ne hp) a' d))
    rw [show c - (d - d) = c by grind] at this
    exact this.congr fun j hj => by rw [(e j hj).1, (e j hj).2]
  exact ⟨fun n => key big_P _ _ _ (x.1 n), fun n => key big_q _ _ _ (x.2 n)⟩
theorem corruption_zero {j : Id} (z : H j = .zero) (a : j ∈ side R j) (a' : j ∈ side (R.addC i) j) : corruptionH H R i j = .zero := by
  refine secx (fun n => ?_) fun n => ?_ <;> simp only [corruptionH, Sec.sub, Sec.at, z, Sec.zero, ell_pt _ a, ell_pt _ a'] <;> grind
theorem ShapeZ.corruption (s : ShapeZ R t H κ p) (h : R.Ok) (k : R.kind = .reshare) (f : Corruptible R i) :
    ShapeZ (R.addC i) (release R.C ω t i) (corruptionH H R i) κ p :=
  ⟨fun j hj => by
    have m := mem_hon_addC.1 hj
    simp only [release, if_neg m.2, upd_other _ _ m.2, Option.isSome_map]; exact s.jn j m.1,
   ⟨fun n => ((s.key.1 n).subset (hon_addC_sub R i _)).congr fun j hj => by rw [keyAt_release _ _ _ (mem_hon_addC.1 hj).2],
    fun n => ((s.key.2 n).subset (hon_addC_sub R i _)).congr fun j hj => by rw [keyAt_release _ _ _ (mem_hon_addC.1 hj).2]⟩,
   ⟨corruption_fit h.S_cor f.2.S_cor (fun j hj => ⟨if_pos (mem_olds.1 hj), if_pos (mem_olds.1 hj)⟩) s.old.1, fun j hj =>
    (mem_cOld_addC.1 hj).elim (fun m => corruption_zero (s.old.2 j m) (by rwa [side, if_pos (mem_cOld_iff.1 m).1])
      (by rwa [side, if_pos (mem_cOld_iff.1 m).1])) fun m => by rw [m.1]; exact corruptionH_self f.1⟩,
   fun q => ⟨corruption_fit (h.N_ok k).2.2.2.2 (f.2.N_ok k).2.2.2.2 (fun j hj => have := mem_news.1 hj
      ⟨if_neg (by omega), if_neg (by omega)⟩) (s.new q).1, fun j hj =>
    (mem_cNew_addC.1 hj).elim (fun m => have := (mem_cNew_iff.1 m).1
      corruption_zero ((s.new q).2 j m) (by rwa [side, if_neg (by omega)]) (by rwa [side, if_neg (by omega)])) fun m => by rw [m.1]; exact corruptionH_self f.1⟩⟩
theorem ShapeZ.skip (s : ShapeZ R t H κ false) (h : R.Ok) (k : R.kind = .reshare) (f : Corruptible R i) (c : 128 ≤ i.val) :
    ShapeZ (R.addC i) (release R.C ω t i) H κ false :=
  ⟨(s.corruption h k f).jn, (s.corruption h k f).key, by rw [cOld_addC_new c]; exact s.old, nofun⟩
theorem shape_first (h : R.Ok) (kc : KeysCons R t) (jn : ∀ j ∈ R.hon R.places, (t.join j).isSome ∧ 0 < (t.tr j).length) :
    ShapeZ R t (hidK R t) (secOf (R.hon R.S) (Par.keyAt t)) false := by
  have key : ∀ {q : Nat} [FermatPrime q] (hp : 256 < q) (u : Id → Zp q), Cons placePt R.f (R.hon R.S) u →
      let K := fun j => interp placePt (R.hon R.S) u (placePt j)
      let E := fun j => K j - (interp placePt R.cOld K (placePt j) - interp placePt R.cOld K 0 * ell placePt R.cOld (placePt j))
      Fit placePt R.f (R.hon R.S) u (interp placePt (R.hon R.S) u 0) ∧ Fit placePt R.f olds E (interp placePt (R.hon R.S) u 0) ∧
        ∀ j ∈ R.cOld, E j = 0 := fun hp u c => by
    have f := honS_facts h hp
    have g := PP.cons_poly f.1 f.2 c
    refine ⟨⟨_, g, fun j hj => (interp_pt f.1 _ hj).symm, rfl⟩, ?_, fun j hj => ?_⟩
    · have := Fit.sub ⟨_, g, fun _ _ => rfl, rfl⟩ (Fit.sub (S := olds) ⟨_, (interp_isPoly (pt := placePt) (cOld_nodup R) fun j => interp placePt (R.hon R.S) u
        (placePt j)).mono (Nat.le_succ_of_le h.S_cor), fun _ _ => rfl, rfl⟩ (fit_cOld h hp olds (interp placePt R.cOld
        (fun j => interp placePt (R.hon R.S) u (placePt j)) 0)))
      rwa [show ∀ a b : Zp _, a - (b - b) = a from fun _ _ => by grind] at this
    · simp only [interp_pt (placePt_distinct hp (cOld_nodup R) (.inl fun k hk => (mem_cOld_iff.1 hk).1)) _ hj, ell_pt _ hj]; grind
  exact ⟨jn, ⟨fun n => (key big_P _ (kc.1 n)).1, fun n => (key big_q _ (kc.2 n)).1⟩,
    ⟨⟨fun n => (key big_P _ (kc.1 n)).2.1.congr fun j hj => by rw [hidK, if_pos (mem_olds.1 hj)]; rfl,
      fun n => (key big_q _ (kc.2 n)).2.1.congr fun j hj => by rw [hidK, if_pos (mem_olds.1 hj)]; rfl⟩, fun j hj => by
      rw [hidK, if_pos (mem_cOld_iff.1 hj).1]
      exact secx (fun n => (key big_P _ (kc.1 n)).2.2 j hj) fun n => (key big_q _ (kc.2 n)).2.2 j hj⟩, nofun⟩
theorem ShapeZ.pass (s : ShapeZ R t H κ p) (h : R.Ok) (k : R.kind = .reshare) (u : Raw) : ShapeZ R t (hidN R t u H) κ true := by
  have l := (h.N_ok k).2.2.2.2
  have key : ∀ {q : Nat} [FermatPrime q] (_ : 256 < q) (c : Zp q) (o : Prop) [Decidable o] (w : Nat → Zp q), Fit placePt R.f' news' (fun j =>
      c * ell placePt R.cNew (placePt j) + if o then zero1 placePt R.f' R.cNew w (placePt j) else 0) c := fun hp c o _ w => by
    have z : Fit placePt R.f' news' (fun j => if o then zero1 placePt R.f' R.cNew w (placePt j) else 0) 0 := by
      split
      · exact zero1_fit _ l _ _
      · exact Fit.const _ _ _ _
    have := (PR.fit_ell (H := news') (placePt_ne hp) l c).add z
    rwa [Semiring.add_zero] at this
  have o : ∀ j : Id, j.val < 128 → hidN R t u H j = H j := fun j c => if_pos c
  have n : ∀ j : Id, 128 ≤ j.val → hidN R t u H j = (κ.vec.sec.at R.cNew j).add (zeroN R u j) := fun j c => by
    rw [hidN, if_neg (by omega), Par.kappa, sec_of_fit h s.key]
  exact ⟨s.jn, s.key, ⟨⟨fun m => (s.old.1.1 m).congr fun j hj => by rw [o j (mem_olds.1 hj)],
      fun m => (s.old.1.2 m).congr fun j hj => by rw [o j (mem_olds.1 hj)]⟩, fun j hj => (o j (mem_cOld_iff.1 hj).1).trans (s.old.2 j hj)⟩,
    fun _ => ⟨⟨fun m => (key big_P _ _ _).congr fun j hj => by rw [n j (mem_news.1 hj)]; rfl,
      fun m => (key big_q _ _ _).congr fun j hj => by rw [n j (mem_news.1 hj)]; rfl⟩, fun j hj => by
      rw [n j (mem_cNew_iff.1 hj).1]
      refine secx (fun m => ?_) fun m => ?_ <;> simp only [zeroN, zero1, Sec.add, Sec.at, Sec.zero, ell_pt _ hj] <;> split <;> grind⟩⟩
theorem last_eq {f : Nat} {L C : List Id} (l : C.length = f) (nd : C.Nodup) (sd : (∀ j ∈ C, j.val < 128) ∨ ∀ j ∈ C, 128 ≤ j.val) (sub : C ⊆ L)
    (x : FitS f L H κ) (z : ∀ j ∈ C, H j = .zero) {j : Id} (hj : j ∈ L) : H j = κ.at C j := by
  have key : ∀ {q : Nat} [FermatPrime q] (_ : 256 < q) (s : Id → Zp q) (c : Zp q), Fit placePt f L s c → (∀ j ∈ C, s j = 0) →
      s j = c * ell placePt C (placePt j) := fun hp s c ⟨g, g1, g2, g3⟩ z => by
    obtain ⟨u, u1, u2, u3⟩ := PR.fit_ell (H := L) (placePt_ne hp) (Nat.le_of_eq l) c
    rw [g2 j hj, g1.eq_of_zero_pts u1 (placePt_distinct hp nd sd) (fun c _ => placePt_ne hp c) (by omega) (g3.trans u3.symm)
      fun k hk => by rw [← g2 k (sub hk), ← u2 k (sub hk), z k hk]; simp only [ell_pt _ hk]; grind]
    exact (u2 j hj).symm
  exact secx (fun n => key big_P _ _ (x.1 n) fun c hc => by rw [z c hc]; rfl) fun n => key big_q _ _ (x.2 n) fun c hc => by rw [z c hc]; rfl
noncomputable def amtE (R : Par) (t : RunSt) := amtR R t (secOf (R.hon R.S) (Par.keyAt t)) (ell ptP R.cOld) (ell ptP R.cNew) (ell ptQ R.cOld) (ell ptQ R.cNew)
theorem link_end (h : R.Ok) (k : R.kind = .reshare) (hi : Inv R ω t) (s : ShapeZ R t H κ p) (l : R.cOld.length = R.f) (l' : R.cNew.length = R.f') :
    Agree R.C ω (minus (amtE R t) ω) ∧ LinkZ R t ω (minus (amtE R t) ω) H (p = true) := by
  have d : ∀ {F : Type} [Field F] {pt : Id → F}, (∀ c, pt c ≠ 0) → Dir R pt (ell pt R.cOld) (ell pt R.cNew) := fun z =>
    ⟨l ▸ ell_isPoly _ _, by simp only [ell_zero fun c _ => z c], fun _ => ell_pt _, l' ▸ ell_isPoly _ _, fun _ => ell_pt _⟩
  have M := link_move (κ := secOf (R.hon R.S) (Par.keyAt t)) h k hi (d (ptsP h k).ne) (d (ptsQ h k).ne) (minus (amtE R t) ω)
  rw [← amtE, plus_minus, sec_of_fit h s.key] at M
  exact ⟨M.1, M.2.weak (fun _ => List.prefix_rfl) (fun j hj _ => by
    rw [if_pos hj]; exact last_eq l (cOld_nodup R) (.inl fun _ z => (mem_cOld_iff.1 z).1) (fun _ z => mem_olds.2 (mem_cOld_iff.1 z).1)
      s.old.1 s.old.2 (mem_olds.2 (h.S_old j hj))) fun q => ⟨trivial, fun j hj => by
    rw [if_neg fun z => (PR.hon_len h k).2.2.2.2 j z hj, last_eq l' (cNew_nodup R) (.inr fun _ z => (mem_cNew_iff.1 z).1)
      (fun _ z => mem_news.2 (mem_cNew_iff.1 z).1) (s.new q).1 (s.new q).2 (mem_news.2 ((h.N_ok k).2.2.1 j hj))]
    exact ⟨fun m hm => by simp only [Sec.at, vec_sec_p, if_pos hm], fun m hm => by simp only [Sec.at, vec_sec_q, if_pos hm]⟩⟩⟩
theorem pass_test (h : R.Ok) (k : R.kind = .reshare) (hi : Inv R ω t) (s : ShapeZ R t H κ p) {y o cs f} (e : (R.step ω t y).1 = .pass o cs f)
    (nb : ¬ BadNow (R, ω, t) y) : FitS R.f' (R.hon R.N) (PR.newSh R ω (R.step ω t y).2 cs) (R.kappa t) := by
  have a := pass_hon (hon_of_inv hi) ⟨o, cs, f, e⟩
  have sn := seen_proj (R := R) (D := R.C) (ω := ω) (fun _ z => z) fun j hj => ((s.le (step_le hi ω y)).jn j hj).1
  have st := step_proj (ω := ω) (t := t) (fun _ z => z) y a
  rw [trTo_pass ⟨o, cs, f, e⟩] at st
  have st : R.step (wipe R.C ω) (pT R.C R ω t) y = _ := st
  rw [BadNow, show top R = R.C from funext fun _ => top_near (.inr k)] at nb
  have nb : ¬ BadAt (R, wipe R.C ω, pT R.C R ω t) y := fun z => nb ⟨by rw [step_wipe ω (hon_of_inv hi)]; exact ⟨o, cs, f, e⟩,
    ⟨fun _ z => z, h⟩, a, by rw [proj_eq, wipe_idem, pT_wipe fun _ z => z]; exact z⟩
  have ky : ∀ j ∈ R.hon R.S, Par.keyAt (pT R.C R ω t) j = Par.keyAt t j := fun j hj => keyAt_projTo (R, ω, t) (mem_hon.1 hj).2
  have fk : FitS R.f (R.hon R.S) (Par.keyAt (pT R.C R ω t)) κ :=
    ⟨fun n => (s.key.1 n).congr fun j hj => by rw [ky j hj], fun n => (s.key.2 n).congr fun j hj => by rw [ky j hj]⟩
  unfold BadAt at nb; simp only [if_pos k] at nb
  have F := byContradiction fun z => nb ⟨o, cs, f, by rw [st]; exact e, (oldOk_iff h _).2 ⟨fun n _ => (fk.1 n).cons, fun n _ => (fk.2 n).cons⟩, z⟩
  rw [st, Par.kappa, sec_of_fit h fk, ← sec_of_fit h s.key] at F
  have x : ∀ j ∈ R.hon R.N, PR.newSh R ω (R.step ω t y).2 cs j = PR.newSh R (wipe R.C ω) (pT R.C R ω (R.step ω t y).2) cs j := fun j hj => by
    have z := sn j (FB.N_places R (mem_hon.1 hj).1) (mem_hon.1 hj).2
    unfold PR.newSh; rw [← (lk_reads (ω := ω) (by rw [z.1]; exact .rfl') z.2.1).1]; rfl
  exact ⟨fun n => (F.1 n).congr fun j hj => by rw [x j hj], fun n => (F.2 n).congr fun j hj => by rw [x j hj]⟩
theorem pass_guard (k : R.kind = .reshare) (hi : Inv R ω t) {y : RunIn} (p : IsPass (R.step ω t y).1) :
    Joined R (R.step ω t y).2 ∧ Par.actor y ∈ R.hon R.N := by
  obtain ⟨o, cs, f, x⟩ := p
  obtain ⟨i, r, J, rfl, hJ, nS, l, e1, _⟩ := PR.pass_case k x
  have I := prInv (hi.step (.reply i r))
  exact ⟨fun j hj => Option.isSome_iff_exists.2 (PR.joined I (PR.after_dealt k I (i := i) (by rw [e1, List.length_append]; omega) hj)),
    mem_hon.2 ⟨(List.mem_append.1 (hi.hon i J hJ).1).resolve_left nS, (hi.hon i J hJ).2⟩⟩
theorem turn_joined (k : R.kind = .reshare) (hi : Inv R ω t) (sh : ∀ j, (t.tr j).length < 2) {y j} (hj : 2 ≤ ((R.step ω t y).2.tr j).length) :
    ∀ d ∈ R.hon R.places, (t.join d).isSome ∧ 0 < (t.tr d).length := fun d hd => by
  have := PR.after_dealt k (prInv (hi.step y)) hj hd
  obtain ⟨J, z⟩ := PR.joined (prInv (hi.step y)) this
  refine ⟨by rw [← big_join k (prInv hi) y hj, z]; rfl, ?_⟩
  have c := PE.step_case R ω t y
  have a := sh j
  generalize R.step ω t y = r at c this hj
  cases c with
  | join i J => simp only [PE.emit_tr, upd] at hj; split at hj; cases hj; omega
  | take i x J =>
    simp only [PE.emit_tr, upd] at this hj
    split at this
    · rename_i e; subst e; split at hj
      · rw [List.length_append] at hj; exact Nat.le_of_succ_le_succ hj
      · omega
    · exact this
  | _ => exact this

end E2E.AD
