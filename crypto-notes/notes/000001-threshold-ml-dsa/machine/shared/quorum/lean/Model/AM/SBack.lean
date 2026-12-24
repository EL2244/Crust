import Model.AM.SStmt
import Model.AM.BMain
import Model.AM.FMain
import Model.PE.KeygenMove
set_option linter.unusedSectionVars false
namespace E2E.AD
open Lean.Grind MM Fields Classical E2E.AD.UB
open E2E.PE (mem_hon Off)
attribute [local irreducible] Pg.keygen Pg.keygenShape Par.sendP Par.sendKB Par.outP Par.outK Par.onW Par.onQ Par.shP Par.shQ addPad tab

theorem secx {a b : Sec} (e : ∀ n, a.p n = b.p n) (e' : ∀ n, a.q n = b.q n) : a = b := PE.Sec.ext' e e'
/-- The views differ at most in late streams that the run does not read before its end. -/
def Lk (R : Par) (u v : View) : Prop := Off u v ∧ (R.kind = .keygen → u = v)
variable {R : Par} {C D : Id → Bool} {u v z : View} {ω ω' : Om} {t t' : RunSt} {i j : Id}
theorem Lk.rfl' : Lk R u u := ⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun _ => rfl⟩
theorem Lk.symm (a : Lk R u v) : Lk R v u := ⟨⟨fun l h => (a.1.1 l h).symm, a.1.2.1.symm, a.1.2.2.symm⟩, fun k => (a.2 k).symm⟩
theorem Lk.trans (a : Lk R u v) (b : Lk R v z) : Lk R u z :=
  ⟨⟨fun l h => (a.1.1 l h).trans (b.1.1 l h), a.1.2.1.trans b.1.2.1, a.1.2.2.trans b.1.2.2⟩, fun k => (a.2 k).trans (b.2 k)⟩
theorem Lk.send (a : Lk R u v) (k : R.kind ≠ .reshare) (key i tr) : R.send u key i tr = R.send v key i tr := by
  unfold Par.send; rw [if_neg k, if_neg k, a.1.sendP, a.1.sendKB]
theorem Lk.conv (a : Lk R u v) (i o) : R.conv u i o = R.conv v i o := by
  by_cases k : R.kind = .keygen
  · rw [a.2 k]
  · unfold Par.conv; rw [if_neg k, if_neg k]
theorem lk_shown (C : Id → Bool) (v : Om) (lt j J) : Lk R (view C (shown R v lt) j J) (view C v j J) := by
  unfold shown; split
  · rename_i b; exact ⟨PE.off_setL _ _ _ _ _, fun k => by rw [b] at k; cases k⟩
  · exact .rfl'
theorem privAt_congr {s s' : Lab → Id → Id → Nat → FP} {G : List Id} (hj : j ∈ G) (e : ∀ a ∈ G, ∀ b ∈ G, s .late a b = s' .late a b) :
    privAt s G j = privAt s' G j := by
  funext n
  simp only [privAt, keyAmong]
  rw [lsum_congr fun k hk => by rw [e j hj k hk, e k hk j hj]]
  refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun c => ?_) fun _ => rfl
  simp only [rowAt, e j hj _ c.2.1, e _ c.2.1 j hj]
theorem priv_shown (h : R.Ok) (hj : j ∈ R.S) (C : Id → Bool) (v v' : Om) (lt J) :
    R.priv (view C (lt, v.2) j J) j = R.priv (view C (shown R v' lt) j J) j := by
  unfold shown; split
  · unfold Par.priv
    rw [privAt_congr hj fun a ha b hb => funext fun n => ?_]
    simp only [view, mix, rdS, PE.setL, PE.swapL, h.S_old a ha, h.S_old b hb, and_self, if_true]
  · rename_i b; simp only [Par.priv, b, if_false]
theorem lk_reads (a : Lk R ((withC R D).viewAt ω' t' j) (R.viewAt ω t j)) (e : t'.tr j = t.tr j) :
    (∀ cs, (withC R D).outAt ω' t' cs j = R.outAt ω t cs j) ∧ (withC R D).xsh ω' t' j = R.xsh ω t j := by
  refine ⟨fun cs => ?_, ?_⟩
  · unfold Par.outAt
    simp only [wc_kind, wc_outP, wc_outK, wc_onW, wc_onQ, wc_shP, wc_shQ, e, a.1.onW, a.1.onQ, a.1.shP, a.1.shQ]
  · unfold Par.xsh
    simp only [wc_pk, wc_xsP, wc_shP, e, a.1.xsP, a.1.shP]
theorem ell_open {p : Nat} [FermatPrime p] (hp : 256 < p) (hi : R.C i = false) (h : i.val < 128) :
    ell (placePt : Id → Zp p) R.cOld (placePt i) ≠ 0 := lprod_ne_zero fun c hc => by
  have m := mem_cOld_iff.1 hc
  have ne : i ≠ c := fun e => by rw [e, m.2] at hi; cases hi
  have a : (placePt i : Zp p) ≠ placePt c := fun e => ne ((placePt_distinct hp (S := [i, c]) (by simp [ne])
    (.inl (by simp [h, m.1]))).inj i (by simp) c (by simp) e)
  have b := placePt_ne hp c
  grind
theorem corruption_self (x : FixS) (hi : R.C i = false) (h : i.val < 128) : (x.corruption R i).D i = .zero := by
  have a := ell_open (R := R) big_P hi h; have b := ell_open (R := R) big_q hi h
  refine secx (fun n => ?_) fun n => ?_ <;> simp only [FixS.corruption, mAt, Sec.sub, Sec.at, over, Sec.zero, ell_addC_old _ h] <;> grind
theorem supp_of {cs : List Common} {a b : Sec} (s : Supp R cs a) (e : ∀ n, a.p n = 0 → b.p n = 0) (e' : ∀ n, a.q n = 0 → b.q n = 0) :
    Supp R cs b := by
  unfold Supp at s ⊢; split
  · rename_i k; rw [if_pos k] at s; exact ⟨fun n h => e n (s.1 n h), fun n h => e' n (s.2 n h)⟩
  · rename_i k; rw [if_neg k] at s; exact ⟨fun n h h' => e n (s.1 n h h'), fun n h => e' n (s.2 n h)⟩

theorem firstOf_at (v : Om) (i0 : Id) (x : FixS) : firstOf R v t i0 (x.at R i) j = firstOf R v t i0 ⟨x.cs, .zero, x.lead, x.lt⟩ j := by
  simp only [firstOf, FixS.at]
theorem struct_blank {c} (s : StructKB R t c) : StructKB R (blankT t) c :=
  struct_up (D := R.C) (ω := Om.zero) (fun _ z => z) (fun j _ _ => ⟨FB.viewAt_rekey R _ t _ j, rfl, Option.isSome_map⟩) s
theorem back_blank {x h} (B : Back R i (blankT t) x h ω' ω) : Back R i t x h ω' ω := by
  have v : ∀ w, R.viewAt w (blankT t) = R.viewAt w t := fun w => funext (FB.viewAt_rekey R w t _)
  have o : ∀ w cs, R.outAt w (blankT t) cs = R.outAt w t cs := fun w cs => funext (FB.outAt_rekey _ cs)
  have s : ∀ w, R.xsh w (blankT t) = R.xsh w t := fun w => funext fun j => (FB.alike_rekey R w t _ j).xsh
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := B
  unfold firstOf at b4; unfold xkOf at b6; unfold ykOf at b7
  simp only [v, o, s] at b2 b3 b4 b5 b6 b7
  exact ⟨b1, b2, b3, by unfold firstOf; exact b4, b5, by unfold xkOf; exact b6, by unfold ykOf; exact b7, b8, b9⟩
theorem back_far (h : R.Ok) (c : ¬ i.val < 128) (x a) : Back R i t x a ω ω := by
  have nS : i ∉ R.S := fun z => c (h.S_old i z)
  have e1 : (R.addC i).i0 = R.i0 := congrArg (·.headD 0) (hon_addC_of_not_mem nS)
  have e2 : (R.addC i).H0 = R.H0 := congrArg (·.take (R.f + 1)) (hon_addC_of_not_mem fun z => nS (FB.D_subS R z))
  refine ⟨id, fun _ _ _ _ => rfl, fun j _ => ?_, fun _ _ => by rw [e1], fun _ => by rw [e1], fun _ => by rw [e2], fun _ => by rw [e2],
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine secx (fun n => ?_) fun n => ?_ <;> simp only [mAt, Sec.add, Sec.sub, cOld_addC_new (Nat.le_of_not_lt c)] <;> grind
theorem hopBack : StBack := fun X sp R i t ω v' x mv a xk yk w h fl k inv st cons sh sl L Dt => by
  have hi := fl.1
  have sf := (st.facts h k).2
  have SP : ∀ {j}, j ∈ R.hon R.S → j ∈ R.hon R.places := fun z => FB.hon_mono (FB.S_places R) z
  have fz : ∀ {j}, R.C j = false → j ≠ i → ∀ J, view (R.addC i).C (shown R v' x.lt) j (freeze R.C ω i j J) = view R.C (shown R v' x.lt) j J :=
    fun c ne J => by rw [← freeze_of_slice_eq sl J c]; exact AD.view_freeze _ J c ne
  have lj : ∀ {j}, R.C j = false → j ≠ i → ∀ J, Lk R (view (R.addC i).C v' j (freeze R.C ω i j J)) (view R.C v' j J) :=
    fun c ne J => (lk_shown _ _ x.lt _ _).symm.trans (fz c ne J ▸ lk_shown _ _ _ _ _)
  have li : ∀ J, Lk R (view R.C v' i J) (view R.C ω i J) := fun J => view_of_slice_eq sl J hi ▸ (lk_shown _ _ x.lt _ _).symm
  have at' : ∀ {j}, j ∈ R.hon R.places → j ≠ i → ∃ J, (∀ y, R.viewAt y t j = view R.C y j J) ∧
      (∀ y, (R.addC i).viewAt y (release R.C ω t i) j = view (R.addC i).C y j (freeze R.C ω i j J)) ∧
      (release R.C ω t i).tr j = t.tr j := fun {j} hj ne => by
    obtain ⟨J, e⟩ := Option.isSome_iff_exists.1 (sf j hj).1
    exact ⟨J, fun y => PE.viewAt_eq e y, fun y => PE.viewAt_eq (by simp only [release, if_neg ne, e, Option.map_some]) y, upd_other _ _ ne⟩
  have vw : ∀ {j}, j ∈ R.hon R.places → j ≠ i → Lk R ((R.addC i).viewAt v' (release R.C ω t i) j) (R.viewAt v' t j) ∧
      (R.addC i).viewAt ω (release R.C ω t i) j = R.viewAt ω t j ∧ (release R.C ω t i).tr j = t.tr j := fun hj ne => by
    obtain ⟨J, e1, e2, e3⟩ := at' hj ne
    rw [e1, e1, e2, e2]; exact ⟨lj (mem_hon.1 hj).2 ne J, AD.view_freeze _ J (mem_hon.1 hj).2 ne, e3⟩
  have oa : ∀ {j}, j ∈ R.hon R.places → j ≠ i → (R.addC i).outAt v' (release R.C ω t i) x.cs j = R.outAt v' t x.cs j ∧
      (R.addC i).outAt ω (release R.C ω t i) x.cs j = R.outAt ω t x.cs j := fun hj ne =>
    ⟨(lk_reads (vw hj ne).1 (vw hj ne).2.2).1 _, (lk_reads ((vw hj ne).2.1 ▸ .rfl') (vw hj ne).2.2).1 _⟩
  have oi : R.outAt v' t x.cs i = R.outAt ω t x.cs i := (lk_reads (D := R.C) (li _) rfl).1 _
  have ws : (R.addC i).send = R.send := wc_send
  have pk : ∀ j ∈ R.hon R.places, ∀ J, R.send (view R.C v' j J) .nil j [] = R.send (view R.C ω j J) .nil j [] := fun j hj J => by
    by_cases e : j = i
    · subst e; exact (li J).send k _ _ _
    · have := L.peek j (mem_hon_addC.2 ⟨hj, e⟩) (freeze R.C ω i j J)
      rw [ws, (lj (mem_hon.1 hj).2 e J).send k] at this
      exact this.trans (congrArg (R.send · .nil j []) (AD.view_freeze _ J (mem_hon.1 hj).2 e))
  have cv : ConsAll R v' t := FB.vis_deep h inv (fun d hd => ⟨Option.isSome_iff_exists.1 (sf d hd).1, by have := (sf d hd).2.2; omega⟩)
    (fun j J e => (pk j (mem_hon.2 (inv.hon j J e)) J).symm) cons
  obtain ⟨v, ev, B⟩ : ∃ v, (if i.val < 128 then X R (blankT t) (some (x.at R i)) i .zero v else v) = v' ∧
      Back R i t (x.at R i) .zero v' v := by
    split
    · exact (sp R i (blankT t) (x.at R i) .zero v' h fl.2 ⟨hi, .inl ‹_›⟩ k (struct_blank st) ((FB.consAll_rekey _).2 cv)
        (supp_of (sh.supp i) (fun n e => by simp only [FixS.at, over, Sec.add, Sec.zero, e]; grind)
          fun n e => by simp only [FixS.at, over, Sec.add, Sec.zero, e]; grind)).imp fun _ z => ⟨z.1, back_blank z.2⟩
    · exact ⟨v', rfl, back_far h ‹_› _ _⟩
  have i0 := mem_hon_addC.1 (PE.i0_mem fl.2)
  have bo : ∀ j ∈ R.hon R.S, R.outAt v' t x.cs j = (R.outAt v t x.cs j).add (mAt ((over (x.D i) R i).add .zero) R i j) := B.out
  refine ⟨v, ev, ⟨fun j hj r hr => (B.send j hj r hr).trans ?_, fun j hj J => (B.peek j hj J).trans (pk j hj J), fun j hj => ?_,
    fun j hj => ?_, fun j hj => (firstOf_at v _ x).symm.trans ((B.first j hj).trans ((firstOf_at v' _ x).trans ?_))⟩, ⟨?_, (B.xk a).trans (Eq.trans ?_ Dt.xk), (B.yk a).trans (Eq.trans ?_ Dt.yk),
    fun kg => (B.wide kg).trans ((congrArg Par.wide ((vw (SP i0.1) i0.2).1.2 kg).symm).trans (Dt.wide kg))⟩⟩
  · by_cases e : j = i
    · subst e; exact (li _).send k _ _ _
    · have := L.send j (mem_hon_addC.2 ⟨hj, e⟩) r hr
      rwa [ws, (vw hj e).1.send k, (vw hj e).2.1, (vw hj e).2.2] at this
  · have o : (R.outAt v' t x.cs j).add ((x.corruption R i).D j) = R.outAt ω t x.cs j := by
      by_cases e : j = i
      · subst e; rw [corruption_self x hi (h.S_old _ (mem_hon.1 hj).1), oi]; exact secx (fun _ => Semiring.add_zero _) fun _ => Semiring.add_zero _
      · rw [← (oa (SP hj) e).1, ← (oa (SP hj) e).2]; exact L.out j (mem_hon_addC.2 ⟨hj, e⟩)
    rw [← o, bo j hj]
    refine secx (fun n => ?_) fun n => ?_ <;> simp only [FixS.corruption, mAt, Sec.add, Sec.sub, Sec.at, Sec.zero] <;> grind
  · by_cases e : j = i
    · subst e; exact (priv_shown h (mem_hon.1 hj).1 _ v v' _ _).trans (congrArg (R.priv · j) (view_of_slice_eq sl _ hi))
    · obtain ⟨J, e1, e2, _⟩ := at' (SP hj) e
      have : R.priv _ j = R.priv _ j := L.priv j (mem_hon_addC.2 ⟨hj, e⟩)
      rw [(vw (SP hj) e).2.1, e2] at this
      rw [← this, e1, priv_shown h (mem_hon.1 hj).1 _ v v', ← fz (mem_hon.1 hj).2 e]
      exact (priv_shown h (mem_hon.1 hj).1 _ v' v' _ _).symm
  · by_cases e : j = i
    · subst e
      simp only [firstOf, if_neg (Ne.symm i0.2), oi]; exact (li _).conv _ _
    · have : _ = R.conv _ j ((R.addC i).outAt ω _ x.cs j) := L.first j (mem_hon_addC.2 ⟨hj, e⟩)
      rw [(vw (SP hj) e).2.1, (oa (SP hj) e).2] at this
      rw [← this]
      have c : R.conv (R.viewAt v' t j) j (R.outAt v' t x.cs j) = (R.addC i).conv ((R.addC i).viewAt v' (release R.C ω t i) j) j
          ((R.addC i).outAt v' (release R.C ω t i) x.cs j) := by rw [(oa (SP hj) e).1]; exact ((vw (SP hj) e).1.conv _ _).symm
      simp only [firstOf, FixS.corruption, c]
  · have co := hopOut R v' t x.cs h k st cv
    have key : ∀ {p : Nat} [FermatPrime p] (_ : 256 < p) (s s' s'' : Id → Zp p) (c d : Zp p), Cons placePt R.f (R.hon R.S) s' →
        Fit placePt R.f ((R.addC i).hon R.S) s'' c → (∀ j ∈ (R.addC i).hon R.S, s' j = s'' j) →
        (∀ j ∈ R.hon R.S, s' j = s j + (d * ell placePt R.cOld (placePt j) - d * ell placePt (R.addC i).cOld (placePt j))) →
        Fit placePt R.f (R.hon R.S) s c := fun hp s s' s'' c d c1 c2 c3 c4 => by
      obtain ⟨y, f⟩ := c1.fit
      have e : y = c := Fit.unique (honS_facts fl.2 hp).1 (honS_facts fl.2 hp).2 (f.subset (hon_addC_sub R i _)) (c2.congr c3)
      have := (f.sub (fit_cOld h hp _ d)).add (fit_cOld fl.2 hp (R.hon R.S) d)
      rw [e, show c - d + d = c by grind] at this
      exact this.congr fun j hj => by rw [c4 j hj]; grind
    exact ⟨fun n => key big_P _ _ _ _ _ (co.1 n) (Dt.fit.1 n)
        (fun j hj => by rw [(oa (SP (mem_hon_addC.1 hj).1) (mem_hon_addC.1 hj).2).1]) fun j hj => by rw [bo j hj]; rfl,
      fun n => key big_q _ _ _ _ _ (co.2 n) (Dt.fit.2 n)
        (fun j hj => by rw [(oa (SP (mem_hon_addC.1 hj).1) (mem_hon_addC.1 hj).2).1]) fun j hj => by rw [bo j hj]; rfl⟩
  all_goals
    funext n
    have H : ∀ j ∈ (R.addC i).H0, Lk R ((R.addC i).viewAt v' (release R.C ω t i) j) (R.viewAt v' t j) ∧
        (R.addC i).xsh v' (release R.C ω t i) j = R.xsh v' t j := fun j hj =>
      have m := mem_hon_addC.1 (List.mem_of_mem_take hj)
      have y := vw (SP (FB.hon_mono (FB.D_subS R) m.1)) m.2
      ⟨y.1, (lk_reads y.1 y.2.2).2⟩
    have pr : (R.addC i).prs = R.prs := wc_prs
    first | unfold xkOf | unfold ykOf
    refine ite_congr rfl (fun _ => congrArg _ (lsum_congr fun j hj => ?_)) fun _ => rfl
    rw [(H j hj).2, pr]
    first | exact (congrFun (congrFun (congrFun ((H j hj).1.1.addShare (R := R)) _) _) _).symm
          | exact (congrFun (congrFun (congrFun ((H j hj).1.1.rounded (R := R)) _) _) _).symm

end E2E.AD
