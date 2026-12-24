import Model.PP.SoundE
set_option linter.unusedSectionVars false
namespace E2E.PP.Snd
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay
open MM.Packed.Layout (isCoin iel)
open E2E.PE (mach mem_hon S_nodup inv_st)
attribute [local irreducible] Par.task Real.at' Par.opening Par.onS Par.onW Par.onQ view Par.sendP aft

theorem comb_at {F E : Type} [Field F] [Field E] (X : Ext F E) {pt : Id → F} {G : List Id} (hG : Distinct pt G)
    (s : Id → Nat → F) (n : Nat) (γ x : E) {j : Id} (hj : j ∈ G) :
    Packed.comb (upEl X pt G s n) n (up X pt G s) γ (pe X pt j) = Packed.comb (fun _ => eltAt X (s j) n) n (fun m _ => X.emb (s j m)) γ x := by
  unfold Packed.comb; simp only [upEl_at X hG s n hj, up_at X hG s _ hj]

section
variable {R : Par} (h : R.Ok) (k : R.pk) {ω : Om} {t : RunSt} {c0 : List Common} (st : Struct R t c0) (ow : Owned R ω t c0)
  {s s' : Id → Nat → FP} {u : Id → Nat → Fq} (hs : ∀ j ∈ R.hon R.places, s j = atS R ω t j)
  (hs' : ∀ j ∈ R.hon R.places, s' j = atW R ω t j) (hu : ∀ j ∈ R.hon R.places, u j = atQ R ω t j)
include h k st ow hs hs' hu
theorem accept : Prog.Accept (R.lay c0).P (R.lay []).Φ peP (R.hon R.places) (R.hon R.S) R.task.fb R.f (aOf R s) (b0Of R s') (bOf R s')
      (blS R s) (blW R s') (R.lay c0).s1 (R.lay c0).s2 (coins R s') ∧
    Cons peQ R.f (R.hon R.S) fun j => Packed.comb (blQ R u) (3840 * R.task.Kc) (qOf R u) (coinQ R u) (peQ j) := by
  have l := lens h k
  have d := dists h k (p := P) (by decide); have d' := dists h k (p := q) (by decide)
  have dP := dist h k (p := P) (by decide) (places_nodup h k) fun _ x => x
  have dS := dist h k (p := P) (by decide) (S_nodup h) S_sub; have dS' := dist h k (p := q) (by decide) (S_nodup h) S_sub
  have lS : R.f + 1 ≤ R.S.length := by have := h.S_len; omega
  have dim : XP.dim = 12 := Setting.dimP; have dim' : XQ.dim = 32 := Setting.dimQ
  have pr := progOk h k c0
  obtain ⟨ec, eq⟩ := coins_eq h k st ow hs' hu
  have t0 := (st.tests 10 (by omega)).1.2.1 (len_take st (by omega))
  have t5 := (st.tests 15 (by omega)).1.2.2.2.2 (len_take st (by omega))
  rw [lay_take R c0 (Nat.le_refl _)] at t5
  obtain ⟨f1, f2, f3, f4⟩ := t5
  obtain ⟨gx, p1, x1, y1⟩ := fit_poly XP dP l.2.2.2.2.1 f1 0 (by omega) (by omega)
  obtain ⟨gy, p2, x2, y2⟩ := fit_poly XP dP l.2.2.2.2.1 f1 12 (by omega) (by omega)
  obtain ⟨gc, p3, x3, -⟩ := fit_poly XP dP l.2.2.2.2.1 f1 24 (by omega) (by omega)
  obtain ⟨gx', p4, x4, y4⟩ := fit_poly XP dS lS f2 36 (by omega) (by omega)
  obtain ⟨gy', p5, x5, y5⟩ := fit_poly XP dS lS f2 48 (by omega) (by omega)
  obtain ⟨gz, p6, x6, y6⟩ := fit_poly XP dS lS f2 60 (by omega) (by omega)
  obtain ⟨gw, p7, x7, -⟩ := fit_poly XP dS lS f2 72 (by omega) (by omega)
  obtain ⟨gq, p8, x8, -⟩ := fit_poly XQ dS' lS f3 0 (by omega) (by omega)
  have g := fun j hj => ent_gate h k st ow (j := j) hj
  have sk := fun y l o => elt_skip XP dim y l o
  rw [ec, eq]
  refine ⟨⟨t0.2.2, ⟨gc, p3, fun j hj => ?_⟩, ⟨gw, p7, fun j hj => ?_⟩, gx, gy, gx', gy', gz, p1, p2, p4, p5, p6, fun j hj => ?_,
    fun j hj => ?_, ?_⟩, gq, p8, fun j hj => ?_⟩
  · rw [x3 j (mem_hon.1 hj).1, g j hj, ← hs j hj]
    simp only [Par.gateP, List.append_assoc]
    rw [show 24 = 12 + (12 + 0) from rfl, sk, sk, elt_left]
    exact comb_at XP d.1 s _ _ _ hj
  · rw [x7 j (mem_hon.1 hj).1, g j (hon_places hj), ← hs' j (hon_places hj)]
    simp only [Par.gateP, List.append_assoc, (mem_hon.1 hj).1, if_true]
    rw [show 72 = 12 + (12 + (12 + (12 + (12 + (12 + 0))))) from rfl, sk, sk, sk, sk, sk, sk, elt_self]
    exact comb_at XP d.2.1 s' _ _ _ hj
  · have a := Prog.lxy_congr pr.ok (a := Par.upE (s j)) (a' := aOf R s) (Par.upE (atW R ω t j)) (b0Of R s') (x := peP j)
      (fun n _ => (up_at XP d.1 s n hj).symm) (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2
    rw [x1 j (mem_hon.1 hj).1, x2 j (mem_hon.1 hj).1, g j hj, ← hs j hj]
    simp only [Par.gateP, List.append_assoc]
    rw [elt_left, show 12 = 12 + 0 from rfl, sk, elt_left]
    exact a
  · let b : Nat → EP → EP := fun n => if isCoin R.task n then b0Of R s' n else Par.upE (s' j) n
    have eb : ∀ n, ¬ isCoin R.task n → Par.upE (s' j) n = b n := fun n hn => (if_neg hn).symm
    have lg := Prog.log_on (a := Par.upE (atS R ω t j)) pr.ok.readsS pr.prods pr.nc (fun j => (pr.up j).1) (fun _ _ => rfl) eb
    have fn : ∀ {φ : Aff EP}, φ.on (¬ isCoin R.task ·) → φ.fn (Par.upE (s' j)) = φ.fn b := fun x =>
      funext fun _ => Aff.congr_on x fun n hn => by rw [eb n hn]
    have a := Prog.lw_congr pr.ok (Par.upE (atS R ω t j)) (aOf R s) (b := b) (b' := b0Of R s') (x := peP j) (fun n _ => by
      simp only [b]; split
      · rfl
      · rename_i y; unfold b0Of; rw [if_neg y]; exact (up_at XP d.2.1 s' n hj).symm)
      (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2 (R.lay c0).s1 (R.lay c0).s2
    rw [← a.1, ← a.2.1, ← a.2.2, x4 j (mem_hon.1 hj).1, x5 j (mem_hon.1 hj).1, x6 j (mem_hon.1 hj).1, g j (hon_places hj),
      ← hs' j (hon_places hj)]
    simp only [Par.gateP, List.append_assoc, (mem_hon.1 hj).1, if_true]
    rw [show 36 = 12 + (12 + (12 + 0)) from rfl, show 48 = 12 + (12 + (12 + (12 + 0))) from rfl,
      show 60 = 12 + (12 + (12 + (12 + (12 + 0)))) from rfl]
    simp only [sk, elt_left, Prog.lx', Prog.ly', Prog.lz, lg, fn pr.x0.1, fn pr.x0.2, fun j => fn (pr.up j).2.1, fun j => fn (pr.up j).2.2]
    exact ⟨rfl, rfl, rfl⟩
  · have z4 := y4 0; have z5 := y5 0; have z6 := y6 0
    rw [XP.hom.zero] at z4 z5 z6
    rw [lay_κ, (tk h k).κ, z4, z5, z6]
    simp only [lay_sl, y1, y2]
    exact f4
  · rw [x8 j (mem_hon.1 hj).1, g j (hon_places hj), ← hu j (hon_places hj)]
    simp only [Par.gateP, (mem_hon.1 hj).1, if_true]
    rw [elt_self]
    exact comb_at XQ d'.2.1 u _ _ _ hj

theorem good_of (nP : ¬ EvP R s s' c0 (R.lay c0).s1 (R.lay c0).s2) (nQ : ¬ EvQ R u) : Good R ω t c0 := by
  obtain ⟨acc, accQ⟩ := accept h k st ow hs hs' hu
  have nf := fun x => nP ⟨x, acc⟩
  have l := lens h k
  have d := dists h k (p := P) (by decide); have d' := dists h k (p := q) (by decide)
  have dim : XP.dim = 12 := Setting.dimP; have dim' : XQ.dim = 32 := Setting.dimQ
  have pr := progOk h k c0
  have all : ∀ {F E : Type} [Field F] [Field E] (X : Ext F E) {pt : Id → F} {G : List Id} {d n : Nat} {γ : E} (v : Id → Nat → F),
      Distinct pt G → d + 1 ≤ G.length → (∀ m, m < n → Cons (pe X pt) d G fun j => up X pt G v m (pe X pt j)) →
      (Cons (pe X pt) d G fun j => Packed.comb (upEl X pt G v n) n (up X pt G v) γ (pe X pt j)) →
      ∀ m, m < n + X.dim → Cons pt d G fun j => v j m := fun X pt G d n γ v hG hl a b m hm => by
    by_cases c : m < n
    · exact cons_base X.hom hG hl ((a m c).congr fun j hj => (up_at X hG v m hj).symm)
    · have := elt_cons X (v := fun x j => v j (n + x)) ((blind_cons a b).congr fun j hj => (upEl_at X hG v n hj).symm)
        (k := m - n) (by omega)
      rwa [show n + (m - n) = m by omega] at this
  have cS := all XP s d.1 l.1 (fun m hm => byContradiction fun c => nf (.inl ⟨m, hm, c⟩)) acc.cS
  have cW := all XP s' d.2.1 l.2.1 (fun m hm => by
    obtain ⟨_, a⟩ := (byContradiction fun c => nf (.inr (.inl ⟨m, hm, c⟩)) : Cons peP R.f _ fun j => b0Of R s' m (peP j)).fit
    obtain ⟨_, b⟩ := (b_diff R s' (XP.hom.distinct d.2.1) m).fit
    exact (a.add b).cons.congr fun j _ => by unfold bOf; grind) acc.cW
  have cQ := all XQ u d'.2.1 l.2.1 (fun m hm => byContradiction fun c => nQ ⟨⟨m, hm, c⟩, accQ⟩) accQ
  rw [dim] at cS cW; rw [dim'] at cQ
  have gS := fun n hn => (cS n hn).congr (sh' := fun j => atS R ω t j n) fun j hj => by rw [hs j hj]
  have gW := fun n hn => (cW n hn).congr (sh' := fun j => atW R ω t j n) fun j hj => by rw [hs' j (hon_places hj)]
  have κ := (tk h k).κ
  have both : ∀ {φ : Aff EP}, φ.below (nW R.task) → φ.on (¬ isCoin R.task ·) → φ.on fun n => n < nW R.task ∧ ¬ isCoin R.task n :=
    fun a b x hx => ⟨a x hx, b x hx⟩
  have e := err_congr pr.ok (p := fun n => n < nW R.task ∧ ¬ isCoin R.task n)
    (fun n q hq => ⟨both (pr.ok.rp' n q hq).1 (pr.prods n q hq).1, both (pr.ok.rp' n q hq).2 (pr.prods n q hq).2⟩)
    (fun n g => ⟨both (pr.ok.rn n g).1 (pr.nc n g).1, both (pr.ok.rn n g).2 (pr.nc n g).2⟩)
    (fun n => both (pr.ok.ru n).1 (pr.up n).1) (a := thru R (secS R ω t)) (b := Par.upE (secW R ω t))
    (a' := fun n => canon peP (R.hon R.places) R.task.fb (aOf R s n)) (b' := fun n => canon peP (R.hon R.S) R.f (b0Of R s' n))
    (fun n hn g hg => by
      have hn : n < nS R.task := hn
      have hg : g < R.kap := κ ▸ hg
      have ds : Distinct (fun x => XP.emb (slP x)) (List.range R.kap) := Distinct.of_inj List.nodup_range fun a ha b hb =>
        pr.ok.slot a (κ ▸ List.mem_range.1 ha : a < R.task.κ) b (κ ▸ List.mem_range.1 hb : b < R.task.κ)
      refine (interp_pt ds _ (List.mem_range.2 hg)).trans (Eq.symm ?_)
      unfold secS; rw [if_pos ⟨by omega, hg⟩]
      exact canon_val XP d.1 l.1 (gS n (by omega)) (fun j hj => by rw [← hs j hj]; exact up_at XP d.1 s n hj) _)
    fun n hn => by
      unfold Par.upE secW b0Of; rw [if_pos (by omega), if_neg hn.2]
      have := canon_val XP d.2.1 l.2.1 (gW n (by omega)) (a := bOf R s' n)
        (fun j hj => by rw [← hs' j (hon_places hj)]; exact up_at XP d.2.1 s' n hj) 0
      rw [XP.hom.zero] at this; exact this.symm
  refine ⟨gS, gW, fun n hn => (cQ n hn).congr fun j hj => by rw [hu j (hon_places hj)], fun n hn g hg => ?_, fun x hx => ?_⟩
  · have hg : g < R.task.κ := κ ▸ hg
    rw [e.1 n g hg]; exact byContradiction fun c => nf (.inr (.inr (.inl ⟨n, hn, g, hg, c⟩)))
  · rw [e.2 x]; exact byContradiction fun c => nf (.inr (.inr (.inr ⟨x, hx, c⟩)))
end

theorem sound {R : Par} (h : R.Ok) (k : R.pk) : StSound R := fun adv N => by
  refine (bound h k adv N).mono fun ω ⟨t0, ht, o, cs, first, e, _, ng⟩ => byContradiction fun nb => ng ?_
  obtain ⟨st, ow, -⟩ := first_pass k (inv_st R ω _) e
  have sf := fun j hj => sh_final adv k ht e (j := j) hj
  have c0 := (aft_facts adv k ht e (m := 10) (by omega) (by omega)).2.2
  have c2 := (aft_facts adv k ht e (m := 12) (by omega) (by omega)).2.2
  have c4 := (aft_facts adv k ht e (m := 14) (by omega) (by omega)).2.2
  rw [c0, c2, c4] at nb
  have e1 : (R.lay ((cs.take 16).take 12)).s1 = (R.lay (cs.take 16)).s1 := by
    rw [lay_s1, lay_s1, getD_take _ (by omega)]
  have e2 : (R.lay ((cs.take 16).take 14)).s2 = (R.lay (cs.take 16)).s2 := by
    rw [lay_s2, lay_s2, getD_take _ (by omega)]
  rw [e1, e2] at nb
  refine good_of h k st ow (fun j hj => (sf j hj).1) (fun j hj => (sf j hj).2.1) (fun j hj => (sf j hj).2.2)
    (fun x => nb (.inl ?_)) fun x => nb (.inr x)
  unfold EvP at x ⊢
  rw [prog_take]; exact x

end E2E.PP.Snd

theorem E2E.PP.sound {R : E2E.Par} (h : R.Ok) (k : R.pk) : E2E.PP.StSound R := E2E.PP.Snd.sound h k
