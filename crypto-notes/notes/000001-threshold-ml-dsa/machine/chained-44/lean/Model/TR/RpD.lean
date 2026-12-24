import Model.TR.RpPost
import Model.TR.TwB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
set_option linter.unusedVariables false
attribute [local irreducible] zeros form rwrite sWrite emit sEmit mkTags Par.send Par.newTags
variable {K : Kem1} [Tb K] {c : Cx} {x y : SB K} {z : RW K} {σ : Sh K} {s : RWorld K} {h : Nat} {P : RProc K} {u : Msg} {ρ : Rec K}

theorem rpUpd {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : upd g a b a = b := by simp [upd]
theorem rpRunChecks {xr : RReply} {sum rc th} (H : RInv c s x σ z) (R : AtRest c s x σ P u ρ) (G : Got c x P xr sum rc th) :
    Tri c No (runChecks (c.U.par P.hd) P (P.t.tr P.i).length xr)
      (loc c.cd c.nk c.cm σ (runChecks (c.U.par P.hd) (eraseP P) (P.t.tr P.i).length xr)) x z fun ok y ok' z' =>
      ok' = ok ∧ RInv c s y σ z' ∧ Grow x y ∧ ∀ last (x' : Reply) e, x'.com.ents = xr.x.com.ents → x'.prv.ok = ok →
        verdict (c.U.par P.hd) P.i (P.t.tr P.i) last x' = .ok e → RunChecked c y P x' := by
  have base : (∀ x' : Reply, x'.prv.ok = (fun _ => false) → RunChecked c x P x') →
      Tri c No (.ret fun _ => false : BP K (Id → Bool)) (loc c.cd c.nk c.cm σ (.ret fun _ => false)) x z fun ok y ok' z' =>
      ok' = ok ∧ RInv c s y σ z' ∧ Grow x y ∧ ∀ last (x' : Reply) e, x'.com.ents = xr.x.com.ents → x'.prv.ok = ok →
        verdict (c.U.par P.hd) P.i (P.t.tr P.i) last x' = .ok e → RunChecked c y P x' := fun q =>
    Tri.ret ⟨rfl, H, .refl x, fun _ x' _ _ e _ => q x' e⟩
  unfold runChecks
  split
  · rename_i nm snd rcv len el
    by_cases hi : P.i ∈ rcv
    · rw [if_pos hi, if_pos (show (eraseP P).i ∈ rcv from hi)]
      refine (rpChecks H R G fun j a b => List.mem_filter.2 ⟨(lst_sub el).1 a, by simpa using b⟩).mono ?_ fun _ _ q => q
      rintro ok y _ v ⟨rfl, H1, g, a, b⟩
      refine ⟨rfl, H1, g, fun last x' e e1 e2 au => ?_⟩
      unfold RunChecked; rw [el]; dsimp only; rw [if_pos hi, e1, e2]
      exact rpChecked a b fun j hj ne => e2 ▸ verdict_bit au el hi hj ne
    · rw [if_neg hi, if_neg (show ¬ (eraseP P).i ∈ rcv from hi)]
      exact base fun x' e => by unfold RunChecked; rw [el]; dsimp only; rw [if_neg hi]; exact e
  · rename_i ne
    refine base fun x' e => ?_
    unfold RunChecked; split
    · rename_i el; exact (ne _ _ _ _ el).elim
    · exact e
theorem rpWord (H : RInv c s x σ z) (rid : Y) (r : Nat) (w : Word) (ho : Word.outer w = true) :
    Tri c No (innerWord (c.U.par P.hd) P rid r w) (loc c.cd c.nk c.cm σ (innerWord (c.U.par P.hd) (eraseP P) rid r w)) x z fun wd y wd' z' =>
      wd' = wd ∧ RInv c s y σ z' ∧ Grow x y ∧ ∀ cm : Common, cm.word = wd → WShape P.hd.kind r wd → ¬ (P.hd.kind = .keygen ∧ r = 23) →
        (outer cm).word = w ∧ WordAt y c.U rid P.hd r cm := by
  have plain : ∀ cm : Common, cm.word = w → WShape P.hd.kind r w → ¬ (P.hd.kind = .keygen ∧ r = 23) →
      (outer cm).word = w ∧ WordAt x c.U rid P.hd r cm := fun cm e wo b => by
    have n : ¬ (P.hd.kind = .batch ∧ r = 1) := fun q => by
      obtain ⟨_, _, _, e⟩ := (wo q.1).2 q.2
      rw [e] at ho; cases ho
    refine ⟨?_, by unfold WordAt; rw [if_neg n, if_neg b, e]; exact ho⟩
    unfold outer; dsimp only; rw [e]
    cases w <;> first | rfl | (cases ho; done)
  cases w with
  | salt b =>
    simp only [innerWord]
    by_cases k : P.hd.kind = .batch ∧ r = 1
    · rw [if_pos k, if_pos (show (eraseP P).hd.kind = .batch ∧ r = 1 from k)]
      unfold Prog.map; rw [rpLocBind]
      refine rpBindN (rpRo H rfl) fun q y q' v ⟨e, H1, g, l⟩ => Tri.ret ⟨by rw [e], H1, g, fun cm w wo _ => ?_⟩
      dsimp only at w wo
      have : ∃ a r', auditOf (nAud (c.U.par P.hd)) (nPairs (c.U.par P.hd)) b q.byte = .draw b a r' := by
        obtain ⟨_, _, _, d⟩ := (wo k.1).2 k.2
        unfold auditOf at d ⊢; split
        · exact ⟨_, _, rfl⟩
        · rename_i e; rw [e] at d; cases d
      obtain ⟨a, r', e'⟩ := this
      refine ⟨by unfold outer; dsimp only; rw [w, e'], ?_⟩
      unfold WordAt; rw [if_pos k]; exact ⟨b, a, r', q, w.trans e', l, w.symm⟩
    · rw [if_neg k, if_neg (show ¬ ((eraseP P).hd.kind = .batch ∧ r = 1) from k)]
      exact Tri.ret ⟨rfl, H, .refl x, plain⟩
  | _ => exact Tri.ret ⟨rfl, H, .refl x, plain⟩
theorem rpOwn {rid th : Y} {wd sd} {ω : Om} {b : ISt K} {J : Join} (St : Static c s x P) (h : Drawn b P rid th (P.t.tr P.i).length wd sd ω)
    (key : Vec) : (c.U.par P.hd).send (view (alone (c.U.par P.hd) P.i).C ω P.i J) key P.i (P.t.tr P.i) =
      (c.U.par P.hd).send (view (alone (c.U.par P.hd) P.i).C P.ω P.i J) key P.i (P.t.tr P.i) := by
  have q : (P.hd.kind = .batch → P.t.tr P.i = []) → (c.U.par P.hd).send (view (alone (c.U.par P.hd) P.i).C ω P.i J) key P.i (P.t.tr P.i) =
      (c.U.par P.hd).send (view (alone (c.U.par P.hd) P.i).C P.ω P.i J) key P.i (P.t.tr P.i) := fun n =>
    send_congr St.ok St.place ((fun l u v q => ⟨((view_alone ω J) l u v q).1.trans ((view_alone P.ω J) l u v q).1.symm,
      ((view_alone ω J) l u v q).2.trans ((view_alone P.ω J) l u v q).2.symm⟩)) key _ fun kb ne => absurd (n kb) ne
  unfold Drawn at h
  split at h
  · rename_i a; exact q fun k => by rw [a.1] at k; cases k
  · have h := h.2
    split at h
    · split at h
      · rename_i a; exact q fun _ => List.eq_nil_of_length_eq_zero a.2
      · rw [h]
    · rw [h]
theorem rpNewTags (R : Par) (i : Id) {J : Join} (hl : J.link = fun _ => true) (tr : List Reply) (u : Msg) (f : Nat) :
    (R.newTags J i tr u).map (fun g : Tag => (g.nm, g.j, g.x)) =
      ((R.newTags J0 i tr {}).map fun g : Tag => (g.nm, g.j)).map fun e => (e.1, e.2, tval f e.1 u.ent e.2) := by
  unfold Par.newTags; split
  · rename_i nm snd rcv len el
    have : ∀ j, tval f nm u.ent j = u.ent := fun j => by
      unfold Par.lst Par.lstP at el
      repeat' split at el
      all_goals first | (cases el; done) | (cases el; rfl)
    split <;> simp [hl, J0, Function.comp_def, this]
  · rfl
theorem rpConvLen (R : Par) (hk : R.kind = .keygen) (v : View) (i : Id) (o : Sec) :
    (R.conv v i o).p.length = (zeros 2097 2097).p.length ∧ (R.conv v i o).q.length = (zeros 2097 2097).q.length := by
  unfold Par.conv; rw [if_pos hk]; simp only [addPad, tab, zeros, List.length_map, List.length_zipIdx, List.length_range,
    List.length_replicate, and_self]
theorem rpStop (R : Par) (i : Id) : 4 ≤ R.stop i ∧ R.stop i ≤ 22 := tw_stop_le R i
theorem rpEnt3 (R : Par) (v : View) (k : Vec) (i : Id) (a : Reply) : (R.send v k i [a]).ent = .nil := by
  unfold Par.send; split
  · unfold Par.sendR; simp only [List.length_singleton]
    repeat' split
    all_goals first | rfl | omega
  rename_i nk
  split
  · unfold Par.sendP; simp only [List.length_singleton]
    rw [if_neg (by omega), if_pos (by omega)]
  · rename_i np
    have : 9 ≤ R.k := by
      have b : R.stop i = R.k + 7 := by unfold Par.stop; rw [if_neg nk, if_neg fun q => np q.1]
      cases e : R.kind
      · have := tw_stop_keygen e i; omega
      · have := k_batchL e; omega
      · exact absurd e nk
    unfold Par.sendKB; simp only [List.length_singleton]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem rpPass {s₁ : RWorld K} {xr sum rc th wd ok sd ω o cs fst t'} {v ph : Vec} (A : Parts K) (H : RInv c s x σ z) (hP : s.procs[h]? = some P)
    (R : AtRest c s x σ P u ρ) (C : Counts c s s₁ P.hd ρ.rid) (r2 : P.round ≠ 2) (tk : Took c x P ρ.rid xr sum rc th wd ok sd ω)
    (st : stepOf c P ω (inner P xr rc wd ok) = (.pass o cs fst, t')) (nk : P.hd.kind ≠ .reshare)
    (hv : if P.hd.kind = .keygen then ρ.rid ∈ s₁.kgs ∧ v = fst else ρ.rid ∈ s₁.bats ∧ v = form c.E o P.share.sec (.load (rhoAt P.hd.kh) P.hd.K))
    (ln : v.p.length = ph.p.length ∧ v.q.length = ph.q.length) (m m' : Msg) (tl : List (Tn × Id))
    (e : if P.hd.kind = .keygen then m = { sum := v } ∧ m' = { sum := ph } ∧ tl = [] else
      m = { ent := v } ∧ m' = { ent := ph } ∧ tl = toG c.U P .load) (P' : RProc K)
    (hP' : P' = { P with th := th, t := t', cs := some cs, out := o, sent := v }) :
    Tri c (Lost c.U) ((mkTags P'.pk P'.i P'.th (tl.map fun e => (e.1, e.2, tval (P'.at c.U).f e.1 m.ent e.2))).bind fun tg =>
        emit c.U s₁ h P' ρ.rid (m, tg))
      (sEmit c.cd c.U c.cap c.nk c.cm { σ with w := erase s₁ } h
        { P := eraseP P', rid := ρ.rid, x := some (inner P xr rc wd ok), seed := sd, tl := tl } m') x z (Rel c) := by
  have ms : m.seeds = [] := by split at e <;> rw [e.1]
  have e1 : ({ m with seeds := [] } : Msg) = m := by rw [← ms]
  have e2 : hsOf c P' m = [] := by unfold hsOf audited; rw [if_pos ms]
  have := rpEmit (P' := P') (u := m) (ph := m') (ρ := { P := eraseP P', rid := ρ.rid, x := some (inner P xr rc wd ok), seed := sd, tl := tl })
    A.emit H hP R C (by rw [hP']; exact rpSame P) (by rw [hP']; exact ⟨rfl, rfl⟩) rfl (.inr (Option.some_ne_none _)) 1
    ⟨fun r => (r2 (by rw [hP'] at r; exact r)).elim, fun q => absurd q (by decide)⟩ (fun y' g => ?_) fun t q => ?_
  · rw [e1, e2] at this; exact this
  · have co := Core.pass (sk := 0) ((R.grow g).core.grow C.ext (.refl _)) (tk.grow R.core.pk_lt R.core.static.sv_lt R.core.seeds_lt g)
      (by rw [st]) nk hv _ rfl
    rw [st] at co
    subst hP'
    by_cases k : P.hd.kind = .keygen
    · rw [if_pos k] at e; rw [if_pos k, if_pos k] at co; rw [e.1, e.2.2]; exact co
    · rw [if_neg k] at e; rw [if_neg k, if_neg k] at co; rw [e.1, e.2.2]; exact co
  · rw [e1]; unfold holder; dsimp only at q ⊢
    split at e <;> rw [e.1, e.2.1]
    · exact shape_sum ln.1 ln.2 q
    · exact shape_ent ln.1 ln.2 q

end E2E.TR
