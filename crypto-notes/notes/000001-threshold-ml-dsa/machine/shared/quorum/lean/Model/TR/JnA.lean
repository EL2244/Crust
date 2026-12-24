import Model.TR.JnDefs
import Model.TR.Rules
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {x : SB K} {σ : Sh K} {z : RW K} {P Pe : RProc K} {rid : Y} {ω : Om} {p : Pin} {t : RunSt}

theorem jn_name (h : Same x z) : z.x.1.name = x.1.name := by rw [h.rest]; rfl
theorem jn_gkey (h : Same x z) : gkey z.x.1 = gkey x.1 := by rw [h.rest]; rfl
theorem jn_gkey_snd (b : ISt K) (n : KN K) (q : KCall K) : gkey b n q = ((gkey b n q).1, q) := by cases n <;> rfl
theorem jn_hid (rid : Y) (m : Bool) (l : Lab) (a b : Id) :
    hid (fcall (K := K) rid m l a b) = true ∧ (fcall (K := K) rid m l a b).isEcho = false := by unfold fcall; split <;> exact ⟨rfl, rfl⟩
theorem jn_gam (h : Same x z) {n : KN K} {q : KCall K} (hq : hid q = true ∧ q.isEcho = false) : look z.Γ (gkey x.1 n q) = ans x.1 n q := by
  rw [jn_gkey_snd]; exact h.gam _ _ hq.1 (.inl hq.2)
theorem jn_seq {α β : Type} {T : M K α} {k : α → M K β} {R : α → RW K → Prop} {S : β → RW K → Prop}
    (h : Tri c No (.ret ()) T x z fun _ y a v => y = x ∧ R a v) (H : ∀ a v, R a v → Tri c No (.ret ()) (k a) x v fun _ y b v' => y = x ∧ S b v') :
    Tri c No (.ret ()) (T.bind k) x z fun _ y b v => y = x ∧ S b v := Tri.bindR h H
def JnMore (A : GK K → Prop) (z v : RW K) : Prop :=
  v = { z with known := v.known } ∧ (∀ k ∈ z.known, k ∈ v.known) ∧ ∀ k ∈ v.known, k ∈ z.known ∨ A k
theorem JnMore.trans {A : GK K → Prop} {v w : RW K} (a : JnMore A z v) (b : JnMore A v w) : JnMore A z w :=
  ⟨by rw [b.1, a.1], fun k h => b.2.1 k (a.2.1 k h), fun k h => (b.2.2 k h).elim (a.2.2 k) .inr⟩
theorem jn_looks {α : Type} (f : α → GK K) (A : GK K → Prop) : ∀ (l : List α) (z : RW K),
    (∀ a ∈ l, (look z.Γ (f a)).isSome ∧ (readable (f a) = true ∨ f a ∉ z.used ∨ f a ∈ z.known) ∧ (readable (f a) = false → A (f a))) →
    Tri c No (.ret ()) (eachM (fun a => look' (f a)) l) x z fun _ y zs v => y = x ∧ JnMore A z v ∧ zs.length = l.length ∧
      ∀ e ∈ l.zip zs, look z.Γ (f e.1) = some e.2
  | [], z, _ => Tri.ret ⟨rfl, ⟨rfl, fun _ h => h, fun _ h => .inl h⟩, rfl, fun _ h => by cases h⟩
  | a :: l, z, h => by
    obtain ⟨h1, h2, h3⟩ := h a List.mem_cons_self
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1
    refine jn_seq (R := fun b z' => b = v ∧ JnMore A z z') ((Tri.lookR (h2.imp_right fun q u => q.resolve_left fun n => n u) hv).mono
      (fun _ _ _ z' ⟨e0, e1, e2⟩ => ⟨e0, e1, ?_⟩) fun _ _ d => d) fun b z' ⟨e1, m1⟩ => ?_
    · rw [e2]; split
      · exact ⟨rfl, fun _ h => h, fun _ h => .inl h⟩
      · rename_i r
        exact ⟨rfl, fun _ h => List.mem_cons_of_mem _ h, fun k q => (List.mem_cons.1 q).elim
          (fun e => .inr (e ▸ h3 (by simpa using r))) .inl⟩
    subst b
    have g : z'.Γ = z.Γ := by rw [m1.1]
    have u : z'.used = z.used := by rw [m1.1]
    refine jn_seq (jn_looks f A l z' fun b hb => ?_) fun zs z'' ⟨m2, e2, e3⟩ => Tri.ret ⟨rfl, m1.trans m2, by simp [e2], fun e he => ?_⟩
    · obtain ⟨b1, b2, b3⟩ := h b (List.mem_cons_of_mem _ hb)
      exact ⟨g ▸ b1, b2.imp_right fun q => q.imp (u ▸ ·) (m1.2.1 _), b3⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact hv
      · exact g ▸ e3 e he
def JnBad (c : Cx) (x : SB K) (P : RProc K) (rid : Y) (k : GK K) : Prop :=
  ∃ e ∈ badCalls c.U P, ∃ m, k = gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2) ∧ readable k = false
theorem jn_read (hs : Same x z) {v : RW K} (hv : v.Γ = z.Γ ∧ v.used = z.used ∧ v.known = z.known)
    (rd : ∀ e ∈ badCalls c.U P, ∀ m, (ans x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2)).isSome ∧
      (readable (gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2)) = true ∨
        gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2) ∉ z.used ∨
        gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2) ∈ z.known)) :
    Tri c No (.ret ()) (readS z.x.1 rid (badCalls c.U P)) x v fun _ y kn v' => y = x ∧ JnMore (JnBad c x P rid) v v' ∧
      Fetched x.1 rid (badCalls c.U P) kn := by
  unfold readS; rw [jn_name hs, jn_gkey hs]
  refine jn_seq (jn_looks _ (JnBad c x P rid) _ v fun a ha => ?_) fun bp v₁ ⟨m1, l1, a1⟩ => ?_
  · exact ⟨by rw [hv.1, jn_gam hs (jn_hid ..)]; exact (rd a ha false).1, by rw [hv.2.1, hv.2.2]; exact (rd a ha false).2,
      fun r => ⟨a, ha, false, rfl, r⟩⟩
  have g : v₁.Γ = z.Γ := by rw [m1.1]; exact hv.1
  have u : v₁.used = z.used := by rw [m1.1]; exact hv.2.1
  refine jn_seq (jn_looks _ (JnBad c x P rid) _ v₁ fun a ha => ?_) fun bq v₂ ⟨m2, l2, a2⟩ =>
    Tri.ret ⟨rfl, m1.trans m2, bp, bq, rfl, l1, l2, fun e he => ?_, fun e he => ?_⟩
  · exact ⟨by rw [g, jn_gam hs (jn_hid ..)]; exact (rd a ha true).1,
      by rw [u]; exact (rd a ha true).2.imp_right fun q => q.imp_right fun w => m1.2.1 _ (hv.2.2 ▸ w), fun r => ⟨a, ha, true, rfl, r⟩⟩
  · rw [← jn_gam hs (jn_hid ..), ← hv.1]; exact a1 e he
  · rw [← jn_gam hs (jn_hid ..), ← g]; exact a2 e he

theorem jn_idl {q : Cmd} {a : Ans} {w' : IW} (h : ∀ ω, Eqv (ist c.U c.cap c.E (.pure ω) z.w q) (.pure (a, w'))) :
    Tri c No (.ret ()) (idl q) x z fun _ y b v => y = x ∧ b = a ∧ v = { z with w := w' } :=
  (Tri.idl (R := fun b u => b = a ∧ u = w') fun ω => ⟨a, w', ⟨rfl, rfl⟩, h ω⟩).mono
    (fun _ _ _ v ⟨e, e', q, q'⟩ => ⟨e, q, by rw [e', q']⟩) fun _ _ q => q
noncomputable def jnP (c : Cx) (σ : Sh K) (rid : Y) (P : RProc K) : Proc :=
  { p := partyI c σ rid P, hd := (σ.rid c.cap P.hd P.name rid).hd, name := termOf σ.names P.name, i := P.i, key := P.hd.kh }
noncomputable def jnZ (c : Cx) (σ : Sh K) (z : RW K) (rid : Y) (P : RProc K) : RW K :=
  { z with w := ({ z.w.1 with procs := z.w.1.procs ++ [jnP c σ rid P] }, z.w.2) }
theorem jn_task (J : JPre c x σ z P rid ω p t) {β : Type} {k : Ans → M K β} {S : β → RW K → Prop}
    (H : Tri c No (.ret ()) (k (.nonce z.w.1.procs.length)) x (jnZ c σ z rid P) fun _ y b v => y = x ∧ S b v) :
    Tri c No (.ret ()) (M.bind (if P.hd.kind = .batch then .ret (.out .quiet) else
      idl (.okRun (partyI c σ rid P) ⟨termOf σ.names P.name, (σ.rid c.cap P.hd P.name rid).hd.desc, if P.hd.kind = .keygen then
        (σ.rid c.cap P.hd P.name rid).hd.desc else (σ.rid c.cap P.hd P.name rid).hd.newDesc, P.hd.kh⟩)) fun _ =>
      (idl (.task (partyI c σ rid P) (σ.rid c.cap P.hd P.name rid).hd (termOf σ.names P.name))).bind k) x z
      fun _ y b v => y = x ∧ S b v := by
  have ok : ¬ ¬ ((partyI c σ rid P).2.val < ((wide c.U c.cap).com (partyI c σ rid P).1).N ∧
      ((wide c.U c.cap).com (partyI c σ rid P).1).cor (partyI c σ rid P).2 = false ∧
      Admit (wide c.U c.cap) z.w.1 (partyI c σ rid P) (σ.rid c.cap P.hd P.name rid).hd (termOf σ.names P.name)) :=
    not_not_intro ⟨J.slot.1, J.slot.2, J.admit⟩
  have o0 := J.quiet
  have kd : (σ.rid c.cap P.hd P.name rid).hd.kind = P.hd.kind := rfl
  have pos : P.i = if (σ.rid c.cap P.hd P.name rid).hd.kind = .reshare ∧ (partyI c σ rid P).1 = (σ.rid c.cap P.hd P.name rid).hd.newDesc
    then newId (partyI c σ rid P).2 else oldId (partyI c σ rid P).2 := J.pos
  by_cases kb : P.hd.kind = .batch
  · rw [if_pos kb]
    refine jn_seq (R := fun _ v => z = v) (Tri.ret ⟨rfl, rfl⟩) ?_
    rintro _ _ rfl
    refine jn_seq (jn_idl (a := .nonce z.w.1.procs.length) (w' := (jnZ c σ z rid P).w) fun ω => av_ist fun f => ?_) ?_
    · simp only [ctrl]
      rw [if_neg (by exact ok), if_pos (kd.trans kb), ← pos]
      simp only [Prog.run, E_pure]; rfl
    · rintro _ _ ⟨rfl, rfl⟩; exact H
  · rw [if_neg kb]
    refine jn_seq (jn_idl (a := .out .quiet) (w' := ({ z.w.1 with okRun := [(partyI c σ rid P, ⟨termOf σ.names P.name,
      (σ.rid c.cap P.hd P.name rid).hd.desc, if P.hd.kind = .keygen then (σ.rid c.cap P.hd P.name rid).hd.desc else
        (σ.rid c.cap P.hd P.name rid).hd.newDesc, P.hd.kh⟩)] }, z.w.2)) fun ω => av_ist fun f => ?_) ?_
    · simp only [ctrl, quiet, Prog.run, E_pure, o0]
    rintro _ _ ⟨rfl, rfl⟩
    refine jn_seq (jn_idl (a := .nonce z.w.1.procs.length) (w' := (jnZ c σ z rid P).w) fun ω => av_ist fun f => ?_) ?_
    · have gr : Grants (partyI c σ rid P) (σ.rid c.cap P.hd P.name rid).hd (termOf σ.names P.name) ⟨termOf σ.names P.name,
          (σ.rid c.cap P.hd P.name rid).hd.desc, if P.hd.kind = .keygen then (σ.rid c.cap P.hd P.name rid).hd.desc else
            (σ.rid c.cap P.hd P.name rid).hd.newDesc, P.hd.kh⟩ := by
        unfold Grants; rw [kd]; split
        · rename_i k; exact ⟨by rw [J.kh.1 k]; rfl, rfl⟩
        · rename_i k; exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, J.kh.2 k⟩⟩
      simp only [ctrl]
      rw [if_neg (by exact ok), if_neg (fun q => kb (kd.symm.trans q)), ← pos, List.find?_cons_of_pos (by simpa using gr)]
      simp only [Prog.run, E_pure, List.erase_cons_head, ← o0]; rfl
    · rintro _ _ ⟨rfl, rfl⟩; exact H

theorem jn_first (J : JPre c x σ z P rid ω p t) (kn : Strm) (c' : Om) :
    Eqv (ist c.U c.cap c.E (.pure c') (jnZ c σ z rid P).w (.first z.w.1.procs.length (fun _ => σ.num rid) (fun _ => true) kn))
      (.pure (.out (.msg ((c.U.par P.hd).send (view (c.U.par P.hd).C (p.merge ω c') P.i ⟨fun _ => true, kn, P.share⟩) P.share P.i [])),
        ({ z.w.1 with procs := z.w.1.procs ++ [newP c σ rid P] }, { z.w.2.1 with key := upd2 z.w.2.1.key (σ.num rid) P.i P.share },
          z.w.2.2.1, z.w.2.2.2.set (σ.num rid) (some (c.U.par P.hd, p.merge ω c', p.need (c.U.par P.hd) t (.join P.i ⟨fun _ => true, kn, P.share⟩),
            { t with join := upd t.join P.i (some ⟨fun _ => true, kn, P.share⟩), tr := upd t.tr P.i [] }))))) := by
  refine av_ist fun f => ?_
  have g : (z.w.1.procs ++ [jnP c σ rid P])[z.w.1.procs.length]? = some (jnP c σ rid P) := by simp
  have nt : ¬ Taken (jnZ c σ z rid P).w.1 (σ.rid c.cap P.hd P.name rid) P.i := fun ⟨Q, a, b, n, ns, d, e⟩ => by
    rcases List.mem_append.1 a with a | a
    · exact J.free ⟨Q, a, b, n, ns, d, e⟩
    · rw [List.mem_singleton.1 a] at d; cases d
  have lk : (fun j : Id => if (P.hd.kind ≠ .keygen ∧ P.i.val < 128) ∧ j.val < 128 then
      (match z.w.1.disk (partyI c σ rid P) with | some d => d.link j | none => false) else true) = fun _ => true := by
    funext j; split
    · rename_i o; have := J.src; rw [if_pos (show Old P from o.1)] at this
      obtain ⟨d', a, b, _⟩ := this; rw [a]; dsimp only; rw [b]
    · rfl
  have sr : ∀ src : Option Party, src = (if Old P ∧ P.i ∈ (c.U.par P.hd).S then some (partyI c σ rid P) else none) →
      vault c.E z.w.2.1 (.join (σ.num rid) P.i (fun _ => true) kn src) = callRun
        { z.w.2.1 with key := upd2 z.w.2.1.key (σ.num rid) P.i P.share } (σ.num rid) P.i (.act (.join P.i ⟨fun _ => true, kn, P.share⟩)) := by
    intro src h
    have := J.src
    by_cases o : Old P
    · rw [if_pos o] at this
      have e := this.choose_spec.2.2
      by_cases m : P.i ∈ (c.U.par P.hd).S
      · rw [if_pos ⟨o, m⟩] at h; rw [if_pos m] at e; subst h; rw [e]; rfl
      · rw [if_neg fun a => m a.2] at h; rw [if_neg m] at e; subst h; rw [e]; rfl
    · rw [if_neg o] at this; rw [if_neg fun a => o a.1] at h; subst h; rw [this]; rfl
  simp only [ctrl, jnZ, g]
  rw [if_neg (by simp [jnP])]
  unfold firstReply; dsimp only
  rw [if_neg (by exact nt), show List.idxOf? (⟨(jnP c σ rid P).hd, (jnP c σ rid P).name, fun _ => σ.num rid⟩ : Rid) z.w.1.runs =
    some (σ.num rid) from J.idx]
  dsimp only [jnP]
  erw [lk]
  rw [av_act c.E c.cap _ _ _ c' J.eng.1 P.i (.join P.i ⟨fun _ => true, kn, P.share⟩) _ _
    { z.w.2.1 with key := upd2 z.w.2.1.key (σ.num rid) P.i P.share } (sr _ (by
      by_cases o : Old P ∧ P.i ∈ (c.U.par P.hd).S
      · rw [if_pos o]; exact if_pos o
      · rw [if_neg o]; exact if_neg o)),
    av_step_join J.place.1 J.place.2 _ J.eng.2]
  simp only [avStrip, avKeep, Prog.run, E_pure, World.put, newP]
  congr 4
  simp
theorem jn_join (J : JPre c x σ z P rid ω p t) (e : Pe.hd = P.hd ∧ Pe.name = P.name ∧ Pe.i = P.i ∧ Pe.pk = P.pk ∧ Pe.rk = P.rk) :
    Tri c No (.ret ()) (join c.U c.cap σ Pe rid) x z fun _ y σ' v => y = x ∧ JoinEff c x σ z P rid ω p t σ' v := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  unfold join fetchK
  rw [e1, e2, e3, e4, e5, J.new, if_neg (by simp)]
  refine Tri.get (jn_task J ?_)
  refine jn_seq (jn_read (v := jnZ c σ z rid P) J.same ⟨rfl, rfl, rfl⟩ J.read) fun kn v ⟨m, fe⟩ => ?_
  have hw : v.w = (jnZ c σ z rid P).w := by rw [m.1]
  refine jn_seq (Tri.idl (R := fun _ w' => ∃ c' : Om, w' = ({ z.w.1 with procs := z.w.1.procs ++ [newP c σ rid P] },
      { z.w.2.1 with key := upd2 z.w.2.1.key (σ.num rid) P.i P.share }, z.w.2.2.1, z.w.2.2.2.set (σ.num rid) (some (c.U.par P.hd,
        p.merge ω c', p.need (c.U.par P.hd) t (.join P.i ⟨fun _ => true, kn, P.share⟩),
        { t with join := upd t.join P.i (some ⟨fun _ => true, kn, P.share⟩), tr := upd t.tr P.i [] }))))
    fun c' => ⟨_, _, ⟨c', rfl⟩, hw ▸ jn_first J kn c'⟩) fun _ v' ⟨a, c', b⟩ => Tri.ret ⟨rfl, rfl, ?_, ?_, kn, _, _, fe, b, ?_, rfl, ?_⟩
  · rw [a, m.1]; exact ⟨rfl, rfl, rfl⟩
  · rw [a]; exact ⟨m.2.1, m.2.2⟩
  · refine av_merge_agree (fun y h => by simp [Pin.need, h]) (fun y h => ?_) (fun h => h)
      (fun j q => ⟨rfl, av_upd_ne _ _ q, av_upd_ne _ _ q, rfl⟩) (fun _ h => h) (by simp [av_upd])
    simp only [Pin.need, Bool.or_eq_true, decide_eq_true_eq] at h
    rwa [av_keys_true rfl] at h
  · intro y r; simp only [Pin.need, Bool.or_eq_true, decide_eq_true_eq]; rw [av_keys_true rfl]; exact .inr r

end E2E.TR
