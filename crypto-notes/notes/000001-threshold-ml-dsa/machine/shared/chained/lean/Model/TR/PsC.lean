import Model.TR.PsB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z v : RW K} {P Pe Q : RProc K} {κ : Kap} {k : Key}
  {nm th th' : Y} {m : Inner} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}

noncomputable def pregSh (σ : Sh K) (n : KN K) (ρ : PRec K) : Sh K :=
  if (look σ.precs n).isSome then σ else { σ with precs := (n, ρ) :: σ.precs }
theorem pregSh_eq (σ : Sh K) (n ρ) : pregSh σ n ρ = { σ with precs := (pregSh σ n ρ).precs } := by unfold pregSh; split <;> rfl
theorem pregSh_look (σ : Sh K) (n ρ n') :
    look (pregSh σ n ρ).precs n' = if n = n' ∧ look σ.precs n = none then some ρ else look σ.precs n' := by
  unfold pregSh; split <;> rename_i h
  · rw [if_neg fun q => by rw [q.2] at h; cases h]
  · have : look σ.precs n = none := by simpa using h
    simp only [em_look_cons, this, and_true]
theorem ps_zip {α β γ : Type} {f : α → β} {l : List α} {r : List γ} {e : β × γ} : e ∈ (l.map f).zip r ↔ ∃ u ∈ l.zip r, e = (f u.1, u.2) := by
  rw [List.zip_map_left, List.mem_map]
  exact ⟨fun ⟨u, a, b⟩ => ⟨u, a, b.symm⟩, fun ⟨u, a, b⟩ => ⟨u, a, b.symm⟩⟩

theorem ps_vkey (H : RInv c s x σ z) (h : PSent c s x σ P κ k nm th th' m) (e : Pe.pk = P.pk ∧ Pe.i = P.i ∧ Pe.hd = P.hd)
    (sent : ∀ j ∈ pG c.U P, (valAt x.1 (x.1.name (P.pk j)) (.vtag P.i j th none)).isSome) :
    Tri c No (getH (.vkey th P.i none ((pG c.U P).map fun j => (j, P.pk j))))
      (loc c.cd c.nk c.cm σ (getH (.vkey th P.i none ((pG c.U P).map fun j => (j, P.pk j))))) x z fun u y u' v => u' = u ∧
        RInv c s y (pregSh σ (y.1.name u) ⟨Pe, κ, k, nm, th'⟩) v ∧ PSent c s y (pregSh σ (y.1.name u) ⟨Pe, κ, k, nm, th'⟩) P κ k nm th th' m ∧
        SealedAt y P th none (pG c.U P) u ∧ Grow x y := by
  refine (Tri.vkey H.inv.same H.inv.sound _ _ _ _ fun ids u q _ => ?_).mono (fun u y u' v ⟨e0, st, o⟩ => ?_) fun _ _ d => d
  · obtain ⟨_, _, Q, sk, -, a, -, sl, nn, ei⟩ := ps_named H.inv q
    have tw := ((h.same H.inv a).2.2.2.2.2 ei.symm).1
    rw [pG_eq tw.eqs.1 tw.eqs.2.1] at sl
    obtain ⟨r, r1, r2, r3⟩ := sl.name
    have := r3.symm.trans nn
    injection this with _ _ _ a b
    refine ⟨r, by simpa using r1, fun e he => ?_, a.symm, b.symm⟩
    rw [List.map_map] at he
    obtain ⟨w, hw, rfl⟩ := ps_zip.1 he
    have := r2 w hw
    rw [← tw.pk _ (pG_others (List.of_mem_zip hw).1), ei] at this; exact this
  have g := st.grow
  obtain ⟨r, r1, r2, r3⟩ := o.name
  have sl : SealedAt y P th none (pG c.U P) u := by
    refine ⟨by rw [o.names, o.idx]; simp, ⟨r, by simpa using r1, fun e he => ?_, r3⟩, fun j hj => ?_⟩
    · rw [g.name (h.lt _ (List.of_mem_zip he).1)]
      exact r2 ((e.1, x.1.name (P.pk e.1)), e.2) (by rw [List.map_map]; exact ps_zip.2 ⟨e, he, rfl⟩)
    · rw [g.name (h.lt j hj)]; exact twSome (fun _ => g.val) (sent j hj)
  have nw : ∀ {n}, n ∈ y.1.names → n ∈ x.1.names ∨ n = y.1.name u := fun h => by
    rw [o.names] at h; exact (List.mem_append.1 h).imp_right List.mem_singleton.1
  have lk := pregSh_look σ (y.1.name u) ⟨Pe, κ, k, nm, th'⟩
  rw [pregSh_eq]
  generalize (pregSh σ (y.1.name u) ⟨Pe, κ, k, nm, th'⟩).precs = pr at lk
  have h' : PSent c s y { σ with precs := pr } P κ k nm th th' m := (ps_grow H h st).sh rfl
  refine ⟨e0, ps_left H st (fun a b q => by rw [lk, if_neg fun w => by rw [w.1, q] at w; cases w.2]; exact q)
    (fun _ _ _ _ _ q => (nw q).resolve_right fun q => by rw [r3] at q; cases q) (fun n f op _ => ?_) (o.pend.1 ▸ H.inv.pend.1) o.link
    (fun e he => .inl (o.pend.1 ▸ he)) (fun n ρ q => ?_) (fun t i ids l q => (nw q).imp_right fun q => ?_) (.of_eq o.priv _), h', sl, g⟩
  · rcases o.opened with q | ⟨_, _, w, q⟩ <;> rw [q] at op
    · exact op
    · rw [em_look_cons] at op; split at op
      · rename_i q; rw [← q, r3] at f; cases f
      · exact op
  · have q' := q
    rw [lk] at q; split at q
    · rename_i w; cases q
      exact .inr ⟨m, P, th, u, h', e, sl, w.1, q'⟩
    · exact .inl q
  · rw [q, lk]; split
    · rfl
    · rename_i w; exact Option.isSome_iff_ne_none.2 fun a => w ⟨rfl, a⟩

theorem ps_seal (H : RInv c s x σ z) (h : PSent c s x σ P κ k nm th th' m) {u : Nat} (sl : SealedAt x P th none (pG c.U P) u) {m' ph : Inner}
    (sh : m.shape = ph.shape)
    (hm : m' = if x.1.bytes (x.1.name u) = none then ((z.x.1.pend.find? (·.sk = x.1.name u)).map (·.m)).getD ph else m) :
    Tri c No (getBytes (.seal u th P.i none m [])) (loc c.cd c.nk c.cm σ (getBytes (.seal u th P.i none m' []))) x z fun a y a' v =>
      a' = a ∧ RInv c s y σ v ∧ PSent c s y σ P κ k nm th th' m ∧ Grow x y := by
  obtain ⟨ids, l, nn, mem⟩ := sl.isVk
  refine (Tri.sealP H.inv.same H.inv.sound u th P.i m m' ph ⟨ids, l, nn⟩ H.inv.pend.1 (nn ▸ ps_pend H.inv h) sh hm).mono
    (fun a y a' v ⟨e, st, o⟩ => ?_) fun _ _ d => d
  have M := ps_mono (s := s) (σ := σ) (pr := σ.precs) st fun _ _ h => h
  obtain ⟨ρ, m₂, Q, sk, fr, b, d, sq, nq, ei⟩ := ps_named H.inv (nn ▸ mem)
  have em := ((h.same H.inv b).2.2.2.2.2 ei.symm).2
  subst em
  have rg : PReg c s x σ (x.1.name u) ρ m := ⟨Q, th, sk, b, d, sq, nq.trans nn.symm, nn ▸ fr⟩
  refine ⟨e, ps_left (pr := σ.precs) H st (fun _ _ h => h) (fun _ _ _ _ _ h => o.names ▸ h)
    (fun n _ op _ => (o.opened n op).resolve_right fun ⟨_, _, q, _⟩ => nomatch q) ?_ o.link (fun d hd => ?_)
    (fun _ _ h => .inl h) (fun _ _ _ _ h => .inl (o.names ▸ h)) (.of_eq o.priv _), ps_grow H h st, st.grow⟩
  · rcases o.new with q | no
    · rw [q]; exact H.inv.pend.1
    · rcases o.pend with ⟨q, _⟩ | ⟨_, _, _, _, q⟩ <;> rw [q]
      · exact H.inv.pend.1
      · rw [List.filter_cons_of_pos (by rw [nn]; rfl), List.map_cons]
        refine List.nodup_cons.2 ⟨fun q => ?_, H.inv.pend.1⟩
        obtain ⟨d, hd, q⟩ := List.mem_map.1 q; exact no d (List.mem_filter.1 hd).1 q
  · rcases o.pend with ⟨q, _⟩ | ⟨_, _, _, _, q⟩ <;> rw [q] at hd
    · exact .inl hd
    · refine (List.mem_cons.1 hd).symm.imp_right fun q => ?_
      subst q
      exact ⟨by show isPh (x.1.name u) = true; rw [nn]; rfl, rfl, ρ, M.preg H.inv.toInv0.ground rg⟩

theorem ps_assoc {Q A α β γ : Type} (T : Prog Q A α) (k : α → Prog Q A β) (l : β → Prog Q A γ) :
    (T.bind k).bind l = T.bind fun a => (k a).bind l := by
  induction T with
  | ret a => rfl
  | ask q f ih => simp only [Prog.bind, ih]
  | coin d f ih => simp only [Prog.bind, ih]
theorem ps_tail (H : RInv c s x σ z) (h : PSent c s x σ P κ k nm th th' m) (e : Pe.pk = P.pk ∧ Pe.i = P.i ∧ Pe.hd = P.hd)
    {f : List (Id × Bytes) × Nat × Bytes → γ} {g : List (Id × Bytes) → Nat → Sh K → Bytes → δ} (hD : Doom c.U s → ∀ r y, F (f r) y)
    (hk : ∀ vt u a y σ' v, RInv c s y σ' v → PSent c s y σ' P κ k nm th th' m → SealedAt y P th none (pG c.U P) u → Grow x y →
      S (f (vt, u, a)) y (g vt u σ' a) v) :
    Tri c F ((wrap P th none (pG c.U P) m []).map f)
      ((sVtags c.cd c.U c.cap c.nk c.cm Pe th none (pG c.U P) σ).bind fun r =>
        (loc c.cd c.nk c.cm r.2 (getH (.vkey th P.i none ((pG c.U P).map fun j => (j, P.pk j))))).bind fun u => .get fun b =>
        M.bind (if b.bytes (b.name u) = none then .ret (((b.pend.find? (·.sk = b.name u)).map (·.m)).getD
            (holder { ent := zeros 10 0 } (toG c.U P .wListed)), pregSh r.2 (b.name u) ⟨Pe, κ, k, nm, th'⟩)
          else padvance c.U c.cap (pregSh r.2 (b.name u) ⟨Pe, κ, k, nm, th'⟩) (b.name u) ⟨Pe, κ, k, nm, th'⟩) fun w =>
        (loc c.cd c.nk c.cm w.2 (getBytes (.seal u th P.i none w.1 []))).bind fun a => .ret (g r.1 u w.2 a)) x z S := by
  have sh : m.shape = (holder { ent := zeros 10 0 } (toG c.U P .wListed)).shape := by
    have e2 : (({ ent := m.1.ent }, m.2) : Inner) = m := by rw [h.ent]; exact Prod.ext h.ent.symm rfl
    rw [← e2]
    exact shape_ent (by rw [h.ent]; simp [form, tab, zeros]) (by rw [h.ent]; simp [form, zeros]) h.tags.holder
  unfold wrap Prog.map
  rw [ps_assoc]
  refine Tri.bind ((ps_loop e.1 e.2.1 _ x σ z (fun _ h => h) H h).mono (fun _ _ _ _ h => h) fun _ _ d => ?_)
    fun vt y r v ⟨q1, H₂, h₂, g₂, sent⟩ => ?_
  · exact (Post.triv _).bind fun _ _ _ => Post.ret (hD d _ _)
  rw [ps_assoc, q1]
  refine Tri.bind ((ps_vkey H₂ h₂ e sent).mono (fun _ _ _ _ h => h) fun _ _ d => d.elim) fun u y₃ u' v₃ ⟨q2, H₃, h₃, sl, g₃⟩ => ?_
  subst q2
  refine Tri.get ?_
  rw [H₃.inv.same.name, H₃.inv.same.bytes]
  generalize pregSh r.2 (y₃.1.name u') ⟨Pe, κ, k, nm, th'⟩ = σ₃ at H₃ h₃ ⊢
  have last : ∀ σ₄ z₄ m', RInv c s y₃ σ₄ z₄ → PSent c s y₃ σ₄ P κ k nm th th' m →
      m' = (if y₃.1.bytes (y₃.1.name u') = none then ((z₄.x.1.pend.find? (·.sk = y₃.1.name u')).map (·.m)).getD
        (holder { ent := zeros 10 0 } (toG c.U P .wListed)) else m) →
      Tri c F (((getBytes (.seal u' th P.i none m [])).bind fun a => .ret (vt, u', a)).bind fun r => .ret (f r))
        ((loc c.cd c.nk c.cm σ₄ (getBytes (.seal u' th P.i none m' []))).bind fun a => .ret (g vt u' σ₄ a)) y₃ z₄ S :=
    fun σ₄ z₄ m' H₄ h₄ hm => by
      rw [ps_assoc]
      refine Tri.bind ((ps_seal H₄ h₄ sl sh hm).mono (fun _ _ _ _ h => h) fun _ _ d => d.elim) fun a y₅ a' v₅ ⟨q, H₅, h₅, g₅⟩ => Tri.ret ?_
      subst q
      exact hk _ _ _ _ _ _ H₅ h₅ (sl.grow h₄.lt g₅) ((g₂.trans g₃).trans g₅)
  by_cases q : y₃.1.bytes (y₃.1.name u') = none
  · rw [if_pos q]; exact last σ₃ v₃ _ H₃ h₃ (if_pos q).symm
  · rw [if_neg q]
    obtain ⟨ids, l, nn, -⟩ := sl.isVk
    have op : (look y₃.1.opened (y₃.1.name u')).isSome := by rw [← sl.bytes]; exact Option.isSome_iff_ne_none.2 q
    have al := h₃.begun H₃.inv fun j hj => (sl.allTags H₃.inv.sound op j hj).imp_right .inl
    have := padv_tri (F := F) (S := S) (ρ := ⟨Pe, κ, k, nm, th'⟩) (ids := ids) (l := l)
      (k' := fun w => (loc c.cd c.nk c.cm w.2 (getBytes (.seal u' th P.i none w.1 []))).bind fun a => .ret (g vt u' w.2 a))
      H₃ h₃ e al (fun d => (Post.triv _).bind fun _ _ _ => Post.ret (hD d _ _))
      fun σ₄ z₄ H₄ e₄ _ => last σ₄ z₄ m H₄ (h₃.sh e₄) (if_neg q).symm
    rw [← nn] at this; exact this

end E2E.TR
