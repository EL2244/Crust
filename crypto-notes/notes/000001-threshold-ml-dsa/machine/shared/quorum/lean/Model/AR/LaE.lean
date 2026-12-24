import Model.AR.LaD
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
set_option linter.unusedVariables false
attribute [local irreducible] valV readLong
variable {K : Kem1} {c : Cx} {x : SB K} {z : RW K} {σ : Sh K} {s : RWorld K} {P Q : RProc K} {ρ ρ' : Rec K} {u : Msg} {y : RReply}
  {sum : Bytes} {rc : List Y} {th : Y}

theorem la_passR {rid wd ok sd ω o cs fst} (hk : P.hd.kind = .reshare) (T : Took c x P rid y sum rc th wd ok sd ω)
    (st : (stepOf c P ω (inner P y rc wd ok)).1 = .pass o cs fst) : ω = P.ω ∧ (P.t.tr P.i).length = 4 ∧ P.i ∉ (c.U.par P.hd).S ∧
      (inner P y rc wd ok).com = bare y.x.com ∧ cs = csOf P ++ [bare y.x.com] ∧ ∃ J, P.t.join P.i = some J ∧
      verdict (c.U.par P.hd) P.i (P.t.tr P.i) ((c.U.par P.hd).send (view (alone (c.U.par P.hd) P.i).C P.ω P.i J) J.key P.i (P.t.tr P.i)).ent
        (inner P y rc wd ok) = .ok y.x.com.ents ∧
      ∀ v : View, (c.U.par P.hd).out v P.i (P.t.tr P.i ++ [inner P y rc wd ok]) = (c.U.par P.hd).out v P.i (P.t.tr P.i) ∧
      o = (c.U.par P.hd).out (view (alone (c.U.par P.hd) P.i).C P.ω P.i J) P.i (P.t.tr P.i) := by
  have eω : ω = P.ω := by
    have := T.drawn; unfold Drawn at this
    rw [if_neg (by rw [hk]; simp)] at this
    have := this.2; split at this
    · rwa [if_neg (by rw [hk]; simp)] at this
    · exact this
  subst eω
  unfold stepOf at st
  obtain ⟨J, hJ, _, _, vd, em⟩ := step_alone_inv _ _ _ (fun q => by rw [st] at q; cases q) fun j q => by rw [st] at q; cases q
  rw [em] at st
  obtain ⟨e1, e2, e3, e4, _⟩ := emit_pass st
  have ni : P.i ∉ (c.U.par P.hd).S := e3.1.resolve_left fun q => q hk
  have l4 : (P.t.tr P.i).length = 4 := by rw [tw_stop_reshare hk, if_neg ni] at e2; simpa using e2
  have ec : (inner P y rc wd ok).com = bare y.x.com := by
    have a := T.word.1; have b := T.word.2
    unfold WordAt at b; rw [if_neg (by rw [hk]; simp), if_neg (by rw [hk]; simp)] at b
    have w : wd = y.x.com.word := by
      have b : Word.outer wd = true := b
      rw [← a]; unfold outer inner innerCom; dsimp only; cases wd <;> first | rfl | cases b
    unfold inner innerCom bare; dsimp only; rw [l4, w, if_neg (by decide), if_pos ⟨hk, rfl⟩]
  have hd : ∀ v : View, (c.U.par P.hd).out v P.i (P.t.tr P.i ++ [inner P y rc wd ok]) = (c.U.par P.hd).out v P.i (P.t.tr P.i) := fun v => by
    have : (P.t.tr P.i ++ [inner P y rc wd ok]).headD .nil = (P.t.tr P.i).headD .nil := by
      cases q : P.t.tr P.i with
      | nil => rw [q] at l4; cases l4
      | cons _ _ => rfl
    unfold Par.out; rw [show (c.U.par P.hd).kind = .reshare from hk]; dsimp only
    congr 1 <;> funext u <;> cases u <;> simp only [Par.shP, Par.shQ, this]
  exact ⟨rfl, l4, ni, ec, by rw [e1, List.map_append, csOf_none T.pre, List.map_singleton, ec], J, hJ, vd, fun v => ⟨hd v, by rw [e4, hd]⟩⟩
theorem la_getD {cs : List Common} {cm : Common} {n : Nat} (h : n < cs.length) : (cs ++ [cm]).getD n .nil = cs.getD n .nil := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem la_pred (co : Core c s x P u ρ) (hx : ρ.x = none) (h3 : 3 ≤ P.round) : ∃ P₀ u₀ ρ₀ y sum rc, Core c s x P₀ u₀ ρ₀ ∧
    Got c x P₀ y sum rc P.th ∧ P₀.p = P.p ∧ P₀.hd = P.hd ∧ P₀.name = P.name ∧ P₀.i = P.i ∧ P₀.pk = P.pk ∧
    P.key = some (keyLast c P₀ (bare y.x.com)) ∧
    stored P.hd.kind P.out ((csOf P).getD (if P.hd.kind = .keygen then 22 else 2) .nil).sum = shareLast c P₀ := by
  cases co with
  | first _ _ _ _ _ _ _ _ _ e => subst e; dsimp only at h3; omega
  | storedK c₀ hk hc l G E _ _ e =>
    subst e
    refine ⟨_, _, _, _, _, _, c₀, G, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · unfold keyLast; rw [if_pos hk, csOf_some hc, E.says.2.2.2.2.2.1]; rfl
    · unfold shareLast; rw [csOf_some hc, csOf_some rfl]; dsimp only [next]; simp only [hk, if_true]; rw [la_getD (by omega)]
  | storedR c₀ T st hk kh _ _ e =>
    subst e
    obtain ⟨_, l4, _, _, ec, J, hJ, _, ho⟩ := la_passR hk T st
    refine ⟨_, _, _, _, _, _, c₀, T.got, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · unfold keyLast; rw [if_neg (by rw [hk]; decide), kh]; rfl
    · unfold shareLast; rw [csOf_some rfl, hJ, ec]; dsimp only [next]; simp only [hk, reduceCtorEq, if_false]
      rw [la_getD (by rw [csOf_none T.pre, List.length_map]; omega), (ho V0).2]
  | _ => cases hx
theorem la_notOld (st : Static c s x P) (kp : (c.U.par P.hd).keeps P.i) (nb : P.hd.kind ≠ .batch) : ¬ Old P := fun o => by
  have k : P.hd.kind = .reshare := by
    cases q : P.hd.kind with
    | keygen => exact absurd q o.1
    | batch => exact absurd q nb
    | reshare => rfl
  have := (List.mem_append.1 st.place).resolve_left (kp.1.resolve_left fun a => a k)
  unfold Setup.par at this; dsimp only at this; rw [if_pos k] at this
  obtain ⟨a, _, e⟩ := List.mem_map.1 this
  have := o.2; rw [← e] at this; simp only [newId] at this; omega
def placeOf (P : RProc K) (j : Fin 128) : Id := if P.hd.kind = .reshare then newId j else oldId j
theorem la_place (st : Static c s x P) (no : ¬ Old P) (nb : P.hd.kind ≠ .batch) : P.i = placeOf P P.p.2 ∧
    (∀ j : Fin 128, (if P.hd.kind = .reshare then P.pk (oldId j + 128) else P.pk (oldId j)) = P.pk (placeOf P j)) ∧
    ∀ j : Fin 128, j.val < (c.U.com P.p.1).N → j ≠ P.p.2 →
      placeOf P j ∈ others c.U P ∧ (c.U.par P.hd).C (placeOf P j) = (c.U.com P.p.1).bad j := by
  have ad := st.admit.2.2.2; have ix := st.idx
  have mem : ∀ (d : Nat) (j : Fin 128), j.val < (c.U.com d).N → j ∈ (c.U.com d).parties := fun d j h =>
    List.mem_filter.2 ⟨List.mem_finRange j, by simpa using h⟩
  unfold placeOf
  cases k : P.hd.kind with
  | batch => exact absurd k nb
  | keygen =>
    rw [k] at ad ix; simp only [reduceCtorEq, false_and, if_false] at ix ⊢
    refine ⟨ix, fun _ => trivial, fun j a b => ⟨av_others.2 ⟨old_places ?_, fun e => b ?_⟩, ?_⟩⟩
    · rw [ad.2.1, ← ad.1]; exact mem _ j a
    · rw [ix] at e; exact Fin.ext (congrArg (fun i : Id => i.val) e)
    · rw [PA.par_C_old, ad.1]
  | reshare =>
    have nw : P.p.1 = P.hd.newDesc := Classical.byContradiction fun q => no ⟨by rw [k]; decide, by
      rw [ix, if_neg fun e => q e.2]; exact P.p.2.isLt⟩
    rw [if_pos ⟨k, nw⟩] at ix; simp only [if_true]
    refine ⟨ix, fun j => congrArg _ (Fin.ext ?_), fun j a b => ⟨av_others.2 ⟨List.mem_append_right _ ?_, fun e => b ?_⟩, ?_⟩⟩
    · have := j.isLt; simp only [oldId, newId, Fin.val_add]; show (j.val + 128) % 256 = _; omega
    · unfold Setup.par; dsimp only; rw [if_pos k, ← nw]; exact List.mem_map_of_mem (mem _ j a)
    · rw [ix] at e; have := congrArg Fin.val e; simp only [newId] at this; exact Fin.ext (by omega)
    · rw [PA.par_C_new, nw]
theorem la_mem_upd {α β : Type} [DecidableEq α] {g : α → List β} {a p : α} {b d : β} :
    d ∈ upd g a (b :: g a) p ↔ (p = a ∧ d = b) ∨ d ∈ g p := by
  unfold upd; split
  · rename_i e; subst e; simp
  · rename_i e; simp [e]

def wroteS (s : RWorld K) (P : RProc K) (d : RDisk) : RWorld K :=
  { s with disk := upd s.disk P.p (d :: s.disk P.p), log := .wrote P.hd P.p d.key :: s.log }
theorem wroteS_ext (d : RDisk) : Ext s (wroteS s P d) :=
  { Ext.refl s with disk := fun _ _ a => la_mem_upd.2 (.inr a), log := fun _ a => List.mem_cons_of_mem _ a }
theorem la_base (I : Inv c none s x σ z) (co : Core c s x P u ρ) (G : Got c x P y sum rc th) (hr : P.round = lastRound (c.U.par P.hd))
    (nb : P.hd.kind ≠ .batch) (kp : (c.U.par P.hd).keeps P.i) {o dv} (hs : stored P.hd.kind o dv = shareLast c P) :
    Base c (wroteS s P (diskOf P th (keyLast c P (bare y.x.com)) o dv)) x := by
  have B := I.toInv0.base; have st := co.static; have six := la_six (c.U.par P.hd)
  have no := la_notOld st kp nb
  obtain ⟨p1, p2, p3⟩ := la_place st no nb
  generalize ed : diskOf P th (keyLast c P (bare y.x.com)) o dv = d
  have dpk : ∀ j, d.pk (oldId j) = P.pk (placeOf P j) := fun j => by rw [← ed, ← p2]; rfl
  have old : ∀ p d', ¬ Corrupted c.U p → d' ∈ s.disk p → d'.name = th → ∃ P₀ u₀ ρ₀, Core c s x P₀ u₀ ρ₀ ∧ P₀.th = P.th ∧ P₀.hd = P.hd ∧ P₀.p = p ∧
      P₀.i = placeOf P p.2 ∧ d'.old = P₀.name ∧ d'.key = keyLast c P₀ (bare y.x.com) ∧ d'.share = shareLast c P₀ ∧
      ∀ j, d'.pk (oldId j) = P₀.pk (placeOf P j) := fun p d' nf a e => by
    obtain ⟨P', ρ₁, _, g1, g2, g3, _, g5, g6, g7, g8, _, g10, g11, _⟩ := (I.disk p d' a).resolve_left fun q => nf q.1
    obtain ⟨P₀, u₀, ρ₀, y₀, _, _, c₀, G₀, f1, f2, f3, f4, f5, f6, f7⟩ := la_pred g1 g2 g3
    rw [g6, e] at G₀
    have inj := Hs.inj I.sound G₀.hth G.hth
    injection inj with i1 i2
    have eb : bare y₀.x.com = bare y.x.com := (congrArg bare i2 :)
    have eh := (c₀.same_th I.sound co i1).2.1
    have n' := ((g1.shape.resolve_left fun q => by omega).resolve_left fun q => q.2.2.1 g2).2.2.2.2.1
    obtain ⟨q1, q2, _⟩ := la_place g1.static n' (by rw [← f2, eh]; exact nb)
    have pl : placeOf P' = placeOf P := by funext j; unfold placeOf; rw [← f2, eh]
    exact ⟨P₀, u₀, ρ₀, c₀, i1, eh, f1.trans g5, by rw [f4, q1, pl, g5], by rw [f3, g7], Option.some.inj (by rw [← g8, f6, eb]),
      by rw [g11, f7], fun j => by rw [g10, f5, ← pl]; exact q2 j⟩
  have dn : d.name = th := by rw [← ed]; rfl
  have one : ∀ d' ∈ s.disk P.p, d'.name = th → d'.key = d.key ∧ d'.share = d.share ∧ d'.old = d.old ∧
      ∀ j : Id, j.val < (c.U.com P.p.1).N → j ≠ oldId P.p.2 → x.1.name (d'.pk j) = x.1.name (d.pk j) := fun d' a e => by
    obtain ⟨P₀, _, _, c₀, f1, f2, _, f4, f5, f6, f7, f8⟩ := old _ d' (la_nf st) a e
    obtain ⟨T, _⟩ := B.twinC co c₀ (p1.trans f4.symm) f1.symm
    refine ⟨by rw [f6, ← ed, T.rest]; rfl, by rw [f7, ← ed, T.rest]; exact hs.symm, by rw [f5, ← ed, T.rest]; rfl, fun j a b => ?_⟩
    have l : j.val < 128 := Nat.lt_of_lt_of_le a (c.U.fit _).2.2.1
    have ej : j = oldId ⟨j.val, l⟩ := rfl
    rw [ej, f8, dpk]; exact (T.pk _ (p3 ⟨j.val, l⟩ a fun q => b (by rw [ej, q])).1).symm
  have pair : ∀ p', ¬ Corrupted c.U p' → ∀ d' ∈ s.disk p', d'.name = th → P.p.1 = p'.1 → P.p.2 ≠ p'.2 →
      x.1.name (d.pk (oldId p'.2)) = x.1.name (d'.pk (oldId P.p.2)) := fun p' nf d' a e e1 e2 => by
    obtain ⟨P₀, _, _, c₀, f1, f2, f3, f4, _, _, _, f8⟩ := old _ d' nf a e
    obtain ⟨sl, ho⟩ := G.opened (by omega)
    have hj := (p3 p'.2 (by rw [e1]; exact B.slot _ nf _ a) (Ne.symm e2)).1
    obtain ⟨V, _, _, oV, v1, v2, v3⟩ := I.toInv0.all_openC co (I.warm.at I.sound _) sl ho (.inl (by omega)) (fun _ q => nomatch q)
      (fun i ids l => (I.msgs _ i ids l).2) (j := placeOf P p'.2)
      (by rw [peers_eq (fun q => by rw [last_rs (R := c.U.par P.hd) q.1] at hr; omega) fun q => nb q.1]; exact hj) (by rw [← f4, ← f2]; exact c₀.static.hon)
    obtain ⟨_, cV⟩ := oV.core
    obtain ⟨T, _⟩ := B.twinC cV c₀ (v1.trans f4.symm) (v2.trans f1.symm)
    rw [dpk, f8, ← p1, ← v3]
    refine T.pk _ (av_others.2 ⟨by rw [(cV.same_th I.sound co v2).2.1]; exact st.place, fun q => ?_⟩)
    exact (av_others.1 hj).2 (v1.symm.trans q.symm)
  refine ⟨I.sound, I.felt, fun p n d₁ a d₂ b e => ?_, fun p n d₁ a j h1 h2 => ?_, fun p p' n n' d₁ a d₂ b e e1 e2 => ?_, fun p n d₁ a => ?_,
    fun p n d₁ a j h1 h2 h3 => ?_, fun p n d₁ a j h1 h2 h3 => ?_⟩
  · rcases la_mem_upd.1 a with ⟨rfl, rfl⟩ | a' <;> rcases la_mem_upd.1 b with ⟨q, rfl⟩ | b'
    · exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
    · obtain ⟨f1, f2, f3, f4⟩ := one d₂ b' (e.symm.trans dn); exact ⟨f1.symm, f2.symm, f3.symm, fun j u v => (f4 j u v).symm⟩
    · subst q; exact one d₁ a' (e.trans dn)
    · exact B.one p n d₁ a' d₂ b' e
  · rcases la_mem_upd.1 a with ⟨rfl, rfl⟩ | a
    · rw [dpk, ← (p3 j h1 h2).2]; exact (B.says co).pk _ (p3 j h1 h2).1
    · exact B.keys p n d₁ a j h1 h2
  · rcases la_mem_upd.1 a with ⟨rfl, rfl⟩ | a' <;> rcases la_mem_upd.1 b with ⟨q, rfl⟩ | b'
    · exact absurd (congrArg Prod.snd q).symm e2
    · exact pair p' n' d₂ b' (e.symm.trans dn) e1 e2
    · subst q; exact (pair p n d₁ a' (e.trans dn) e1.symm (Ne.symm e2)).symm
    · exact B.pair p p' n n' d₁ a' d₂ b' e e1 e2
  · rcases la_mem_upd.1 a with ⟨rfl, rfl⟩ | a
    · exact st.slot.1
    · exact B.slot p n d₁ a
  · rcases la_mem_upd.1 a with ⟨rfl, rfl⟩ | a
    · obtain ⟨sl, ho⟩ := G.opened (by omega)
      have := I.toInv0.partners co (SealedAt.allTags I.sound sl ho) (placeOf P j)
        (by rw [peers_eq (fun q => by rw [last_rs (R := c.U.par P.hd) q.1] at hr; omega) fun q => nb q.1]; exact (p3 j h1 h2).1)
      rw [if_pos ((p3 j h1 h2).2.trans h3)] at this; rw [dpk]; exact this
    · exact B.bad p n d₁ a j h1 h2 h3
  · rcases la_mem_upd.1 a with ⟨rfl, rfl⟩ | a
    · rw [dpk]; exact (B.says co).cold _ (p3 j h1 h2).1 ((p3 j h1 h2).2.trans h3)
    · exact B.cold p n d₁ a j h1 h2 h3
theorem la_empty (I : Inv0 c none s x σ z) (co : Core c s x P u ρ) (no : ¬ Old P) (nf : (ρ.rid, P.i) ∉ σ.fin) :
    z.w.1.disk (partyI c σ ρ.rid P) = none := by
  cases e : z.w.1.disk (partyI c σ ρ.rid P) with
  | none => rfl
  | some d' =>
    obtain ⟨_, _, T, r, t1, t2, t3, t4⟩ := (I.idisk _ _ e).resolve_left fun q => by
      have l := I.runs.2.2.2.2; have := av_num_lt I (I.says co).rid.2.1
      rw [la_party co.static no] at q; unfold Corrupted AX.Cor at q
      rw [wide_com c.U (by omega)] at q; exact la_nf co.static q
    obtain ⟨_, V, _, ρV, tV, rfl, v2, _, v4⟩ := I.fin _ _ t2
    obtain ⟨_, cV⟩ := tV.1.core
    obtain ⟨h1, h2⟩ := la_two_hd I cV t1
    have nV := la_notOld cV.static (v2 ▸ v4) (h1 ▸ t3)
    have : partyI c σ ρV.rid T = partyI c σ ρV.rid V := by unfold partyI; rw [h1, h2, v2]
    rw [this, la_party co.static no, la_party cV.static nV] at t4
    injection t4 with a b
    have l := I.runs.2.2.2.2
    have r1 := (I.says co).rid.2.1; have r2 := (I.says cV).rid.2.1
    obtain ⟨a1, a2⟩ := code_inj (by have := av_num_lt I r1; omega) (by have := av_num_lt I r2; omega) a
    have er := av_num_inj I r1 r2 a2
    have ei : P.i = V.i := by rw [co.static.idx, cV.static.idx, (co.same_rid I.sound cV er).1, a1, b]
    exact absurd (by rw [er, ei, v2]; exact t2) nf

end E2E.AR
