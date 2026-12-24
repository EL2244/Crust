import Model.AR.JnDefs
import Model.AR.Twin
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {rid rid' : Y}
  {u : Msg} {ρ : Rec K}

theorem jn_num_lt (I : Inv0 c cur s x σ z) (h : rid ∈ s.rids) : σ.num rid < s.rids.length := by
  unfold Sh.num; rw [I.rids]; exact List.idxOf_lt_length_of_mem h
theorem jn_num_le (I : Inv0 c cur s x σ z) (h : rid ∈ s.rids) : σ.num rid ≤ c.cap.run := by
  have := jn_num_lt I h; have := I.runs.2.2.2.2; omega
theorem jn_num_get (I : Inv0 c cur s x σ z) (h : rid ∈ s.rids) : s.rids[σ.num rid]? = some rid := by
  rw [List.getElem?_eq_getElem (jn_num_lt I h)]
  exact congrArg some (by simp only [Sh.num, I.rids]; exact List.getElem_idxOf _)
theorem jn_num_inj (I : Inv0 c cur s x σ z) (h : rid ∈ s.rids) (h' : rid' ∈ s.rids) (e : σ.num rid = σ.num rid') : rid = rid' := by
  have a := jn_num_get I h; rw [e, jn_num_get I h'] at a; exact (Option.some.inj a).symm
theorem jn_idx_le (I : Inv0 c cur s x σ z) (name : Option Y) : idxOf σ.names name ≤ c.cap.run := by
  cases name with
  | none => exact Nat.zero_le _
  | some y =>
    unfold idxOf; dsimp only
    cases e : look σ.names y with
    | none => exact Nat.zero_le _
    | some v => obtain ⟨_, _, _, _, _, _, _, _, a, b, _⟩ := I.names y v.1 v.2 e; show v.2 ≤ _; rw [b]; exact jn_num_le I a.1
theorem jn_ns (I : Inv0 c cur s x σ z) {n : Nat} {r : Rid} (h : z.w.1.runs[n]? = some r) : r.ns = fun _ => n := by
  have lt : n < s.rids.length := I.runs.1 ▸ (List.getElem?_eq_some_iff.1 h).1
  have m := List.getElem_mem lt
  obtain ⟨_, _, _, _, _, _, _, q, _⟩ := I.ridok _ m
  have e : σ.num s.rids[n] = n := av_idx I.runs.2.2.2.1 (List.getElem?_eq_getElem lt) (jn_num_get I m)
  have := q.2.1
  rw [e, h] at this; cases this; exact funext fun _ => e
theorem jn_party (e : P.p = partyAt P.hd P.i) (rid : Y) : partyI c σ rid P =
    (code c.cap P.p.1 (if Old P then idxOf σ.names P.name else σ.num rid), P.p.2) := by
  unfold partyI; rw [e]; unfold partyAt Old
  by_cases l : P.i.val < 128
  · by_cases k : P.hd.kind = .keygen <;> simp [l, k, Sh.rid, hdI]
  · simp [l, Sh.rid, hdI]
theorem jn_ix_le (I : Inv0 c cur s x σ z) (h : rid ∈ s.rids) : (if Old P then idxOf σ.names P.name else σ.num rid) ≤ c.cap.run := by
  split; exact jn_idx_le I _; exact jn_num_le I h
theorem jn_stands (I : Inv0 c cur s x σ z) (st : Static c s x P) (h : rid ∈ s.rids) : ¬ Corrupted (wide c.U c.cap) (partyI c σ rid P) := by
  rw [jn_party st.party]; unfold Corrupted AX.Cor; dsimp only; rw [av_com (jn_ix_le I h)]; exact st.stands
theorem jn_par (I : Inv0 c cur s x σ z) (h : rid ∈ s.rids) (hd : Head) (name : Option Y) :
    (wide c.U c.cap).par (σ.rid c.cap hd name rid).hd = c.U.par hd := by
  have c1 : (wide c.U c.cap).com (σ.rid c.cap hd name rid).hd.desc = c.U.com hd.desc :=
    av_com (by split; exact jn_num_le I h; exact jn_idx_le I _)
  have c2 : (wide c.U c.cap).com (σ.rid c.cap hd name rid).hd.newDesc = c.U.com hd.newDesc := av_com (jn_num_le I h)
  unfold Setup.par; rw [c1, c2]; rfl
theorem jn_new_iff (st : Static c s x P) : (P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc) ↔ ¬ P.i.val < 128 := by
  have := st.idx; split at this <;> rename_i o
  · rw [this]; exact ⟨fun _ => by simp [newId], fun _ => o⟩
  · rw [this]; exact ⟨fun a => absurd a o, fun a => absurd P.p.2.isLt a⟩
theorem jn_loads (I : Inv0 c cur s x σ z) (st : Static c s x P) (o : Old P) (rid : Y) : ∃ d', z.w.1.disk (partyI c σ rid P) = some d' ∧
    d'.name = termOf σ.names P.name ∧ P.hd.kh = some d'.key ∧
    P.share = if P.i ∈ (c.U.par P.hd).S then z.w.2.1.disk (partyI c σ rid P) else .nil := by
  have l := st.load; rw [if_pos o] at l
  obtain ⟨d, l1, l2, l3, l4, _⟩ := l
  obtain ⟨P₀, ρ₀, d', a1, a2, a3, _, a5, _, _, _, _, _, _, b3, b4, b5, b6, b7⟩ := (I.disk _ d l1).resolve_left fun q => st.stands q.1
  have no : ¬ Old P₀ := by
    rcases a1.shape with h | h | h
    · omega
    · exact absurd a2 h.2.2.1
    · exact h.2.2.2.2.1
  have e : partyI c σ ρ₀.rid P₀ = partyI c σ rid P := by
    rw [jn_party a1.static.party, jn_party st.party, if_neg no, if_pos o, a5, ← l2]
    simp only [idxOf, b3, Option.getD_some]
  rw [e] at b4 b7
  exact ⟨d', b4, l2 ▸ b5, b6 ▸ l3, by rw [b7]; exact l4⟩
theorem jn_empty (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (no : ¬ Old P) (n : look σ.hs (ρ.rid, P.i) = none) :
    z.w.1.disk (partyI c σ ρ.rid P) = none := by
  cases e : z.w.1.disk (partyI c σ ρ.rid P) with
  | none => rfl
  | some d' =>
    obtain ⟨_, _, Q, r', q1, q2, q3, q4⟩ := (I.idisk _ _ e).resolve_left (jn_stands I h.static (I.says h).rid.2.1)
    obtain ⟨nb, P', m', ρ', t1, t2, t3, _, t5⟩ := I.fin _ _ q2
    obtain ⟨P₁, u₁, ρ₁, c1, _, c3, c4⟩ := I.two_core q1
    obtain ⟨_, s', _⟩ := t1.1.sent
    obtain ⟨_, c'⟩ := s'.core'
    have s1 := c1.static
    have e1 : Q.hd = P₁.hd := by rw [c4]; rfl
    have e2 : Q.i = P₁.i := by rw [c4]; rfl
    have eh := (Core.same_rid I.sound c' c1 (t2.trans c3.symm)).1
    have no' : ¬ Old P₁ := fun o => by
      rw [eh, e2] at t5
      rcases t5.1 with k | k
      · cases g : P₁.hd.kind with
        | keygen => exact o.1 g
        | batch => exact q3 (e1 ▸ g)
        | reshare => exact k g
      · rcases List.mem_append.1 s1.place with a | a
        · exact k a
        · by_cases g : P₁.hd.kind = .reshare
          · have := (s1.ok.N_ok g).2.2.1 _ a; have := o.2; omega
          · rw [s1.ok.N_nil g fun p => q3 (e1 ▸ p.1)] at a; cases a
    have q5 : partyI c σ r' Q = partyI c σ r' P₁ := by rw [c4]; rfl
    rw [q5, jn_party h.static.party, jn_party s1.party, if_neg no, if_neg no'] at q4
    have r1 := (I.says h).rid.2.1
    have r2 : r' ∈ s.rids := c3 ▸ (I.says c1).rid.2.1
    obtain ⟨g1, g2⟩ := av_code_inj (jn_num_le I r1) (jn_num_le I r2) (congrArg Prod.fst q4)
    have er := jn_num_inj I r1 r2 g2
    have ep : P.p = P₁.p := Prod.ext g1 (Prod.mk.inj q4).2
    have ei : P.i = P₁.i := by rw [h.static.idx, s1.idx, ep, (Core.same_rid I.sound h c1 (er.trans c3.symm)).1]
    have := (I.top _ _ _ t1 (t2 ▸ nb)).1
    rw [t2, t3, e2, ← er, ← ei, n] at this; cases this
theorem jn_rloads {p : Party} {hd : Head} {name : Option Y} (h : (rloads s p hd name).isSome) : p.1 = hd.desc ∧ p.2 ∈ hd.S := by
  unfold rloads at h; split at h
  · assumption
  · cases h
theorem jn_admit (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (n : look σ.hs (ρ.rid, P.i) = none) :
    Admit (wide c.U c.cap) z.w.1 (partyI c σ ρ.rid P) (σ.rid c.cap P.hd P.name ρ.rid).hd (termOf σ.names P.name) := by
  have st := h.static; have ad := st.admit
  have r1 := (I.says h).rid.2.1
  have nw := jn_new_iff st
  have c1 : (wide c.U c.cap).com (σ.rid c.cap P.hd P.name ρ.rid).hd.desc = c.U.com P.hd.desc :=
    av_com (by split; exact jn_num_le I r1; exact jn_idx_le I _)
  have c2 : (wide c.U c.cap).com (σ.rid c.cap P.hd P.name ρ.rid).hd.newDesc = c.U.com P.hd.newDesc := av_com (jn_num_le I r1)
  have ld : Old P → P.p.1 = P.hd.desc ∧ P.p.2 ∈ P.hd.S →
      Loads z.w.1 (partyI c σ ρ.rid P) (σ.rid c.cap P.hd P.name ρ.rid).hd (termOf σ.names P.name) := fun o e => by
    obtain ⟨d', a, b, d, _⟩ := jn_loads I st o ρ.rid
    refine ⟨?_, ?_, d', a, b, d⟩ <;> rw [jn_party st.party]
    · rw [if_pos o, e.1]; simp [Sh.rid, hdI, o.1]
    · exact e.2
  unfold Admit; rw [c1, c2]
  refine ⟨ad.1, ad.2.1, ad.2.2.1, ?_⟩
  have a := ad.2.2.2
  show match P.hd.kind with | .keygen => _ | .batch => _ | .reshare => _
  cases k : P.hd.kind with
  | keygen =>
    rw [k] at a
    have no : ¬ Old P := fun o => o.1 k
    refine ⟨?_, a.2.1, jn_empty I h no n, a.2.2.1, by rw [a.2.2.2.1]; rfl, a.2.2.2.2⟩
    rw [jn_party st.party, if_neg no, a.1]; simp [Sh.rid, hdI, k]
  | batch =>
    rw [k] at a
    exact ⟨ld ⟨by rw [k]; decide, byContradiction fun l => by have := (nw.2 l).1; rw [k] at this; cases this⟩ (jn_rloads a.1), a.2⟩
  | reshare =>
    rw [k] at a
    refine ⟨a.1, a.2.1, ?_⟩
    by_cases o : Old P
    · exact .inl (ld o (a.2.2.elim jn_rloads fun q => absurd o.2 (nw.1 ⟨k, q.1⟩)))
    · refine .inr ⟨?_, jn_empty I h o n⟩
      rw [jn_party st.party, if_neg o, (nw.2 fun l => o ⟨by rw [k]; decide, l⟩).2]; rfl
theorem jn_pos (I : Inv0 c cur s x σ z) (st : Static c s x P) (r1 : rid ∈ s.rids) :
    P.i = if P.hd.kind = .reshare ∧ (partyI c σ rid P).1 = (σ.rid c.cap P.hd P.name rid).hd.newDesc then newId (partyI c σ rid P).2
      else oldId (partyI c σ rid P).2 := by
  have nw := jn_new_iff st
  have ix := st.idx
  rw [jn_party st.party]; dsimp only
  by_cases o : P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc
  · rw [if_pos o] at ix
    rw [if_pos ⟨o.1, by rw [if_neg fun a : Old P => nw.1 o a.2, o.2]; rfl⟩]; exact ix
  · rw [if_neg o] at ix
    rw [if_neg fun a => o ⟨a.1, (av_code_inj (jn_ix_le I r1) (jn_num_le I r1) a.2).1⟩]; exact ix
theorem jn_free (I : Inv0 c cur s x σ z) (r1 : rid ∈ s.rids) (n : look σ.hs (rid, P.i) = none)
    (hon : (c.U.par P.hd).C P.i = false) : ¬ Taken z.w.1 (σ.rid c.cap P.hd P.name rid) P.i := fun ⟨Q', a, b, m, ns, d, e⟩ => by
  obtain ⟨h', a⟩ := List.mem_iff_getElem?.1 a
  rcases I.iproc _ _ a with ⟨_, _, _, g1, g2, g3⟩ | ⟨r', g⟩
  · rw [d] at g1; cases g1; rw [e] at g2; cases g2
    rw [jn_par I r1, b, hon] at g3; cases g3
  obtain ⟨Q, P', q1, _, q3, q4, _⟩ := I.hs _ _ _ g
  rw [a] at q3; cases q3
  have e1 : σ.num rid = m := congrFun (jn_ns I e) 0
  have e2 := q4.2.2.2.2.2.1
  rw [d] at e2; cases e2
  rw [← jn_num_inj I r1 (I.eng Q _ q1).1.1 e1, b, n] at g; cases g
theorem jn_idx (I : Inv0 c cur s x σ z) {hd name} (r : RunAt c s σ z rid hd name) :
    z.w.1.runs.idxOf? (σ.rid c.cap hd name rid) = some (σ.num rid) := by
  cases e : z.w.1.runs.idxOf? (σ.rid c.cap hd name rid) with
  | none => exact absurd (List.mem_of_getElem? r.2.1) (List.idxOf?_eq_none_iff.1 e)
  | some k =>
    obtain ⟨hk, e, _⟩ := List.idxOf?_eq_some_iff.1 e
    exact congrArg some (congrFun (jn_ns I (List.getElem?_eq_some_iff.2 ⟨hk, e⟩)) 0).symm

end E2E.AR
