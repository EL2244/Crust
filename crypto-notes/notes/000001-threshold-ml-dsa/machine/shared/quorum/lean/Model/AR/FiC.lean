import Model.AR.FiB
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q Q' : RProc K} {rid rid' : Y}

abbrev FiCl := Nat × Lab × Id × Id
abbrev calls (U : Setup) (P : RProc K) : List FiCl := fcalls (U.par P.hd) P.i P.pk P.rk
def keyN (k : KN K) (rid : Y) (i j : Id) (l : Lab) : KN K := if l = .late then k else .der k (.run rid (lo i j) (hi i j))
def slotOf (m : Bool) (k : Kx) (d : FiCl) : Sl := if m then .q k d.2.1 d.2.2.1 d.2.2.2 else .p k d.2.1 d.2.2.1 d.2.2.2
def keyOfC (b : ISt K) (rid : Y) (m : Bool) (d : FiCl) : GK K := (b.name d.1, fcall rid m d.2.1 d.2.2.1 d.2.2.2)
theorem plan_mem {U : Setup} {al b e} : e ∈ planS U al b P rid ↔ ∃ d ∈ calls U P, (U.par P.hd).C (far P.i d) = false ∧
    ∃ m, e = (keyOfC b rid m d, slotOf m (kix al b P (far P.i d)) d) := by
  unfold planS; rw [List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, he⟩
    have hd := List.mem_filter.1 hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    exact ⟨d, hd.1, by simpa using hd.2, he.elim (fun q => ⟨false, q⟩) fun q => ⟨true, q⟩⟩
  · rintro ⟨d, hd, hc, m, rfl⟩
    exact ⟨d, List.mem_filter.2 ⟨hd, by simp [hc]⟩, by cases m <;> simp [keyOfC, slotOf]⟩
theorem fcall_inj {rid rid' : Y} {b b' l l' a a' e e'} (h : (fcall rid b l a e : KCall K) = fcall rid' b' l' a' e') :
    b = b' ∧ l = l' ∧ a = a' ∧ e = e' ∧ (l = .late → rid = rid') := by
  unfold fcall at h; split at h <;> split at h <;> cases h <;> simp_all
theorem call_name (hk : P.rk.map (·.1) = partners (c.U.par P.hd) P.i ∧
    ∀ e ∈ P.rk, e.2 < x.1.names.length ∧ DerN x (x.1.name (P.pk e.1)) (.run rid (lo P.i e.1) (hi P.i e.1)) (x.1.name e.2))
    {d : FiCl} (hd : d ∈ calls c.U P) : far P.i d ∈ others c.U P ∧
      ((d.2.2.1 = P.i ∧ d.2.2.2 = far P.i d) ∨ (d.2.2.1 = far P.i d ∧ d.2.2.2 = P.i)) ∧
      isVal (x.1.name d.1) = isVal (x.1.name (P.pk (far P.i d))) ∧
      (isVal (x.1.name (P.pk (far P.i d))) = false → x.1.name d.1 = keyN (x.1.name (P.pk (far P.i d))) rid P.i (far P.i d) d.2.1) := by
  have fr : ∀ j, j ≠ P.i → ((d.2.2.1 = P.i ∧ d.2.2.2 = j) ∨ (d.2.2.1 = j ∧ d.2.2.2 = P.i)) → far P.i d = j := fun j ne h => by
    unfold far; rcases h with h | h
    · rw [if_pos h.1, h.2]
    · rw [if_neg (h.1 ▸ ne), h.1]
  rcases List.mem_append.1 hd with hd | hd
  · obtain ⟨k, hm, hd⟩ := List.mem_flatMap.1 hd
    have hp := hk.1 ▸ List.mem_map_of_mem (f := fun e : Id × Nat => e.1) hm
    have dn := (hk.2 k hm).2
    have fx : d.1 = k.2 ∧ d.2.1 ≠ .late ∧ ((d.2.2.1 = P.i ∧ d.2.2.2 = k.1) ∨ (d.2.2.1 = k.1 ∧ d.2.2.2 = P.i)) := by
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨l, hl, hd⟩ := List.mem_flatMap.1 hd
        have : l ≠ .late := fun e => labelsL.2.2.2.1 (e ▸ hl)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact ⟨rfl, this, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨rfl, this, .inr ⟨rfl, rfl⟩⟩
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd
        exact ⟨rfl, fun e => labelsL.2.2.2.2 (e ▸ hl), lohiL _ _⟩
    rw [fr k.1 (partner_neL hp) fx.2.2]
    refine ⟨partners_others hp, fx.2.2, ?_⟩
    rw [fx.1]; unfold keyN; rw [if_neg fx.2.1]
    revert dn; generalize x.1.name (P.pk k.1) = nm; generalize x.1.name k.2 = nk
    cases nm <;> intro dn <;> first | (obtain ⟨_, _, e⟩ := dn; rw [e]; exact ⟨rfl, fun h => by cases h⟩) |
      (rw [show nk = _ from dn]; exact ⟨rfl, fun _ => rfl⟩)
  · split at hd
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
      have hj := List.mem_filter.1 hj
      have ne : j ≠ P.i := by simpa using hj.2
      rw [fr j ne (lohiL _ _)]
      exact ⟨S_others hj.1 ne, lohiL _ _, rfl, fun _ => (if_pos rfl).symm⟩
    · cases hd
theorem altCode_inj {a b : Nat} (ha : a < 2 ^ 132) (hb : b < 2 ^ 132) (h : altCode a = altCode b) : a = b := by
  have d : ∀ t : Fin 4, a / 2 ^ (33 * t.val) % 2 ^ 33 = b / 2 ^ (33 * t.val) % 2 ^ 33 := fun t =>
    nat_inj (p := Fields.P) (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      (congrFun h t)
  have d0 := d 0; have d1 := d 1; have d2 := d 2; have d3 := d 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl] at d0 d1 d2 d3
  omega

structure KeyInv (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) : Prop where
  base : Base c s x
  two : ∀ Q ∈ σ.two, ∃ P u ρ, Core c s x P u ρ ∧ P.round = 2 ∧ Q = { eraseP P with sk := Q.sk }
  len : σ.alts.length < 2 ^ 132
  alts : ∀ Q rid, Two σ Q rid → ∀ j ∈ others c.U Q, (c.U.par Q.hd).C j = false →
    ((rid, x.1.name (Q.pk j)) ∈ σ.alts ↔ j ∈ keyPlaces (c.U.par Q.hd) Q.i ∧ ¬ TrueKey c.U x Q rid j)
namespace KeyInv
variable (I : KeyInv c s x σ)
include I
theorem facts (h : Two σ Q rid) : (c.U.par Q.hd).Ok ∧ Q.i ∈ (c.U.par Q.hd).places ∧ (c.U.par Q.hd).C Q.i = false ∧
    (∀ j ∈ others c.U Q, KeyAt x (Q.pk j) ((c.U.par Q.hd).C j)) ∧ Q.rk.map (·.1) = partners (c.U.par Q.hd) Q.i ∧
    ∀ e ∈ Q.rk, e.2 < x.1.names.length ∧ DerN x (x.1.name (Q.pk e.1)) (.run rid (lo Q.i e.1) (hi Q.i e.1)) (x.1.name e.2) := by
  obtain ⟨P, ns, cts, b⟩ := two_bk I.two h
  obtain ⟨u, ρ, co, rfl, _⟩ := b.core
  have sy := I.base.says co
  rw [b.eq]; exact ⟨sy.static.ok, sy.static.place, sy.static.hon, sy.pk, sy.rk⟩
theorem hd_eq (h : Two σ Q rid) (h' : Two σ Q' rid) : Q'.hd = Q.hd ∧ Q'.name = Q.name := by
  obtain ⟨P, ns, cts, b⟩ := two_bk I.two h; obtain ⟨P', ns', cts', b'⟩ := two_bk I.two h'
  have := b.fst.same I.base.sound b'.fst
  rw [b.eqs.1, b'.eqs.1, b.eqs.2.1, b'.eqs.2.1]; exact ⟨this.1, this.2.1⟩
theorem hidden (h : Two σ Q rid) {j} (hj : j ∈ others c.U Q) (hc : (c.U.par Q.hd).C j = false) : isVal (x.1.name (Q.pk j)) = false := by
  cases e : isVal (x.1.name (Q.pk j))
  · rfl
  · rw [((I.facts h).2.2.2.1 j hj).2.1 e] at hc; cases hc
theorem not_hot (h : Two σ Q rid) {d : FiCl} (hd : d ∈ calls c.U Q) (hc : (c.U.par Q.hd).C (far Q.i d) = false) : ¬ Hot x (x.1.name d.1) := by
  obtain ⟨a1, _, _, a4⟩ := call_name (I.facts h).2.2.2.2 hd
  have co : Cold x (x.1.name (Q.pk (far Q.i d))) := by
    obtain ⟨P, ns, cts, b⟩ := two_bk I.two h
    obtain ⟨u, ρ, co, _⟩ := b.core
    have := (I.base.says co).cold; rw [b.eq] at a1 hc ⊢; exact this _ a1 hc
  rw [a4 (I.hidden h a1 hc)]; unfold keyN; split <;> exact fun q => Hot.not_cold (by exact q) co
theorem shared (h : Two σ Q rid) (h' : Two σ Q' rid) (hj : Q'.i ∈ others c.U Q)
    (e : x.1.name (Q.pk Q'.i) = x.1.name (Q'.pk Q.i)) : (rid, x.1.name (Q.pk Q'.i)) ∉ σ.alts := by
  obtain ⟨P, ns, cts, b⟩ := two_bk I.two h; obtain ⟨P', ns', cts', b'⟩ := two_bk I.two h'
  obtain ⟨e1, _, e3, _, e5, _⟩ := b.eqs; obtain ⟨f1, _, f3, _, f5, _⟩ := b'.eqs
  have eh := (b.fst.same I.base.sound b'.fst).1
  have hc : (c.U.par Q.hd).C Q'.i = false := by rw [e1, f3, ← eh]; exact b'.fst.st.hon
  intro m
  obtain ⟨k, nt⟩ := (I.alts Q rid h _ hj hc).1 m
  rw [e1, e3, f3] at k; rw [e1, f3] at hc; rw [e5, f5, e3, f3] at e; rw [b.trueKey, f3] at nt
  have ne := (fi_others.1 (fi_key_others b.fst.st.ok k)).2
  rcases b.fst.one_key I.base.sof b'.fst k hc (by rw [eh]; exact fi_key_symm b.fst.st.ok b.fst.st.place k ne)
    (by rw [eh]; exact b.fst.st.hon) e.symm with q | q
  · exact ne q.1
  · exact nt q
theorem true_eq (h : Two σ Q rid) (h' : Two σ Q' rid) {j j'} (hj : j ∈ others c.U Q) (hc : (c.U.par Q.hd).C j = false)
    (hj' : j' ∈ others c.U Q') (e : (Q'.i = Q.i ∧ j' = j) ∨ (Q'.i = j ∧ j' = Q.i)) (n : (rid, x.1.name (Q.pk j)) ∉ σ.alts)
    (n' : (rid, x.1.name (Q'.pk j')) ∉ σ.alts) : x.1.name (Q'.pk j') = x.1.name (Q.pk j) := by
  have eh := I.hd_eq h h'
  have hc' : (c.U.par Q'.hd).C j' = false := by rw [eh.1]; exact e.elim (fun q => q.2 ▸ hc) fun q => q.2 ▸ (I.facts h).2.2.1
  rw [I.alts Q rid h j hj hc] at n; rw [I.alts Q' rid h' j' hj' hc'] at n'
  obtain ⟨P, ns, cts, b⟩ := two_bk I.two h; obtain ⟨P', ns', cts', b'⟩ := two_bk I.two h'
  obtain ⟨u, ρ, co, er, _⟩ := b.core; obtain ⟨u', ρ', co', er', _⟩ := b'.core
  obtain ⟨e1, e2, e3, _, e5, _⟩ := b.eqs; obtain ⟨f1, f2, f3, _, f5, _⟩ := b'.eqs
  have hj₁ : j ∈ others c.U P := by unfold others at hj ⊢; rwa [← e1, ← e3]
  rw [b.trueKey, e1, e3] at n; rw [b'.trueKey, f1, f3] at n'; rw [e1, f1, e2, f2] at eh; rw [e1] at hc; rw [e3, f3] at e; rw [e5, f5]
  have ne := (fi_others.1 hj₁).2
  by_cases k : j ∈ keyPlaces (c.U.par P.hd) P.i
  · have t := Classical.not_not.1 fun q => n ⟨k, q⟩
    rcases e with ⟨q1, rfl⟩ | ⟨rfl, rfl⟩
    · exact b.fst.true_same I.base.sof b'.fst q1 k hc t (Classical.not_not.1 fun q => n' ⟨by rw [eh.1, q1]; exact k, q⟩)
    · exact b.fst.true_pair I.base.sof b'.fst k t
        (Classical.not_not.1 fun q => n' ⟨by rw [eh.1]; exact fi_key_symm b.fst.st.ok b.fst.st.place k ne, q⟩)
  · rcases e with ⟨q1, rfl⟩ | ⟨rfl, rfl⟩
    · exact ((I.base.one_place co co' (er.trans er'.symm) q1.symm).2.2.2.1 _ hj₁ k).symm
    · exact (I.base.old_pair b.fst.st b'.fst.st eh.1.symm eh.2.symm hj₁ k hc).symm
theorem ends (h : Two σ Q rid) (h' : Two σ Q' rid') {d d' : FiCl} (hd : d ∈ calls c.U Q) (hd' : d' ∈ calls c.U Q') (e : d'.2 = d.2) :
    (Q'.i = Q.i ∧ far Q'.i d' = far Q.i d) ∨ (Q'.i = far Q.i d ∧ far Q'.i d' = Q.i) := by
  obtain ⟨_, a, _⟩ := call_name (I.facts h).2.2.2.2 hd; obtain ⟨_, b, _⟩ := call_name (I.facts h').2.2.2.2 hd'
  rw [e] at b; rcases a with a | a <;> rcases b with b | b
  · exact .inl ⟨b.1.symm.trans a.1, b.2.symm.trans a.2⟩
  · exact .inr ⟨b.2.symm.trans a.2, b.1.symm.trans a.1⟩
  · exact .inr ⟨b.1.symm.trans a.1, b.2.symm.trans a.2⟩
  · exact .inl ⟨b.2.symm.trans a.2, b.1.symm.trans a.1⟩
theorem slot_key (h : Two σ Q rid) (h' : Two σ Q' rid) {d d' : FiCl} (hd : d ∈ calls c.U Q) (hd' : d' ∈ calls c.U Q') (e : d'.2 = d.2)
    (hc : (c.U.par Q.hd).C (far Q.i d) = false) (ek : kix σ.alts x.1 Q' (far Q'.i d') = kix σ.alts x.1 Q (far Q.i d)) :
    x.1.name d'.1 = x.1.name d.1 := by
  obtain ⟨a1, _, _, a4⟩ := call_name (I.facts h).2.2.2.2 hd; obtain ⟨b1, _, _, b4⟩ := call_name (I.facts h').2.2.2.2 hd'
  have en := I.ends h h' hd hd' e
  have nm : x.1.name (Q'.pk (far Q'.i d')) = x.1.name (Q.pk (far Q.i d)) := by
    unfold kix at ek; rw [h.2, h'.2] at ek; dsimp only [Option.getD] at ek
    split at ek <;> split at ek
    · rename_i m' m
      have := altCode_inj (Nat.lt_trans (List.idxOf_lt_length_of_mem m') I.len) (Nat.lt_trans (List.idxOf_lt_length_of_mem m) I.len)
        (Prod.mk.inj (Sum.inr.inj ek)).2
      have q := List.getElem_idxOf (List.idxOf_lt_length_of_mem m')
      simp only [this, List.getElem_idxOf] at q
      exact (Prod.mk.inj q).2.symm
    · cases ek
    · cases ek
    · rename_i m' m; exact I.true_eq h h' a1 hc b1 en m m'
  have v := I.hidden h a1 hc
  rw [a4 v, b4 (nm ▸ v), nm, e]
  unfold keyN; rcases en with q | q
  · rw [q.2, q.1]
  · rw [q.2, q.1, (fi_lohi (fi_others.1 a1).2).1, (fi_lohi (fi_others.1 a1).2).2]
theorem key_slot (h : Two σ Q rid) (h' : Two σ Q' rid') {d d' : FiCl} (hd : d ∈ calls c.U Q) (hd' : d' ∈ calls c.U Q') {m m'}
    (hc : (c.U.par Q.hd).C (far Q.i d) = false) (e : keyOfC x.1 rid' m' d' = keyOfC x.1 rid m d) : rid' = rid ∧ m' = m ∧ d'.2 = d.2 ∧
      (c.U.par Q'.hd).C (far Q'.i d') = false ∧ kix σ.alts x.1 Q' (far Q'.i d') = kix σ.alts x.1 Q (far Q.i d) := by
  obtain ⟨a1, _, a3, a4⟩ := call_name (I.facts h).2.2.2.2 hd; obtain ⟨b1, _, b3, b4⟩ := call_name (I.facts h').2.2.2.2 hd'
  obtain ⟨k1, k2⟩ := Prod.mk.inj e
  obtain ⟨c0, c1, c2, c3, c4⟩ := fcall_inj k2
  have ed : d'.2 = d.2 := Prod.ext c1 (Prod.ext c2 c3)
  have v := I.hidden h a1 hc
  have v' : isVal (x.1.name (Q'.pk (far Q'.i d'))) = false := by rw [← b3, k1, a3, v]
  rw [a4 v, b4 v', c1] at k1
  have g : rid' = rid ∧ x.1.name (Q'.pk (far Q'.i d')) = x.1.name (Q.pk (far Q.i d)) := by
    unfold keyN at k1; split at k1
    · rename_i l; exact ⟨c4 (c1.trans l), k1⟩
    · injection k1 with q1 q2; injection q2 with q2; exact ⟨q2, q1⟩
  obtain ⟨rfl, nm⟩ := g
  have eh := (I.hd_eq h h').1
  rcases I.ends h h' hd hd' ed with q | q
  · refine ⟨rfl, c0, ed, by rw [eh, q.2]; exact hc, ?_⟩
    unfold kix; rw [h.2, h'.2, nm, q.1]
  · refine ⟨rfl, c0, ed, by rw [eh, q.2]; exact (I.facts h).2.2.1, ?_⟩
    have := I.shared h h' (q.1 ▸ a1) (by rw [q.1, ← nm, q.2])
    rw [q.1] at this
    unfold kix; rw [h.2, h'.2, nm]; dsimp only [Option.getD]; rw [if_neg this, if_neg this]
end KeyInv
theorem fcall_ne (rid : Y) (m l a b) : (fcall rid m l a b : KCall K) ≠ .wide ∧ ∀ r u i n, (fcall rid m l a b : KCall K) ≠ .dither r u i n := by
  unfold fcall; split <;> exact ⟨nofun, fun _ _ _ _ => nofun⟩
theorem planB_kind {b : ISt K} {ρ : Rec K} {k} (h : k ∈ (planB b ρ).map (·.1)) : k.2 = .wide ∨ ∃ r u i n, k.2 = .dither r u i n := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  unfold planB at he; split at he
  · rw [List.mem_singleton.1 he]; exact .inl rfl
  · split at he
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 he; exact .inr ⟨_, _, _, _, rfl⟩
    · cases he
theorem used_plan (I : Inv0 c cur s x σ z) {k : GK K} (hu : k ∈ z.used) {r m l a b} (e : k.2 = fcall r m l a b) :
    (k ∈ z.known ∧ (Hot x k.1 ∨ ∃ Q rid m, Two σ Q rid ∧ ∃ d ∈ calls c.U Q, (c.U.par Q.hd).C (far Q.i d) = true ∧ k = keyOfC x.1 rid m d)) ∨
    ∃ Q rid, Two σ Q rid ∧ k ∈ (planS c.U σ.alts x.1 Q rid).map (·.1) := by
  have no : ∀ {ρ : Rec K}, k ∉ (planB x.1 ρ).map (·.1) := fun q => by
    rcases planB_kind q with q | ⟨_, _, _, _, q⟩ <;> rw [e] at q
    · exact (fcall_ne _ _ _ _ _).1 q
    · exact (fcall_ne _ _ _ _ _).2 _ _ _ _ q
  rcases I.used k hu with q | q | ⟨⟨r', i⟩, l', q1, q2⟩ | ⟨_, _, _, _, _, q⟩
  · exact .inl q
  · exact .inr q
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (I.blk r' i l' q1).1; exact absurd q2 no
  · exact absurd q no
end E2E.AR
