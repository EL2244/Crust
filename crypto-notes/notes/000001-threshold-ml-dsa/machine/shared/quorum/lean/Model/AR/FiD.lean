import Model.AR.FiC
import Model.AR.FmA
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P Q Q' : RProc K} {rid rid' : Y}
  {ns : Id → Y} {cts : Id → K.CT} {m : Msg}

noncomputable def fiW (s : RWorld K) (h : Nat) (Q : RProc K) (rid : Y) : RWorld K :=
  { s.put h Q with rids := if rid ∈ s.rids then s.rids else s.rids ++ [rid] }
noncomputable def fiS (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (h : Nat) (Q : RProc K) (rid : Y) (ns : Id → Y) (cts : Id → K.CT)
    (r : List (GK K × Big)) : Sh K :=
  { σ with w := erase (fiW s h Q rid), two := eraseP Q :: σ.two, alts := σ.alts ++ newAlts c.U σ.alts x.1 Q rid ns cts, rest := r ++ σ.rest }
structure FiCx (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (h : Nat) (P Q : RProc K) (rid : Y) (ns : Id → Y)
    (cts : Id → K.CT) (m : Msg) : Prop where
  inv : RInv c s x σ z
  get : s.procs[h]? = some P
  idle : P.rid = none
  keep : Q.nonce = P.nonce ∧ Q.sv = P.sv
  fst : Fst c s x Q rid ns cts
  core : Core c (fiW s h Q rid) x Q m { P := eraseP Q, rid := rid }
  round : Q.round = 2
  cap : rid ∈ s.rids ∨ s.rids.length < c.cap.run
theorem fi_ext (s : RWorld K) (h Q rid) : Ext s (fiW s h Q rid) :=
  ⟨fun _ _ a => a, fun _ _ a => a, by unfold fiW; dsimp only; split; exact List.prefix_rfl; exact List.prefix_append _ _,
    fun _ a => a, fun _ a => a, fun _ a => a, fun _ a => a⟩
theorem fi_rid_mem (s : RWorld K) (h Q rid) : rid ∈ (fiW s h Q rid).rids := by unfold fiW; dsimp only; split <;> simp [*]
theorem new_mem {al e} : e ∈ newAlts c.U al x.1 Q rid ns cts ↔ e ∉ al ∧ ∃ j ∈ keyPlaces (c.U.par Q.hd) Q.i, (c.U.par Q.hd).C j = false ∧
    ¬ TrueCt x.1 (Q.hd, Q.name) (ns j) j Q.i Q.p (cts j) ∧ e = (rid, x.1.name (Q.pk j)) := by
  unfold newAlts; simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨⟨j, ⟨a, b, d⟩, e⟩, f⟩ => ⟨f, j, a, b, d, e.symm⟩, fun ⟨f, j, a, b, d, e⟩ => ⟨⟨j, ⟨a, b, d⟩, e.symm⟩, f⟩⟩
theorem key_len {R : Par} (ok : R.Ok) (i : Id) (hi : i ∈ R.places) : (keyPlaces R i).length ≤ 255 := by
  have nd := places_nodup ok
  have k : ∀ l : List Id, l.Nodup → i ∉ l → l.length ≤ 255 := fun l a b => by
    have := List.Nodup.length_le_of_subset (List.nodup_cons.2 ⟨b, a⟩) (l₂ := List.finRange 256) fun j _ => List.mem_finRange j
    simp at this; omega
  unfold keyPlaces; split
  · exact Nat.zero_le _
  · exact k _ ((List.nodup_append.1 nd).1.filter _) (by simp)
  · split
    · rename_i o; exact k _ (List.nodup_append.1 nd).2.1 fun q => (List.nodup_append.1 nd).2.2 i o i q rfl
    · exact k _ (nd.filter _) (by simp)
theorem count_set {α : Type} (p : α → Bool) : ∀ {l : List α} {h : Nat} {a b : α}, l[h]? = some a → p a = false → p b = true →
    (l.set h b).countP p = l.countP p + 1
  | [], _, _, _, e, _, _ => nomatch e
  | d :: l, 0, a, b, e, u, v => by cases e; simp [List.countP_cons, u, v]
  | d :: l, h + 1, a, b, e, u, v => by
    have := count_set p (l := l) (h := h) e u v
    simp only [List.set_cons_succ, List.countP_cons, this]; omega

namespace FiCx
variable (F : FiCx c s x σ z h P Q rid ns cts m) {r : List (GK K × Big)}
include F
theorem I0 : Inv0 c none s x σ z := F.inv.inv.toInv0
theorem base : Base c (fiW s h Q rid) x := F.I0.base.grow (.refl x) F.I0.sound rfl
theorem two_cases (t : Two (fiS c s x σ h Q rid ns cts r) Q' rid') : (Q' = eraseP Q ∧ rid' = rid) ∨ Two σ Q' rid' :=
  (List.mem_cons.1 t.1).imp (fun e => ⟨e, Option.some.inj ((e ▸ t.2 : (eraseP Q).rid = _).symm.trans F.fst.hrid)⟩) fun e => ⟨e, t.2⟩
theorem two_new : Two (fiS c s x σ h Q rid ns cts r) (eraseP Q) rid := ⟨List.mem_cons_self, F.fst.hrid⟩
omit F in
theorem two_old (t : Two σ Q' rid') : Two (fiS c s x σ h Q rid ns cts r) Q' rid' := ⟨List.mem_cons_of_mem _ t.1, t.2⟩
theorem alts_len : (fiS c s x σ h Q rid ns cts r).alts.length ≤ 255 * (fiW s h Q rid).procs.countP (·.rid.isSome) := by
  have a := F.I0.alts.1
  have b : (newAlts c.U σ.alts x.1 Q rid ns cts).length ≤ 255 := by
    unfold newAlts
    exact Nat.le_trans (List.length_filter_le _ _) (by
      rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) (key_len F.fst.st.ok _ F.fst.st.place))
  show (σ.alts ++ _).length ≤ 255 * (s.procs.set h Q).countP _
  rw [List.length_append, count_set _ F.get (by rw [F.idle]; rfl) (by rw [F.fst.hrid]; rfl)]; omega
theorem new_false {P' ns' cts'} (f : Fst c s x P' rid ns' cts') {j} (hj : j ∈ others c.U P') (hc : (c.U.par P'.hd).C j = false)
    (mem : (rid, x.1.name (P'.pk j)) ∈ newAlts c.U σ.alts x.1 Q rid ns cts) :
    j ∈ keyPlaces (c.U.par P'.hd) P'.i ∧ ¬ TrueKey c.U x P' rid j := by
  obtain ⟨_, j₁, a, b, d, e⟩ := new_mem.1 mem
  have e := (Prod.mk.inj e).2
  have so := F.I0.sound
  rw [← F.fst.true_iff F.I0.base.sof a b] at d
  have k : j ∈ keyPlaces (c.U.par P'.hd) P'.i :=
    byContradiction fun k => stored_ne F.I0 f.st hj k hc F.fst (f.same so F.fst).1 a b e.symm
  rcases F.fst.one_key F.I0.base.sof f a b k hc e with q | q
  · exact ⟨k, fun t => d (q.2.2.1 t)⟩
  · exact absurd q d
theorem alts_iff (t : Two (fiS c s x σ h Q rid ns cts r) Q' rid') {j} (hj : j ∈ others c.U Q') (hc : (c.U.par Q'.hd).C j = false) :
    (rid', x.1.name (Q'.pk j)) ∈ (fiS c s x σ h Q rid ns cts r).alts ↔ j ∈ keyPlaces (c.U.par Q'.hd) Q'.i ∧ ¬ TrueKey c.U x Q' rid' j := by
  have so := F.I0.sound
  show _ ∈ σ.alts ++ _ ↔ _
  rw [List.mem_append]
  rcases F.two_cases t with ⟨rfl, rfl⟩ | t
  · refine ⟨fun q => q.elim (fun q => ?_) (F.new_false F.fst hj hc), fun ⟨k, n⟩ => ?_⟩
    · obtain ⟨Q₁, j₁, a, b, d, e⟩ := (F.I0.alts.2.1 _ q).resolve_left fun g => by
        have := ((F.base.says F.core).pk j hj).2.1 g; rw [show (c.U.par Q.hd).C j = false from hc] at this; cases this
      obtain ⟨P₁, ns₁, cts₁, bk⟩ := two_bk F.I0.two a
      have o : j₁ ∈ others c.U Q₁ := fi_key_others (by rw [bk.eqs.1]; exact bk.fst.st.ok) d
      have n := ((F.I0.alts.2.2 Q₁ _ a j₁ o e).1 (b ▸ q)).2
      obtain ⟨e1, _, e3, _, e5, _⟩ := bk.eqs
      rw [bk.trueKey] at n; rw [e1, e3] at d; rw [e1] at e; rw [e5] at b
      have k : j ∈ keyPlaces (c.U.par Q.hd) Q.i :=
        byContradiction fun k => stored_ne F.I0 F.fst.st hj k hc bk.fst (F.fst.same so bk.fst).1 d e b.symm
      rcases bk.fst.one_key F.I0.base.sof F.fst d e k hc b with u | u
      · exact ⟨k, fun v => n (u.2.2.1 v)⟩
      · exact absurd u n
    · by_cases q : (rid', x.1.name (Q.pk j)) ∈ σ.alts
      · exact .inl q
      · exact .inr (new_mem.2 ⟨q, j, k, hc, fun v => n ((F.fst.true_iff F.I0.base.sof k hc).2 v), rfl⟩)
  · rw [← F.I0.alts.2.2 Q' rid' t j hj hc]
    refine ⟨fun q => q.elim id fun q => ?_, .inl⟩
    obtain ⟨_, _, _, _, _, e⟩ := new_mem.1 q
    cases (Prod.mk.inj e).1
    obtain ⟨P₁, ns₁, cts₁, bk⟩ := two_bk F.I0.two t
    obtain ⟨e1, _, e3, _, e5, _⟩ := bk.eqs
    rw [F.I0.alts.2.2 Q' _ t j hj hc, bk.trueKey, e1, e3]
    exact F.new_false bk.fst (by unfold others at hj ⊢; rwa [← e1, ← e3]) (e1 ▸ hc) (e5 ▸ q)
theorem twos : ∀ Q' ∈ (fiS c s x σ h Q rid ns cts r).two, ∃ P u ρ, Core c (fiW s h Q rid) x P u ρ ∧ P.round = 2 ∧
    Q' = { eraseP P with sk := Q'.sk } := fun Q' t => by
  rcases List.mem_cons.1 t with rfl | t
  · exact ⟨Q, m, _, F.core, F.round, rfl⟩
  · obtain ⟨P, u, ρ, a, b⟩ := F.I0.two Q' t; exact ⟨P, u, ρ, a.grow (fi_ext ..) (.refl x), b⟩
theorem keyInv : KeyInv c (fiW s h Q rid) x (fiS c s x σ h Q rid ns cts r) :=
  ⟨F.base, F.twos, by
    have := F.alts_len (r := r); have := List.countP_le_length (p := (·.rid.isSome)) (l := (fiW s h Q rid).procs)
    have l : (fiW s h Q rid).procs.length = s.procs.length := List.length_set
    have := F.inv.len; have := c.small; omega, fun _ _ t _ hj hc => F.alts_iff t hj hc⟩
theorem kix_old (t : Two σ Q' rid') {j} (hj : j ∈ others c.U Q') (hc : (c.U.par Q'.hd).C j = false) :
    kix (fiS c s x σ h Q rid ns cts r).alts x.1 Q' j = kix σ.alts x.1 Q' j := by
  have e := (F.alts_iff (r := r) (two_old t) hj hc).trans (F.I0.alts.2.2 Q' rid' t j hj hc).symm
  unfold kix; rw [t.2]; dsimp only [Option.getD]
  by_cases q : (rid', x.1.name (Q'.pk j)) ∈ σ.alts
  · rw [if_pos q, if_pos (e.2 q), mo_idx (l' := (fiS c s x σ h Q rid ns cts r).alts) (List.prefix_append _ _) q]
  · rw [if_neg q, if_neg fun u => q (e.1 u)]
theorem plan_old (t : Two σ Q' rid') (a : Y) : planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 Q' a = planS c.U σ.alts x.1 Q' a := by
  unfold planS
  exact fm_flatMap fun e he => by
    have he := List.mem_filter.1 he
    rw [F.kix_old t (F.I0.ground.far_others t.1 he.1).1 (by simpa using he.2)]
theorem reads_old (t : Two σ Q' rid') {y : Kx × Lab × Id × Id} (a : y.2.2.1 ∈ (c.U.par Q'.hd).hon (c.U.par Q'.hd).places)
    (b : y.2.2.2 ∈ (c.U.par Q'.hd).hon (c.U.par Q'.hd).places) (ne : y.2.2.1 ≠ y.2.2.2) :
    Reads Q'.i (kix (fiS c s x σ h Q rid ns cts r).alts x.1 Q') y ↔ Reads Q'.i (kix σ.alts x.1 Q') y := by
  refine and_congr_right fun e => ?_
  have a := tw_mem_hon.1 a; have b := tw_mem_hon.1 b
  split
  · rename_i q; rw [F.kix_old t (fi_others.2 ⟨b.1, fun w => ne (q.trans w.symm)⟩) b.2]
  · rename_i q; rw [F.kix_old t (fi_others.2 ⟨a.1, q⟩) a.2]
end FiCx

end E2E.AR
