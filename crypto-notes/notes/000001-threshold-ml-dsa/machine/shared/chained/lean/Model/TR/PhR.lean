import Model.TR.PhN
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid nm : Y} {cs : List Common} {k : Key} {cm : Common} {φ : RPhase}

def Always {α : Type} (p : α → Prop) : Prog Bytes Y α → Prop
  | .ret a => p a
  | .ask _ k => ∀ y, Always p (k y)
  | .coin _ k => ∀ b, Always p (k b)
theorem Always.bind {α β : Type} {p : α → Prop} {q : β → Prop} {T : Prog Bytes Y α} {k : α → Prog Bytes Y β} (h : Always p T)
    (H : ∀ a, p a → Always q (k a)) : Always q (T.bind k) := by
  induction T with
  | ret a => exact H a h
  | ask _ f ih => exact fun y => ih y (h y)
  | coin _ f ih => exact fun y => ih y (h y)
theorem Always.triv {α : Type} (T : Prog Bytes Y α) : Always (fun _ => True) T := by
  induction T with
  | ret a => trivial
  | ask _ f ih => exact ih
  | coin _ f ih => exact ih
theorem Always.again {α : Type} {p : α → Prop} {T : Prog Bytes Y α} (h : Always p T) {a τ} (ag : Again T a τ) : p a := by
  have e : ∀ τ, (T.run (lazy (univ Y)) τ).E (fun r => if p r.1 then 0 else 1) = 0 := by
    clear ag
    induction T with
    | ret b => intro τ; simp only [Prog.run, E_pure]; exact if_pos h
    | ask _ f ih => intro τ; simp only [Prog.run, E_bind, fun y => ih y (h y), E_const, Rat.mul_zero]
    | coin _ f ih => intro τ; simp only [Prog.run, E_bind, fun y => ih y (h y), E_const, Rat.mul_zero]
  have := (ag τ (fun _ _ e => e) _).symm.trans (e τ)
  rw [E_pure] at this
  exact Classical.byContradiction fun q => by rw [if_neg q] at this; exact absurd this (by decide)
theorem always_seed (E : Env) (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) :
    Always (fun o => o.length = l.length) (pickSeed E A μ ψ l) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (Always.triv _).bind fun _ _ => (Always.triv _).bind fun _ _ => ih.bind fun _ e => congrArg (· + 1) e
theorem ph_mapM {α : Type} : ∀ {o : List (Option α)} {l : List α}, o.mapM id = some l → l.length = o.length
  | [], _, h => by cases h; rfl
  | none :: _, _, h => by simp at h
  | some a :: o, l, h => by
    rw [List.mapM_cons] at h
    cases q : o.mapM id with
    | none => rw [q] at h; cases h
    | some r => rw [q] at h; cases h; exact congrArg (· + 1) (ph_mapM q)
theorem picks_len {E A R cs wh μ ψ I L τ} (h : Again (picksOf E A R cs wh μ ψ I) (some L) τ) : L.length = 2 * (nonces I).length := by
  have fl : ∀ l : List (Sig.NP Int × Sig.NP Int), (flatP l).length = 2 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => unfold flatP at ih ⊢; rw [List.flatMap_cons, List.length_append, ih]; simp only [List.length_cons, List.length_nil]; omega
  have : Always (fun o => ∀ L, o = some L → L.length = 2 * (nonces I).length) (picksOf E A R cs wh μ ψ I) :=
    (always_seed ..).bind fun o e L q => by
      obtain ⟨l, q1, rfl⟩ := Option.map_eq_some_iff.1 q
      rw [fl, ph_mapM q1, e]; simp
  exact this.again h L rfl

theorem Phs.used {R : RProc K} (h : Phs c x σ z R rid k cs P') {a : Nat} :
    a ∈ P'.phases.flatMap (·.I) ↔ ∃ κ ∈ σ.lau, κ.1 = rid ∧ a ∈ κ.2.2.1 := by
  refine ⟨fun q => ?_, fun ⟨κ, l1, l2, l3⟩ => ?_⟩
  · obtain ⟨φ, q1, q2⟩ := List.mem_flatMap.1 q
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 q1
    have lt : t < (σ.lau.filter (·.1 = rid)).length := h.2.1 ▸ (List.getElem?_eq_some_iff.1 ht).1
    have mem := List.mem_filter.1 (List.getElem_mem lt)
    exact ⟨_, mem.1, by simpa using mem.2, (h.2.2 t _ φ (List.getElem?_eq_getElem lt) ht).head.1 ▸ q2⟩
  · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 (show κ ∈ σ.lau.filter (·.1 = rid) from List.mem_filter.2 ⟨l1, by simpa using l2⟩)
    have lt : t < P'.phases.length := h.2.1 ▸ (List.getElem?_eq_some_iff.1 ht).1
    exact List.mem_flatMap.2 ⟨_, List.getElem_mem lt, (h.2.2 t κ _ ht (List.getElem?_eq_getElem lt)).head.1 ▸ l3⟩

theorem back_ideal (H : RInv c s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) (J : List Nat) (j : Nat) :
    RInv c s x { σ with ret := (back J j).map (ρ.rid, Q.i, ·) ++ σ.ret }
      (z.pw (z.w.1.put (σ.proc ρ.rid Q.i) { P' with unused := returns (P'.phases.flatMap (·.I)) P'.unused J j })) := by
  have I := H.inv
  have lt := (List.getElem?_eq_some_iff.1 St.up.here).1
  generalize eW : z.w.1.put (σ.proc ρ.rid Q.i) { P' with unused := returns (P'.phases.flatMap (·.I)) P'.unused J j } = W
  have g1 : ∀ h : Nat, W.procs[h]? = if σ.proc ρ.rid Q.i = h then
      some { P' with unused := returns (P'.phases.flatMap (·.I)) P'.unused J j } else z.w.1.procs[h]? := fun h => by
    rw [← eW]; show (List.set _ _ _)[h]? = _
    split
    · rename_i e; subst e; exact List.getElem?_set_self lt
    · exact List.getElem?_set_ne ‹_›
  have g2 : W.tags = z.w.1.tags := by rw [← eW]; rfl
  have T : PStep s s σ { σ with ret := (back J j).map (ρ.rid, Q.i, ·) ++ σ.ret } z.w.1 W := by
    refine ⟨rfl, fun Q a => ⟨Q, a, rfl⟩, fun Q a => ⟨Q, a, rfl⟩, rfl, fun _ a => a, fun _ a => .inl a, rfl, rfl, fun _ a => a, List.prefix_rfl,
      fun _ _ e => e, by rw [← eW]; rfl, by rw [← eW]; exact List.length_set .., fun h R' a => ?_, fun _ a => g2 ▸ a,
      by rw [← eW]; exact fun _ a => a, by rw [← eW]; exact ⟨fun _ a => a, fun _ a => a⟩, fun _ a => List.mem_append_right _ a⟩
    rw [g1]; split
    · rename_i e; subst e; cases St.up.here.symm.trans a
      exact ⟨_, _, rfl, fun r => absurd St.rdy r⟩
    · exact ⟨_, _, a, fun _ => ⟨rfl, rfl⟩⟩
  have M := T.mono (x := x)
  have new : ∀ r i a, (r, i, a) ∈ (back J j).map (ρ.rid, Q.i, ·) ++ σ.ret ↔ (r = ρ.rid ∧ i = Q.i ∧ a ∈ back J j) ∨ (r, i, a) ∈ σ.ret :=
    fun r i a => by
      rw [List.mem_append, List.mem_map]
      exact or_congr_left ⟨fun ⟨b, q1, q2⟩ => by cases q2; exact ⟨rfl, rfl, q1⟩, fun ⟨q1, q2, q3⟩ => ⟨a, q3, by rw [q1, q2]⟩⟩
  refine H.ideal T rfl (I.pstep T ?pt (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b => absurd b a) ?rdy
    (fun _ _ a => .inl a) ⟨I.lau.1, I.lau.2.1, fun _ a => .inl a⟩ (fun _ _ _ a => .inl a) (fun _ _ _ _ _ a => .inl (by rw [← eW] at a; exact a))
    fun r i a q => ((new r i a).1 q).symm.imp_right fun ⟨q1, q2, _⟩ => by rw [q1, q2]; exact St.fin)
  case pt =>
    intro r i R₂ a hs
    replace a : W.procs[σ.proc r i]? = some R₂ := a
    rw [g1] at a; rw [g2]; split at a
    · rename_i q
      cases a
      exact I.ptags r i P' (q ▸ St.up.here) hs
    · exact I.ptags r i _ a hs
  case rdy =>
    intro R a b R' R'' cm' k' t p1 p2 cu f hb' e1 e2 ph
    rw [g1] at p2; split at p2
    · rename_i e3
      obtain ⟨rfl, rfl⟩ := St.own I t (I.fin _ _ f).1 e3.symm
      cases St.up.here.symm.trans p1; cases p2
      refine ⟨fun u => ?_, ph.2.1, fun t' κ' φ' u' v => (M.phIdeal (ph.2.2 t' κ' φ' u' v) fun _ => rfl).congr ⟨rfl, rfl, rfl, rfl⟩⟩
      have old := ph.1 u
      have us := ph.used (a := u)
      unfold Had at old ⊢
      show u ∈ returns _ _ _ _ ↔ (_ ∨ (_, _, u) ∈ _ ++ _) ∧ ∀ κ ∈ σ.lau, _
      rw [new]; unfold returns
      rw [List.mem_append, List.mem_filter, decide_eq_true_eq, us]
      refine ⟨fun q => q.elim (fun q => let w := old.1 q; ⟨w.1.imp_right .inr, w.2⟩) fun ⟨q1, q2, _⟩ =>
        ⟨.inr (.inl ⟨rfl, rfl, q1⟩), fun κ l1 l2 l3 => q2 ⟨κ, l1, l2, l3⟩⟩, fun ⟨q1, q2⟩ => ?_⟩
      by_cases e : u ∈ P'.unused
      · exact .inl e
      · rcases q1 with q1 | q1 | q1
        · exact absurd (old.2 ⟨.inl q1, q2⟩) e
        · exact .inr ⟨q1.2.2, fun ⟨κ, l1, l2, l3⟩ => q2 κ l1 l2 l3, e⟩
        · exact absurd (old.2 ⟨.inr q1, q2⟩) e
    · rename_i e3
      cases p1.symm.trans p2
      refine ⟨fun u => (ph.1 u).trans (and_congr_left fun _ => or_congr_right ?_), ph.2.1,
        fun t' κ' φ' u' v => M.phIdeal (ph.2.2 t' κ' φ' u' v) fun _ => rfl⟩
      show _ ↔ (_, _, u) ∈ _ ++ _
      rw [new]
      exact ⟨.inr, fun q => q.resolve_left fun ⟨q1, q2, _⟩ => e3 (by rw [q1, q2])⟩

theorem free_tri (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (hd : P.dead = false) {t : Nat} (hφ : P.phases[t]? = some φ)
    (ho : φ.over = false) (hn : P.cs ≠ none) (j : Nat) (a : List FP) :
    Tri c (Lost c.U) (rfree s h P t φ j a) (sFree σ h (eraseP P) t φ j a) x z (Rel c) := by
  have pi := H.procs P (List.mem_of_getElem? hP)
  have mem := List.mem_of_getElem? hφ
  have ne := List.ne_nil_of_mem mem
  obtain ⟨rid, hr⟩ : ∃ rid, P.rid = some rid := by
    cases e : P.rid with
    | some rid => exact ⟨rid, rfl⟩
    | none => exact absurd (pi.idle e hd).2.2.2.2.2.2.2.2.2.2.1 ne
  obtain ⟨cs, k, hc, hk⟩ : ∃ cs k, P.cs = some cs ∧ P.hd.kh = some k := by
    by_cases td : P.t.dead P.i = true
    · exact absurd (pi.dead_t td) hn
    obtain ⟨P₀, u, ρ₀, a1, -, -, -, a5⟩ := pi.live rid hr hd (by simpa using td)
    rcases a5 with rfl | ⟨⟨b1, -, -, -, cm, -, -, e⟩, -⟩
    · exact absurd (H.inv.toInv0.says a1).fresh.2.2.2.2 ne
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (pi.static.kh (by rw [e]; show P₀.hd.kind ≠ _; rw [b1]; nofun)).1
      exact ⟨_, k, by rw [e], hk⟩
  obtain ⟨Q, m, ρ, P', cm, He⟩ := here_of H hP hd hr hc hk (.inr ne)
  have bg := (He.phases φ mem).1
  unfold rfree sFree
  dsimp only
  by_cases e1 : 2 * (nonces φ.I).length ≤ j
  · rw [if_pos e1, if_pos e1]
    exact Tri.ret ⟨rfl, H.setPh hP hc He.len hφ _ (by exact ⟨rfl, rfl⟩) _ (fun _ a => .inl a) fun r k' a1 a2 => by
      cases hr.symm.trans a1; exact ⟨bg, nofun⟩⟩
  rw [if_neg e1, if_neg e1]
  by_cases r3 : φ.r = 3
  case neg => rw [if_pos r3, if_pos r3]; exact Tri.ret ⟨rfl, H⟩
  rw [if_neg (not_not_intro r3), if_neg (not_not_intro r3)]
  obtain ⟨pcs, b1, -, -, pub, b5⟩ := (He.phases φ mem).2 ho
  obtain ⟨sn, l⟩ := b5 (by omega)
  obtain ⟨q1, q2, -, -, q7, -⟩ := He.eqs
  obtain ⟨φ', a', b, -⟩ := He.partySlot.phase l He.hrid.symm
  have el : φ'.cs.length = 3 := by
    rw [r3] at sn; obtain ⟨u, e, -⟩ := sn
    have := (b.kept 2).1 (by rw [q1, e]; rfl); have := b.len.1; omega
  have hp := b.pub.hpick; rw [if_pos (by omega)] at hp
  have h1 : φ'.I = φ.I := b.head.1
  have eo : z.w.2.1.out (σ.num ρ.rid) P'.i = P.out := by
    rw [He.partySlot.pi, ← q7]; exact He.partySlot.cur.out (by rw [He.partySlot.hcs.1]; nofun)
  have hD := pdoes_free (c := c) (u := z.w.2) He.partySlot.up a' (j := j) ⟨el, by rw [picks_len hp]; exact Nat.lt_of_not_le e1⟩ a
  have R := back_ideal H He.partySlot φ.I j
  rw [eo, h1, q1, He.hrid] at hD; rw [q1, He.hrid] at R
  rw [show (eraseP P).rid.getD (fun _ => 0) = rid by rw [show (eraseP P).rid = some rid from hr]; rfl]
  by_cases e2 : a = E2E.keyOf P.out (phNo φ.I) j
  · rw [if_pos e2, if_pos e2] at hD; rw [if_pos e2]
    refine ph_does hD (Tri.ret ⟨rfl, R.setPh hP hc He.len hφ _ (by exact ⟨rfl, rfl⟩) _ (fun u q => ?_) fun r k' a1 a2 => ?_⟩)
    · refine (List.mem_append.1 q).imp_right fun q r e => ?_
      cases hr.symm.trans e
      exact List.mem_append_left _ (List.mem_map.2 ⟨u, (List.mem_filter.1 q).1, rfl⟩)
    · cases hr.symm.trans a1; exact ⟨bg, nofun⟩
  · rw [if_neg e2, if_neg e2] at hD; rw [if_neg e2]
    exact ph_does hD (Tri.ret ⟨rfl, H.drop hP⟩)

theorem keeps_free' (c : Cx) (h t j : Nat) (a : List FP) : Keeps (K := K) c (.free h t j a) := fun s x σ z H => by
  unfold rstep sstep0; dsimp only
  have e : σ.w.procs[h]? = (s.procs[h]?).map eraseP := by rw [H.shadow]; exact List.getElem?_map
  rw [e]
  cases hP : s.procs[h]? with
  | none => exact Tri.ret ⟨rfl, H⟩
  | some P =>
    show Tri c _ (match (P.phases[t]?).map (P, ·) with | some (P, φ) => _ | none => _)
      (match (P.phases[t]?).map (eraseP P, ·) with | some (P, φ) => _ | none => _) x z _
    cases hφ : P.phases[t]? with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some φ =>
      show Tri c _ (if P.dead ∨ φ.over ∨ P.cs = none then _ else _) (if P.dead ∨ φ.over ∨ P.cs = none then _ else _) x z _
      split
      · exact Tri.ret ⟨rfl, H⟩
      · rename_i q
        exact free_tri H hP (by simpa using fun e => q (.inl e)) hφ (by simpa using fun e => q (.inr (.inl e))) (fun e => q (.inr (.inr e))) j a

end E2E.TR
