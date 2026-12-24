import Model.TR.PhJ
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid nm : Y} {cs : List Common} {k : Key} {cm : Common}

theorem ph_again_one {α : Type} {T : Prog Bytes Y α} {a b : α} {τ} (h : Again T a τ) (h' : Again T b τ) : a = b := by
  have := (h τ fun _ _ e => e).symm.trans (h' τ fun _ _ e => e) fun r => if r.1 = a then 1 else 0
  simp only [E_pure, if_true] at this
  exact Classical.byContradiction fun e => by rw [if_neg (Ne.symm e)] at this; exact absurd this (by decide)
theorem pub_le {hd κ p q a a' μ μ'} (ok : (c.U.par hd).Ok) (h : PhPub c x σ hd k cs κ μ p a) (h' : PhPub c x σ hd k cs κ μ' q a')
    (le : p.length ≤ q.length) : μ = μ' ∧ p = q.take p.length ∧ (2 ≤ p.length → a = a') := by
  have e : ∀ t, t < p.length → p[t]? = q[t]? := fun t lt => by
    rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le lt le)]
    exact congrArg some (acc_unique ok (h.acc t _ (List.getElem?_eq_getElem lt)) (h'.acc t _ (List.getElem?_eq_getElem _)))
  have em := ph_again_one h.mu h'.mu
  refine ⟨em, List.ext_getElem? fun t => ?_, fun l => ?_⟩
  · rw [List.getElem?_take]; split
    · exact e t ‹_›
    · exact List.getElem?_eq_none (by omega)
  · have u := h.hpick; have v := h'.hpick
    rw [if_pos l] at u; rw [if_pos (Nat.le_trans l le)] at v
    rw [List.getD_eq_getElem?_getD] at u v; rw [e 1 l, em] at u
    exact Option.some.inj (ph_again_one u v)
theorem pm_cons {κ i r t u} (l : List ((Kap × Id × Nat) × Msg)) :
    look (((κ, i, r), u) :: l) (κ, i, t) = if r = t then some u else look l (κ, i, t) := by
  show (if _ then _ else _) = _; simp

theorem step_ideal (H : RInv c s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) {κ : Kap} (hl : κ ∈ σ.lau) (e : κ.1 = ρ.rid) {φ ψ : Phase} {t₀ : Nat}
    (hφ : P'.phases[t₀]? = some φ) (u0 : (σ.lau.filter (·.1 = ρ.rid))[t₀]? = some κ) (hb : (κ, Q.i) ∈ σ.beg) {u : Msg}
    (hn : look σ.pm (κ, Q.i, φ.cs.length) = none) (tn : Option Tn)
    (new : Mono s x σ z s x { σ with pm := ((κ, Q.i, φ.cs.length), u) :: σ.pm }
        (z.pw (pphW c z.w.1 (σ.proc ρ.rid Q.i) (σ.num ρ.rid) t₀ P' (csOf Q ++ [cm]) ψ tn)) →
      PhIdeal c x { σ with pm := ((κ, Q.i, φ.cs.length), u) :: σ.pm }
        (z.pw (pphW c z.w.1 (σ.proc ρ.rid Q.i) (σ.num ρ.rid) t₀ P' (csOf Q ++ [cm]) ψ tn)) Q P' k (csOf Q ++ [cm]) κ ψ)
    (tg : ∀ t, t ≤ ψ.cs.length ∧ t ≤ 2 → (t ≤ φ.cs.length ∧ phName ψ t = phName φ t ∧ (ψ.I, ψ.M, ψ.cs.take t) = (φ.I, φ.M, φ.cs.take t)) ∨
      (t = ψ.cs.length ∧ t = φ.cs.length + 1 ∧ tn = some (phName ψ t) ∧ u.ent = ψ.sent)) :
    RInv c s x { σ with pm := ((κ, Q.i, φ.cs.length), u) :: σ.pm }
      (z.pw (pphW c z.w.1 (σ.proc ρ.rid Q.i) (σ.num ρ.rid) t₀ P' (csOf Q ++ [cm]) ψ tn)) ∧
    Mono s x σ z s x { σ with pm := ((κ, Q.i, φ.cs.length), u) :: σ.pm }
      (z.pw (pphW c z.w.1 (σ.proc ρ.rid Q.i) (σ.num ρ.rid) t₀ P' (csOf Q ++ [cm]) ψ tn)) := by
  have I := H.inv
  have lt := (List.getElem?_eq_some_iff.1 St.up.here).1
  generalize eW : pphW c z.w.1 (σ.proc ρ.rid Q.i) (σ.num ρ.rid) t₀ P' (csOf Q ++ [cm]) ψ tn = W at new ⊢
  have g1 : ∀ h : Nat, W.procs[h]? = if σ.proc ρ.rid Q.i = h then some { P' with phases := P'.phases.set t₀ ψ } else z.w.1.procs[h]? :=
    fun h => by
    rw [← eW]; show (List.set _ _ _)[h]? = _
    split
    · rename_i e; subst e; exact List.getElem?_set_self lt
    · exact List.getElem?_set_ne ‹_›
  have g2 : ∀ t ∈ z.w.1.tags, t ∈ W.tags := fun t a => eW ▸ List.mem_append_right _ a
  have pm : ∀ a, a ≠ (κ, Q.i, φ.cs.length) → look (((κ, Q.i, φ.cs.length), u) :: σ.pm) a = look σ.pm a := fun a ne => if_neg (Ne.symm ne)
  have T : PStep s s σ { σ with pm := ((κ, Q.i, φ.cs.length), u) :: σ.pm } z.w.1 W := by
    refine ⟨rfl, fun Q a => ⟨Q, a, rfl⟩, fun Q a => ⟨Q, a, rfl⟩, rfl, fun _ a => a, fun _ a => .inl a, rfl, rfl, fun _ a => a, List.prefix_rfl,
      fun a b e => (pm a fun e' => by rw [e', hn] at e; cases e).trans e, by rw [← eW]; rfl,
      by rw [← eW]; exact List.length_set .., fun h R' a => ?_, g2, by rw [← eW]; exact fun _ a => a, by rw [← eW]; exact ⟨fun _ a => a, fun _ a => a⟩, fun _ a => a⟩
    rw [g1]; split
    · rename_i e; subst e; cases St.up.here.symm.trans a
      exact ⟨_, _, rfl, fun r => absurd St.rdy r⟩
    · exact ⟨_, _, a, fun _ => ⟨rfl, rfl⟩⟩
  have M := T.mono (x := x)
  have pe : ∀ κ' i t v, (κ', i, t - 1) ≠ (κ, Q.i, φ.cs.length) ∨ t = 0 →
      PEnt { σ with pm := ((κ, Q.i, φ.cs.length), u) :: σ.pm } κ' i t v → PEnt σ κ' i t v := fun κ' i t v ne a => by
    unfold PEnt at *; split
    · rename_i q; rwa [if_pos q] at a
    · rename_i q; rw [if_neg q] at a; obtain ⟨w, a, b⟩ := a; exact ⟨w, pm _ (ne.resolve_right q) ▸ a, b⟩
  have idx : ∀ t' : Nat, (σ.lau.filter (·.1 = ρ.rid))[t']? = some κ → t₀ = t' := fun t' a => av_idx (I.lau.1.filter _) a u0
  refine ⟨H.ideal T rfl (I.pstep T ?pt (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b => absurd b a) ?rdy
    (fun _ _ a => .inl a) ⟨I.lau.1, I.lau.2.1, fun _ a => .inl a⟩ (fun κ' i t a => ?pm) fun _ _ _ _ _ a => .inl (by rw [← eW] at a; exact a)), M⟩
  case pm =>
    by_cases e1 : (κ', i, t) = (κ, Q.i, φ.cs.length)
    · cases e1; exact .inr ⟨hl, hb⟩
    · exact .inl (pm _ e1 ▸ a)
  case pt =>
    intro r i R₂ a hs t κ' φ₂ cs' u1 u2 u3 j hj ne rr v hr hv
    replace a : W.procs[σ.proc r i]? = some R₂ := a
    replace u1 : (σ.lau.filter (·.1 = r))[t]? = some κ' := u1
    rw [g1] at a; split at a
    · rename_i q
      have q := ph_hs_inj I (a := (r, i)) (b := (ρ.rid, Q.i)) hs St.hs q.symm
      injection q with q1 q2; subst q1 q2
      cases a
      have old := I.ptags _ _ _ St.up.here hs
      have u2 : (P'.phases.set t₀ ψ)[t]? = some φ₂ := u2
      by_cases e4 : t₀ = t
      · subst e4
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hφ).1] at u2; cases u2; cases u0.symm.trans u1
        cases St.up.cs.symm.trans u3
        rcases tg rr hr with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩
        · have := g2 _ (old _ _ φ _ u0 hφ u3 j hj ne rr v ⟨a1, hr.2⟩ (pe _ _ _ _ (by
            by_cases z0 : rr = 0
            · exact .inr z0
            · exact .inl fun q => by injection q with _ q; injection q with _ q; omega) hv))
          rw [← a2, ← a3] at this; exact this
        · rw [← eW]
          refine List.mem_append_left _ ?_
          have ev : v = ψ.sent := by
            unfold PEnt at hv; rw [if_neg (by omega)] at hv
            obtain ⟨w, b1, b2⟩ := hv
            have b1 : look (_ :: _) _ = _ := b1
            rw [pm_cons, if_pos (by omega)] at b1; cases b1; exact b2.trans a4
          rw [a3, a1, List.take_length, ev, ← St.pi]
          exact mem_mkTags St.kind rfl St.link hj (St.pi ▸ ne)
      · rw [List.getElem?_set_ne e4] at u2
        exact g2 _ (old t κ' φ₂ cs' u1 u2 u3 j hj ne rr v hr (pe _ _ _ _ (.inl fun q => e4 (idx t (by injection q with q1 _; exact q1 ▸ u1))) hv))
    · rename_i q
      refine g2 _ (I.ptags r i _ a hs t κ' φ₂ cs' u1 u2 u3 j hj ne rr v hr (pe _ _ _ _ (.inl fun q' => q ?_) hv))
      have e6 : κ'.1 = r := by simpa using (List.mem_filter.1 (List.mem_of_getElem? u1)).2
      injection q' with e7 e8; injection e8 with e8 _
      rw [← e, ← e7, e6, e8]
  case rdy =>
    intro R a b R' R'' cm' k' t p1 p2 cu f hb' e1 e2 ph
    rw [g1] at p2; split at p2
    · rename_i e3
      obtain ⟨rfl, rfl⟩ := St.own I t (I.fin _ _ f).1 e3.symm
      cases St.up.here.symm.trans p1; cases p2; cases St.kh.symm.trans e2
      cases List.append_cancel_left (Option.some.inj (St.up.cs.symm.trans e1))
      refine ⟨ph.1, (List.length_set ..).trans ph.2.1, fun t' κ' φ' u' v => ?_⟩
      by_cases e4 : t₀ = t'
      · subst e4
        cases u0.symm.trans u'
        have v' : (P'.phases.set t₀ ψ)[t₀]? = some φ' := v
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hφ).1] at v'; cases v'
        exact (new M).congr ⟨rfl, rfl, rfl, rfl⟩
      · have v' : (P'.phases.set t₀ ψ)[t']? = some φ' := v
        rw [List.getElem?_set_ne e4] at v'
        exact (M.phIdeal (ph.2.2 t' κ' φ' u' v') fun _ => pm _ fun e5 => e4 (idx t' (by cases e5; exact u'))).congr ⟨rfl, rfl, rfl, rfl⟩
    · rename_i e3
      cases p1.symm.trans p2
      refine ⟨ph.1, ph.2.1, fun t' κ' φ' u' v => M.phIdeal (ph.2.2 t' κ' φ' u' v) fun _ => pm _ fun e5 => e3 ?_⟩
      have e6 : κ'.1 = b.rid := by simpa using (List.mem_filter.1 (List.mem_of_getElem? u')).2
      injection e5 with e7 e8; injection e8 with e8 _
      rw [← e, ← e7, e6, e8]

end E2E.TR
