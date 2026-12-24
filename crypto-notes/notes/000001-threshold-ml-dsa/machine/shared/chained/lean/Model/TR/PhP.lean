import Model.TR.PhK
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {nm th th' : Y} {k : Key} {cm : Common} {κ : Kap} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}

theorem PSent.partySlot (I : Inv c none s x σ z) (h : PSent c s x σ P κ k nm th th' m) :
    ∃ Q m' ρ P' cm, PPartySlot c s x σ z Q m' ρ P' cm k ∧ ρ.rid = κ.1 ∧ Twin c.U x.1 P Q := by
  obtain ⟨m₀, hs, ρ₀, R, a1, a2, a3, a4, -⟩ := h.rdy
  obtain ⟨Q, m', ρ, P', cm, St, e, tw, -⟩ := ready_partySlot (k := k) I a1 a2 a3 a4 h.key.1
  exact ⟨Q, m', ρ, P', cm, St, e, tw⟩
theorem PPartySlot.named (I : Inv c none s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) (e : κ.1 = ρ.rid) (hb : (κ, Q.i) ∈ σ.beg) :
    ∃ nm, Q.name = some nm := by
  obtain ⟨P₀, _, _, _, ρ₀, nm, _, a1, -, a3, -, -, -, a7, -⟩ := I.beg _ _ hb
  obtain ⟨_, co⟩ := a1.core'; obtain ⟨_, co'⟩ := St.top.1.core
  exact ⟨nm, (co.same_rid I.sound co' (a3.trans e)).2.1 ▸ a7⟩
theorem PPartySlot.all (I : Inv c none s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) (e : κ.1 = ρ.rid) (hl : κ ∈ σ.lau) :
    ∀ j ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).S, (κ, j) ∈ σ.beg := by
  obtain ⟨R₀, o, -, f2⟩ := I.lau.2.2 κ hl
  obtain ⟨_, co⟩ := St.top.1.core
  obtain ⟨R₁, _, r₁, co₁, -, f1, f3⟩ := I.toInv0.two_core o
  have eh : R₀.hd = Q.hd := by rw [f3]; exact (co₁.same_rid I.sound co (f1.trans e)).1
  exact eh ▸ f2
theorem acc_nil (hd : Head) (κ : Kap) : Acc c σ hd κ 0 .nil :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, (0, 0), fun _ _ => ⟨rfl, rfl⟩, fun _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem seed_tri {T : BP K γ} {k' : Msg × Sh K → M K δ} (H : RInv c s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) (e : κ.1 = ρ.rid)
    (hl : κ ∈ σ.lau) (hb : (κ, Q.i) ∈ σ.beg)
    (hk : ∀ u l W, RInv c s x { σ with pm := l } (z.pw W) → Mono s x σ z s x { σ with pm := l } (z.pw W) → look l (κ, Q.i, 0) = some u →
      u.ent = form c.E Q.out Q.share.sec (.psi κ.2.2.1 κ.2.2.2) → (∀ a b, look σ.pm a = some b → look l a = some b) →
      Tri c F T (k' (u, { σ with pm := l })) x (z.pw W) S) :
    Tri c F T ((phaseMsg σ Q.i κ 0 signed).bind k') x z S := by
  have I := H.inv
  obtain ⟨φ, a', b, d⟩ := St.phase hl e
  have h1 := b.head.1; have hM := b.head.2.1; have ad := b.head.2.2.2
  unfold phaseMsg
  cases e0 : look σ.pm (κ, Q.i, 0) with
  | some u => exact hk u σ.pm z.w.1 H (.refl ..) e0 (by rw [(b.vals 0 u e0).1 rfl, h1, hM]) fun _ _ a => a
  | none =>
    have el : φ.cs.length = 0 := Nat.eq_zero_of_not_pos fun q => by have := (b.kept 0).2 q; rw [e0] at this; cases this
    have ec : φ.cs = [] := List.length_eq_zero_iff.1 el
    have es : φ.sent = .nil := by have := b.sent; rw [el] at this; exact this
    obtain ⟨nm, hn⟩ := St.named I e hb
    have pa := ph_at (n := σ.num ρ.rid) St.kind St.par (csOf Q ++ [cm], some (φ.I, φ.M, φ.cs))
    have tk : (P'.at (wide c.U c.cap) (σ.num ρ.rid) (csOf Q ++ [cm], some (φ.I, φ.M, φ.cs))).echo z.w.1.tags .sign φ.sent (0, 0) (· = .none)
        signed = .ok signed.com.ents := by
      refine ph_judge.2 ⟨⟨⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩, es.symm⟩, fun j hj ne => ⟨rfl, ?_⟩,
        ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩, rfl⟩
      show ((wide c.U c.cap).par P'.hd).C j = true ∨ (P'.link j = true ∧ (⟨_, _, j, P'.i, _, _⟩ : PTag) ∈ _)
      rw [St.par, St.link, St.pi]
      cases q : (c.U.par Q.hd).C j with
      | true => exact .inl rfl
      | false =>
        refine .inr ⟨rfl, ?_⟩
        have hj' : j ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).S := tw_mem_hon.2 ⟨pa.2 ▸ hj, q⟩
        obtain ⟨R, _, r, R', _, S1, a1, a2, a3, -, -, a5, -⟩ := St.other I hn e (St.all I e hl j hj')
        obtain ⟨φ₁, u1, u2, u3⟩ := S1.phase hl a1.symm
        have := S1.tag I u1 u3 u2 (r := 0) ⟨Nat.zero_le _, Nat.zero_le _⟩ (v := .nil) rfl (j := Q.i)
          (a3 ▸ (tw_mem_hon.1 (St.place I)).1) (by rw [a2]; exact fun q => ne (q.symm.trans St.pi.symm))
        rw [a1, e, a2, a5] at this
        show (⟨_, _, _, _, (_, some (φ.I, φ.M, φ.cs)), _⟩ : PTag) ∈ _
        rw [h1, hM, ec]; exact this
    have eo : z.w.2.1.out (σ.num ρ.rid) P'.i = Q.out := by rw [St.pi]; exact St.cur.out (by rw [St.hcs.1]; nofun)
    have ek : z.w.2.1.key (σ.num ρ.rid) P'.i = Q.share := by rw [St.pi]; exact St.cur.key
    have hD := pdoes_r0 (u := z.w.2) St.up a' b.len.2 ad St.kind St.par el tk
      (v := form c.E Q.out Q.share.sec (.psi κ.2.2.1 κ.2.2.2)) (by rw [eo, ek, h1, hM])
    have R := step_ideal H St hl e (ψ := { φ with cs := φ.cs ++ [.nil], sent := form c.E Q.out Q.share.sec (.psi κ.2.2.1 κ.2.2.2) }) a' d hb
      (u := { ent := form c.E Q.out Q.share.sec (.psi κ.2.2.1 κ.2.2.2) }) (by rw [el]; exact e0) (some .wListed)
      (fun M => ⟨⟨h1, hM, hb, M.admits ad⟩, ⟨by simp [el], b.len.2⟩, M.phPub ⟨b.pub.mu, fun t a q => ?_, ?_⟩, ?_, fun t => ?_, fun t u q => ?_⟩)
      fun t ht => ?_
    · rw [Ph.bind_assoc]
      rw [el] at R; rw [← e] at hD
      refine ph_doesM hD ?_
      rw [← e] at R
      exact hk _ _ _ R.1 R.2 (if_pos rfl) rfl R.2.pm
    · have q : (φ.cs ++ [Common.nil])[t]? = some a := q
      rw [ec] at q
      match t, q with
      | 0, q => cases q; exact acc_nil ..
    · have := b.pub.hpick
      show if 2 ≤ (φ.cs ++ [Common.nil]).length then _ else φ.picks = []
      rw [ec] at this ⊢; exact this
    · unfold PEnt; rw [if_neg (by simp)]
      exact ⟨_, by show look (_ :: _) _ = _; rw [pm_cons, if_pos (by simp)], rfl⟩
    · show (look (_ :: _) _).isSome ↔ t < (φ.cs ++ [Common.nil]).length
      rw [pm_cons, List.length_append]
      have := b.kept t
      split
      · simp; omega
      · rw [this]; simp; omega
    · have q : look (_ :: _) _ = _ := q
      rw [pm_cons] at q; split at q
      · rename_i e2; cases q; rw [← e2, el]
        exact ⟨fun _ => by rw [← h1, ← hM], nofun, nofun⟩
      · have := (b.kept t).1 (by rw [q]; rfl); omega
    · by_cases le : t = 0
      · subst le; exact .inl ⟨Nat.zero_le _, rfl, rfl⟩
      · have e1 : t = 1 := by have := ht.1; simp [el] at this; omega
        exact .inr ⟨by simp [el, e1], by omega, by rw [e1]; rfl, rfl⟩

end E2E.TR
