import Model.AR.FmA
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {cur cur' : Option (RProc K)} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K}
  {P Q : RProc K} {m : Inner} {hs : List Nat} {ρ : Rec K}

structure Moved (R : Par) (ω : Om) (p : Pin) (t : RunSt) (ω' : Om) (p' : Pin) (t' : RunSt) : Prop where
  keep : ∀ u, p.s u = true → p'.s u = true ∧ ∀ n, ω'.1 (u.1, u.2.1, u.2.2.1, u.2.2.2, n) = ω.1 (u.1, u.2.1, u.2.2.1, u.2.2.2, n) ∧
    ω'.2.1 (u.1, u.2.1, u.2.2.1, u.2.2.2, n) = ω.2.1 (u.1, u.2.1, u.2.2.1, u.2.2.2, n)
  back : ∀ u, p'.s u = true → u.2.2.1 ∈ R.hon R.places → u.2.2.2 ∈ R.hon R.places → u.2.2.1 ≠ u.2.2.2 → p.s u = true
  blk : ∀ i, p.b i = true → p'.b i = true ∧ ∀ a n, ω'.2.2 (i, a, n) = ω.2.2 (i, a, n)
  join : t'.join = t.join
  idle : ∀ i, t.join i = none → p'.b i = p.b i ∧ t'.tr i = t.tr i ∧ t'.dead i = t.dead i
theorem Moved.refl (R ω p t) : Moved R ω p t ω p t :=
  ⟨fun _ h => ⟨h, fun _ => ⟨rfl, rfl⟩⟩, fun _ h _ _ _ => h, fun _ h => ⟨h, fun _ _ => rfl⟩, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
def EngMove (z z' : RW K) : Prop := ∀ (n : Nat) R ω p t, z.w.2.2.2[n]? = some (some (R, ω, p, t)) →
  ∃ ω' p' t', z'.w.2.2.2[n]? = some (some (R, ω', p', t')) ∧ Moved R ω p t ω' p' t'
theorem EngMove.of_eq (h : z'.w.2.2.2 = z.w.2.2.2) : EngMove z z' := fun _ R ω p t e => ⟨ω, p, t, h ▸ e, .refl R ω p t⟩
theorem planS_slot (B : Ground c s x σ) (h : Q ∈ σ.two) {l rid e} (he : e ∈ planS c.U l x.1 Q rid) : ∃ u : Kx × Lab × Id × Id,
    (e.2 = .p u.1 u.2.1 u.2.2.1 u.2.2.2 ∨ e.2 = .q u.1 u.2.1 u.2.2.1 u.2.2.2) ∧ Reads Q.i (kix l x.1 Q) u ∧
    u.2.2.1 ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places ∧ u.2.2.2 ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places ∧ u.2.2.1 ≠ u.2.2.2 := by
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
  obtain ⟨ha, hc⟩ := List.mem_filter.1 ha
  obtain ⟨f1, f2, f3⟩ := B.far_others h ha
  obtain ⟨P, u, ρ, co, _, eq⟩ := B.two Q h
  have me : Q.i ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places := by
    have st := (B.toBase.says co).static; rw [eq]; exact tw_mem_hon.2 ⟨st.place, st.hon⟩
  have fr : far Q.i a ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places := tw_mem_hon.2 ⟨(List.mem_filter.1 f1).1, by simpa using hc⟩
  refine ⟨(kix l x.1 Q (far Q.i a), a.2), ?_, ⟨f2, rfl⟩, ?_, ?_, f3⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · unfold far at fr; split at fr
    · rename_i q; exact q ▸ me
    · exact fr
  · unfold far at fr; split at fr
    · exact fr
    · rename_i q; exact (f2.resolve_left q) ▸ me
theorem Same.gam_grow (h : Same x z) (h' : Same y z') (g : Grow x y) {k : GK K} {v} (hk : hid k.2 = true) (e : look z.Γ k = some v) :
    look z'.Γ k = some v := by
  have q := (h.gamE _ _ hk).symm.trans e
  refine (h'.gamE _ _ hk).trans ?_
  cases a : valAt x.1 k.1 k.2 with
  | some u => unfold seenAt at q ⊢; rw [g.val a]; rwa [a] at q
  | none =>
    obtain ⟨b1, b2, _⟩ := h.early k.1 k.2 (by unfold seenAt at q; rw [a] at q; exact Option.isSome_iff_exists.2 ⟨_, q⟩)
    exact g.early _ _ _ b1 b2 q

structure SameG (σ σ' : Sh K) : Prop where
  two : σ'.two = σ.two
  alts : σ'.alts = σ.alts
  blk : σ'.blk = σ.blk
  rest : σ'.rest = σ.rest
  burnt : σ'.burnt = σ.burnt
  hs : σ'.hs = σ.hs
theorem planB_slot (B : Base c s x) {u w} (co : Core c s x P u ρ) (hw : w ∈ planB x.1 ρ) : ∃ a, w.2 = .b P.i a := by
  unfold planB at hw; rw [(B.says co).entry] at hw
  split at hw
  · exact ⟨_, by rw [List.mem_singleton.1 hw]; rfl⟩
  · split at hw
    · obtain ⟨d, _, rfl⟩ := List.mem_map.1 hw; exact ⟨_, rfl⟩
    · cases hw
theorem Hold.invGH (F : Hold c cur s x σ z s' y σ' z') (E : SameG σ σ') (same : Same y z') (hr : s'.rids = s.rids)
    (cnt : s.procs.countP (·.rid.isSome) ≤ s'.procs.countP (·.rid.isSome)) (hu : z'.used = z.used) (mv : EngMove z z')
    (hk : ∀ k ∈ z'.known, k ∈ z.known ∨ k ∈ z.used ∨ ((look y.1.opened k.1).isSome ∨ Hot y k.1) ∨ (∃ rid ∈ σ.burnt, OfRun k rid) ∨
      ∃ Q rid m, Two σ Q rid ∧ ∃ e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk, (c.U.par Q.hd).C (far Q.i e) = true ∧
        k = (x.1.name e.1, fcall rid m e.2.1 e.2.2.1 e.2.2.2)) : InvG c s' y σ' z' := by
  have I := F.inv; have M := F.mono; have B := I.ground; have g := M.grow
  have tw : ∀ {Q rid}, Two σ' Q rid → Two σ Q rid := fun h => ⟨E.two ▸ h.1, h.2⟩
  have pb : ∀ {P m ρ}, Open c s x σ P m ρ → planB y.1 ρ = planB x.1 ρ := fun o => let ⟨_, co⟩ := o.core; planB_grow B.toBase g co
  have hon : ∀ {R : Par} {i}, i ∈ R.hon R.places → i ∈ R.places := fun h => (tw_mem_hon.1 h).1
  have back : ∀ rid ∈ s.rids, ∀ R ω' p' t', z'.w.2.2.2[σ.num rid]? = some (some (R, ω', p', t')) → ∃ ω p t,
      z.w.2.2.2[σ.num rid]? = some (some (R, ω, p, t)) ∧ Moved R ω p t ω' p' t' := fun rid hr R ω' p' t' e => by
    obtain ⟨_, _, _, ω, p, t, _, _, a⟩ := I.ridok rid hr
    obtain ⟨ω₁, p₁, t₁, b, d⟩ := mv _ _ _ _ _ a
    rw [e] at b; cases b
    exact ⟨ω, p, t, a, d⟩
  have fr : ∀ {k : GK K}, (∃ Q rid m, Two σ Q rid ∧ ∃ e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk, (c.U.par Q.hd).C (far Q.i e) = true ∧
      k = (x.1.name e.1, fcall rid m e.2.1 e.2.2.1 e.2.2.2)) → ∃ Q rid m, Two σ' Q rid ∧ ∃ e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk,
      (c.U.par Q.hd).C (far Q.i e) = true ∧ k = (y.1.name e.1, fcall rid m e.2.1 e.2.2.1 e.2.2.2) :=
    fun ⟨Q, rid, m, a, e, b, d, f⟩ => ⟨Q, rid, m, M.twoM a, e, b, d, by rw [g.name (B.calls_lt a.1 e b)]; exact f⟩
  refine { alts := ⟨E.alts ▸ Nat.le_trans I.alts.1 (Nat.mul_le_mul_left _ cnt), fun e he => ?_, fun Q rid q j hj hc => ?_⟩
           eng := fun Q rid q => ?_, pins := fun rid h R ω' p' t' e => ?_, blk := fun rid i l h => ?_
           blk_of := fun P m ρ o r b => ?_, wides := fun P m ρ o r => ?_, used := fun k h => ?_, known := fun k h => ?_
           taught := ⟨fun rid b k u o => M.known _ (I.taught.1 rid (E.burnt ▸ b) k (hu ▸ u) o),
             fun rid i a l u v e he q => M.known _ (I.taught.2 rid i a l (F.aud' u) (E.blk ▸ v) e he q)⟩ }
  · refine (I.alts.2.1 e (E.alts ▸ he)).imp_right fun ⟨Q, j, a, b, d, f⟩ => ?_
    obtain ⟨P, u, ρ, sy, co, r2, _, eq⟩ := B.two_says a
    obtain ⟨P₀, _, _, _, st, ku, _, e2, _, e4, _⟩ := co.two_inv B.toBase r2
    have lt : Q.pk j < x.1.names.length := by
      obtain ⟨_, _, nw⟩ := ku.new
      have d' : j ∈ P₀.cts.map (·.1) := by rw [st.cts_places, e2, e4]; rw [eq] at d; exact d
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 d'
      rw [eq]; exact (nw w hw).1
    exact ⟨Q, j, M.twoM a, by rw [g.name lt]; exact b, d, f⟩
  · rw [E.alts, M.pkTwo B (tw q).1 hj, I.alts.2.2 Q rid (tw q) j hj hc]
    exact and_congr_right fun k => not_congr (trueKey_iff B g F.base.sound (tw q) hj k hc).symm
  · obtain ⟨a, ω, p, t, b, d, e⟩ := I.eng Q rid (tw q)
    obtain ⟨ω', p', t', b', v⟩ := mv _ _ _ _ _ b
    rw [M.num B a.1, E.alts, E.rest, planS_grow B g (tw q).1, hu]
    refine ⟨M.runAt B a, ω', p', t', b', fun u r h1 h2 ne => (v.keep u (d u ((reads_grow B g (tw q).1 _ (hon h1) (hon h2) ne).1 r) h1 h2 ne)).1,
      fun w hw => ?_⟩
    obtain ⟨f1, val, f2, f3, f4⟩ := e w hw
    obtain ⟨u, sl, r, h1, h2, ne⟩ := planS_slot B (tw q).1 hw
    have k := (v.keep u (d u r h1 h2 ne)).2
    refine ⟨f1, val, I.same.gam_grow same g (planS_hid hw) f2, ?_, f4⟩
    rcases sl with sl | sl <;> rw [sl] at f3 ⊢
    · exact fun n => (k n).1.trans (f3 n)
    · exact fun n => (k n).2.trans (f3 n)
  · rw [hr] at h; rw [M.num B h] at e
    obtain ⟨ω, p, t, a, v⟩ := back rid h R ω' p' t' e
    obtain ⟨g1, g2⟩ := I.pins rid h R ω p t a
    rw [E.hs, E.alts, v.join]
    refine ⟨fun u pu h1 h2 ne => ?_, fun i => ⟨(g2 i).1, fun j => ?_⟩⟩
    · obtain ⟨Q', q', r⟩ := g1 u (v.back u pu h1 h2 ne) h1 h2 ne
      obtain ⟨_, _, _, _, a', _⟩ := I.eng Q' rid q'
      rw [a] at a'; cases a'
      exact ⟨Q', M.twoM q', (reads_grow B g q'.1 _ (hon h1) (hon h2) ne).2 r⟩
    · obtain ⟨b1, b2, b3⟩ := v.idle i j; rw [b1, b2, b3]; exact (g2 i).2 j
  · obtain ⟨⟨P, m, ρ, o, a1, a2, a3, a4⟩, b⟩ := I.blk rid i l (E.blk ▸ h)
    obtain ⟨_, co⟩ := o.core
    have hr' : rid ∈ s.rids := a1 ▸ (B.toBase.says co).rid.2.1
    refine ⟨⟨P, m, ρ, F.opn o, a1, a2, a3, by rw [pb o]; exact a4⟩, fun R ω' p' t' e w hw => ?_⟩
    rw [M.num B hr'] at e
    obtain ⟨ω, p, t, a, v⟩ := back rid hr' R ω' p' t' e
    obtain ⟨f1, f2, val, f3, f4, f5⟩ := b R ω p t a w hw
    refine ⟨hu ▸ f1, (v.blk i f2).1, val, I.same.gam_grow same g (planB_hid (a4 ▸ hw)) f3, ?_, E.rest ▸ f5⟩
    obtain ⟨d, sl⟩ := planB_slot B.toBase co (a4 ▸ hw)
    rw [a2] at sl
    rw [sl] at f4 ⊢; exact fun n => ((v.blk i f2).2 d n).trans (f4 n)
  · rw [E.blk, pb (F.opn' o)]; exact I.blk_of P m ρ (F.opn' o) r (E.burnt ▸ b)
  · rw [pb (F.opn' o), hu]
    obtain ⟨_, co⟩ := (F.opn' o).core
    have hr' := (B.toBase.says co).rid.2.1
    refine fun w hw => ⟨(I.wides P m ρ (F.opn' o) r w hw).1, fun R ω' p' t' e => ?_⟩
    rw [M.num B hr'] at e
    obtain ⟨ω, p, t, a, v⟩ := back _ hr' R ω' p' t' e
    obtain ⟨f2, val, f3, f4, f5⟩ := (I.wides P m ρ (F.opn' o) r w hw).2 R ω p t a
    refine ⟨(v.blk _ f2).1, val, I.same.gam_grow same g (planB_hid hw) f3, ?_, E.rest ▸ f5⟩
    obtain ⟨d, sl⟩ := planB_slot B.toBase co hw
    rw [sl] at f4 ⊢; exact fun n => ((v.blk _ f2).2 d n).trans (f4 n)
  · refine (I.used k (hu ▸ h)).imp (fun a => ⟨M.known _ a.1, a.2.imp (·.grow g) fr⟩) ?_
    rintro (⟨Q, rid, a, b⟩ | a | ⟨P, m, ρ, o, a, b⟩)
    · exact .inl ⟨Q, rid, M.twoM a, by rw [E.alts, planS_grow B g a.1]; exact b⟩
    · exact .inr (.inl (E.blk ▸ a))
    · exact .inr (.inr ⟨P, m, ρ, F.opn o, a, by rw [pb o]; exact b⟩)
  · rw [hu, E.burnt]
    rcases hk k h with a | a | a | a | a
    · rcases I.known k a with a | a | a | a
      · exact .inl a
      · exact .inr (.inl (a.imp (twSome (g.opened _)) (·.grow g)))
      · exact .inr (.inr (.inl a))
      · exact .inr (.inr (.inr (fr a)))
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr (.inl a))
    · exact .inr (.inr (.inr (fr a)))
theorem Hold.invG (F : Hold c cur s x σ z s' y σ' z') (E : SameG σ σ') (same : Same y z') (hr : s'.rids = s.rids)
    (cnt : s.procs.countP (·.rid.isSome) ≤ s'.procs.countP (·.rid.isSome)) (hu : z'.used = z.used) (mv : EngMove z z')
    (hk : ∀ k ∈ z'.known, k ∈ z.known ∨ k ∈ z.used ∨ (look y.1.opened k.1).isSome ∨ (∃ rid ∈ σ.burnt, OfRun k rid) ∨
      ∃ Q rid m, Two σ Q rid ∧ ∃ e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk, (c.U.par Q.hd).C (far Q.i e) = true ∧
        k = (x.1.name e.1, fcall rid m e.2.1 e.2.2.1 e.2.2.2)) : InvG c s' y σ' z' :=
  F.invGH E same hr cnt hu mv fun k h => (hk k h).imp_right (·.imp_right (·.imp_left .inl))

end E2E.AR
