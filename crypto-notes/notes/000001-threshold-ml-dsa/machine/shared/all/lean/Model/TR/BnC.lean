import Model.TR.BnB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z v : RW K} {P Q : RProc K}
  {rid : Y} {ω ω₀ : Om} {p p₀ : Pin} {t t₀ : RunSt} {ρ : Rec K} {R : Par} {m : Inner}

theorem bn_planB {b : ISt K} {e : GK K × Sl} (h : e ∈ planB b ρ) : ∃ a, e.2 = .b ρ.P.i a := by
  unfold planB at h; split at h
  · rw [List.mem_singleton.1 h]; exact ⟨_, rfl⟩
  · split at h
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 h; exact ⟨_, rfl⟩
    · cases h
theorem bn_blk (I : Inv0 c cur s x σ z) {i l} (h : look σ.blk (rid, i) = some l) {e : GK K × Sl} (he : e ∈ l) : ∃ a, e.2 = .b i a := by
  obtain ⟨P, m, ρ, o, _, rfl, _, rfl⟩ := (I.blk _ _ _ h).1
  obtain ⟨_, co⟩ := o.core
  have := bn_planB he; rwa [(I.says co).entry] at this
theorem bn_pinned (I : Inv0 c cur s x σ z) (T : Two σ P rid) (e0 : z.w.2.2.2[σ.num rid]? = some (some (R, ω, p, t))) {e : GK K × Sl}
    (he : e ∈ planS c.U σ.alts x.1 P rid) :
    match e.2 with | .p k l a b => p.s (k, l, a, b) = true | .q k l a b => p.s (k, l, a, b) = true | .b j _ => p.b j = true := by
  obtain ⟨_, ω', p', t', a, pin, _⟩ := I.eng _ _ T
  rw [e0] at a; cases a
  obtain ⟨d, _, j, b1, b2, b3, _, b4⟩ := bn_mem_plan (bn_rk I T).1 he
  have hi := (bn_rk I T).2
  have : p.s (kix σ.alts x.1 P j, d.2.1, d.2.2.1, d.2.2.2) = true := by
    rcases b3 with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact pin _ ⟨.inl g1, by simp [g1, g2]⟩ (g1 ▸ hi) (g2 ▸ b1) (by rw [g1, g2]; exact b2.symm)
    · exact pin _ ⟨.inr g2, by simp [g1, b2]⟩ (g1 ▸ b1) (g2 ▸ hi) (by rw [g1, g2]; exact b2)
  rcases b4 with rfl | rfl <;> exact this

theorem bn_fin (H : BPre c s x σ z Q rid ω₀ p₀ t₀) {j l} (nd : j ∉ l) (B : BL c x σ z rid (c.U.par Q.hd) ω₀ p₀ t₀ (j :: l) σ' v ω p t)
    {Pe : RProc K} (T : Two σ Pe rid) (ej : Pe.i = j) (hj : (look σ'.hs (rid, j)).isSome) :
    Tri c No (.ret ()) ((idl (.fin (σ'.proc rid j))).bind fun a => match a with
      | .out (.disclose w) => .get fun b => (teach σ' w ((planS c.U σ'.alts b Pe rid).filter notLate ++ (look σ'.blk (rid, j)).getD [])).bind fun _ => .ret σ'
      | _ => .fail) x v fun _ y σ₁ v₁ => y = x ∧ ∃ ω₁ p₁ t₁, BL c x σ z rid (c.U.par Q.hd) ω₀ p₀ t₀ l σ₁ v₁ ω₁ p₁ t₁ := by
  have I := H.inv
  obtain ⟨h, e⟩ := Option.isSome_iff_exists.1 hj
  obtain ⟨P', ns, J, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := B.alive j List.mem_cons_self h e
  have at' := B.at H.eng
  have hon : j ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places := by rw [← (bn_hd I H.two T).1, ← ej]; exact (bn_rk I T).2
  have st : ∀ o, (c.U.par Q.hd).step o t (.fin j) = (.disclose (view (c.U.par Q.hd).C o j J).early, { t with dead := upd t.dead j true }) :=
    fun o => by unfold Par.step; simp only [a6]; rw [if_pos ⟨H.kind, by simp [a8], a9⟩]
  rw [show σ'.proc rid j = h by unfold Sh.proc; rw [e]; rfl]
  refine Tri.bindR (Tri.idl (R := fun a w => ∃ c', a = .out (.disclose (view (c.U.par Q.hd).C (p.merge ω c') j J).early) ∧
    w = (v.w.1, v.w.2.1, v.w.2.2.1, v.w.2.2.2.set (σ.num rid) (some (c.U.par Q.hd, p.merge ω c',
      p.need (c.U.par Q.hd) t (.fin j), { t with dead := upd t.dead j true })))) fun c' => ⟨_, _, ⟨c', rfl, rfl⟩, av_ist fun f => ?_⟩) ?_
  · simp only [ctrl, a1, a2, a3, a4, a5]
    rw [av_act c.E c.cap _ _ _ c' at' j (.fin j) _ _ v.w.2.1 rfl, st]
    simp [avStrip, avKeep, coordinator, Prog.run]
  rintro _ v₁ ⟨e1, c', rfl, w⟩
  have ag : Agree j ω p t (p.merge ω c') (p.need (c.U.par Q.hd) t (.fin j)) { t with dead := upd t.dead j true } :=
    av_merge_agree (fun y q => by simp [Pin.need, q]) (fun y q => by
      simp only [Pin.need, Bool.or_eq_true, decide_eq_true_eq] at q
      exact q.imp_right fun ⟨J', g1, g2⟩ => by rw [a6] at g1; cases g1; rwa [av_keys_true a7] at g2) (fun _ => by simp [Pin.need])
      (fun i g => ⟨by simp [Pin.need, g], rfl, rfl, av_upd_ne _ _ g⟩) (fun _ q => q) (by rw [a6]; nofun)
  have sm : Same x v := B.same I.same
  have ex : v₁.x = v.x := by rw [e1]
  refine Tri.get ?_
  have eσ : σ'.alts = σ.alts ∧ σ'.blk = σ.blk ∧ σ'.rest = σ.rest := by rw [B.sh]; exact ⟨rfl, rfl, rfl⟩
  rw [ex, bn_planS sm, eσ.1, eσ.2.1]
  have val : ∀ e : GK K × Sl, ∀ a, (match e.2 with
      | .p k l a b => p₀.s (k, l, a, b) = true | .q k l a b => p₀.s (k, l, a, b) = true | .b j _ => p₀.b j = true) → Has e.2 ω₀ a →
      Has e.2 (p.merge ω c') a := fun e a q g => ag.has (by
    revert q; cases e.2 <;> intro q
    · exact (B.s_old _ q).1
    · exact (B.s_old _ q).1
    · exact (B.b_old _ q).1) (B.has q g)
  unfold teach
  refine Tri.bindR (R := fun _ v₂ => v₂ = { v₁ with known := v₂.known } ∧ ∀ k, k ∈ v₂.known ↔ k ∈ v₁.known ∨
    k ∈ ((planS c.U σ.alts x.1 Pe rid).filter notLate ++ (look σ.blk (rid, j)).getD []).map (·.1))
    (Tri.bindR (bn_teach _ _ _ fun d hd => ?_) fun _ _ q => Tri.ret ⟨rfl, q⟩) fun _ v₂ ⟨e2, kn⟩ =>
      Tri.ret ⟨rfl, p.merge ω c', p.need (c.U.par Q.hd) t (.fin j), { t with dead := upd t.dead j true }, ?_⟩
  · rw [eσ.2.2, show v₁.used = z.used by rw [e1]; exact B.rest.2.1, show v₁.Γ = z.Γ by rw [e1]; exact B.rest.2.2]
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨hd, nl⟩ := List.mem_filter.1 hd
      obtain ⟨_, ω', p', t', b1, _, b2⟩ := I.eng _ _ T
      rw [H.eng] at b1; injection b1 with b1; injection b1 with b1; injection b1 with _ b1; injection b1 with b1 _; subst b1
      obtain ⟨g1, a, g2, g3, g4⟩ := b2 d hd
      refine ⟨g1, a, g2, g4, bn_fill a7 ?_ (val d a (bn_pinned I T H.eng hd) g3)⟩
      obtain ⟨f, _, i, q1, q2, q3, q4, q5⟩ := bn_mem_plan (bn_rk I T).1 hd
      have hh := (bn_hd I H.two T).1
      rw [bn_kix I T (hh ▸ H.kind)] at q5; rw [hh] at q1; rw [ej] at q2 q3
      have q6 := q4 nl
      rcases q5 with rfl | rfl <;> exact ⟨rfl, q6, i, (tw_mem_hon.1 q1).2, q2, q3⟩
    · cases q : look σ.blk (rid, j) with
      | none => rw [q] at hd; cases hd
      | some bl =>
        rw [q] at hd
        obtain ⟨g1, g0, a, g2, g3, g4⟩ := (I.blk _ _ _ q).2 _ _ _ _ H.eng d hd
        obtain ⟨n, en⟩ := bn_blk I q hd
        exact ⟨g1, a, g2, g4, bn_fill a7 (by rw [en]) (val d a (by rw [en]; exact g0) g3)⟩
  have w2 : v₂.w = _ := (show v₂.w = v₁.w by rw [e2]).trans w
  have k1 : v₁.known = v.known := by rw [e1]
  have pr : v₂.w.1 = v.w.1 := by rw [w2]
  refine
    { sh := B.sh, hs_old := B.hs_old, hs_new := pr ▸ B.hs_new
      rest := by rw [e2, e1]; exact B.rest
      known := ⟨fun k q => (kn k).2 (.inl (k1 ▸ B.known.1 k q)), fun k q => ((kn k).1 q).elim (fun a => B.known.2 k (k1 ▸ a)) fun a => ?_⟩
      world := pr ▸ B.world
      vault := by rw [w2]; exact B.vault
      tau := by rw [w2]; exact B.tau
      old := pr ▸ B.old, new := pr ▸ B.new
      eng := by rw [w2, B.eng]; exact List.set_set ..
      s_old := fun y q => ⟨(ag.s y (B.s_old y q).1).1, fun n => ⟨((ag.s y (B.s_old y q).1).2 n).1.trans ((B.s_old y q).2 n).1,
        ((ag.s y (B.s_old y q).1).2 n).2.trans ((B.s_old y q).2 n).2⟩⟩
      s_new := fun y q => (ag.s_new y q).elim (B.s_new y) fun a => .inr ⟨_, hon, a⟩
      b_old := fun i q => ⟨(ag.blk i (B.b_old i q).1).1, fun n => ((ag.blk i (B.b_old i q).1).2 n).trans ((B.b_old i q).2 n)⟩
      tags := B.tags, join := fun i => ⟨(B.join i).1, fun q => ?_⟩, alive := fun i q h' a => ?_, done := fun i a b => ?_ }
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 a
    refine .inr (.inl ?_)
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨_, _, _, _, _, _, b2⟩ := I.eng _ _ T; exact (b2 d (List.mem_filter.1 hd).1).1
    · cases q : look σ.blk (rid, j) with
      | none => rw [q] at hd; cases hd
      | some bl => rw [q] at hd; exact ((I.blk _ _ _ q).2 _ _ _ _ H.eng d hd).1
  · have g : i ≠ j := fun g => by rw [g] at q; rw [show t.join j = none from q] at a6; cases a6
    obtain ⟨b1, b2, b3⟩ := (B.join i).2 q
    exact ⟨(ag.b i g).1.trans b1, b2, (ag.b i g).2.2.2.trans b3⟩
  · have g : i ≠ j := fun g => nd (g ▸ q)
    obtain ⟨P₁, ns', J₁, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := B.alive i (List.mem_cons_of_mem _ q) h' a
    exact ⟨P₁, ns', J₁, pr ▸ b1, b2, b3, b4, b5, b6, b7, (av_upd_ne _ _ g).trans b8, b9⟩
  · by_cases g : i = j
    · subst g
      refine ⟨fun Q' d f k q nl => (kn _).2 (.inr (List.mem_map_of_mem (List.mem_append_left _ (List.mem_filter.2 ⟨?_, nl⟩)))), fun bl d k q =>
        (kn _).2 (.inr (List.mem_map_of_mem (List.mem_append_right _ (by rw [d]; exact q))))⟩
      rwa [← bn_plan_eq I T d ((bn_hd I H.two T).1 ▸ H.kind) (f.trans ej.symm)]
    · have := B.done i a (by simp [g, b])
      exact ⟨fun Q' d f k q nl => (kn _).2 (.inl (k1 ▸ this.1 Q' d f k q nl)), fun bl d k q => (kn _).2 (.inl (k1 ▸ this.2 bl d k q))⟩

theorem bn_loop (H : BPre c s x σ z Q rid ω₀ p₀ t₀) : ∀ (l : List Id) (σ' : Sh K) (v : RW K) ω p t, l.Nodup →
    (∀ i ∈ l, i ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places) → BL c x σ z rid (c.U.par Q.hd) ω₀ p₀ t₀ l σ' v ω p t →
    Tri c No (.ret ()) (burnAll c.U c.cap rid l σ') x v fun _ y σ₁ v₁ => y = x ∧
      ∃ ω₁ p₁ t₁, BL c x σ z rid (c.U.par Q.hd) ω₀ p₀ t₀ [] σ₁ v₁ ω₁ p₁ t₁
  | [], _, _, _, _, _, _, _, B => Tri.ret ⟨rfl, _, _, _, B⟩
  | j :: l, σ', v, ω, p, t, nd, hl, B => by
    rw [List.nodup_cons] at nd
    unfold burnAll
    refine Tri.bindR (R := fun σ₁ v₁ => ∃ ω₁ p₁ t₁, BL c x σ z rid (c.U.par Q.hd) ω₀ p₀ t₀ l σ₁ v₁ ω₁ p₁ t₁) ?_
      fun σ₁ v₁ ⟨ω₁, p₁, t₁, B₁⟩ => bn_loop H l σ₁ v₁ ω₁ p₁ t₁ nd.2 (fun i h => hl i (List.mem_cons_of_mem _ h)) B₁
    unfold burn1
    rw [show σ'.two = σ.two by rw [B.sh]]
    cases f : σ.two.find? fun P => P.rid = some rid ∧ P.i = j with
    | none =>
      obtain ⟨_, Q', a, b⟩ := H.all j (hl j List.mem_cons_self)
      exact absurd (List.find?_eq_none.1 f Q' a.1) (by simp [a.2, b])
    | some Pe =>
      have g := List.find?_some f; simp only [decide_eq_true_eq] at g
      have T : Two σ Pe rid := ⟨List.mem_of_find?_eq_some f, g.1⟩
      exact Tri.bindR (bn_join H B T (g.2 ▸ List.mem_cons_self)) fun σ₁ v₁ ⟨a, _, _, _, B₁⟩ => bn_fin H nd.1 B₁ T g.2 (g.2 ▸ a)

end E2E.TR
