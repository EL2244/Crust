import Common.Channels.Proof.RealInv
/-! # The real host is the layer over real pads and real commitments -/
noncomputable section
namespace Common.Channels.Real
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop}
  {loc : τ.Id → Γ.Local} {z : Γ.Net × Table Γ} {u : Ix Γ → Part Γ} {t : Lay Γ} {l l' : Γ.Local} {i : τ.Id}

theorem Same.after (S : Same l l') (n e) {x : Act ρ ρ.V ρ.D} (hx : ∀ a, x ≠ .release a) :
    Same (l.after i n e x) (l'.after i n e x.head) := by
  cases x with
  | send a y => exact ⟨S.hist, by simp only [Local.after, Act.head, S.sent], S.used, S.got, S.dead, S.own⟩
  | commit => exact S
  | release a => exact absurd rfl (hx a)
  | follow m => exact ⟨by simp only [Local.after, Act.head, S.hist], S.sent, S.used, S.got, S.dead, S.own⟩
  | passes a =>
    cases e with
    | passed b tags past => exact ⟨by simp only [Local.after, Act.head, S.hist], S.sent, S.used, S.got, S.dead, S.own⟩
    | openings b r tags =>
      simp only [Local.after, Act.head, S.basis]
      split
      exacts [⟨by simp only [S.hist], S.sent, S.used, S.got, S.dead, S.own⟩, S]
    | _ => exact S
theorem same_update {loc' : τ.Id → Γ.Local} (S : ∀ j, Same (loc j) (loc' j)) (h : Same l l') (j) :
    Same (update loc i l j) (update loc' i l' j) := by
  by_cases e : j = i
  · subst e; simpa using h
  · simpa [update_of_ne e] using S j
theorem Inv.set {k} (I : Inv bad loc k z u) (ho : l.own = (loc i).own) (hu : ∀ c, (loc i).used c → l.used c)
    (hs : ∀ a, (loc i).sent a → l.sent a) (hg : ∀ a, (l.got a).isSome → ((loc i).own a).isSome ∨ ((loc i).got a).isSome) :
    Inv bad (update loc i l) k z u := by
  refine I.mono (fun j => ?_) (fun j => ?_) (fun j => ?_) fun j => ?_ <;> by_cases e : j = i
  all_goals first | (subst e; rw [update_self]; assumption) | rw [update_of_ne e]
  exacts [fun _ h => h, fun _ h => h, fun _ h => .inr h]
theorem Inv.after {k} (I : Inv bad loc k z u) (i n e) (x : Act ρ ρ.V ρ.D) : Inv bad (update loc i ((loc i).after i n e x)) k z u := by
  cases x with
  | send => exact I.set rfl (fun _ h => h) (fun _ h => .inl h) fun _ h => .inr h
  | release a =>
    simp only [Local.after]
    split
    · refine I.set rfl (fun _ h => h) (fun _ h => h) fun b h => ?_
      by_cases e : b = a
      · subst e; exact .inl (by simp [*])
      · exact .inr (by simpa [update_of_ne e] using h)
    · simpa using I
  | passes a => simp only [Local.after]; repeat' split
                all_goals exact I.set rfl (fun _ h => h) (fun _ h => h) fun _ h => .inr h
  | _ => exact I.set rfl (fun _ h => h) (fun _ h => h) fun _ h => .inr h
/-- The state after a commitment, on the instance that holds it. -/
theorem Inv.vow {k} (I : Inv bad loc k z u) {a} (hn : ¬ (loc i).used (ρ.ctx a.1)) (n c r y x) :
    Inv bad (update loc i ((loc i).vow n a c r)) k ({ z.1 with G := update z.1.G (ρ.ctx a.1, i, r) (some y) }, z.2)
      (update u (.com (ρ.ctx a.1) i) (.com true (update (fun r => z.1.G (ρ.ctx a.1, i, r)) r (some y), some (c, x, some r)))) := by
  have J := (I.set (i := i) (l := { loc i with used := ((loc i).vow n a c r).used }) rfl (fun _ h => .inl h) (fun _ h => h) fun _ h => .inr h).setCom
    (ρ.ctx a.1) i r y (o := some (c, x, some r)) ⟨fun _ => by simp [Local.vow], fun b h cm r' e o => absurd
      (e ▸ I.used i b (.inl (by simp only [update_self] at o; rw [o]; rfl))) hn⟩
  refine ⟨J.named, J.tag, fun c' j => ?_, fun v => ?_, fun v => ?_, fun j b => ?_⟩
  · obtain ⟨o, h1, h2⟩ := J.com c' j
    refine ⟨o, h1, ?_⟩
    by_cases e : j = i
    · subst e
      simp only [update_self] at h2 ⊢
      refine ⟨h2.1, fun b h cm r' e o' => ?_⟩
      by_cases e' : b = a
      · subst e' e
        simp only [update_self, Local.vow, Option.some.injEq, Prod.mk.injEq, Part.com.injEq, true_and] at h1 o'
        exact ⟨x, by rw [← h1.2, o'.2.1, o'.2.2]⟩
      · exact h2.2 b h cm r' e (by simpa [Local.vow, update_of_ne e'] using o')
    · simpa [update_of_ne e] using h2
  · obtain ⟨m, h1, h2⟩ := J.padV v
    exact ⟨m, h1, fun j hj => by by_cases e : j = i <;> simpa [e, Local.vow] using h2 j hj⟩
  · obtain ⟨m, h1, h2⟩ := J.padD v
    exact ⟨m, h1, fun j hj => by by_cases e : j = i <;> simpa [e, Local.vow] using h2 j hj⟩
  · by_cases e : j = i
    · subst e
      by_cases e' : b = a
      · subst e'; simp [Local.vow]
      · simp only [Local.vow, update_self, update_of_ne e']; exact fun h => .inl (I.used j b h)
    · rw [update_of_ne e]; exact I.used j b
abbrev Out (bad : τ.Id → Prop) (loc : τ.Id → Γ.Local) (t : Lay Γ) (i : τ.Id) (r : (Γ.Msg × Γ.Local) × Γ.Net × Table Γ)
    (r' : (Γ.Msg × Lay Γ) × (Ix Γ → Part Γ)) : Prop := r.1.1 = r'.1.1 ∧ (∀ j, Same (update loc i r.1.2 j) (r'.1.2.loc j)) ∧
  r'.1.2.cur = t.cur ∧ Inv bad (update loc i r.1.2) r'.1.2.named r.2 r'.2
theorem emit_cp (hi : ¬ bad i) (S : ∀ j, Same (loc j) (t.loc j)) (I : Inv bad loc t.named z u) (n e) (x : Act ρ ρ.V ρ.D) :
    Cp (Out bad loc t i) (lawWith (tabH bad (some i)) (emit i n e (loc i) x) z)
      (lawWith (par part') (t.emit bad false i n e x) u) := by
  have stay : Cp (Out bad loc t i) (.pure ((.none, loc i), z)) (.pure ((.none, t), u)) :=
    Coupled.pure ⟨rfl, by simpa using S, rfl, by simpa using I⟩
  have plain {x : Act ρ ρ.V ρ.D} (hx : ∀ a, x ≠ .release a) : Cp (Out bad loc t i) (.pure ((.none, (loc i).after i n e x), z))
      (.pure ((.none, { t with loc := update t.loc i ((t.loc i).after i n e x.head) }), u)) :=
    Coupled.pure ⟨rfl, same_update S ((S i).after n e hx), rfl, I.after i n e x⟩
  cases x with
  | send a y =>
    simp only [emit, Lay.emit, (S i).sent, (S i).hist]
    split_ifs with hc
    swap
    · exact stay
    obtain ⟨m, h1, h2⟩ := I.padV (a, (loc i).hist n)
    have hm : m i = none := by_contra fun h => hc.2 (h2 i (Option.isSome_iff_ne_none.2 h))
    rw [via_corrupt, pure_bind, lawWith_map, lawWith_seq, law_oneOp, h1, part', Pads.real,
      if_pos ⟨mem_filter.2 ⟨hc.1.1, hi⟩, hm⟩, PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.map]
    refine (zeroShare_cp _ _ _ hi unif_pad a.2 z).bind ?_
    rintro ⟨w, N, T⟩ ⟨w', _⟩ ⟨h3, rfl, rfl, h4⟩
    simp only [comp_apply]
    rw [lawWith_seq, law_oneOp, update_self, part', Pads.real, PMF.pure_map, PMF.pure_map, PMF.pure_bind, update_idem]
    refine Coupled.pure ⟨?_, same_update S ((S i).after n e (x := .send a y) nofun), rfl,
      (I.after i n e (.send a y)).setV (a, (loc i).hist n) h4 (m := update m i (some (y + w'))) fun j hj => ?_⟩
    · simp only [update_self, Option.getD_some, ← I.named] at h3 ⊢
      rw [h3, add_assoc, add_comm w']
    · by_cases e : j = i
      · subst e; simp [Local.after]
      · simpa [update_of_ne e] using h2 j (by simpa [update_of_ne e] using hj)
  | commit a δ =>
    simp only [emit, Lay.emit, (S i).used, (S i).hist]
    split_ifs with hc
    swap
    · exact stay
    obtain ⟨m, h1, h2⟩ := I.padD (a, (loc i).hist n)
    have hm : m i = none := by_contra fun h => hc.2 (h2 i (Option.isSome_iff_ne_none.2 h))
    rw [via_corrupt, pure_bind, lawWith_seq, lawWith_seq (par part'), law_oneOp, h1, part', Pads.real,
      if_pos ⟨mem_filter.2 ⟨hc.1.1, hi⟩, hm⟩, PMF.map_comp, PMF.map_comp, PMF.bind_map]
    refine (zeroShare_cp _ _ _ hi unif_check a.2 z).bind ?_
    rintro ⟨w, N, T⟩ ⟨w', _⟩ ⟨h3, rfl, rfl, h4⟩
    simp only [comp_apply, early, Bool.false_eq_true, if_false, bind_map_left]
    rw [lawWith_seq (par part'), law_oneOp, update_self, part', Pads.real, PMF.pure_map, PMF.pure_map, PMF.pure_bind, update_idem]
    obtain ⟨o, k1, k2⟩ := I.com (ρ.ctx a.1) i
    obtain rfl : o = none := by_contra fun h => hc.2 (k2.1 h)
    dsimp only
    rw [lawWith_seq (par part'), law_oneOp, update_of_ne (a := Ix.com _ _) (by simp), k1, part', Commit.host, lawWith_sample_seq]
    simp only [PMF.map_bind, PMF.bind_bind, PMF.map_comp, PMF.bind_map, comp_def]
    refine Cp.same _ fun r => ?_
    rw [lawWith_seq, hashG, show lawWith (tabH bad (some i)) (.ask (.G _ i r) .ret) (z.1, T) = _ from lawWith_call .., tab_hash,
      PMF.bind_map]
    refine Cp.same _ fun y => ?_
    have ev : δ + w = (update m i (some (δ + w')) i).getD 0 + corrupt (·.2.1) .check (a, (loc i).hist n) t.named i
        (((a.2.erase i).sort (· ≤ ·)).filter (bad ·)) := by
      simp only [update_self, Option.getD_some, ← I.named] at h3 ⊢
      rw [h3, add_assoc, add_comm w']
    simp only [comp_apply, ← ev]
    have J := (I.vow hc.2 n (y.1, y.2 + Γ.enc (δ + w)) r y (some (Γ.enc (δ + w)))).setD (a, (loc i).hist n) h4
      (m := update m i (some (δ + w'))) fun j hj => by
        by_cases e : j = i
        · subst e; simp [Local.vow]
        · simpa [update_of_ne e] using h2 j (by simpa [update_of_ne e] using hj)
    rw [update_comm (by simp)] at J
    refine (code_cp hi (only_tags _ _ fun _ => by trivial) J).seq fun p p' k => Coupled.pure ⟨by rw [k.1], same_update S ?_, rfl, k.2⟩
    refine ⟨(S i).hist, (S i).sent, by simp only [Local.vow, (S i).used], (S i).got, (S i).dead, fun b => ?_⟩
    by_cases e : b = a
    · subst e
      exact .inr ⟨_, _, r, default, update_self .., by rw [← (S i).hist]; exact update_self .., fun h => absurd (I.used i b (.inr h)) hc.2⟩
    · simpa [Local.vow, update_of_ne e] using (S i).own b
  | release a =>
    simp only [emit, Lay.emit]
    rcases (S i).own a with ⟨h1, h2⟩ | ⟨h, c, r, r', h1, h2, -⟩ <;> simp only [h1, h2]
    · exact stay
    obtain ⟨m, k1, -⟩ := I.padD (a, h)
    obtain ⟨o, k2, k3⟩ := I.com (ρ.ctx a.1) i
    obtain ⟨x, rfl⟩ := k3.2 a h c r rfl h1
    rw [lawWith_seq (par part'), law_oneOp, k1, part', Pads.real, PMF.pure_map, PMF.pure_map, PMF.pure_bind, ← k1, update_eq_self]
    simp only [bind_map_left]
    rw [lawWith_seq (par part'), law_oneOp, k2, part', Commit.host, PMF.pure_map, PMF.pure_map, PMF.pure_bind, ← k2, update_eq_self,
      map_eq_pure_bind]
    have S' : Same ((loc i).after i n e (.release a : Act ρ ρ.V ρ.D)) { (t.loc i).after i n e (.release a : Act ρ Unit Unit) with
        own := update (t.loc i).own a (some (h, c, r)) } := by
      have own (g : ρ.At → Option (τ.Id → Γ.Com)) (hg : ∀ b, b ≠ a → g b = (loc i).got b) (b) :
          ((loc i).own b = none ∧ update (t.loc i).own a (some (h, c, r)) b = none) ∨ ∃ h' c' r₁ r₂, (loc i).own b = some (h', c', r₁) ∧
            update (t.loc i).own a (some (h, c, r)) b = some (h', c', r₂) ∧ ((g b).isSome → r₂ = r₁) := by
        by_cases e : b = a
        · subst e; exact .inr ⟨h, c, r, r, h1, update_self .., fun _ => rfl⟩
        · simpa [update_of_ne e, hg b e] using (S i).own b
      cases e <;> simp only [Local.after, h1, h2]
      case commitments => exact ⟨by simp only [(S i).hist], (S i).sent, (S i).used, by simp only [(S i).got], (S i).dead,
        own _ fun b e => update_of_ne e ..⟩
      all_goals exact ⟨(S i).hist, (S i).sent, (S i).used, (S i).got, (S i).dead, own _ fun _ _ => rfl⟩
    dsimp only [Act.head]
    rw [show ((t.loc i).after i n e (.release a : Act ρ Unit Unit)).hist = _ from S'.hist]
    exact (code_cp hi (only_tags _ _ fun _ => by trivial) (I.after i n e (.release a))).seq fun p p' k =>
      Coupled.pure ⟨by rw [k.1], same_update S ⟨rfl, S'.sent, S'.used, S'.got, S'.dead, S'.own⟩, rfl, k.2⟩
  | passes a =>
    have S' := (S i).after (i := i) n e (x := .passes a) nofun
    simp only [emit, Lay.emit]
    split_ifs
    · rw [map_eq_pure_bind, map_eq_pure_bind, S'.hist]
      exact (code_cp hi (only_tags _ _ fun _ => by trivial) (I.after i n e (.passes a))).seq fun p p' k =>
        Coupled.pure ⟨by rw [k.1], same_update S S', rfl, k.2⟩
    · exact Coupled.pure ⟨rfl, same_update S S', rfl, I.after i n e (.passes a)⟩
  | follow a => exact plain nofun
end Common.Channels.Real
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite Real
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)
theorem stepReal (Z : Prog (Core Γ) Core.Ans Prop) : StepReal bad Z := by
  refine win_le_of_cp (I := fun s v => (∀ j, Same (s.loc j) (v.1.loc j)) ∧ s.cur = v.1.cur ∧
    Inv bad s.loc v.1.named (s.net, s.tab) v.2) ?_ Z ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ => .inl ⟨rfl, rfl⟩⟩, rfl, rfl,
      fun _ _ => rfl, fun _ _ => ⟨none, rfl, fun h => absurd rfl h, fun _ _ _ _ _ h => nomatch h⟩, fun _ => ⟨_, rfl, fun _ h => nomatch h⟩,
      fun _ => ⟨_, rfl, fun _ h => nomatch h⟩, fun _ _ h => h.elim (nomatch ·) (nomatch ·)⟩
  rintro x s ⟨t, u⟩ ⟨S, hc, I⟩
  dsimp only at S hc I
  rw [layered_eq, lawOf]
  cases x with
  | hear i e =>
    simp only [realCore, layer]
    split_ifs with hi
    · rw [Draws.law_pure, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, S, hc, I⟩
    rw [law_realRun, (S i).hear, via_map, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine Coupled.map (((code_cp hi (only_hear ..) I).left (lawWith_leaves (leaves_dead ..) _)).imp ?_)
    rintro ⟨⟨ok, l⟩, z⟩ ⟨_, u'⟩ ⟨⟨rfl, J⟩, hl⟩
    dsimp only at hl J
    refine ⟨rfl, same_update S ?_, by simp only [comp_apply, hc], J.set ?_ ?_ ?_ ?_⟩ <;> rw [hl]
    exacts [⟨rfl, rfl, rfl, rfl, rfl, (S i).own⟩, fun _ h => h, fun _ h => h, fun _ h => .inr h]
  | emit i n x =>
    have al : Allowed (t.cur i) (t.loc i) x = Allowed (s.cur i) (s.loc i) x := by cases x <;> simp only [Allowed, hc, (S i).got]
    simp only [realCore, layer, al]
    split_ifs with hi
    · rw [Draws.law_pure, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, S, hc, I⟩
    rw [law_realRun, hc]
    exact Coupled.map ((emit_cp (not_or.1 hi).1 S I n _ x).imp fun r r' h => ⟨h.1, h.2.1, h.2.2.1.symm, h.2.2.2⟩)
  | prim c y =>
    simp only [realCore, layer]
    split_ifs with hi
    swap
    · rw [Draws.law_pure, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, S, hc, I⟩
    rw [← id_map (s.run ..), law_realRun, show lawWith (tabH bad c) (.ask y .ret) (s.net, s.tab) = _ from lawWith_call ..]
    cases y with
    | stream j x =>
      have : tabH bad c (.stream j x) (s.net, s.tab) = .pure ((0, 0, default), s.net, s.tab) := by
        cases c with
        | none => exact Draws.law_pure _
        | some i => simp only [tabH, lawOf, onTab, serve, if_pos (hi i rfl)]; exact Draws.law_pure _
      rw [this, PMF.pure_map]
      exact (PMF.pure_map ..).symm ▸ Coupled.pure ⟨rfl, S, hc, I⟩
    | G a j r =>
      have := hash_cp I c a j r
      rw [lawWith_map] at this
      simp only [lawWith_map, PMF.map_comp]
      rw [← PMF.map_id (tabH ..)] at this
      exact Coupled.map (Cp.imp (Coupled.of_map this) fun r r' h => ⟨h.1, S, hc, h.2⟩)
    | key n i j k =>
      rw [show tabH bad c (.key n i j k) (s.net, s.tab) = _ from Draws.law_pure _]
      exact Coupled.map <| Coupled.pure ⟨rfl, S, hc, congrArg (fun w : Named Γ => update w n (update (w n) i (update (w n i) j k))) I.named,
        I.tag, I.com, I.padV, I.padD, I.used⟩
end Common.Channels
