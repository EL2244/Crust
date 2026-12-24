import Common.Channels.Quantum.Proof.CoreRealInv
/-! # The last real world at fixed functions is the layer over real pads and ideal commitments -/
noncomputable section
namespace Common.Channels.Fixed.Rx
open Classical Finset Function Common.Threshold Suite Prog
open _root_.Common.Channels.Real (only_tags only_hear leaves_dead)
open scoped ENNReal
section
variable {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fixed_seq (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) :=
  fixed_bind' g p f
theorem fixed_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fixed_bind' g p _
theorem fixed_sample_seq (p : PMF α) (f : α → Prog Z V β) : fixed g (sample p >>= f) = p.bind fun a => fixed g (f a) := rfl
theorem unif_shift [Fintype α] [Nonempty α] [Fintype β] [AddCommGroup β] (x : β) :
    Cp (fun y c => c = (y.1, y.2 + x)) (unif (α × β)) (unif (α × β)) := by
  have := Cp.maps (Rel := fun y c => c = (y.1, y.2 + x)) (unif (α × β)) (f := id)
    (g := (Equiv.refl α).prodCongr (Equiv.addRight x)) fun _ _ => rfl
  rwa [PMF.map_id, unif_map_equiv] at this
end
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {β γ : Type} (g : Whole Γ) {bad : τ.Id → Prop}

theorem tab_open (W : Written Γ) (c : Option τ.Id) (p : Γ.Code β) (z : Named Γ × Table Γ) :
    lawWith (tabH bad c) p (⟨tableOf g W, z.1⟩, z.2) =
      (fixed g (p.serve (primO bad W c) z)).map fun r => (r.1, ⟨tableOf g W, r.2.1⟩, r.2.2) := by
  rw [← law_pin, ← Draws.law_map, pin, via_serve, tabH, ← Draws.law_serve]
  refine congrArg _ (serve_abs (fun z : Named Γ × Table Γ => ((⟨tableOf g W, z.1⟩, z.2) : Γ.Net × Table Γ)) (fun x z => ?_) p z).symm
  cases x with
  | stream j x =>
    cases c with
    | none => rfl
    | some i =>
      simp only [primO, onTab, Suite.serve]
      split_ifs
      · rfl
      · rfl
      · rw [via_map, lookup_via, Functor.map_map]; rfl
  | G a j r =>
    simp only [primO, onTab, Suite.serve, via_map, via_gOf g _ _ _ fun _ => rfl, lookup, tableOf]
    rfl
  | key => rfl
def NoG : Γ.Prim → Prop | .G .. => False | _ => True
theorem serve_noG (W W' : Written Γ) (c : Option τ.Id) {p : Γ.Code β} (hp : Only NoG p) (z) :
    p.serve (primO bad W c) z = p.serve (primO bad W' c) z := by
  induction p generalizing z with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hp b) z)
  | ask x k ih =>
    have : primO bad W c x z = primO bad W' c x z := by
      cases x with
      | G => exact hp.1.elim
      | _ => rfl
    simp only [Prog.serve, this]
    exact congrArg _ (funext fun r => ih r.1 (hp.2 r.1) r.2)
theorem run_cp (s : RealO Γ) (W : Written Γ) (c : Option τ.Id) {p : Γ.Code β} (hW : W = s.written ∨ Only NoG p) {q : PMF γ}
    {Rel : β × Γ.Net × Table Γ → γ → Prop} (h : Cp Rel (lawWith (tabH bad c) p (⟨tableOf g W, s.named⟩, s.tab)) q) :
    Cp (fun r r' => ∃ k T, r.2 = { s with named := k, tab := T } ∧ Rel (r.1, ⟨tableOf g W, k⟩, T) r')
      (fixed g (s.run bad c p)) q := by
  rw [tab_open g W c p (s.named, s.tab), ← PMF.map_id q] at h
  rw [RealO.run, fixed_map, ← PMF.map_id q, show p.serve (primO bad s.written c) _ = p.serve (primO bad W c) _ from
    hW.elim (fun e => by rw [e]) fun hp => serve_noG _ _ c hp _]
  exact Coupled.map (Cp.imp (Coupled.of_map h) fun r r' k => ⟨_, _, rfl, k⟩)
/-- The two worlds fit. -/
def Fits (bad : τ.Id → Prop) (s : RealO Γ) (v : Lay Γ × (Ix Γ → Part Γ)) : Prop :=
  v.1.loc = s.loc ∧ v.1.cur = s.cur ∧ Inv bad s.loc s.late v.1.named (⟨tableOf g s.written, s.named⟩, s.tab) v.2
abbrev Out (bad : τ.Id → Prop) (r : β × RealO Γ) (r' : (β × Lay Γ) × (Ix Γ → Part Γ)) : Prop :=
  r.1 = r'.1.1 ∧ Fits g bad r.2 (r'.1.2, r'.2)
variable {g} {s : RealO Γ} {u : Ix Γ → Part Γ} {i : τ.Id} (hi : ¬ bad i) {side : ρ.At → τ.Id → ρ.D}
  (I : Inv bad s.loc s.late s.named (⟨tableOf g s.written, s.named⟩, s.tab) u) (n : ℕ) (e : Γ.Proof)
include hi I
theorem send_cp (a y) : Cp (Out g bad) (fixed g (s.emit bad i n e (.send a y)))
    (lawWith (par part') (Lay.emit bad false i n e ⟨s.loc, s.cur, s.named, side⟩ (.send a y)) u) := by
  rw [RealO.emit, fixed_map, ← PMF.map_id (lawWith ..)]
  rotate_left
  · nofun
  · nofun
  refine Coupled.map ((run_cp g s _ i (.inl rfl) (Rel := fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2.loc = update s.loc i r.1.2 ∧
    r'.1.2.cur = s.cur ∧ Inv bad (update s.loc i r.1.2) s.late r'.1.2.named r.2 r'.2) ?_).imp ?_)
  swap
  · rintro ⟨y, _⟩ r' ⟨k, T, rfl, h⟩
    exact h
  simp only [emit, Lay.emit]
  split_ifs with hc
  swap
  · exact Coupled.pure ⟨rfl, by simp, rfl, by simpa using I⟩
  obtain ⟨m, h1, h2⟩ := I.padV (a, (s.loc i).hist n)
  have hm : m i = none := by_contra fun h => hc.2 (h2 i (Option.isSome_iff_ne_none.2 h))
  rw [via_corrupt, pure_bind, lawWith_map, lawWith_seq, law_oneOp, h1, part', Pads.real,
    if_pos ⟨mem_filter.2 ⟨hc.1.1, hi⟩, hm⟩, PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.map]
  refine (zeroShare_cp _ _ _ hi unif_pad a.2 _).bind ?_
  rintro ⟨w, N, T⟩ ⟨w', _⟩ ⟨h3, rfl, rfl, h4⟩
  simp only [comp_apply]
  rw [lawWith_seq, law_oneOp, update_self, part', Pads.real, PMF.pure_map, PMF.pure_map, PMF.pure_bind, update_idem]
  refine Coupled.pure ⟨?_, rfl, rfl, (I.set (i := i) (l := (s.loc i).after i n e (.send a y : Act ρ ρ.V ρ.D)) rfl rfl (fun _ => .inl) rfl).setV
    (a, (s.loc i).hist n) h4 (m := update m i (some (y + w'))) fun j hj => ?_⟩
  · simp only [update_self, Option.getD_some] at h3 ⊢
    rw [h3, add_assoc, add_comm w']
  · by_cases e : j = i
    · subst e; simp [Local.after]
    · simpa [update_of_ne e] using h2 j (by simpa [update_of_ne e] using hj)
theorem other_cp (x : Act ρ ρ.V ρ.D) (hx : (∃ a, x = .passes a) ∨ ∃ m, x = .follow m) : Cp (Out g bad) (fixed g (s.emit bad i n e x))
    (lawWith (par part') (Lay.emit bad false i n e ⟨s.loc, s.cur, s.named, side⟩ x) u) := by
  have J : Inv bad (update s.loc i ((s.loc i).after i n e x)) s.late s.named (⟨tableOf g s.written, s.named⟩, s.tab) u := by
    rcases hx with ⟨a, rfl⟩ | ⟨m, rfl⟩ <;> simp only [Local.after] <;> (repeat' split) <;> exact I.set rfl rfl (fun _ => id) rfl
  rcases hx with ⟨a, rfl⟩ | ⟨m, rfl⟩
  swap
  · exact Coupled.pure ⟨rfl, rfl, rfl, J⟩
  simp only [RealO.emit, emit, Lay.emit]
  split_ifs
  swap
  · exact Coupled.pure ⟨rfl, rfl, rfl, J⟩
  rw [fixed_map, lawWith_map]
  refine Coupled.map ((run_cp g s _ i (.inl rfl) (Rel := fun r r' => r.1 = (.passed r'.1, (s.loc i).after i n e (.passes a : Act ρ ρ.V ρ.D)) ∧
    Inv bad (update s.loc i ((s.loc i).after i n e (.passes a : Act ρ ρ.V ρ.D))) s.late s.named r.2 r'.2) ?_).imp ?_)
  · rw [lawWith_map, ← PMF.map_id (lawWith (par part') ..)]
    exact Coupled.map ((code_cp hi (only_tags _ _ fun _ => by trivial) J).imp fun r r' k => ⟨by rw [k.1]; rfl, k.2⟩)
  · rintro ⟨_, _⟩ r' ⟨k, T, rfl, rfl, h⟩
    exact ⟨rfl, rfl, rfl, h⟩
theorem commit_cp (a δ) : Cp (Out g bad) (fixed g (s.emit bad i n e (.commit a δ)))
    (lawWith (par part') (Lay.emit bad false i n e ⟨s.loc, s.cur, s.named, side⟩ (.commit a δ)) u) := by
  simp only [RealO.emit, Lay.emit]
  split_ifs with hc
  swap
  · exact Coupled.pure ⟨rfl, rfl, rfl, I⟩
  obtain ⟨m, h1, h2⟩ := I.padD (a, (s.loc i).hist n)
  have hm : m i = none := by_contra fun h => hc.2 (h2 i (Option.isSome_iff_ne_none.2 h))
  rw [via_corrupt, pure_bind, fixed_seq, lawWith_seq (par part'), law_oneOp, h1, part', Pads.real,
    if_pos ⟨mem_filter.2 ⟨hc.1.1, hi⟩, hm⟩, PMF.map_comp, PMF.map_comp, PMF.bind_map]
  refine (run_cp g s _ i (.inl rfl) (zeroShare_cp _ _ _ hi unif_check a.2 _)).bind ?_
  rintro ⟨w, _⟩ ⟨w', _⟩ ⟨k, T, rfl, h3, h5, rfl, h4⟩
  obtain rfl : k = s.named := congrArg (·.named) h5
  simp only [comp_apply, early, Bool.false_eq_true, if_false, bind_map_left]
  rw [lawWith_seq (par part'), law_oneOp, update_self, part', Pads.real, PMF.pure_map, PMF.pure_map, PMF.pure_bind, update_idem]
  obtain ⟨o, k1, k2⟩ := I.com (ρ.ctx a.1) i
  obtain rfl : o = none := by_contra fun h => hc.2 (k2.1 h)
  have ev : δ + w = (update m i (some (δ + w')) i).getD 0 + corrupt (·.2.1) .check (a, (s.loc i).hist n) s.named i
      (((a.2.erase i).sort (· ≤ ·)).filter (bad ·)) := by
    simp only [update_self, Option.getD_some] at h3 ⊢
    rw [h3, add_assoc, add_comm w']
  dsimp only
  rw [lawWith_seq (par part'), law_oneOp, update_of_ne (a := Ix.com _ _) (by simp), k1, ← ev]
  simp only [part', Commit.host, PMF.map_comp, PMF.bind_map]
  rw [fixed_sample_seq]
  refine (unif_shift (Γ.enc (δ + w))).bind ?_
  rintro y _ rfl
  have J := (I.vow hc.2 n (y.1, y.2 + Γ.enc (δ + w)) (Γ.enc (δ + w))).setD (a, (s.loc i).hist n) h4
    (m := update m i (some (δ + w'))) fun j hj => by
      by_cases e : j = i
      · subst e; simp [Local.vow]
      · simpa [update_of_ne e] using h2 j (by simpa [update_of_ne e] using hj)
  rw [update_comm (by simp), add_sub_cancel_right] at J
  show Cp _ (fixed g (RealO.run .. >>= _)) (lawWith _ (_ >>= _) _)
  rw [fixed_seq, lawWith_seq]
  refine (run_cp g { s with tab := T } _ i (.inl rfl) (code_cp hi (only_tags _ _ fun _ => by trivial) J)).bind ?_
  rintro ⟨ts, _⟩ ⟨_, u'⟩ ⟨k, T', rfl, rfl, h⟩
  exact Coupled.pure ⟨rfl, rfl, rfl, h⟩
omit e in
theorem release_cp (a L tags) (gt : (s.loc i).got a = none) :
    Cp (Out g bad) (fixed g (s.emit bad i n (.commitments a L tags) (.release a)))
      (lawWith (par part') (Lay.emit bad false i n (.commitments a L tags) ⟨s.loc, s.cur, s.named, side⟩ (.release a)) u) := by
  simp only [RealO.emit, Lay.emit]
  rcases o : (s.loc i).own a with _ | ⟨h, c, r₀⟩
  · exact Coupled.pure ⟨rfl, rfl, rfl, I⟩
  obtain ⟨m, k1, -⟩ := I.padD (a, h)
  obtain ⟨_, k2, k3⟩ := I.com (ρ.ctx a.1) i
  obtain ⟨x, rfl, lt⟩ := k3.2 a h c r₀ rfl o gt
  dsimp only at lt ⊢
  rw [lawWith_seq (par part'), law_oneOp, k1, part', Pads.real, PMF.pure_map, PMF.pure_map, PMF.pure_bind, ← k1, update_eq_self]
  simp only [bind_map_left]
  rw [lawWith_seq (par part'), law_oneOp, k2, part', Commit.host, PMF.map_comp, PMF.map_comp, PMF.bind_map, lt]
  refine Cp.same _ fun r => ?_
  let l' : Γ.Local := { s.loc i with
    own := update (s.loc i).own a (some (h, c, r)), got := update (s.loc i).got a (some L)
    hist := update (s.loc i).hist n (h ++ [.inl (listOf a.2 L)]) }
  have J := I.release o (c.1, c.2 - x) (some x) (r := r) (L := L) (l := l') ⟨rfl, rfl, rfl, rfl⟩
  rw [← tableOf_update] at J
  simp only [comp_apply, emit, update_self, Local.after, Act.head, o, Option.getD_some]
  show Cp _ (fixed g (RealO.run .. >>= _)) (lawWith _ (_ >>= _) _)
  rw [fixed_seq, lawWith_seq]
  refine (run_cp g s (update s.written (ρ.ctx a.1, i, r) (some (c.1, c.2 - x))) i (.inr ((only_mapM (fun _ => ?_) _).map _))
    (Rel := fun p p' => p.1 = (.opening r p'.1, l') ∧ Inv bad (update s.loc i l') s.late s.named p.2 p'.2) ?_).bind ?_
  · exact ⟨trivial, fun _ => trivial⟩
  · rw [lawWith_map, ← PMF.map_id (lawWith (par part') ..)]
    exact Coupled.map ((code_cp hi (only_tags _ _ fun _ => by trivial) J).imp fun r r' k => ⟨by rw [k.1]; rfl, k.2⟩)
  · rintro ⟨_, _⟩ ⟨_, u'⟩ ⟨k, T', rfl, rfl, h⟩
    exact Coupled.pure ⟨rfl, rfl, rfl, h⟩
end Common.Channels.Fixed.Rx
