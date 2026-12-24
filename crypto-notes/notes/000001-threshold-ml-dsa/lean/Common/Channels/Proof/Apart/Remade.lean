import Common.Channels.Proof.Apart.Fresh
/-! # Split streams with dropped tests are common streams behind the layer -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
attribute [-instance] instDecidableEqProd instDecidableEqSum
variable {τ : Types} [LinearOrder τ.Id] {O β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop}
  (E : Env O RO) (g : (z : Fix Γ) → z.Ans) {i : τ.Id}

variable (bad) in
structure Masked (s : SplitSt Γ) (w : Wrap Γ) (t : SplitSt Γ) : Prop where
  loc : t.loc = s.loc
  cur : t.cur = s.cur
  net : t.net = s.net
  cut : w.1.cut = s.cut
  seen : ∀ i, ¬ bad i → w.2 i = s.cur i
  good : ∀ i, Good i (s.loc i) (s.cur i) s.tab w.1.tags
variable {s t : SplitSt Γ} {w : Wrap Γ}
theorem Masked.set (V : Masked bad s w t) {l T U} (h : ∀ y : Point Γ, y.1 ≠ some i → T y = s.tab y) (h' : ∀ k, k.1 ≠ i → U k = w.1.tags k)
    (G : Good i l (s.cur i) T U) (T' c) :
    Masked bad ⟨update s.loc i l, s.cur, s.net, T, s.cut⟩ (⟨w.1.cut, U⟩, w.2) ⟨update s.loc i l, s.cur, s.net, T', c⟩ := by
  refine ⟨rfl, rfl, rfl, V.cut, V.seen, fun j => ?_⟩
  by_cases e : j = i
  · subst e; simpa only [update_self] using G
  · simpa only [update_of_ne e] using (V.good j).frame (fun y q => h y fun o => e (Option.some.inj (q.symm.trans o))) fun k q => h' k fun o => e (q ▸ o)
theorem Masked.framed (V : Masked bad s w t) {l T k v} (f : Framed i k v s.tab T) (G : Good i l (s.cur i) T w.1.tags) (T' c) :
    Masked bad ⟨update s.loc i l, s.cur, s.net, T, s.cut⟩ w ⟨update s.loc i l, s.cur, s.net, T', c⟩ :=
  V.set (fun y n => (f y).resolve_right fun q => n q.1) (fun _ _ => rfl) G T' c
theorem Framed.done {l : Γ.Local} {k v} {T T' : Points Γ} (f : Framed i k v T T') (n : k ≠ .passed) (d : ∀ a b, Done l (k, a, b, v)) (y) :
    T' y = T y ∨ y.2.2.1 ≠ .passed ∧ Done l y.2.2 := (f y).imp_right fun q => by
  obtain ⟨_, _, _, a, b, _⟩ := y
  obtain ⟨-, rfl, rfl⟩ := q
  exact ⟨n, d a b⟩
theorem upd_ne {A B : Type} {d : DecidableEq A} {T : A → B} {x z : A} {v : B} (h : z ≠ x) : @update _ _ d T x v z = T z := @update_of_ne _ _ d _ _ h _ _
theorem screen_free (c : Cut Γ) (e : Γ.Proof) : ∀ a ∈ place (screen bad c i e), ¬ Lonely bad c i a := by
  unfold screen; split_ifs with h
  exacts [nofun, fun a ha q => h ⟨a, ha, q⟩]
theorem law_one {γ : Type} (x : Core Γ) (f : x.Ans → Channels.Around O RO Γ γ) (u) (t : SplitSt Γ) :
    lawWith (under' E g (openReal bad)) (.ask (.inr x) f) (u, t) =
      (fixed g (openReal bad x t)).bind fun r => lawWith (under' E g (openReal bad)) (f r.1) (u, r.2) := by
  rw [lawWith, under', PMF.bind_map]; rfl
theorem veil_hear (V : Masked bad s w t) (i e) : let e' := screen bad s.cut i e
    Cp (fun r r' => r.1 = r'.1 ∧ Masked bad r.2 (w.1, update w.2 i (if r.1 then some e' else none)) r'.2)
      (fixed g (openCore bad true (.inl (.hear i e)) s)) (fixed g (openReal bad (.hear i e') t)) := by
  intro e'
  simp only [openReal, openCore]
  by_cases hi : bad i
  · simp only [if_pos hi]
    exact Coupled.pure ⟨rfl, V.loc, V.cur, V.net, V.cut, fun j h => (update_of_ne (fun q : j = i => h (q ▸ hi)) ..).trans (V.seen j h), V.good⟩
  simp only [if_neg hi, Bool.false_eq_true, if_false, if_true, fixed_run, V.loc, V.cur, V.net]
  have fin {d} (ok : Prop) (h : ok → (∀ a r k, e' = .openings a r k → ((s.loc i).basis i a r).isSome) ∧ ∀ a k p, e' = .passed a k p → i ∉ a.2) :
      Masked bad ⟨update s.loc i { s.loc i with dead := d }, update s.cur i (if ok then some e' else none), s.net, s.tab, s.cut⟩
        (w.1, update w.2 i (if ok then some e' else none))
        ⟨update s.loc i { s.loc i with dead := d }, update s.cur i (if ok then some e' else none), s.net, t.tab, ⊥⟩ := by
    refine ⟨rfl, rfl, rfl, V.cut, fun j hj => ?_, fun j => ?_⟩ <;> by_cases q : j = i
    · subst q; simp only [update_self]
    · simpa only [update_of_ne q] using V.seen j hj
    · subst q; simp only [update_self]
      have G := V.good j
      refine ⟨G.used, G.got, fun a r k o => ?_, fun a k p o => ?_, G.fresh, G.link⟩ <;> split_ifs at o with y
      exacts [(h y).1 a r k (Option.some.inj o), (h y).2 a k p (Option.some.inj o)]
    · simpa only [update_of_ne q] using V.good j
  rcases hear_cases i (s.loc i) e' with h | ⟨a, ha, -, lab, h, tags, rest, -, hr, facts, h'⟩
  · rw [h _ ⟨rfl, rfl, fun _ _ => .rfl⟩]; erw [PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, fin False False.elim⟩
  obtain ⟨μ, -, law⟩ := law_hear g hi hr
  rw [h' _ ⟨rfl, rfl, fun _ _ => .rfl⟩, law, law, reads_none _ fun j hj q => screen_free s.cut e a ha ⟨j, (mem_sort _).1 hj, q⟩,
    reads_none _ fun j _ => not_alone _ j, PMF.pure_bind, PMF.pure_bind, PMF.map_comp, PMF.map_comp]
  refine Cp.maps _ fun ok _ => ⟨rfl, fin ok fun _ => ⟨fun a' r k o => ?_, fun a' k p o => ?_⟩⟩
  all_goals obtain rfl : a' = a := Option.some.inj (by rw [o] at ha; exact ha)
  exacts [facts.1 r k o, facts.2 k p o]
theorem remake_none {Q : Type} {R : Q → Type} (e) (w : Extra Γ) (x) : (remake bad i e w x .none : Prog Q R _) = pure (.none, w) := by
  cases x <;> rfl
/-- What the layer does with a message. -/
def after' (bad : τ.Id → Prop) (i : τ.Id) (e : Γ.Proof) (w : Wrap Γ) (x : Act ρ Unit Unit) (m : Γ.Msg) : Channels.Around O RO Γ (Γ.Msg × Wrap Γ) :=
  (fun r => (r.1, r.2, w.2)) <$> remake bad i e w.1 x m
abbrev Post (bad : τ.Id → Prop) (u : E.σ) (r : Γ.Msg × SplitSt Γ) (r' : (Γ.Msg × Wrap Γ) × E.σ × SplitSt Γ) : Prop :=
  r.1 = r'.1.1 ∧ u = r'.2.1 ∧ Masked bad r.2 r'.1.2 r'.2.2
theorem real_emit (V : Masked bad s w t) (n x) (h : ¬ (bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x)) : fixed g (openReal bad (.emit i n x) t) =
    (lawWith (prims bad g ⊥ (some i)) (Suite.emit i n ((s.cur i).getD .none) (s.loc i) x) (s.net, t.tab)).map
      fun r => (r.1.1, ⟨update s.loc i r.1.2, s.cur, r.2.1, r.2.2, ⊥⟩) := by
  simp only [openReal, openCore, V.loc, V.cur, V.net, if_neg h, fixed_run]
theorem veil_emit (V : Masked bad s w t) (u : E.σ) (i n x) : Cp (Post E bad u) (fixed g (openCore bad true (.inl (.emit i n x)) s))
    (lawWith (under' E g (openReal bad)) (wrap bad true (.inr (.inl (.emit i n x))) w) (u, t)) := by
  let H := under' E g (openReal (Γ := Γ) bad)
  have right : lawWith H (wrap bad true (.inr (.inl (.emit i n x))) w) (u, t) = (lawWith H (veil bad true s.cut i x) (u, t)).bind fun y =>
      (fixed g (openReal bad (.emit i n y.1) y.2.2)).bind fun r => lawWith H (after' bad i ((w.2 i).getD .none) w x.head r.1) (y.2.1, r.2) := by
    rw [wrap, lawWith_seq, V.cut]
    exact congrArg _ (funext fun y => law_one E g (.emit i n y.1) _ y.2.1 y.2.2)
  rw [right]
  have vow (a δ) : lawWith H (veil bad true s.cut i (.commit a δ)) (u, t) =
      (if Lonely bad s.cut i a then unif ρ.D else .pure δ).map fun d => (.commit a d, u, t) := by
    simp only [veil, true_and]; split_ifs
    exacts [by rw [lawWith_map, lawWith_sample, PMF.map_comp]; rfl, (PMF.pure_map (fun d => (Act.commit a d, u, t)) δ).symm]
  have idle {l e y} (G : Good i l (s.cur i) s.tab w.1.tags) : Cp (Post E bad u)
      (PMF.pure (.none, ⟨update s.loc i l, s.cur, s.net, s.tab, s.cut⟩))
      (lawWith H (after' bad i e w y .none) (u, ⟨update s.loc i l, s.cur, s.net, t.tab, ⊥⟩)) := by
    rw [after', remake_none]
    exact Coupled.pure ⟨rfl, rfl, V.set (fun _ _ => rfl) (fun _ _ => rfl) G _ _⟩
  simp only [openCore]
  split_ifs with c
  · have stop (y) (h : bad i ∨ ¬ Allowed (s.cur i) (s.loc i) y) : Cp (Post E bad u) (PMF.pure (.none, s)) ((fixed g (openReal bad (.emit i n y) t)).bind
        fun r => lawWith H (after' bad i ((w.2 i).getD .none) w x.head r.1) (u, r.2)) := by
      simp only [openReal, openCore, V.loc, V.cur, if_pos h]
      erw [PMF.pure_bind, after', remake_none]
      exact Coupled.pure ⟨rfl, rfl, rfl, rfl, V.net, V.cut, V.seen, V.good⟩
    cases x with
    | commit a δ => rw [vow, PMF.bind_map]; exact Cp.drop _ fun d _ => stop _ c
    | _ => exact (PMF.pure_bind ..).symm ▸ stop _ c
  have hi := (not_or.1 c).1
  have al := not_not.1 (not_or.1 c).2
  have G := V.good i
  rw [fixed_run, V.seen i hi]
  have plain (h : veil bad true s.cut i x = (pure x : Channels.Around O RO Γ _)) : ((lawWith H (veil bad true s.cut i x) (u, t)).bind fun y =>
      (fixed g (openReal bad (.emit i n y.1) y.2.2)).bind fun r => lawWith H (after' bad i ((s.cur i).getD .none) w x.head r.1) (y.2.1, r.2)) =
      (lawWith (prims bad g ⊥ (some i)) (Suite.emit i n ((s.cur i).getD .none) (s.loc i) x) (s.net, t.tab)).bind fun r =>
        lawWith H (after' bad i ((s.cur i).getD .none) w x.head r.1.1) (u, ⟨update s.loc i r.1.2, s.cur, r.2.1, r.2.2, ⊥⟩) := by
    rw [h]; erw [PMF.pure_bind]; rw [real_emit g V n x c, PMF.bind_map]; rfl
  cases x with
  | follow m =>
    rw [plain rfl]; erw [PMF.pure_map, PMF.pure_bind]
    exact idle (G.same rfl rfl rfl rfl)
  | send a m =>
    rw [plain rfl]
    simp only [Suite.emit]
    split_ifs with d
    swap
    · erw [PMF.pure_map, PMF.pure_bind]; exact idle G
    have G' {T} (f : Framed i .pad (a, (s.loc i).hist n) s.tab T) : Good i ((s.loc i).after i n ((s.cur i).getD .none) (.send a m : Act ρ ρ.V ρ.D))
        (s.cur i) T w.1.tags := G.step G.used G.got (fun _ _ => id) (fun _ _ => id) (fun _ => .inl) (f.done nofun fun _ _ => .inr rfl)
    rw [lawWith_map, lawWith_map, share_plain (cut := ⊥) g hi _ _ (a, _) fun ⟨j, _, q⟩ => not_alone _ j q, PMF.pure_map, PMF.pure_bind, PMF.map_comp]
    simp only [after', Act.head, remake, V.cut]
    split_ifs with q
    · rw [lawWith_map, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]
      refine Coupled.map ((share_fresh g hi _ _ (a, _) unif_pad q _ (fun k b b' => by_contra fun o => d.2 (by exact G.fresh _ _ o)) m 0).imp ?_)
      rintro ⟨z, _, T⟩ y ⟨e, rfl, f⟩
      exact ⟨congrArg Msg.padded (e.trans (add_zero y)), rfl, V.framed f (G' f) _ _⟩
    · rw [share_plain g hi _ _ (a, _) q, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rfl, V.set (fun _ _ => rfl) (fun _ _ => rfl) (G' fun _ => .inl rfl) _ _⟩
  | release a =>
    rw [plain rfl]
    obtain ⟨⟨e, he, rel⟩, got⟩ := al
    rcases e with _ | ⟨_, L, tags⟩ | _ | _ <;> cases rel
    simp only [Suite.emit]
    rcases o : (s.loc i).own a with _ | ⟨h, cm, r⟩
    · erw [PMF.pure_map, PMF.pure_bind]; exact idle G
    simp only [show s.cur i = _ from he, Option.getD, Local.after, o, update_self, lawWith_map, tags_plain g hi, PMF.pure_map, PMF.pure_bind,
      PMF.map_comp, after', Act.head, remake, V.cut]
    refine Coupled.map ((tags_fresh g H hi _ (a, _) a.2 (s.net, s.tab) (fun k b => by_contra fun q => (G.fresh _ _ q : (s.loc i).got a ≠ none) got) _).imp ?_)
    rintro ⟨ts, _, T⟩ _ ⟨rfl, rfl, f⟩
    refine ⟨rfl, rfl, V.framed f ?_ _ _⟩
    refine G.step G.used (fun b q => ?_) (fun _ _ => id) (fun b k q => ?_) (fun _ => id) (f.done nofun fun _ _ => by simp [Done])
    · by_cases e : b = a
      · rw [e, o]; nofun
      · exact G.got b fun y => q ((upd_ne e).trans y)
    · exact (upd_ne fun e : b = a => by rw [e, got] at q; cases q).trans q
  | passes a =>
    rw [plain rfl]
    simp only [Suite.emit]
    have same (e) : Good i ((s.loc i).after i n e (.passes a : Act ρ ρ.V ρ.D)) (s.cur i) s.tab w.1.tags := by
      cases e <;> simp only [Local.after] <;> (try split) <;> exact G.same rfl rfl rfl rfl
    split_ifs with d
    swap
    · erw [PMF.pure_map, PMF.pure_bind]; exact idle (same _)
    obtain ⟨e, he, rel⟩ := al
    rcases e with _ | _ | ⟨_, r, tags⟩ | _ <;> cases rel
    swap; · exact absurd d (G.watched _ _ _ he)
    obtain ⟨⟨h, L⟩, o⟩ := Option.isSome_iff_exists.1 (G.opened _ _ _ he)
    have b : base (s.loc i) a = some (h ++ [.inl (listOf a.2 L)]) := by
      simp only [Local.basis, base] at o ⊢
      split_ifs at o
      rcases e₁ : (s.loc i).own a with _ | k <;> rcases e₂ : (s.loc i).got a with _ | k' <;> simp_all
    have G₁ := same (.openings a r tags)
    simp only [show s.cur i = _ from he, Option.getD, Local.after, o, update_self, lawWith_map, tags_plain g hi, PMF.pure_map, PMF.pure_bind,
      PMF.map_comp, after', Act.head, remake, plainTags] at G₁ ⊢
    rw [law_tags g hi, PMF.map_comp, ← V.cut]
    have key (j) : passedAt i j a (h ++ [.inl (listOf a.2 L)] ++ [.inr (listOf a.2 r)]) =
      (some i, Γ.handle i j (.passed, i, j, a, h ++ [.inl (listOf a.2 L), .inr (listOf a.2 r)]), .passed, i, j, a,
        h ++ [.inl (listOf a.2 L), .inr (listOf a.2 r)]) := by rw [List.append_assoc]; rfl
    let x (j) : Γ.Input := (.passed, i, j, a, h ++ [.inl (listOf a.2 L), .inr (listOf a.2 r)])
    refine Coupled.map (((again_cp H a (listOf a.2 r) (pt := fun j => (some i, Γ.handle i j (x j), x j)) (fun _ _ q => congrArg (·.2.2.2.2.1) q)
      _ _ _ s.tab w.1 fun j => by rw [G.link, b, Option.bind_some, key]).left (framed _ x (fun _ => ⟨rfl, rfl⟩) _ _ _)).imp ?_)
    rintro ⟨ys, T⟩ ⟨⟨ts, c', U⟩, _⟩ ⟨⟨rfl, rfl, rfl, lk, fr⟩, f⟩
    refine ⟨rfl, rfl, ?_⟩
    have := V.set (i := i) (T := T) (U := U) (fun y n => (f y).resolve_right fun q => n q.1) (fun k n => fr k fun j q => n (q ▸ rfl))
      (l := { s.loc i with hist := update (s.loc i).hist n (h ++ [.inl (listOf a.2 L), .inr (listOf a.2 r)]) })
      ⟨G.used, G.got, G.opened, G.watched, fun k x q => (f _).elim (fun e => G.fresh k x (e ▸ q)) fun e => ?_, fun j a' rs => ?_⟩ t.tab ⊥
    · rw [← V.cut] at this; exact this
    · obtain ⟨_, _, _, _⟩ := x
      obtain ⟨-, rfl, rfl⟩ := e
      intro q; simp [base, show (s.loc i).got a = none from q] at b
    · by_cases e : a' = a ∧ rs = listOf a.2 r
      · obtain ⟨rfl, rfl⟩ := e
        refine (lk j).trans ?_
        erw [b, Option.bind_some, key]
      · refine (fr _ fun _ q => e ⟨congrArg (·.2.2.1) q, congrArg (·.2.2.2) q⟩).trans ((G.link j a' rs).trans ?_)
        refine Option.bind_congr fun k hk => congrArg _ ((f _).resolve_right fun q => e ?_).symm
        obtain ⟨rfl, q⟩ : a' = a ∧ _ := Prod.ext_iff.1 q.2.2
        obtain rfl : k = _ := Option.some.inj (hk.symm.trans b)
        exact ⟨rfl, by simpa [passedAt] using q⟩
  | commit a δ =>
    rw [vow, PMF.bind_map]
    simp only [comp_def, fun d => real_emit g V n (.commit a d) c, PMF.bind_map, Suite.emit]
    by_cases d : ρ.Member i a ∧ ¬ (s.loc i).used (ρ.ctx a.1)
    swap
    · simp only [if_neg d]; erw [PMF.pure_map]
      exact Cp.drop _ fun _ _ => (PMF.pure_bind ..).symm ▸ idle G
    have own : (s.loc i).own a = none := by_contra fun o => d.2 (G.used a o)
    have sp := share_plain (cut := ⊥) g hi (·.2.1) .check (a, (s.loc i).hist n) (fun ⟨j, _, q⟩ => not_alone _ j q) (s.net, t.tab)
    dsimp only at sp
    simp only [if_pos d, lawWith_seq, sp, PMF.pure_bind, lawWith_sample, PMF.bind_map,
      comp_def, hashG, lawWith, prims_hash, tags_plain g hi, PMF.bind_bind, PMF.map_bind]
    refine Cp.bind (Rel := fun r d => δ + r.1 = d + share bad g i (·.2.1) .check (a, (s.loc i).hist n) s.net ∧ r.2.1 = s.net ∧
      Framed i .check (a, (s.loc i).hist n) s.tab r.2.2) ?_ ?_
    · split_ifs with q
      · exact share_fresh g hi _ .check (a, _) unif_check q (s.net, s.tab)
          (fun k b b' => by_contra fun o => (show (s.loc i).own a ≠ none from G.fresh _ _ o) own) _ _
      · rw [share_plain g hi _ _ (a, _) q]; exact Coupled.pure ⟨rfl, rfl, fun _ => .inl rfl⟩
    rintro ⟨z, _, T⟩ d' ⟨e, rfl, f⟩
    refine Cp.same _ fun r => ?_
    dsimp only at e f ⊢
    rw [e]
    generalize ((g (.inr (ρ.ctx a.1, i, r))).1, (g (.inr (ρ.ctx a.1, i, r))).2 + Γ.enc _) = cm
    erw [PMF.pure_bind]
    simp only [after', Act.head, remake, V.cut, lawWith_map, PMF.map_comp]
    rw [← PMF.bind_pure_comp]
    refine Cp.bind (tags_fresh g H hi (.commitment cm) (a, _) a.2 (s.net, T) (fun k b => ?_) _) ?_
    · refine ((f _).resolve_right fun q => absurd q.2.1 (by simp)).trans (by_contra fun o => ?_)
      exact (show (s.loc i).own a ≠ none from G.fresh _ _ o) own
    rintro ⟨ts, _, T'⟩ _ ⟨rfl, rfl, f'⟩
    erw [PMF.pure_map]
    have done {k} (hk : k = .check ∨ k = .commitment cm) (b b') : Done ((s.loc i).vow n a cm r) (k, b, b', a, (s.loc i).hist n) := by
      rcases hk with rfl | rfl <;> simp [Done, Local.vow]
    refine Coupled.pure ⟨rfl, rfl, V.set (fun y q => ((f' y).resolve_right fun o => q o.1).trans ((f y).resolve_right fun o => q o.1))
      (fun _ _ => rfl) ?_ _ _⟩
    refine G.step (fun b q => ?_) (fun b q => ?_) (fun b k q => ?_) (fun _ _ => id) (fun _ => id) fun y =>
      (f'.done nofun (done (.inr rfl)) y).elim (fun q => (f.done nofun (done (.inl rfl)) y).imp_left q.trans) .inr
    · by_cases e : b = a
      exacts [.inr (e ▸ rfl), .inl (G.used b fun o => q ((upd_ne e).trans o))]
    · by_cases e : b = a
      · subst e; simp [Local.vow]
      · exact fun o => G.got b q ((upd_ne e).symm.trans o)
    · exact (upd_ne fun e : b = a => by rw [e, own] at q; cases q).trans q
theorem remakes : Remade E Γ := fun bad Z => by
  rw [← splitOf_init, ← realOf_init, ← add_zero (chance E (realCore bad) ..)]
  refine chance_le E (opens_split bad true) (opens_real bad) fun g u => ?_
  rw [add_zero, wrapped, win, win, mean_lawWith_map, mean_lawWith_serve]
  refine win_le_of_cp (h' := under (under' E g (openReal bad)) (wrap bad true)) (I := fun a b => a.1 = b.2.1 ∧ Masked bad a.2 b.1 b.2.2) ?_ Z
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => ⟨fun _ n => absurd rfl n, fun _ n => absurd rfl n, nofun, nofun, fun _ _ n => absurd rfl n,
      fun _ _ _ => rfl⟩⟩
  rintro x ⟨u, s⟩ ⟨w, _, t⟩ ⟨rfl, V⟩
  rcases x with y | (⟨i, e⟩ | ⟨i, n, x⟩ | ⟨c, y⟩) | p
  · rw [under, show wrap bad true (.inl y) w = (·, w) <$> call (R := Two RO Core.Ans) (.inl y) from rfl, lawWith_map, lawWith_call, under', under',
      PMF.map_comp, PMF.map_comp]
    exact Cp.maps _ fun _ _ => ⟨rfl, rfl, V⟩
  · rw [under, wrap, law_one, under', PMF.map_bind, ← PMF.bind_pure_comp, V.cut]
    refine (veil_hear g V i e).bind fun r r' h => ?_
    erw [PMF.pure_map]
    exact Coupled.pure ⟨h.1, rfl, h.1 ▸ h.2⟩
  · exact Coupled.map ((veil_emit E g V u i n x).imp fun _ _ h => h)
  · rw [under, wrap, law_one, under', PMF.map_bind, ← PMF.bind_pure_comp]
    refine Cp.bind (Rel := fun r r' => r.1 = r'.1 ∧ Masked bad r.2 w r'.2) ?_ fun r r' h => ?_
    · simp only [openReal, openCore]
      split_ifs with h
      · obtain ⟨r, k, e⟩ := prims_other g (cut := s.cut) (cut' := ⊥) h y s.net
        rw [fixed_prim, fixed_prim, V.net, (e s.tab t.tab).1, (e s.tab t.tab).2, PMF.pure_map, PMF.pure_map]
        exact Coupled.pure ⟨rfl, V.loc, V.cur, rfl, V.cut, V.seen, V.good⟩
      · exact Coupled.pure ⟨rfl, V.loc, V.cur, V.net, V.cut, V.seen, V.good⟩
    · erw [PMF.pure_map]
      exact Coupled.pure ⟨h.1, rfl, h.2⟩
  · erw [under', under, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, V.loc, V.cur, V.net, congrArg (· ⊔ p) V.cut, V.seen, V.good⟩
end Common.Channels.Apart
