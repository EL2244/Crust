import RangeKeys.Proof.ListsRun
/-! # The exact simulation -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {α β : Type}

/-! ## The left side, on renamed cells -/
def served (a : Rho × Mat) (sk : Fin Y.n → G.Γ.SK) (x : Move Y X) (s : State Y) : Full.Code G X (x.Reply × State Y) :=
  (host a x s).via (below sk)
theorem up_below (sk : Fin Y.n → G.Γ.SK) (p : Full.Code G X α) : (up p).via (below sk) = p := by
  rw [up, Common.via_via]; simp only [via_call]; exact via_self p
abbrev LowCode (G : Setting) (X : Full.Dealing G) := Prog (Low G X) (Low.Ans G X)
variable (hN : G.N ≤ 128)
theorem open_onH (o) (p : P α) : Only ((moving (Y := Y) (X := X) E hN).Open o) (onH p) :=
  only_via (only_true p) fun _ _ => only_call fun _ h => by cases h
omit hN in
theorem common_session (L : Listing Y) (z : Full.Point L.on (dealing X L)) :
    Only (fun y : Full.Point G X => session y = session (G := L.on) z) (common L z) := by
  cases z <;> exact only_call rfl
theorem served_open (a sk) (x : Move Y X) (s : State Y) : Only ((moving E hN).Open s.opened) (served a sk x s) ∧
    Leaves (fun r => ∀ κ L, s.opened κ = some L → r.2.opened κ = some L) (served a sk x s) := by
  have same : ∀ κ L, s.opened κ = some L → s.opened κ = some L := fun _ _ => id
  cases x <;> simp only [served, host, Common.via_map, via_ite, up_below, Common.via_pure, via_call]
  · exact ⟨only_map _ (only_call fun _ h => by cases h), RangeKeys.leaves_map _ fun _ => same⟩
  · exact ⟨only_map _ (only_call fun _ h => by cases h), RangeKeys.leaves_map _ fun _ => same⟩
  · exact ⟨only_map _ (only_call fun _ h => by cases h), RangeKeys.leaves_map _ fun _ => same⟩
  · refine ⟨trivial, fun k L' e => ?_⟩
    unfold State.begin; split
    · rename_i z; exact update_stays z.1 _ _ _ e
    · exact e
  · rename_i L κ t
    split
    · rename_i o
      refine ⟨only_map _ (only_via (turn_here (G := L.on) a _ κ t _).1 fun z hz => only_mono (common_session L z) fun y e k hk => ?_),
        RangeKeys.leaves_map _ fun _ => same⟩
      have hk' : k ∈ session y := by cases y <;> first | exact hk | (cases hk)
      rw [hz k (e ▸ hk'), o]; simp
    · exact ⟨trivial, same⟩
  · split; exacts [⟨only_map _ (open_onH hN _ _), RangeKeys.leaves_map _ fun _ => same⟩, ⟨trivial, same⟩]
def lowHash (p : P α) : LowCode G X α := p.via fun x => call (Sum.inl (Full.Point.h x))
theorem onH_read (o) (p : P α) : (onH p).via ((moving (Y := Y) (X := X) E hN).read o) = lowHash p := by
  rw [onH, Common.via_via]; rfl
variable (E) in
def leftCode (𝒜 : Adversary Y X) : LowCode G X ((Rho × Mat) × Forgery Y × Prop × State Y) := do
  let a ← sample (unif (Rho × Mat)); let k ← lowHash (each Y.n fun _ => G.Γ.keygen)
  let y ← (𝒜 (a, fun j => (k j).1)).serve (fun x s => (served a (fun j => (k j).2) x s).via ((moving E hN).read s.opened)) .empty
  pure (a, y.1, ← lowHash (passes a (fun j => (k j).1) y.1), y.2)
abbrev lowLaw (G : Setting) (X : Full.Dealing G) :=
  laws (Full.Point.law (G := bare G) (X := bareDealing X)) (Full.Point.law (G := G) (X := X))
theorem left_le (𝒜 : Adversary Y X) : mean (lazy Full.Point.law (run 𝒜) fun _ => none) (fun r => ind (Kept r)) ≤
    mean (lazy (lowLaw G X) (leftCode E hN 𝒜) fun _ => none) fun r => ind (Kept r) := by
  have c : Coupled (fun r r' => r.1 = r'.1) 1 0 (lazyT Full.Point.law (run 𝒜) fun _ => none)
      (lazyT (lowLaw G X) (leftCode E hN 𝒜) fun _ => none) := by
    refine coupled_same _ fun a => ?_
    have e : (each Y.n fun _ => onH (X := X) G.Γ.keygen) = onH (each Y.n fun _ => G.Γ.keygen) := (via_each ..).symm
    show Coupled _ _ _ (lazyT _ ((each Y.n fun _ => onH G.Γ.keygen) >>= _) _) (lazyT _ (lowHash _ >>= _) _)
    rw [e, lazyT_bind, lazyT_bind, ← onH_read (Y := Y) (E := E) hN fun _ => none]
    refine coupled_seq (Renaming.step (open_onH hN _ _) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩) fun k k' c => ?_
    rw [← c.1, lazyT_bind, lazyT_bind, Common.via_serve]
    refine coupled_seq (Renaming.run State.opened (fun x s => (served_open (E := E) hN a _ x s).1)
      (fun x s => (served_open (E := E) hN a _ x s).2)
      _ _ c.2) fun y y' d => ?_
    rw [← d.1, lazyT_bind, lazyT_bind, ← onH_read (Y := Y) (E := E) hN y.1.2.opened]
    exact coupled_seq (Renaming.step (open_onH hN _ _) d.2) fun z z' b => Coupled.pure (by rw [b.1])
  have := c (fun r => ind (Kept r.1)) (fun r => ind (Kept r.1)) (fun _ => ind_le_one _) fun _ _ e => e ▸ le_rfl
  rw [lazy_eq_map, lazy_eq_map, mean_map, mean_map]; simpa using this

/-! ## The right side -/
variable (E) in
def playing (𝒜 : Adversary Y X) (a : Rho × Mat) : Lower G X (RangeKeys.Forgery (bare G)) := do
  let k ← each Y.n fun _ => lowH G.Γ.keygen
  let y ← (𝒜 (a, fun j => (k j).1)).serve (plays E a fun j => (k j).2) (.empty, fun _ _ => none)
  pure ⟨y.1.pk, [], y.1.who, fun _ => (), y.1.msg, y.1.sigs⟩
def ending (a : Rho × Mat) (y : RangeKeys.Forgery (bare G) × Under G) : Full.Code (bare G) (bareDealing X) Prop :=
  (fun ok => InSession ⟨a, fun _ => (), y.1, ok, y.2.1⟩) <$> (RangeKeys.passes a (fun _ => ()) y.1).via fun x => Full.read (.h x)
variable (E) in
def rightCode (𝒜 : Adversary Y X) : LowCode G X Prop := do
  let a ← sample (unif (Rho × Mat))
  Full.onLeft (ending a (← (playing E 𝒜 a).serve (Full.lifted (Full.host a fun _ => ())) (.empty, ∅)))
omit hN in
theorem right_eq (𝒜 : Adversary Y X) :
    Full.chance (toFull E 𝒜) InSession = (mean (lazy (lowLaw G X) (rightCode E 𝒜) fun _ => none) ind).toReal := by
  have e : aside Full.Point.law (rightCode E 𝒜) = InSession <$> Full.game (toFull E 𝒜) := by
    refine (Full.aside_left Full.Point.law (sample _) _).trans ?_
    simp only [Full.game, _root_.map_bind]
    refine congrArg _ (funext fun a => (Full.serve_keeps Full.Point.law _ _ (ending a) _ _).trans ?_)
    rw [show (each (bare G).N fun _ => (bare G).Γ.keygen.via fun x => Full.read (X := bareDealing X) (.h x)) = pure fun _ => ((), ())
      from each_pure _, pure_bind]
    simp only [ending, map_pure, bind_pure_comp]
    rfl
  rw [Full.chance, ← e, Reshare.lazy_aside, mean_ind_true]

/-! ## At fixed cells -/
variable (g : (z : Low G X) → Low.Ans G X z) (a : Rho × Mat)
def hashAt : Bytes → Out := fun x => g (.inl (.h x))
omit hN in
theorem fixed_lowHash (p : P α) : fixed g (lowHash p) = fixed (V := fun _ => Out) (hashAt g) p := fixed_via' g _ _ (fun _ => rfl) p
omit hN in
theorem fixed_lifted (y c) : fixed g (Full.lifted (Full.host a fun _ => ()) y c) = .pure (lowOf g a y c) := by
  rcases y with m | z
  · refine (fixed_via' g _ (gB g) (fun _ => rfl) _).trans (fixed_eval _ ?_)
    rcases m with (x | _ | ⟨κ, l, x⟩ | _) | _ | ⟨κ, i⟩ | ⟨κ, l⟩ | ⟨κ, i, φ⟩
    exacts [fun _ => trivial, fun _ => trivial, (turn_here a _ κ (.ask l x) c).2,
      by simp only [Full.host, RangeKeys.host]; split <;> trivial, fun _ => trivial,
      (turn_here a _ κ (.points i) c).2, (turn_here a _ κ (.seeds l) c).2, (turn_here a _ κ (.scores i φ) c).2]
  · rfl
abbrev lowP : (y : Full.Move (bare G) (bareDealing X) ⊕ Full.Point G X) → Under G → PMF (Two Full.Move.Reply Full.Point.Ans y × Under G) :=
  fun y c => .pure (lowOf g a y c)
omit hN in
theorem law_lowH (p : P α) (c) : lawWith (lowP g a) (lowH p) c = (fixed (V := fun _ => Out) (hashAt g) p).map (·, c) := by
  induction p with
  | ret x => exact (PMF.pure_map (·, c) x).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (PMF.pure_bind ..).trans (ih _)
theorem fixed_read (o : Fin G.U → Option (Listing Y)) (p : Full.Code G X α) : fixed g (p.via ((moving E hN).read o)) =
    fixed (fun z => ((moving E hN).cell o z).2 (g ((moving E hN).cell o z).1)) p := fixed_via' g _ _ (fun _ => rfl) p
omit hN in
theorem move_both (hY : Y.Fit E w) (sk) {s : State Y} {n c} (h : Rel g a s n c) (x : Move Y X) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ r.2 = r'.1.2.1 ∧ Rel g a r.2 r'.1.2.2 r'.2) 1 0
      (fixed g ((served a sk x s).via ((moving E hY.base.size.2).read s.opened))) (lawWith (lowP g a) (plays E a sk x (s, n)) c) := by
  cases x with
  | hash x => rw [law_walk _ (p := plays E a sk (.hash x) (s, n)) fun _ => trivial]; exact Coupled.pure ⟨rfl, rfl, h⟩
  | commit e op => rw [law_walk _ (p := plays E a sk (.commit e op) (s, n)) fun _ => trivial]; exact Coupled.pure ⟨rfl, rfl, h⟩
  | draw e σ => rw [law_walk _ (p := plays E a sk (.draw e σ) (s, n)) fun _ => trivial]; exact Coupled.pure ⟨rfl, rfl, h⟩
  | «open» κ L =>
    refine Coupled.pure ⟨rfl, rfl, ?_⟩
    show Rel g a (s.begin κ L) n c
    unfold State.begin; split
    · rename_i z; exact rel_open h z.1 z.2.1 z.2.2.1
    · exact h
  | turn L κ t =>
    rw [fixed_read]; simp only [served, host, plays, via_ite, Common.via_map, up_below, Common.via_pure]
    split
    · rename_i o
      obtain ⟨f1, f2⟩ := rel_turn hY h o t
      have th := turn_here (G := L.on) a (fun _ => ()) κ t (s.steps L)
      rw [law_walk _ (noDraw_map _ (tame_turn (g := g) ..).1.2), Hop.fixed_map,
        fixed_eval _ (noDraw_via th.2 fun z => by cases z <;> exact noDraw_call _), eval_via,
        eval_only (v' := gOn E g L) (only_mono th.1 fun z hz => ?_), PMF.pure_map, walk_map, f1]
      · exact Coupled.pure ⟨rfl, rfl, f2⟩
      · cases z with
        | h => rfl
        | g | draw =>
          have := hz _ rfl
          show (target E (some (Y.named _)) _).2 (g _) = _
          rw [this, ← h.named κ L o]; rfl
        | seed | coef | mask =>
          have := hz _ rfl
          show (target E (s.opened _) _).2 (g _) = _
          rw [this, o]; rfl
    · exact Coupled.pure ⟨rfl, rfl, h⟩
  | sign j m =>
    simp only [served, host, plays, via_ite, Common.via_map, Common.via_pure, via_call, below, onH_read]
    split
    · rw [Hop.fixed_map, fixed_lowHash, lawWith_map, law_lowH, PMF.map_comp]
      exact coupled_same _ fun _ => Coupled.pure ⟨rfl, rfl, h⟩
    · exact Coupled.pure ⟨rfl, rfl, h⟩
omit hN in
theorem serve_both (hY : Y.Fit E w) (sk) (p : Prog (Move Y X) Move.Reply α) {s : State Y} {n c} (h : Rel g a s n c) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ Rel g a r.2 r'.1.2.2 r'.2) 1 0
      (fixed g (p.serve (fun x s => (served a sk x s).via ((moving E hY.base.size.2).read s.opened)) s))
      (lawWith (lowP g a) (p.serve (plays E a sk) (s, n)) c) := by
  induction p generalizing s n c with
  | ret x => exact Coupled.pure ⟨rfl, h⟩
  | draw l k ih => exact coupled_same l fun b => ih b h
  | ask x k ih =>
    show Coupled _ _ _ (fixed g (_ >>= _)) (lawWith _ (_ >>= _) c)
    rw [Hop.fixed_bind, lawWith_seq]
    refine coupled_seq (move_both g a hY sk h x) fun r r' d => ?_
    have := ih r.1 d.2.2
    rwa [d.1, d.2.1] at this ⊢
omit hN in
theorem end_in (hY : Y.Fit E w) {s : State Y} {n c} (h : Rel g a s n c) (f : Forgery Y) {ok ok' : Prop} (i : ok → ok')
    (x : Kept (a, f, ok, s)) : InSession (G := bare G) ⟨a, fun _ => (), ⟨f.pk, [], f.who, fun _ => (), f.msg, f.sigs⟩, ok', c.1⟩ := by
  obtain ⟨x1, ⟨l, hl, x2⟩, x3⟩ := x
  obtain ⟨κ, t, terms, e1, e2⟩ := (h.sure f.L).vouched _ x2
  have o : s.opened κ = some f.L := by
    by_contra z; have := (h.other κ f.L z).1; rw [this] at e1; cases e1
  have y := (h.along κ f.L o).2.sync
  refine ⟨i x1, κ, f.L.perm l, t, ((y.proc l hl).t).trans e1, (hY.names _ _ _ _ e2).2.symm, lt_of_le_of_lt (card_le_card ?_) x3⟩
  intro z hz
  obtain ⟨hz, hκ⟩ := mem_filter.1 hz
  obtain ⟨h1, u, π, r, t', h2, h3, h4, h5⟩ := mem_filter.1 hz
  subst hκ
  obtain ⟨j, rfl⟩ := f.L.perm.surjective u
  have hj : ¬ f.L.Filled j := (h.inv.plan_ok h2.1).1
  have fl := h.flagged _ _ z.2 (h2.2.1 ▸ Option.some_ne_none _)
  obtain ⟨π', r', h6, rfl⟩ := y.req j hj _ _ h2.2.1
  exact mem_filter.2 ⟨mem_filter.2 ⟨h1, j, π', r', t', h6, h3, (y.proc j hj).t ▸ h4, h5⟩, fl⟩
omit hN in
theorem opens : Opens := fun G Y X E 𝒜 i => by
  let note (y : Full.Move (bare G) (bareDealing X) ⊕ Full.Point G X) (S : Finset (Fin G.U)) : Lower G X (_ × Finset (Fin G.U)) :=
    (·, (y.elim askedFull fun _ => none).elim S (insert · S)) <$> call y
  have under {β : Type} {P : β × Finset (Fin G.U) → Prop} (p : Lower G X β) (S T) (h : Leaves P (p.serve note S)) :
      Leaves (fun r => P (r.1.1, r.2)) ((p.serve (keeps Full.Point.law) T).serve
        (fun x (S : Finset (Fin G.U)) => (·, (askedFull (G := bare G) x).elim S (insert · S)) <$> call x) S) := by
    induction p generalizing S T with
    | ret x => exact h
    | draw l k ih => exact fun b => ih b S T (h b)
    | ask y k ih =>
      rcases y with x | z
      · exact fun r => ih r _ T (h r)
      · show Leaves _ ((keeps Full.Point.law (.inr z) T >>= _).serve _ S)
        simp only [keeps]; split; exacts [ih _ S T (h _), fun v => ih v S _ (h v)]
  have stay {β : Type} {p : Lower G X β} {κ : Option (Fin G.U)} (h : Only (fun y => ∀ k ∈ y.elim askedFull fun _ => none, some k = κ) p)
      (S) : Leaves (fun r => ∀ k ∈ r.2, k ∈ S ∨ some k = κ) (p.serve note S) := by
    induction p generalizing S with
    | ret x => exact fun _ => .inl
    | draw l k ih => exact fun b => ih b (h b) S
    | ask y k ih =>
      refine fun r => leaves_mono (ih r (h.2 r) _) fun _ z j hj => (z j hj).elim (fun x => ?_) .inr
      cases e : y.elim askedFull fun _ => none with
      | none => exact .inl (by simpa only [e, Option.elim] using x)
      | some j' =>
        have x : j = j' ∨ j ∈ S := mem_insert.1 (by simpa only [e, Option.elim] using x)
        exact x.symm.imp_right fun q : j = j' => q ▸ h.1 j' e
  have lh {β : Type} (p : P β) : Only (fun y => ∀ k ∈ y.elim askedFull fun _ => none, some k = none) (lowH (X := X) p) :=
    only_via (only_true p) fun _ _ => only_call fun _ h => by cases h
  let I (u : (State Y × Notes G) × Finset (Fin G.U)) := (∀ k ∈ u.2, u.1.1.opened k ≠ none) ∧ #{k | u.1.1.opened k ≠ none} ≤ Y.most
  have key (sk) (x : Move Y X) (u : State Y × Notes G) (S) (h : I (u, S)) :
      Leaves (fun r => I (r.1.2, r.2)) ((plays E i.1 sk x u).serve note S) := by
    have calm {p : Lower G X x.Reply} (o : Only (fun y => ∀ k ∈ y.elim askedFull fun _ => none, some k = none) p) :
        Leaves (fun r => I (r.1.2, r.2)) (((·, u) <$> p).serve note S) := by
      rw [serve_map]; exact RangeKeys.leaves_bind (stay o S) fun r z => ⟨fun k hk => h.1 k ((z k hk).resolve_right (by simp)), h.2⟩
    cases x with
    | hash | commit | draw => exact calm (only_call fun _ h => by cases h)
    | sign j m => simp only [plays]; split; exacts [calm (lh _), h]
    | «open» κ L =>
      show I ((u.1.begin κ L, u.2), S)
      unfold State.begin; split
      · rename_i z
        refine ⟨fun k hk => ?_, (card_le_card (t := insert κ (univ.filter fun k => u.1.opened k ≠ none)) fun k hk => ?_).trans
          ((card_insert_le ..).trans z.2.2.2)⟩
        · by_cases q : k = κ; exacts [by simp [q], by simpa [q] using h.1 k hk]
        · by_cases q : k = κ; exacts [by simp [q], by simpa [q] using hk]
      · exact h
    | turn L κ t =>
      simp only [plays]; split
      · rename_i o
        rw [serve_map]
        exact RangeKeys.leaves_bind (stay (κ := some κ) (only_mono (tame_turn (g := fun z => (lowLaw G X z).support_nonempty.some) ..).1.1
          fun _ z k hk => congrArg some (z.2 k hk)) S) fun r z =>
          ⟨fun k hk => (z k hk).elim (h.1 k) fun q => by cases q; show u.1.opened _ ≠ none; simp [o], h.2⟩
      · exact h
  show Leaves _ ((Prod.fst <$> (playing E 𝒜 i.1).serve (keeps Full.Point.law) fun _ => none).serve _ ∅)
  rw [serve_map]
  refine RangeKeys.leaves_bind (under (P := (#·.2 ≤ Y.most)) _ _ _ ?_) fun _ => id
  rw [playing, serve_seq]
  refine RangeKeys.leaves_bind (stay (only_each fun _ => lh _) ∅) fun k z => ?_
  rw [serve_seq, serve_serve_pair]
  refine RangeKeys.leaves_bind (RangeKeys.leaves_bind (leaves_serve_inv (I := I) (fun x u hu => RangeKeys.leaves_bind (key _ x u.1 u.2 hu)
    fun _ => id) _ ⟨fun j hj => (z j hj).elim (by simp) (by simp), by simp [State.empty]⟩) (P' := fun r => I (r.1.2, r.2)) fun _ => id)
    fun r h => show #r.2 ≤ Y.most from (card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, h.1 k hk⟩).trans h.2
theorem simulates : Simulates := fun G Y X E w hY 𝒜 => by
  rw [right_eq, kept, lazy_map, ← mean_ind_true, mean_map]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) ((left_le (E := E) hY.base.size.2 𝒜).trans ?_)
  refine averaged _ _ _ _ _ _ _ _ _ fun g => ?_
  show mean _ _ ≤ mean _ _
  simp only [leftCode, rightCode, mean_fixed_bind, mean_fixed_sample, fixed_lowHash, Hop.fixed_pure, mean_pure]
  refine mean_mono _ fun a _ => ?_
  have e : (each Y.n fun _ => lowH (X := X) G.Γ.keygen) = lowH (each Y.n fun _ => G.Γ.keygen) := (via_each ..).symm
  rw [fixed_serve', show (fun y c => fixed g (Full.lifted (Full.host a fun _ => ()) y c)) = lowP g a from
    funext fun y => funext fun c => fixed_lifted g a y c, playing, e, mean_lawWith_seq, law_lowH, mean_map]
  refine mean_mono _ fun k _ => ?_
  rw [mean_lawWith_seq]
  refine (serve_both g a hY _ _ rel_start _ _ (fun _ => mean_ind_le_one _ _) fun r r' d => ?_).trans
    ((add_zero _).trans (one_mul _)).le
  rw [mean_lawWith_pure, Lists.mean_passes, Full.onLeft, fixed_via' g _ (gB g) (fun _ => rfl), ending, mean_fixed_map,
    fixed_via' (gB g) _ (hashAt g) (fun _ => rfl), RangeKeys.mean_passes, ← d.1]
  refine mean_le _ fun card _ => le_mean _ fun card' hc => ind_mono (end_in g a hY d.2 r.1 fun ok => ⟨fun i _ => ?_, ok.2.2⟩)
  have : each (bare G).D (verdict (G := bare G) (hashAt g) (fun _ => ())
      ⟨r.1.pk, [], r.1.who, fun _ => (), r.1.msg, r.1.sigs⟩) = .pure fun _ => True := by
    refine (fixed_each' (V := fun _ : Bytes => Out) (hashAt g) fun _ => pure True).symm.trans ?_
    rw [each_pure]; rfl
  rw [this, PMF.mem_support_pure_iff] at hc
  rw [hc]; trivial
end RangeKeys.Lists
