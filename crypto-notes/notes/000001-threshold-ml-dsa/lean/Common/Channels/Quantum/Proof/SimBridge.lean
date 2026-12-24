import Common.Channels.Quantum.Proof.SimCore
/-! # The hosts of the joins as worlds that draw -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Prog Fixed
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {β γ κ Q : Type} {R : Q → Type}

theorem win_pack {σ σ' : Type} {k : (x : Q) → σ → Draws (R x × σ)} {k' : (x : Q) → σ' → Draws (R x × σ')} (pack : σ → σ')
    (h : ∀ x s, k' x (pack s) = (fun r => (r.1, pack r.2)) <$> k x s) (Z : Prog Q R Prop) (s : σ) :
    win (lawOf k) Z s = win (lawOf k') Z (pack s) :=
  win_le_of_leafwise (I := fun s t => t = pack s) (fun x s t e => by
    rw [e, h, ← id_map (k x s), Functor.map_map]; exact .maps _ fun _ => ⟨rfl, rfl⟩) Z rfl

/-! ## A world over a box -/
section Over
variable (B : Box Q R)
/-- A program on the box's calls, with the box's cells drawn as they are read. -/
def thru (p : Prog Q R β) (u : B.β × Tab B.V) : Draws (β × B.β × Tab B.V) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (p.serve B.host u.1).serve (lazyHost B.ν) u.2
theorem thru_pure (a : β) (u) : thru B (pure a) u = pure (a, u) := rfl
theorem thru_bind (p : Prog Q R β) (f : β → Prog Q R γ) (u) : thru B (p >>= f) u = thru B p u >>= fun r => thru B (f r.1) r.2 := by
  simp only [thru, serve_seq, _root_.map_bind, bind_map_left]
theorem thru_map (f : β → γ) (p : Prog Q R β) (u) : thru B (f <$> p) u = (fun r => (f r.1, r.2)) <$> thru B p u := by
  simp only [thru, serve_map, Functor.map_map]
theorem thru_sample (p : PMF β) (u) : thru B (sample p) u = (·, u) <$> sample p := rfl
theorem thru_lookup {X Y : Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X) (u) :
    thru B (lookup T x) u = (·, u) <$> lookup T x := by unfold lookup; cases T x <;> rfl
variable (m : Meets Γ Q R κ) (bad : τ.Id → Prop)
/-- The world of `m` over `B`. -/
def onBox : DM Γ (κ × B.β × Tab B.V) where
  get k x := (fun r => (r.1, k.1, r.2)) <$> thru B (m.get k.1 x) k.2
  commit a i k := (fun r => (r.1.1, r.1.2, r.2)) <$> thru B (m.commit a i k.1) k.2
  release a i r k := (fun r => (r.1.1, r.1.2, r.2)) <$> thru B (m.release a i r k.1) k.2
def packB (w : WSt Γ κ) (u : B.β × Tab B.V) : WSt Γ (κ × B.β × Tab B.V) := ⟨w.loc, w.cur, w.named, w.tab, w.k, u⟩
theorem run_over (c) (p : Γ.Code β) (w : WSt Γ κ) (u) : runD (onBox B m) bad (packB B w u) c p =
    (fun r => (r.1.1, packB B r.1.2 r.2)) <$> thru B (w.run m bad c p) u := by
  induction p generalizing w u with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b w u)
  | ask x k ih =>
    have one : primD (onBox B m) bad c x (packB B w u) = (fun r => (r.1.1, packB B r.1.2 r.2)) <$> thru B (wserve m bad c x w) u := by
      cases x with
      | key => rfl
      | G a j r => simp only [primD, wserve, onBox, thru_map, Functor.map_map]; rfl
      | stream j x =>
        cases c with
        | none => rfl
        | some i =>
          simp only [primD, wserve]
          split_ifs
          · rfl
          · rfl
          · simp only [thru_map, thru_lookup, Functor.map_map]; rfl
    show primD _ bad c x _ >>= _ = _ <$> thru B (wserve m bad c x w >>= _) u
    rw [one, thru_bind]
    simp only [_root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
theorem core_over (x : Core Γ) (w : WSt Γ κ) (u) : coreD (onBox B m) bad x (packB B w u) =
    (fun r => (r.1.1, packB B r.1.2 r.2)) <$> thru B (coreW m bad x w) u := by
  cases x with
  | prim c y =>
    simp only [coreD, coreW]
    split_ifs
    exacts [run_over B m bad c _ w u, rfl]
  | hear i e =>
    simp only [coreD, coreW]
    split_ifs
    · rfl
    · rw [run_over, thru_map]; simp only [Functor.map_map]; rfl
  | emit i n x =>
    simp only [coreD, coreW]
    change (if bad i ∨ ¬ Allowed (w.cur i) (w.loc i) x then _ else emitD _ bad i n ((w.cur i).getD .none) _ x) = _
    split_ifs
    · rfl
    have other (x) : (fun r => (r.1.1, { r.2 with loc := update w.loc i r.1.2 })) <$>
        runD (onBox B m) bad (packB B w u) i (Suite.emit i n ((w.cur i).getD .none) (w.loc i) x) =
        (fun r => (r.1.1, packB B r.1.2 r.2)) <$> thru B ((fun r => (r.1.1, { r.2 with loc := update w.loc i r.1.2 })) <$>
          w.run m bad i (Suite.emit i n ((w.cur i).getD .none) (w.loc i) x)) u := by
      rw [run_over, thru_map]; simp only [Functor.map_map]; rfl
    cases x with
    | send => exact other _
    | passes => exact other _
    | follow => exact other _
    | commit a δ =>
      simp only [emitD, WSt.emit]
      change (if ρ.Member i a ∧ ¬ (w.loc i).used (ρ.ctx a.1) then _ else _) = _
      split_ifs
      swap
      · rfl
      simp only [run_over, thru_bind, _root_.map_bind, bind_map_left]
      refine congrArg _ (funext fun z => ?_)
      simp only [onBox, bind_map_left]
      refine congrArg _ (funext fun y => ?_)
      erw [run_over B m bad i _ { z.1.2 with k := y.1.2 } y.2, Functor.map_map, map_eq_pure_bind]
      rfl
    | release a =>
      simp only [emitD, WSt.emit]
      change (match (w.loc i).own a with | some o => _ | none => _) = _
      rcases (w.loc i).own a with _ | ⟨h, c, r₀⟩
      · rfl
      simp only [thru_bind, _root_.map_bind, onBox, bind_map_left]
      refine congrArg _ (funext fun y => ?_)
      erw [run_over B m bad i _ { w with k := y.1.2 } y.2, Functor.map_map, map_eq_pure_bind]
      rfl
theorem winOver_core (k₀ : κ) (Z) :
    winOver m k₀ B bad Z = win (lawOf (coreD (onBox B m) bad)) Z (.init (k₀, B.b₀, fun _ => none)) :=
  win_pack (k := inlineCore m B bad) (fun u => packB B u.1 u.2) (fun x u => by
    rw [core_over, inlineCore, thru, Functor.map_map, Functor.map_map]) Z _
end Over
variable (bad : τ.Id → Prop)

/-! ## The real parties -/
abbrev GTab (Γ : Suite ρ) := Pt Γ → Option Γ.Com
def dmReal : DM Γ (GTab Γ) where
  get T x := lookup T x
  commit a i T := sample (unif Γ.Rnd) >>= fun r => (fun y => ((r, y.1), y.2)) <$> lookup T (ρ.ctx a.1, i, r)
  release _ _ r T := pure (r, T)
def packR (s : RealSt Γ) : WSt Γ (GTab Γ) := ⟨s.loc, s.cur, s.net.named, s.tab, s.net.G⟩
theorem run_real (c) (p : Γ.Code β) (s : RealSt Γ) :
    runD dmReal bad (packR s) c p = (fun r => (r.1, packR r.2)) <$> s.run bad c p := by
  rw [RealSt.run, Functor.map_map]
  refine serve_only (G := fun _ => True) (fun z : Γ.Net × Table Γ => (⟨s.loc, s.cur, z.1.named, z.2, z.1.G⟩ : WSt Γ (GTab Γ)))
    (fun x z _ => ?_) (Only.all p) (s.net, s.tab)
  cases x with
  | key => rfl
  | G a j r => simp only [primD, dmReal, Suite.serve]; erw [Functor.map_map]
  | stream j x =>
    cases c with
    | none => rfl
    | some i =>
      simp only [primD, Suite.serve]
      split_ifs
      · rfl
      · rfl
      · simp only [Suite.random, Functor.map_map]
theorem runD_seq (m : DM Γ κ) (s : WSt Γ κ) (c) (p : Γ.Code β) (f : β → Γ.Code γ) :
    runD m bad s c (p >>= f) = runD m bad s c p >>= fun r => runD m bad r.2 c (f r.1) := serve_seq ..
theorem runD_hash (m : DM Γ κ) (s : WSt Γ κ) (c a j r) :
    runD m bad s c (hashG a j r) = (fun y => (y.1, { s with k := y.2 })) <$> m.get s.k (a, j, r) := serve_call ..
theorem runD_sample (m : DM Γ κ) (s : WSt Γ κ) (c) (p : PMF β) : runD m bad s c (sample p) = (·, s) <$> sample p := rfl
theorem runD_pure (m : DM Γ κ) (s : WSt Γ κ) (c) (a : β) : runD m bad s c (pure a) = pure (a, s) := rfl
theorem core_real (x : Core Γ) (s : RealSt Γ) :
    coreD dmReal bad x (packR s) = (fun r => (r.1, packR r.2)) <$> realCore bad x s := by
  cases x with
  | prim c y =>
    simp only [coreD, realCore]
    split_ifs
    exacts [run_real bad c _ s, rfl]
  | hear i e =>
    simp only [coreD, realCore]
    split_ifs
    · rfl
    · rw [run_real]; simp only [Functor.map_map]; rfl
  | emit i n x =>
    simp only [coreD, realCore]
    change (if bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x then _ else emitD _ bad i n ((s.cur i).getD .none) _ x) = _
    split_ifs
    · rfl
    have other (x) : (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$>
        runD dmReal bad (packR s) i (Suite.emit i n ((s.cur i).getD .none) (s.loc i) x) =
        (fun r => (r.1, packR r.2)) <$> (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$>
          s.run bad i (Suite.emit i n ((s.cur i).getD .none) (s.loc i) x) := by
      rw [run_real]; simp only [Functor.map_map]; rfl
    cases x with
    | send => exact other _
    | passes => exact other _
    | follow => exact other _
    | release a =>
      refine Eq.trans ?_ (other _)
      simp only [emitD]
      change (match (s.loc i).own a with | some o => _ | none => _) = _
      rcases e : (s.loc i).own a with _ | ⟨h, c, r₀⟩
      · simp only [Suite.emit, e]
        change pure _ = pure (Msg.none, ({ packR s with loc := update s.loc i (s.loc i) } : WSt Γ (GTab Γ)))
        rw [update_eq_self]; rfl
      · simp only [dmReal, pure_bind]
        change _ <$> runD _ bad (packR s) i (Suite.emit i n _ { s.loc i with own := update (s.loc i).own a (some (h, c, r₀)) } _) = _
        rw [← e, update_eq_self]; rfl
    | commit a δ =>
      refine Eq.trans ?_ (other _)
      simp only [emitD, Suite.emit]
      change (if ρ.Member i a ∧ ¬ (s.loc i).used (ρ.ctx a.1) then _ else _) = _
      split_ifs
      swap
      · change pure _ = pure (Msg.none, ({ packR s with loc := update s.loc i (s.loc i) } : WSt Γ (GTab Γ)))
        rw [update_eq_self]; rfl
      simp only [runD_seq, runD_hash, runD_sample, runD_pure, runD_noG _ _ _ _ (noG_share ..), runD_noG _ _ _ _ (noG_tags ..),
        bind_map_left, Functor.map_map, _root_.map_bind, map_pure, dmReal, LawfulMonad.bind_assoc]
      simp only [map_eq_pure_bind]
      rfl
theorem win_real (Z) : win (lawOf (realCore (Γ := Γ) bad)) Z .init = win (lawOf (coreD dmReal bad)) Z (.init fun _ => none) :=
  win_pack packR (core_real bad) Z _

/-! ## The last real world -/
/-- Written values, pairs of commitments, fingerprints and pads. -/
abbrev DTab (Γ : Suite ρ) := GTab Γ × (ρ.At → τ.Id → Option Γ.Com) × (Pt Γ → Option Γ.Fp) × (ρ.Cx × τ.Id × Γ.Fp → Option Γ.W)
def dmLast : DM Γ (DTab Γ) where
  get k x := match k.1 x with
    | some y => pure (y, k)
    | none => lookup k.2.2.1 x >>= fun f => (fun g => ((f.1, g.1), k.1, k.2.1, f.2, g.2)) <$> lookup k.2.2.2 (x.1, x.2.1, f.1)
  commit a i k := (fun y => ((default, y), k.1, put k.2.1 a i y, k.2.2)) <$> sample (unif Γ.Com)
  release a i _ k := (fun r => (r, (k.2.1 a i).elim k.1 fun y => update k.1 (ρ.ctx a.1, i, r) (some y), k.2)) <$> sample (unif Γ.Rnd)
def packD (s : RealD Γ) : WSt Γ (DTab Γ) := ⟨s.loc, s.cur, s.net.named, s.tab, s.net.written, s.net.late, s.net.fp, s.net.pad⟩
theorem run_last (c) (p : Γ.Code β) (s : RealD Γ) :
    runD dmLast bad (packD s) c p = (fun r => (r.1, packD r.2)) <$> s.run bad c p := by
  rw [RealD.run, Functor.map_map]
  refine serve_only (G := fun _ => True) (fun z : DNet Γ × Table Γ => packD ⟨s.loc, s.cur, z.1, z.2⟩)
    (fun x z _ => ?_) (Only.all p) (s.net, s.tab)
  cases x with
  | key => rfl
  | G a j r =>
    simp only [primD, dmLast, dserve, DNet.G, packD]
    cases z.1.written (a, j, r) with
    | some y => rfl
    | none => simp only [_root_.map_bind, Functor.map_map, map_pure]; simp only [map_eq_pure_bind]
  | stream j x =>
    cases c with
    | none => rfl
    | some i =>
      simp only [primD, dserve]
      split_ifs
      · rfl
      · rfl
      · simp only [Functor.map_map]; rfl
theorem last_noG (c) {p : Γ.Code β} (hp : Only NoG p) (s : RealD Γ) : s.run bad c p = (fun r => (r.1,
    { s with net := { s.net with named := r.2.1 }, tab := r.2.2 })) <$> p.serve (prim0 bad c) (s.net.named, s.tab) := by
  have := serve_only (G := NoG) (h := prim0 bad c) (h' := dserve bad c) (fun z : Channels.Named Γ × Table Γ =>
    (({ s.net with named := z.1 }, z.2) : DNet Γ × Table Γ)) (fun x z g => ?_) hp (s.net.named, s.tab)
  · rw [RealD.run, show p.serve (dserve bad c) (s.net, s.tab) = _ from this, Functor.map_map]
  cases x with
  | G => exact g.elim
  | key => rfl
  | stream j x =>
    cases c with
    | none => rfl
    | some i =>
      simp only [prim0, dserve]
      split_ifs
      · rfl
      · rfl
      · simp only [Functor.map_map]
theorem noG_release (i : τ.Id) (n e) (l : Γ.Local) (a) : Only NoG (Suite.emit i n e l (.release a)) := by
  simp only [Suite.emit]
  split
  exacts [(noG_tags ..).map _, trivial]
theorem core_last (x : Core Γ) (s : RealD Γ) :
    coreD dmLast bad x (packD s) = (fun r => (r.1, packD r.2)) <$> realCoreD bad x s := by
  cases x with
  | prim c y =>
    simp only [coreD, realCoreD]
    split_ifs
    exacts [run_last bad c _ s, rfl]
  | hear i e =>
    simp only [coreD, realCoreD]
    split_ifs
    · rfl
    · rw [run_last]; simp only [Functor.map_map]; rfl
  | emit i n x =>
    simp only [coreD, realCoreD]
    change (if bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x then _ else emitD _ bad i n ((s.cur i).getD .none) _ x) = _
    split_ifs
    · rfl
    have other (x) : (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$>
        runD dmLast bad (packD s) i (Suite.emit i n ((s.cur i).getD .none) (s.loc i) x) =
        (fun r => (r.1, packD r.2)) <$> (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$>
          s.run bad i (Suite.emit i n ((s.cur i).getD .none) (s.loc i) x) := by
      rw [run_last]; simp only [Functor.map_map]; rfl
    cases x with
    | send => exact other _
    | passes => exact other _
    | follow => exact other _
    | release a =>
      simp only [emitD, RealD.emit]
      change (match (s.loc i).own a with | some o => _ | none => _) = _
      rcases (s.loc i).own a with _ | ⟨h, c, r₀⟩
      · rfl
      simp only [runD_noG _ _ _ _ (noG_release ..), last_noG _ _ (noG_release ..), dmLast, bind_map_left, Functor.map_map,
        _root_.map_bind]
      refine congrArg _ (funext fun r => ?_)
      rw [map_eq_pure_bind]
      refine congrArg _ (funext fun t => ?_)
      simp only [packD]
      cases s.net.late a i <;> rfl
    | commit a δ =>
      simp only [emitD, RealD.emit]
      change (if ρ.Member i a ∧ ¬ (s.loc i).used (ρ.ctx a.1) then _ else _) = _
      split_ifs
      swap
      · rfl
      simp only [runD_noG _ _ _ _ (noG_share ..), runD_noG _ _ _ _ (noG_tags ..), last_noG _ _ (noG_share ..),
        last_noG _ _ (noG_tags ..), dmLast, bind_map_left, Functor.map_map, _root_.map_bind, map_pure]
      simp only [map_eq_pure_bind]
      rfl
theorem win_last (Z) : win (lawOf (realCoreD (Γ := Γ) bad)) Z .init =
    win (lawOf (coreD dmLast bad)) Z (.init (fun _ => none, fun _ _ => none, fun _ => none, fun _ => none)) :=
  win_pack packD (core_last bad) Z _
end Common.Channels.Quantum
