import Common.Channels.Proof.Apart.Plan
import Common.Channels.Proof.GlueReal
import Common.Channels.Proof.LayerBase
/-! # The game with cut sides is the program around the parties' code on split streams

In one move only the party that moves reads streams, and the cuts stay as they are. So the move is a move on common streams,
read on the part of the table that this party sees. -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite Prog
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O Q α β : Type} {RO : O → Type} {R : Q → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}
  {P : Protocol τ O RO ρ} (cut : Cut Γ) (d : Option τ.Id) (T : Points Γ)

/-! ## The part of the table that a party sees -/
def view : Table Γ := fun y => T (d.filter (cut · y.1), y)
def put (V : Table Γ) : Points Γ := fun z => if z.1 = d.filter (cut · z.2.1) then V z.2 else T z
theorem put_view : put cut d T (view cut d T) = T := by
  funext z; unfold put view; split_ifs with h
  exacts [by rw [← h], rfl]
theorem lookup_put (V : Table Γ) (y) :
    (lookup (put cut d T V) (d.filter (cut · y.1), y) : Prog Q R _) = (fun r => (r.1, put cut d T r.2)) <$> lookup V y := by
  have e : put cut d T V (d.filter (cut · y.1), y) = V y := if_pos rfl
  unfold lookup; rw [e]
  cases V y with
  | some v => rfl
  | none =>
    dsimp only; rw [Functor.map_map]
    refine congrArg (· <$> _) (funext fun v => Prod.ext rfl (funext fun z => ?_))
    obtain ⟨o, z⟩ := z
    by_cases c : z = y
    · subst c
      by_cases c' : o = d.filter (cut · z.1)
      · subst c'; simp [put]
      · simp [put, c']
    · simp [put, c]
variable (bad : τ.Id → Prop)
theorem serve_put {c} (h : c = d ∨ ∀ i ∈ c, bad i) (y : Γ.Prim) (z : Γ.Net × Table Γ) :
    Suite.serve (sided cut c) bad c y (z.1, put cut d T z.2) = (fun r => (r.1, r.2.1, put cut d T r.2.2)) <$> Suite.serve Γ.random bad c y z := by
  rcases y with ⟨j, x⟩ | _ | _
  · cases c with
    | none => rfl
    | some i =>
      simp only [Suite.serve]
      split_ifs with b
      · rfl
      · rfl
      · obtain rfl := h.resolve_right fun a => b (a i rfl)
        simp only [sided, Suite.random, lookup_put cut _ T z.2 (_, x), Functor.map_map]
  · simp only [Suite.serve, Functor.map_map]; rfl
  · rfl
def up (s : RealSt Γ) : SplitSt Γ := ⟨s.loc, s.cur, s.net, put cut d T s.tab, cut⟩
theorem run_up {c} (h : c = d ∨ ∀ i ∈ c, bad i) (s : RealSt Γ) (p : Γ.Code β) :
    (up cut d T s).run bad c p = (fun r => (r.1, up cut d T r.2)) <$> s.run bad c p := by
  have := serve_abs (fun z : Γ.Net × Table Γ => (z.1, put cut d T z.2)) (h := Suite.serve (Γ.random : Γ.Source Empty fun _ => Unit) bad c)
    (h' := Suite.serve (sided cut c) bad c) (fun y z => (serve_put cut d T bad h y z).symm) p (s.net, s.tab)
  rw [SplitSt.run, RealSt.run, Functor.map_map]
  erw [← this, Functor.map_map]; rfl
/-- The call is one of the party `d`, or it reads no stream. -/
def By : O ⊕ Core Γ → Prop | .inr (.hear i _) | .inr (.emit i ..) => some i = d | _ => True
theorem core_up (y : Core Γ) (h : By (O := O) d (.inr y)) (s : RealSt Γ) :
    splitCore bad false (.inl y) (up cut d T s) = (fun r => (r.1, up cut d T r.2)) <$> realCore bad y s := by
  rcases y with ⟨i, e⟩ | ⟨i, n, x⟩ | ⟨c, y⟩
  · rw [splitCore, realCore]; split_ifs with a b
    · rfl
    · cases b
    · dsimp only; rw [run_up cut d T bad (.inl h), Functor.map_map, Functor.map_map]; rfl
  · rw [splitCore, realCore]
    by_cases a : bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x
    · rw [if_pos a, if_pos (by exact a)]; rfl
    · rw [if_neg a, if_neg (by exact a), run_up cut d T bad (.inl h), Functor.map_map, Functor.map_map]; rfl
  · rw [splitCore, realCore]; split_ifs with a
    exacts [run_up cut d T bad (.inr a) .., rfl]
variable (E : Env O RO)
theorem raise_law {p : Channels.Around O RO Γ β} (h : Only (By d) p) (u : E.σ) (s : RealSt Γ) :
    lawWith (beside E (splitCore bad false)) (raise p) (u, up cut d T s) =
      (lawWith (beside E (realCore bad)) p (u, s)).map fun r => (r.1, r.2.1, up cut d T r.2.2) := by
  induction p generalizing u s with
  | ret a => exact (PMF.pure_map (fun r : β × E.σ × RealSt Γ => (r.1, r.2.1, up cut d T r.2.2)) (a, u, s)).symm
  | draw l k ih => show l.bind _ = _; rw [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (h b) u s)
  | ask x k ih =>
    rw [lawWith, PMF.map_bind]
    rcases x with x | x
    · show ((E.answer x u).map _).bind _ = ((E.answer x u).map _).bind _
      rw [PMF.bind_map, PMF.bind_map]; exact congrArg _ (funext fun r => ih _ (h.2 _) _ s)
    · show ((splitCore bad false (.inl x) (up cut d T s)).law.map _).bind _ = ((realCore bad x s).law.map _).bind _
      rw [core_up cut d T bad x h.1, Draws.law_map, PMF.map_comp, PMF.bind_map, PMF.bind_map]
      exact congrArg _ (funext fun r => ih _ (h.2 _) _ _)
omit cut d T in
theorem by_lift (d) (p : Prog O RO β) : Only (By (Γ := Γ) d) (lift p) :=
  Only.via (G' := fun _ => True) (fun _ _ => by exact ⟨trivial, fun _ => trivial⟩) (.all p)
variable (M : Model P.onBoard)
omit cut d T E in
theorem by_outer (x : Move (Real P Γ)) (o : Outer P) : Only (By (mover x)) (Channels.outer bad M x o) := by
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, x | x⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · rw [Channels.outer]; split_ifs
    swap; · trivial
    refine (Only.sample _).bind fun c => Only.bind ⟨rfl, fun _ => trivial⟩ fun ok => Only.bind (Only.serve (fun y t => ?_) _ _) fun _ =>
      (Only.mapM fun _ _ => by exact ⟨rfl, fun _ => trivial⟩).bind fun _ => .pure _
    rcases y with (y | y) | y
    exacts [⟨trivial, fun _ => trivial⟩, (by_lift ..).map _, trivial]
  · trivial
  · rw [Channels.outer]; split_ifs; exacts [(by_lift ..).map _, trivial]
  · rw [Channels.outer]; split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]

/-! ## The game -/
omit cut d T bad E M
/-- The cuts and the table as one host. -/
def both : (y : (O ⊕ Cut Γ) ⊕ Point Γ) → Cut Γ × Points Γ →
    Prog O RO (Two (Two RO fun _ => Unit) (fun _ => Γ.Stream) y × Cut Γ × Points Γ)
  | .inl (.inl y), t => (·, t) <$> call y
  | .inl (.inr p), t => pure ((), t.1 ⊔ p, t.2)
  | .inr y, t => (fun r => (r.1, t.1, r.2)) <$> lookup t.2 (y.1.filter (t.1 · y.2.1), y.2)
theorem both_left (p : Prog O RO β) (t : Cut Γ × Points Γ) : (p.via fun y => .ask (.inl (.inl y)) .ret).serve both t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => simp only [via, Prog.serve, ih]; rfl
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
def reopen (g : Config (On P (Γ.random : Γ.Source O RO))) : Config (OpenS P Γ) :=
  ⟨⟨g.log.pub, g.log.events.map fun | .step i n x o t => .step i n x o t | .corrupt i => .corrupt i⟩, g.state, g.shared.1, g.shared.2.1, ()⟩
theorem reopen_closed (g : Config (OpenS P Γ)) (k) : reopen (closed Γ.random (g, k)) = g := by
  obtain ⟨⟨pub, ev⟩, st, sh⟩ := g
  simp only [reopen, closed, closeLog, closeSh, List.map_map]
  congr 2
  exact (List.map_congr_left fun e _ => by cases e <;> rfl).trans (List.map_id _)
theorem closed_reopen (g : Config (On P (Γ.random : Γ.Source O RO))) : closeLog Γ.random (reopen g).log = g.log := by
  obtain ⟨⟨pub, ev⟩, st, sh⟩ := g
  simp only [reopen, closeLog, List.map_map]
  congr 1
  exact (List.map_congr_left fun e _ => by cases e <;> rfl).trans (List.map_id _)
variable (M : Model P.onBoard)
theorem reading_both (x : Move (Real P Γ)) (g : Config (OpenS P Γ)) (t : Cut Γ × Points Γ) :
    (reading (RX := fun _ : Cut Γ => Unit) M (.inl x) g).serve both t =
      (fun r => ((r.1, reopen r.2), t.1, put t.1 (mover x) t.2 r.2.shared.2.2)) <$>
        (carry x).serve (wired M).answer (closed Γ.random (g, view t.1 (mover x) t.2)) := by
  have := serve_abs (fun V : Table Γ => (t.1, put t.1 (mover x) t.2 V)) (h := byHost (Γ.random : Γ.Source O RO))
    (h' := fun y u => (match y with | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr (mover x, y)) .ret :
      Reading RO (fun _ : Cut Γ => Unit) Γ (OpenedAns RO Γ y)).serve both u) (fun y V => ?_)
    ((carry x).serve (wired M).answer g) (view t.1 (mover x) t.2)
  · rw [put_view] at this
    rw [reading, serve_via]
    erw [← move_close, Functor.map_map]
    refine Eq.trans ?_ (this.symm.trans ?_)
    · congr 1
    · simp only [reopen_closed]; rfl
  · rcases y with y | y
    · rfl
    · erw [serve_call, both, lookup_put, Functor.map_map]; rfl
variable (E : Env O RO) (C : Finset τ.Id)
def Linked (g : Config (OpenS P Γ) × Cut Γ × Points Γ) (u : E.σ) (o : Outer P) (v : E.σ × SplitSt Γ) : Prop :=
  plain g.1.log = o.log ∧ g.1.log.Corrupt = (· ∈ C) ∧ (∀ i, g.1.state i = (o.state i, v.2.loc i)) ∧
    g.1.shared = (o.shared, v.2.net, ()) ∧ v.1 = u ∧ g.2 = (v.2.cut, v.2.tab)
theorem moves (x : Move (Real P Γ) ⊕ Cut Γ) (g u o v) (h : Linked E C g u o v) :
    Twin (fun a b => a.1.1 = b.1.1 ∧ Linked E C a.1.2 a.2 b.1.2 b.2)
      (lawWith E.answer ((fun r => (r.1.1, r.1.2, r.2)) <$> (reading M x g.1).serve both g.2) u)
      (lawWith (beside E (splitCore (· ∈ C) false)) (outer (· ∈ C) M x o) v) := by
  obtain ⟨g, t⟩ := g; obtain ⟨u', s⟩ := v
  obtain ⟨h1, h2, h3, h4, rfl, rfl⟩ : plain g.log = o.log ∧ g.log.Corrupt = (· ∈ C) ∧ (∀ i, g.state i = (o.state i, s.loc i)) ∧
    g.shared = (o.shared, s.net, ()) ∧ u' = u ∧ t = (s.cut, s.tab) := h
  rcases x with x | p
  · let s' : RealSt Γ := ⟨s.loc, s.cur, s.net, view s.cut (mover x) s.tab⟩
    have e : s = up s.cut (mover x) s.tab s' := by simp only [up, s', put_view]
    have m := Channels.moves E C M x (closed Γ.random (g, s'.tab)) u' o (u', s')
      ⟨(plain_close ..).trans h1, (corrupt_close ..).trans h2, h3, by simp only [closed, closeSh, h4]; rfl, rfl⟩
    rw [reading_both, Functor.map_map, lawWith_map, outer]
    conv => enter [3, 3]; rw [e]
    rw [raise_law _ _ _ _ E (by_outer _ M x o)]
    intro F F' hF
    rw [mean_map, mean_map]
    refine m _ _ ?_
    rintro a b ⟨k0, k1, k2, k3, k4, k5⟩
    refine hF _ _ ⟨k0, ?_, ?_, k3, ?_, k5, ?_⟩
    · rw [← k1, ← closed_reopen a.1.2, plain_close]
    · rw [← k2, ← closed_reopen a.1.2, corrupt_close]
    · simp only [reopen, k4]; rfl
    · simp only [k4]; rfl
  · refine Twin.congr (q := .pure (((), g, s.cut ⊔ p, s.tab), u')) (q' := .pure (((), o), u', { s with cut := s.cut ⊔ p })) rfl ?_
      (.pure ⟨rfl, h1, h2, h3, h4, rfl, rfl⟩)
    show ((splitCore _ false (.inr p) s).law.map _).bind _ = _
    rw [splitCore, Draws.law_pure, PMF.pure_map, PMF.pure_bind]; rfl
theorem raise_lift {σ : Type} (h : (x : Call Γ) → σ → Draws (x.Ans × σ)) (p : Prog O RO β) (u : E.σ) (s : σ) :
    lawWith (beside E h) (raise (lift p)) (u, s) = (lawWith E.answer p u).map fun r => (r.1, r.2, s) := by
  induction p generalizing u with
  | ret a => exact (PMF.pure_map (fun r : β × E.σ => (r.1, r.2, s)) (a, u)).symm
  | draw l f ih => show l.bind _ = _; simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b u)
  | ask x f ih =>
    show ((E.answer x u).map _).bind _ = _
    simp only [lawWith, PMF.map_bind, PMF.bind_map]; exact congrArg _ (funext fun r => ih _ _)
omit E in
theorem aside_game (win : LogGoal P α) (A : Cutter P Γ α) :
    aside (fun _ => unif Γ.Stream) (game M C win A) = Prod.fst <$> (readGame M C win A).serve both (⊥, fun _ => none) := by
  rw [aside, game, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ fun y t => ?_)
  rcases y with (y | y) | y
  · rfl
  · rfl
  · simp only [cutting, both, Prog.serve, keeps, lookup]; split <;> simp only [*] <;> rfl
theorem glueSplit (win : LogGoal P α) (A : Cutter P Γ α) : GlueSplit M E C win A := by
  rw [GlueSplit, aside_game, Env.law_true, chance]
  refine le_of_eq (mean_congr _ fun u _ => ?_)
  refine (?_ : Twin (fun a b => a.1 = b.1) _ _) _ _ fun a b e => by rw [e]
  rw [readGame, around, serve_seq, both_left, bind_map_left, map_bind]
  refine Twin.seq (Rel := fun a b => b = (a.1, a.2, .init)) ?_ ?_
  · rw [raise_lift, ← PMF.map_id (lawWith E.answer P.setup u), PMF.map_comp]
    exact Twin.maps _ fun _ _ => rfl
  rintro ⟨⟨pub, st, sh⟩, u₁⟩ _ rfl
  dsimp only
  rw [serve_seq, serve_serve_pair, bind_map_left, map_bind]
  refine Twin.seq (Twin.serve (Inv := Linked E C) (moves M E C) _ ⟨?_, ?_, fun _ => rfl, rfl, rfl, rfl⟩) ?_
  · simp only [plain, List.map_map]; rfl
  · funext i; simp [Log.Corrupt]
  rintro ⟨⟨a, g⟩, u₂⟩ ⟨⟨a', o⟩, u₃, s⟩ ⟨h0, h1, -, -, -, h5, -⟩
  dsimp only at h0 h1 h5 ⊢
  subst h0 h5
  rw [both_left, Functor.map_map, id_map', h1, raise_lift, ← PMF.map_id (lawWith E.answer _ u₃), PMF.map_comp]
  exact Twin.maps _ fun _ _ => rfl
omit E in
/-- With no cut, the game is the one on a common random function. -/
theorem aside_uncut (win : LogGoal P α) (A : Adversary (Real P Γ) α) :
    aside (fun _ => unif Γ.Stream) (game M C win fun w => (A w).via fun x => .ask (.inl x) .ret) =
      (wired (ora := fun x => call x) (src := Γ.random) M).game C win.onWire fun w => (A w).via carry := by
  let φ (g : Config (On P (Γ.random : Γ.Source O RO))) : Config (OpenS P Γ) × Cut Γ × Points Γ :=
    (reopen g, ⊥, put ⊥ none (fun _ => none) g.shared.2.2)
  have no (d : Option τ.Id) (h : Γ.Handle) : d.filter ((⊥ : Cut Γ) · h) = none := by cases d <;> simp
  have key (p : Prog (Move (Real P Γ)) Move.Reply α) (g) := serve_abs φ (h := fun x g => (carry x).serve (wired M).answer g) (h' := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$>
    (reading (RX := fun _ : Cut Γ => Unit) M (.inl x) u.1).serve both u.2) (fun x g => by
      have e : closed Γ.random (reopen g, view ⊥ (mover x) (put ⊥ none (fun _ => none) g.shared.2.2)) = g := by
        rw [show view ⊥ (mover x) (put ⊥ none (fun _ => none) g.shared.2.2) = g.shared.2.2 from
          funext fun y => by simp only [view, put, no, if_true]]
        exact congrArg (Config.mk · g.state g.shared) (closed_reopen g)
      rw [reading_both, e, Functor.map_map]
      refine congrArg (· <$> _) (funext fun r => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun z => ?_))))
      simp only [φ, put, no]; split_ifs <;> rfl) p g
  show _ = ((_ <$> P.setup.via call) >>= _) >>= _
  rw [aside_game, readGame, serve_seq, both_left, via_self, bind_map_left, bind_map_left, map_bind, LawfulMonad.bind_assoc]
  refine congrArg (P.setup >>= ·) (funext fun r => ?_)
  dsimp only
  have := key (A (r.1, fun i => if i ∈ C then some (r.2.1 i, .init Γ) else none))
    ⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, fun _ => none⟩
  rw [show φ _ = (⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩, ⊥, fun _ => none) by
    simp only [φ, reopen, List.map_map]; exact Prod.ext rfl (Prod.ext rfl (funext fun z => ite_self _))] at this
  rw [serve_seq, serve_via, serve_serve_pair, bind_map_left, map_bind, serve_via]
  simp only [show ∀ x g, (Prog.ask (Sum.inl x) .ret).serve (reading (RX := fun _ : Cut Γ => Unit) M) g = reading M (.inl x) g from
    fun x g => serve_call ..]
  erw [← this, bind_map_left]
  congr 1
  · congr; funext i; congr
  · funext u
    rw [both_left, Functor.map_map, id_map', LogGoal.onWire, ← plain_close Γ.random, closed_reopen]; exact (via_self _).symm
end Common.Channels.Apart
