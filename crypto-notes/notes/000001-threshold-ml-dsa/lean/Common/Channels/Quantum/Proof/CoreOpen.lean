import Common.Channels.Quantum.Proof.Worlds
import Common.Channels.Quantum.Proof.CoreTools
/-! # The two hosts as code that calls the private functions

Both hosts read the fingerprints and pads from tables that they draw as they read them. Here they are code that calls these
functions, so that a bound at each fixed pair of functions gives the bound for both hosts. -/
noncomputable section
namespace Common.Channels.Fixed
open Classical Finset Function Common.Threshold Suite Prog
open _root_.Common.Channels.Quantum (Priv gOf QSim SimProg RealD DNet dserve realCoreD PrivTab drawPriv onBoardQ IdealQ idealCoreQ)
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {β : Type} (bad : τ.Id → Prop)

abbrev Opened (Γ : Suite ρ) := Prog (Priv Γ) (Priv.Ans (Γ := Γ))
abbrev Written (Γ : Suite ρ) := ρ.Cx × τ.Id × Γ.Rnd → Option Γ.Com
instance (z : Priv Γ) : Countable z.Ans := by cases z <;> exact Finite.to_countable

/-! ## The real host -/
def primO (W : Written Γ) (c : Option τ.Id) : (x : Γ.Prim) → Named Γ × Table Γ → Opened Γ (x.Ans × Named Γ × Table Γ)
  | .stream j x, z => match c with
    | some i => if bad i then pure ((0, 0, default), z) else
      if bad j then pure (Γ.F (z.1 (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x), z)
      else (fun r => (r.1, z.1, r.2)) <$> lookup z.2 (Γ.handle i j x, x)
    | none => pure ((0, 0, default), z)
  | .G a j r, z => (·, z) <$> gOf W (a, j, r)
  | .key n i j k, z => pure ((), update z.1 n (update (z.1 n) i (update (z.1 n i) j k)), z.2)
structure RealO (Γ : Suite ρ) where
  (loc : τ.Id → Γ.Local) (cur : τ.Id → Option Γ.Proof) (written : Written Γ) (late : ρ.At → τ.Id → Option Γ.Com)
  (named : Named Γ) (tab : Table Γ)
def RealO.init : RealO Γ := ⟨fun _ => .init Γ, fun _ => none, fun _ => none, fun _ _ => none, fun _ _ _ => default, fun _ => none⟩
def RealO.run (s : RealO Γ) (c : Option τ.Id) (p : Γ.Code β) : Opened Γ (β × RealO Γ) :=
  (fun r => (r.1, { s with named := r.2.1, tab := r.2.2 })) <$> p.serve (primO bad s.written c) (s.named, s.tab)
def RealO.emit (i : τ.Id) (n : ℕ) (e : Γ.Proof) (s : RealO Γ) : Act ρ ρ.V ρ.D → Opened Γ (Γ.Msg × RealO Γ)
  | .commit a δ => let l := s.loc i
    if ρ.Member i a ∧ ¬ l.used (ρ.ctx a.1) then do
      let (z, s) ← s.run bad i (zeroShare i (·.2.1) .check (a, l.hist n) a.2)
      let y ← sample (unif Γ.Com)
      let c := (y.1, y.2 + Γ.enc (δ + z))
      let (ts, s) ← s.run bad i (tagsTo i (.commitment c) (a, l.hist n) a.2)
      pure (.commitment c ts, { s with loc := update s.loc i (l.vow n a c default), late := put s.late a i y })
    else pure (.none, s)
  | .release a => match (s.loc i).own a with
    | some (h, c, _) => do
      let r ← sample (unif Γ.Rnd)
      let l := { s.loc i with own := update (s.loc i).own a (some (h, c, r)) }
      let ((m, l), s') ← s.run bad i (Suite.emit i n e l (.release a))
      let s' := { s' with loc := update s.loc i l }
      match s.late a i with
      | some y => pure (m, { s' with written := update s'.written (ρ.ctx a.1, i, r) (some y) })
      | none => pure (m, s')
    | none => pure (.none, s)
  | x => (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$> s.run bad i (Suite.emit i n e (s.loc i) x)
def realO : (x : Core Γ) → RealO Γ → Opened Γ (x.Ans × RealO Γ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => (r.1.1, { r.2 with
      loc := update s.loc i r.1.2, cur := update s.cur i (if r.1.1 then some e else none) })) <$> s.run bad i (Suite.hear i (s.loc i) e)
  | .emit i n x, s => if bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x then pure (.none, s) else s.emit bad i n ((s.cur i).getD .none) x
  | .prim c y, s => if ∀ i ∈ c, bad i then s.run bad c (.ask y .ret) else pure (y.idle, s)
def fpOf (T : PrivTab Γ) (x : ρ.Cx × τ.Id × Γ.Rnd) : Option Γ.Fp := T (.fp x.1 x.2.1 x.2.2)
def padOf (T : PrivTab Γ) (x : ρ.Cx × τ.Id × Γ.Fp) : Option Γ.W := T (.pad x.1 x.2.1 x.2.2)
def join (s : RealO Γ) (T : PrivTab Γ) : RealD Γ := ⟨s.loc, s.cur, ⟨s.written, s.late, fpOf T, padOf T, s.named⟩, s.tab⟩

theorem serve_nest {Q Q' Z α σ σ' υ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {I : σ → σ' → υ → Prop}
    {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → σ' → Prog Z V (R x × σ')} {h : (z : Z) → υ → Prog Q' R' (V z × υ)}
    (hk : ∀ x s t u, I s t u → Leafwise (fun r r' => r.1 = r'.1.1 ∧ I r.2 r'.1.2 r'.2) (k x s) ((k' x t).serve h u))
    (p : Prog Q R α) {s t u} (i : I s t u) :
    Leafwise (fun r r' => r.1 = r'.1.1 ∧ I r.2 r'.1.2 r'.2) (p.serve k s) ((p.serve k' t).serve h u) := by
  induction p generalizing s t u with
  | ret a => exact .ret ⟨rfl, i⟩
  | draw p _ ih => exact .draw p fun b => ih b i
  | ask x f ih =>
    show Leafwise _ (k x s >>= _) ((k' x t >>= _).serve h u)
    rw [serve_seq]
    exact (hk x s t u i).bind fun r r' e => e.1 ▸ ih r.1 e.2
theorem serve_lookup {Q Z X Y υ : Type} {R : Q → Type} {V : Z → Type} [Fintype Y] [Nonempty Y] (h : (z : Z) → υ → Prog Q R (V z × υ))
    (T : X → Option Y) (x : X) (u : υ) : (lookup T x : Prog Z V _).serve h u = (·, u) <$> lookup T x := by
  unfold lookup; cases T x <;> rfl
theorem fp_update (T : PrivTab Γ) (x : ρ.Cx × τ.Id × Γ.Rnd) (f) :
    fpOf (update T (.fp x.1 x.2.1 x.2.2) (some f)) = update (fpOf T) x (some f) ∧
      padOf (update T (.fp x.1 x.2.1 x.2.2) (some f)) = padOf T := by
  refine ⟨funext fun y => ?_, funext fun y => update_of_ne (by simp) ..⟩
  by_cases e : y = x
  · subst e; rw [update_self]; exact update_self ..
  · rw [update_of_ne e]; exact update_of_ne (fun h => e (by cases y; cases x; simp_all [Prod.ext_iff])) ..
theorem pad_update (T : PrivTab Γ) (x : ρ.Cx × τ.Id × Γ.Fp) (f) :
    padOf (update T (.pad x.1 x.2.1 x.2.2) (some f)) = update (padOf T) x (some f) ∧
      fpOf (update T (.pad x.1 x.2.1 x.2.2) (some f)) = fpOf T := by
  refine ⟨funext fun y => ?_, funext fun y => update_of_ne (by simp) ..⟩
  by_cases e : y = x
  · subst e; rw [update_self]; exact update_self ..
  · rw [update_of_ne e]; exact update_of_ne (fun h => e (by cases y; cases x; simp_all [Prod.ext_iff])) ..
theorem look_fp (T : PrivTab Γ) (x : ρ.Cx × τ.Id × Γ.Rnd) :
    Leafwise (fun r r' => r.1 = r'.1 ∧ r.2 = fpOf r'.2 ∧ padOf r'.2 = padOf T) (lookup (fpOf T) x : Draws _)
      (tabD Priv.law (.fp x.1 x.2.1 x.2.2) T) := by
  unfold lookup tabD
  rw [show T (.fp x.1 x.2.1 x.2.2) = fpOf T x from rfl]
  cases fpOf T x with
  | some v => exact .ret ⟨rfl, rfl, rfl⟩
  | none => exact .draw _ fun v => .ret ⟨rfl, by convert (fp_update T x v).1.symm, by convert (fp_update T x v).2⟩
theorem look_pad (T : PrivTab Γ) (x : ρ.Cx × τ.Id × Γ.Fp) :
    Leafwise (fun r r' => r.1 = r'.1 ∧ r.2 = padOf r'.2 ∧ fpOf r'.2 = fpOf T) (lookup (padOf T) x : Draws _)
      (tabD Priv.law (.pad x.1 x.2.1 x.2.2) T) := by
  unfold lookup tabD
  rw [show T (.pad x.1 x.2.1 x.2.2) = padOf T x from rfl]
  cases padOf T x with
  | some v => exact .ret ⟨rfl, rfl, rfl⟩
  | none => exact .draw _ fun v => .ret ⟨rfl, by convert (pad_update T x v).1.symm, by convert (pad_update T x v).2⟩
theorem run_open (s : RealO Γ) (T : PrivTab Γ) (c : Option τ.Id) (p : Γ.Code β) :
    Leafwise (fun r r' => r.1 = r'.1.1 ∧ r.2 = join r'.1.2 r'.2 ∧ ∃ k U, r'.1.2 = { s with named := k, tab := U })
      ((join s T).run bad c p) ((s.run bad c p).serve (tabD Priv.law) T) := by
  rw [RealD.run, RealO.run, serve_map]
  refine Leafwise.map (serve_nest (I := fun (z : DNet Γ × Table Γ) (w : Named Γ × Table Γ) U =>
    z = (⟨s.written, s.late, fpOf U, padOf U, w.1⟩, w.2)) (k := dserve bad c) (k' := primO bad s.written c)
    (t := (s.named, s.tab)) (u := T) ?_ p rfl) fun r r' e => ⟨e.1, by rw [e.2]; rfl, _, _, rfl⟩
  rintro x _ ⟨k, W⟩ U rfl
  cases x with
  | stream j x =>
    cases c with
    | none => exact .ret ⟨rfl, rfl⟩
    | some i =>
      simp only [dserve, primO]
      split_ifs
      · exact .ret ⟨rfl, rfl⟩
      · exact .ret ⟨rfl, rfl⟩
      · rw [serve_map, serve_lookup, Functor.map_map]
        exact .maps _ fun _ => ⟨rfl, rfl⟩
  | G a j r =>
    simp only [dserve, primO, DNet.G, gOf]
    cases s.written (a, j, r) with
    | some y => exact .ret ⟨rfl, rfl⟩
    | none =>
      rw [serve_map]
      refine Leafwise.map (Rel := fun (y : Γ.Com × DNet Γ) (y' : Γ.Com × PrivTab Γ) =>
        y.1 = y'.1 ∧ y.2 = ⟨s.written, s.late, fpOf y'.2, padOf y'.2, k⟩) ?_ fun y y' e => ⟨e.1, by rw [e.2]⟩
      refine (look_fp U (a, j, r)).bind ?_
      rintro ⟨f, _⟩ ⟨_, U'⟩ ⟨e1, e2, e⟩
      dsimp only at e1 e2 e ⊢
      subst e1 e2
      rw [← e]
      refine (look_pad U' (a, j, f)).bind ?_
      rintro ⟨g, _⟩ ⟨_, U''⟩ ⟨e1, e2, e⟩
      dsimp only at e1 e2 e
      subst e1 e2
      exact .ret ⟨rfl, by dsimp only; rw [e]⟩
  | key => exact .ret ⟨rfl, rfl⟩
theorem run_then {γ γ' : Type} {Rel : γ → γ' × PrivTab Γ → Prop} (s : RealO Γ) (T : PrivTab Γ) (c : Option τ.Id) (p : Γ.Code β)
    {f : β × RealD Γ → Draws γ} {f' : β × RealO Γ → Opened Γ γ'} (h : ∀ y k U T', Leafwise Rel
      (f (y, join { s with named := k, tab := U } T')) ((f' (y, { s with named := k, tab := U })).serve (tabD Priv.law) T')) :
    Leafwise Rel ((join s T).run bad c p >>= f) ((s.run bad c p >>= f').serve (tabD Priv.law) T) := by
  rw [serve_seq]
  refine (run_open bad s T c p).bind ?_
  rintro ⟨y, _⟩ ⟨⟨_, _⟩, T'⟩ ⟨e1, e2, k, U, e3⟩
  dsimp only at e1 e2 e3
  subst e1 e3 e2
  exact h ..
theorem emit_open (s : RealO Γ) (T : PrivTab Γ) (i n e) (x : Act ρ ρ.V ρ.D) :
    Leafwise (fun r r' => r.1 = r'.1.1 ∧ r.2 = join r'.1.2 r'.2) ((join s T).emit bad i n e x)
      ((s.emit bad i n e x).serve (tabD Priv.law) T) := by
  cases x with
  | commit a δ =>
    simp only [RealD.emit, RealO.emit]
    by_cases c : ρ.Member i a ∧ ¬ (s.loc i).used (ρ.ctx a.1)
    · erw [if_pos c, if_pos c]
      exact run_then bad s T _ _ fun z k U T' => .draw _ fun y => run_then bad _ T' _ _ fun ts k U T'' => .ret ⟨rfl, rfl⟩
    · erw [if_neg c, if_neg c]; exact .ret ⟨rfl, rfl⟩
  | release a =>
    simp only [RealD.emit, RealO.emit, show (join s T).loc = s.loc from rfl, show (join s T).net.late = s.late from rfl]
    rcases (s.loc i).own a with _ | ⟨h, c, r₀⟩
    · exact .ret ⟨rfl, rfl⟩
    refine .draw _ fun r => run_then bad s T _ _ fun ⟨m, l⟩ k U T' => ?_
    dsimp only
    cases s.late a i <;> exact .ret ⟨rfl, rfl⟩
  | _ => exact run_then bad s T _ _ fun _ _ _ _ => .ret ⟨rfl, rfl⟩
theorem real_open (Z : Prog (Core Γ) Core.Ans Prop) :
    win (lawOf (realCoreD bad)) Z .init = win (lawOf (lz Priv.law (realO bad))) Z (.init, fun _ => none) := by
  refine win_le_of_leafwise (I := fun s u => s = join u.1 u.2) ?_ Z rfl
  rintro x _ ⟨s, T⟩ rfl
  rw [lz, ← id_map (realCoreD ..)]
  refine Leafwise.map (Rel := fun r r' => r.1 = r'.1.1 ∧ r.2 = join r'.1.2 r'.2) ?_ fun _ _ => id
  cases x with
  | hear i e =>
    simp only [realCoreD, realO]
    split_ifs
    · exact .ret ⟨rfl, rfl⟩
    · exact run_then bad s T _ _ fun _ _ _ _ => .ret ⟨rfl, rfl⟩
  | emit i n x =>
    simp only [realCoreD, realO]
    by_cases c : bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x
    · erw [if_pos c, if_pos c]; exact .ret ⟨rfl, rfl⟩
    · erw [if_neg c, if_neg c]; exact emit_open bad s T i n _ x
  | prim c y =>
    simp only [realCoreD, realO]
    split_ifs
    · exact (run_open bad s T c _).imp fun _ _ e => ⟨e.1, e.2.1⟩
    · exact .ret ⟨rfl, rfl⟩

/-! ## The ideal host -/
def onBoardO (p : SimProg ρ Γ β) (b : Board ρ) : Opened Γ (β × Board ρ) :=
  p.serve (fun x b => match x with
    | .inl x => pure (b.look bad x)
    | .inr z => (·, b) <$> call z) b
abbrev IdealO (Γ : Suite ρ) := QSim Γ × (τ.Id → Option Γ.Proof) × Board ρ
def idealO : (x : Core Γ) → IdealO Γ → Opened Γ (x.Ans × IdealO Γ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => let v := verdict bad r.2 e r.1.1
      (v, r.1.2, update s.2.1 i (if v then some e else none), r.2)) <$> onBoardO bad (s.1.hear i e) s.2.2
  | .emit i n x, s => if bad i ∨ ¬ Allowed (s.2.1 i) (s.1.loc i) x then pure (.none, s) else
      (fun r => (r.1.1, r.1.2, s.2.1, r.2)) <$> onBoardO bad (s.1.emit i n ((s.2.1 i).getD .none) x.head) (s.2.2.act bad i x).2
  | .prim c y, s => if ∀ i ∈ c, bad i then (fun r => (r.1.1, r.1.2, s.2.1, r.2)) <$> onBoardO bad (s.1.run c (.ask y .ret)) s.2.2
      else pure (y.idle, s)
omit [LinearOrder τ.Id] in
theorem drawPriv_eq (T : PrivTab Γ) (z : Priv Γ) : drawPriv T z = tabD Priv.law z T := by
  unfold drawPriv tabD; cases T z <;> rfl
theorem board_open (p : SimProg ρ Γ β) (b : Board ρ) (T : PrivTab Γ) :
    Leafwise (fun r r' => r.1 = r'.1.1 ∧ r.2 = (r'.1.2, r'.2)) (onBoardQ bad p (b, T)) ((onBoardO bad p b).serve (tabD Priv.law) T) := by
  refine serve_nest (I := fun u b T => u = (b, T)) ?_ p rfl
  rintro (x | z) _ b T rfl
  · exact .ret ⟨rfl, rfl⟩
  · rw [serve_map]
    show Leafwise _ (_ <$> drawPriv T z) (_ <$> (tabD Priv.law z T >>= pure))
    rw [bind_pure, drawPriv_eq]
    exact .maps _ fun _ => ⟨rfl, rfl⟩
theorem ideal_open (Z : Prog (Core Γ) Core.Ans Prop) : win (lawOf (idealCoreQ bad)) Z (.init bad) =
    win (lawOf (lz Priv.law (idealO bad))) Z ((.init bad, fun _ => none, .init ρ), fun _ => none) := by
  refine win_le_of_leafwise (I := fun s u => s = ⟨u.1.1, u.1.2.1, u.1.2.2, u.2⟩) ?_ Z rfl
  rintro x _ ⟨⟨q, cur, b⟩, T⟩ rfl
  rw [lz]
  cases x <;> simp only [idealCoreQ, idealO] <;> split_ifs
  all_goals first
    | exact .ret ⟨rfl, rfl⟩
    | (rw [serve_map, Functor.map_map]
       refine (board_open bad _ _ T).map ?_
       rintro ⟨y, _⟩ ⟨⟨_, b⟩, T⟩ ⟨e1, e2⟩
       dsimp only at e1 e2
       subst e1 e2
       exact ⟨rfl, rfl⟩)
end Common.Channels.Fixed
