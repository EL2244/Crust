import Flurry.Proof.SettleLaws
import Flurry.Proof.MaskClaims
import Common.Basic
import Common.MLDSA
import Common.Oracle
import Common.Prog
import Common.Laws
/-! # The code that takes masked responses from the game Masks, and what the steps other than Answer do -/
noncomputable section
open Common
namespace Flurry.Settle
open Classical Finset Function
variable {G : Setting} {Q σ τ α β : Type} {R : Q → Type}

abbrev Spot := Dig × Dig
abbrev Ask (G : Setting) := Masks.Call G.N Spot Share
abbrev Beyond (G : Setting) := Two (Plain G) fun _ : Ask G => Option Share
def aside' (z : Bytes ⊕ Own G) : Prog ((Bytes ⊕ Own G) ⊕ Ask G) (Beyond G) (Plain G z) := call (Sum.inl z)
/-- The part of a response that the masks of honest pairs hide. -/
def payOf (m : Mem G) (t : ℕ) (k : Key G) (a : Token G) (ct : Request G) (g : Party G → ZMod 512) (c : Fin 256 → ℤ)
    (β : Dig) : MidAct G Share := do
  let v ← masksBy byPair m k (ct.S ∩ G.C) β; let r ← turnsOf k; let K ← get
  pure (rot (g k.i) (modq (K.x t).1) + scale c (weight ct.S k.i • K.share a.key k r) + signed (ct.S ∩ G.C) k.i v)
/-- Among the logged inputs of bind, those on ct are those with the digest β. -/
def Fits (K : Mid G) (ct : Request G) (β : Dig) : Prop :=
  ∀ b ct' y d, (.inl (.bind b ct' y), d) ∈ K.log → (ct' = ct ↔ d = β)
def asking (A : Mat) : Code G (Mid G) (Beyond G) := { (dealing A).via aside' with
  answer := fun m t k a ct g c β => do
    let pay ← (payOf m t k a ct g c β).via aside'; let K ← get
    if Fits K ct β then do need (← up (call (Sum.inr ⟨(k.kid, β), ct.S, k.i, pay⟩)))
    else do set { K with dead := True }; need none }

/-! ## Acts that only make side calls -/
section Sim
variable (g : (z : Bytes ⊕ Own G) → Plain G z) (W : Kernel (Beyond G) τ)
/-- W answers side calls by g. -/
def Sides : Prop := ∀ z t, W (.inl z) t = .pure (g z, t)
def Sim (p : Act σ (Plain G) α) (p' : Act σ (Beyond G) α) : Prop :=
  ∀ s t, run W (p'.run s) t = (Common.fixed g (p.run s)).map (·, t)
abbrev SimRel (σ : Type) : ActRel σ σ (Plain G) (Beyond G) := fun p p' => Sim g W p p'
variable {g W}
theorem run_aside (h : Sides g W) (p : Prog _ (Plain G) α) (t : τ) : run W (p.via aside') t = (Common.fixed g p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => simp only [Prog.via, run_draw, fx_draw, PMF.map_bind, ih]
  | ask z k ih => rw [Prog.via, run_bind', aside', run_call, h z t, PMF.pure_bind, ih, fx_ask]
theorem sim_laws : Laws (@SimRel G τ g W σ) where
  pure a s t := (PMF.pure_map (·, t) (some a, s)).symm
  need a s t := (PMF.pure_map (·, t) (a, s)).symm
  bind hp hf s t := by
    rw [act_run_bind, act_run_bind, run_bind, hp, fx_bind, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext ?_)
    rintro ⟨_ | a, s'⟩
    · exact (PMF.pure_map (·, t) (none, s')).symm
    · exact hf a s' t
theorem sim_via (h : Sides g W) (p : Act σ (Plain G) α) : Sim g W p (p.via aside') := fun _ t => run_aside h _ t
theorem sim_hashes (h : Sides g W) (A : Mat) : (∀ x, Sim g W ((dealing (G := G) A).callG x) ((asking A).callG x)) ∧
    ∀ y, Sim (σ := Mid G) g W (liftM ((dealing (G := G) A).callH y)) (liftM ((asking (G := G) A).callH y)) := by
  refine ⟨fun x s t => ?_, fun y s t => ?_⟩
  · show run W (_ <$> ((dealing A).g x s).via aside') t = PMF.map _ (Common.fixed g (_ <$> (dealing A).g x s))
    rw [run_map, run_aside h, fx_map, PMF.map_comp, PMF.map_comp]; rfl
  · rw [lift_run, lift_run]
    show run W (_ <$> _ <$> ((dealing A).h y s).via aside') t = PMF.map _ (Common.fixed g (_ <$> _ <$> (dealing A).h y s))
    rw [run_map, run_map, run_aside h, fx_map, fx_map]; simp only [PMF.map_comp]; rfl
theorem sim_hooks (h : Sides g W) (A : Mat) : Hooks (@SimRel G τ g W (Mid G)) (dealing A) (asking A) where
  H x _ := (sim_hashes h A).1 x
  fips := (sim_hashes h A).2
  offer _ _ _ := sim_via h _
  «open» _ _ _ := sim_via h _
  keep _ _ _ _ _ _ := sim_via h _
  enter _ _ _ _ _ _ _ := sim_via h _
  commit _ _ := sim_via h _
  reveal _ _ _ _ _ := sim_via h _
  give _ _ _ _ := sim_via h _
  take _ _ _ _ _ := sim_via h _
theorem sim_outer : Outer (@SimRel G τ g W σ) (@SimRel G τ g W (Mem G × σ)) fun _ => True where
  laws := sim_laws
  sec h s t := by rw [sec_run, sec_run, run_map, h, fx_map, PMF.map_comp, PMF.map_comp]; rfl
  mem h s t := h s.1 trivial s t
  put m _ s t := (PMF.pure_map (·, t) (some (), m, s.2)).symm
  keeps _ _ _ _ _ := trivial
theorem sim_step (h : Sides g W) (rho A) (x : Call G) (hx : ¬ IsAnswer x) :
    Sim g W (step (guard (dealing A)) rho A x) (step (guard (asking A)) rho A x) := by
  refine step_laws sim_laws sim_outer ((sim_hooks h A).guard sim_laws) rho A (fun x s t => ?_) (fun y s t => ?_) x hx
  · show run W (_ <$> ((dealing A).g x s.2).via aside') t = PMF.map _ (Common.fixed g (_ <$> (dealing A).g x s.2))
    rw [run_map, run_aside h, fx_map, PMF.map_comp, PMF.map_comp]; rfl
  · show run W (_ <$> ((dealing A).h y s.2).via aside') t = PMF.map _ (Common.fixed g (_ <$> (dealing A).h y s.2))
    rw [run_map, run_aside h, fx_map, PMF.map_comp, PMF.map_comp]; rfl
end Sim

/-! ## Acts that do not read the debts, add no input of bind to the log and leave a dead run dead -/
def owing (d : Request G → Share) (K : Mid G) : Mid G := { K with debt := d }
def Ext (K0 K : Mid G) : Prop :=
  (K0.dead → K.dead) ∧ K0.log ⊆ K.log ∧ ∀ b ct y d, (.inl (.bind b ct y), d) ∈ K.log → (.inl (.bind b ct y), d) ∈ K0.log
theorem Ext.refl (K : Mid G) : Ext K K := ⟨id, List.Subset.refl _, fun _ _ _ _ h => h⟩
theorem Ext.note {K0 K : Mid G} (h : Ext K0 K) {x : GIn G ⊕ Bytes} (hx : ∀ b ct y, x ≠ .inl (.bind b ct y)) (d : Dig)
    {K' : Mid G} (l : K'.log = (x, d) :: K.log) (e : K'.dead = K.dead) : Ext K0 K' := by
  refine ⟨fun u => e ▸ h.1 u, l ▸ List.Subset.trans h.2.1 (List.subset_cons_self ..), fun b ct y d' hm => ?_⟩
  rw [l, List.mem_cons] at hm
  exact hm.elim (fun u => (hx b ct y (Prod.mk.inj u).1.symm).elim) (h.2.2 b ct y d')
theorem leaves_congr {P : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β} (hp : Leaves P p) (h : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  show p.bind f = p.bind f'
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (hp b))
/-- On states that meet I, p keeps I, commutes with each map T d and keeps each E s0. -/
def Tame {D : Type} (I : σ → Prop) (T : D → σ → σ) (E : σ → σ → Prop) (p : Act σ R α) : Prop :=
  (∀ d s, I s → p.run (T d s) = (fun r => (r.1, T d r.2)) <$> p.run s) ∧
    ∀ s0, ALeaves (fun s => I s ∧ E s0 s) p fun _ s => I s ∧ E s0 s
theorem tame_laws {D : Type} {I : σ → Prop} {T : D → σ → σ} {E : σ → σ → Prop} (hE : ∀ s, E s s) :
    Laws (σ := σ) (τ := σ) (R := R) (R' := R) fun p _ => Tame I T E p where
  pure a := ⟨fun _ _ _ => rfl, fun _ _ h => h⟩
  need a := ⟨fun _ _ _ => rfl, fun _ _ h => h⟩
  bind hp hf := by
    refine ⟨fun d s i => ?_, fun s0 => (hp.2 s0).bind (fun a => (hf a).2 s0) fun _ h => h⟩
    rw [act_run_bind, act_run_bind, hp.1 d s i, _root_.bind_map_left, _root_.map_bind]
    refine leaves_congr (hp.2 s s ⟨i, hE s⟩) ?_
    rintro ⟨_ | a, s'⟩ h
    · rfl
    · exact (hf a).1 d s' h.1
def Calm (p : Act (Mid G) R α) : Prop := Tame (fun _ => True) owing Ext p
abbrev CalmRel (G : Setting) (R : Q → Type) : ActRel (Mid G) (Mid G) R R := fun p _ => Calm p
theorem calm_laws : Laws (@CalmRel Q G R) := tame_laws Ext.refl
theorem Calm.bind {p : Act (Mid G) R α} {f : α → Act (Mid G) R β} (hp : Calm p) (hf : ∀ a, Calm (f a)) : Calm (p >>= f) :=
  calm_laws.bind (p' := p) (f' := f) hp hf
theorem Calm.pure (a : α) : Calm (pure a : Act (Mid G) R α) := calm_laws.pure a
theorem Calm.test (p : Prop) : Calm (test p : Act (Mid G) R Unit) := calm_laws.test p
theorem Calm.each {n : ℕ} {f : Fin n → Act (Mid G) R α} (h : ∀ i, Calm (f i)) : Calm (each n f) := calm_laws.each (f' := f) h
theorem Calm.up (p : Prog Q R α) : Calm (up p : Act (Mid G) R α) :=
  ⟨fun d s _ => by simp only [up_run, Functor.map_map], fun _ => ALeaves.up p fun _ _ h => h⟩
theorem Calm.modify (f : Mid G → Mid G) (h : ∀ d K, f (owing d K) = owing d (f K)) (e : ∀ K0 K, Ext K0 K → Ext K0 (f K)) :
    Calm (modify f : Act (Mid G) R PUnit) :=
  ⟨fun d s _ => by simp only [modify_run, h, map_pure], fun s0 s hs => ⟨trivial, e s0 s hs.2⟩⟩
theorem Calm.get {f : Mid G → Act (Mid G) R α} (h : ∀ d K, f (owing d K) = f K) (hf : ∀ K, Calm (f K)) : Calm (get >>= f) :=
  ⟨fun d s i => by
    show (f (owing d s)).run (owing d s) = _ <$> (f s).run s
    rw [h, (hf s).1 d s i], fun s0 s hs => (hf s).2 s0 s hs⟩
end Flurry.Settle
