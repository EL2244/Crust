import Flurry.Proof.SettleTrack
import Flurry.Proof.BaseRel
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.MLDSA
import Common.Tools.Mean
import Common.Dist
/-! # The steps other than Answer read no mask of an honest pair, and games against a kernel -/
noncomputable section
open Common
namespace Flurry.Settle
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q σ τ α β : Type} {R : Q → Type} (g g' : (z : Bytes ⊕ Own G) → Plain G z)

/-- The oracles agree but at the masks of honest pairs. -/
def Agree : Prop := ∀ z, (∀ a b kid β lo hi, z ≠ .inr (.hidden a b (.mask kid β lo hi))) → g z = g' z
def Blind (p : Act σ (Plain G) α) : Prop := ∀ s, Common.fixed g (p.run s) = Common.fixed g' (p.run s)
abbrev BlindRel (σ : Type) : ActRel σ σ (Plain G) (Plain G) := fun p _ => Blind g g' p
variable {g g'}
theorem blind_laws : Laws (@BlindRel G g g' σ) where
  pure _ _ := rfl
  need _ _ := rfl
  bind hp hf s := by
    rw [act_run_bind, fx_bind, fx_bind, hp]
    refine congrArg _ (funext ?_)
    rintro ⟨_ | a, s'⟩; exacts [rfl, hf a s']
theorem Blind.bind {p : Act σ (Plain G) α} {f : α → Act σ (Plain G) β} (hp : Blind g g' p) (hf : ∀ a, Blind g g' (f a)) :
    Blind g g' (p >>= f) := blind_laws.bind (p' := p) (f' := f) hp hf
theorem Blind.each {n : ℕ} {f : Fin n → Act σ (Plain G) α} (h : ∀ i, Blind g g' (f i)) : Blind g g' (each n f) :=
  blind_laws.each (f' := f) h
theorem Blind.get {f : σ → Act σ (Plain G) α} (h : ∀ K, Blind g g' (f K)) : Blind g g' (get >>= f) := fun s => h s s
theorem Blind.sample (p : PMF α) : Blind g g' (up (sample p) : Act σ (Plain G) α) := fun s => by
  simp only [up_run, fx_map, fx_sample]
theorem Agree.hAt (h : Agree g g') : hAt g = hAt g' := funext fun _ => h _ nofun
theorem Agree.hash (h : Agree g g') (y : Bytes) : g (.inl y) = g' (.inl y) := h _ fun _ _ _ _ _ _ e => by cases e
variable (h : Agree g g')
include h
theorem blind_own (x : Own G) (hx : ∀ a b kid β lo hi, x ≠ .hidden a b (.mask kid β lo hi)) :
    Blind g g' (up (own x) : Act σ (Plain G) x.Ans) := fun s => by
  simp only [up_run, fx_map, own, fx_call, h (.inr x) fun a b kid β lo hi e => hx a b kid β lo hi (Sum.inr.inj e)]
theorem blind_byPair (m : Mem G) (i j x) (hx : ∀ kid β lo hi, x ≠ .mask kid β lo hi) :
    Blind g g' (byPair m i j x : Act σ (Plain G) _) := by
  unfold byPair
  split_ifs
  · exact blind_own h (.g (.pair _ x)) nofun
  · exact blind_own h (.hidden _ _ x) fun a b kid β lo hi e => hx kid β lo hi (Own.hidden.inj e).2.2
theorem blind_base (m : Mem G) (k w sum) : Blind g g' (baseOf m k w sum : MidAct G _) := by
  refine Blind.bind (Blind.each fun j => ?_) fun _ _ => rfl
  split_ifs; exacts [blind_byPair h _ _ _ _ nofun, fun _ => rfl]
theorem blind_shut (m : Mem G) (st x v) : Blind g g' (shut m st x v) :=
  Blind.bind (Blind.sample _) fun _ => Blind.bind (blind_own h (.g _) nofun) fun _ _ => rfl
theorem blind_hooks (A : Mat) : Hooks (@BlindRel G g g' (Mid G)) (dealing A) (dealing A) where
  H x _ K := by rw [fx_H, fx_H, h.hAt]
  fips y K := by rw [fx_fips, fx_fips, h.hash]
  offer _ _ _ := by
    refine Blind.bind (Blind.sample _) fun _ => Blind.bind (blind_shut h _ _ _ _) fun _ =>
      Blind.bind (Blind.bind (Blind.each fun j => ?_) fun _ _ => rfl) fun _ _ => rfl
    split_ifs; exacts [blind_byPair h _ _ _ _ nofun, Blind.sample _]
  «open» _ _ _ _ := rfl
  keep _ _ _ _ _ _ := Blind.bind (blind_base h _ _ _ _) fun _ => Blind.bind (fun _ => rfl) fun _ => blind_byPair h _ _ _ _ nofun
  enter _ _ _ _ _ _ _ := Blind.bind (blind_base h _ _ _ _) fun _ => Blind.get fun _ =>
    Blind.bind (blind_byPair h _ _ _ _ nofun) fun _ => Blind.bind (fun _ => rfl) fun _ => Blind.bind (fun _ => rfl) fun _ =>
      Blind.sample _
  commit _ _ := Blind.bind (Blind.sample _) fun _ => blind_shut h _ _ _ _
  reveal _ _ _ _ _ _ := rfl
  give _ _ _ _ := blind_byPair h _ _ _ _ nofun
  take _ _ _ _ _ := Blind.bind (blind_byPair h _ _ _ _ nofun) fun _ _ => rfl
omit h in
theorem blind_outer : Outer (@BlindRel G g g' σ) (@BlindRel G g g' (Mem G × σ)) fun _ => True where
  laws := blind_laws
  sec h s := by rw [sec_run, fx_map, fx_map, h]
  mem h s := h s.1 trivial s
  put _ _ _ := rfl
  keeps _ _ _ _ _ := trivial
theorem blind_step (rho A) (x : Call G) (hx : ¬ IsAnswer x) : Blind g g' (step (guard (dealing A)) rho A x) := by
  refine step_laws (c' := guard (dealing A)) blind_laws blind_outer ((blind_hooks h A).guard blind_laws) rho A
    (fun x s => ?_) (fun y s => ?_) x hx
  · show Common.fixed g (_ <$> own (.g x)) = Common.fixed g' (_ <$> own (.g x))
    rw [fx_map, fx_map, own, fx_call, fx_call, show g (.inr (.g x)) = g' (.inr (.g x)) from congrFun h.hAt x]
  · show Common.fixed g (_ <$> fipsCall y) = Common.fixed g' (_ <$> fipsCall y)
    rw [fx_map, fx_map, fipsCall, fx_call, fx_call, h.hash]
theorem blind_front (A : Mat) (k : Key G) (ct sd) : Blind g g' (front (dealing A) A k ct sd) :=
  have H := (blind_hooks h A).toHashes
  Blind.bind (H.pads blind_laws _ _ _ _) fun _ => Blind.bind (H.spins blind_laws _) fun _ =>
    Blind.bind (H.fips _) fun _ => Blind.bind (H.fips _) fun _ _ => rfl
omit h

/-! ## A game against a kernel -/
/-- The verdict at the end, read through the act that makes the last check's calls. -/
def verdict (A : Mat) (rho : Rho) (E : Event G) (f : Forgery G) (m : Mem G) (r : Option (Prop × Read) × Mid G) : ℝ≥0∞ :=
  ind (∃ v ∈ r.1, r.2.Good ∧ E f (v.1 ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A)) m)
abbrev wins (E : Event G) : Forgery G → Prop → Read → Mem G → Mid G → Prop := fun f ok _ m K => K.Good ∧ E f ok m
theorem ends_eq (c : MidCode G) (A rho E f) (s : Mem G × Mid G) : ends g c A (wins E) rho f s =
    mean (Common.fixed g ((liftM (checks c f) : MidAct G _).run s.2)) (verdict A rho E f s.1) := by
  rw [ends, reading_eq, lift_run, fx_map, fx_map, mean_map, mean_map]
  refine congrArg _ (funext fun r => congrArg ind (propext ?_))
  simp
def endsBy (W : Kernel R τ) (c : Code G (Mid G) R) (A : Mat) (rho : Rho) (E : Event G) (f : Forgery G)
    (s : (Mem G × Mid G) × τ) : ℝ≥0∞ :=
  mean (run W ((liftM (checks c f) : Act (Mid G) R _).run s.1.2) s.2) fun r => verdict A rho E f s.1.1 r.1
theorem mean_run_game (W : Kernel R τ) (c : Mat → Code G (Mid G) R) (s0 : Mid G) (E : Event G) (𝒜 : Attacker G) (t : τ) :
    mean (run W (game c (pure s0) (wins E) 𝒜) t) (fun r => ind r.1) = mean (unif Mat) fun A => mean (unif Rho) fun rho =>
      worth (served W fun x => (step (c A) rho A x).run) (endsBy W (c A) A rho E) (𝒜 rho A) ((.empty, s0), t) := by
  simp only [game, play, run_bind, run_sample, mean_bind, mean_map]
  refine congrArg _ (funext fun A => (mean_pure s0 _).trans (congrArg _ (funext fun rho => ?_)))
  refine Eq.trans ?_ (worth_serve W _ (fun p t => endsBy W (c A) A rho E p.1 (p.2, t)) _ _ _)
  rw [worth]
  refine congrArg _ (funext fun r => ?_)
  rw [endsBy, reading_eq, lift_run, run_map, run_map, mean_map, mean_map]
  refine congrArg _ (funext fun r => ?_)
  rw [run_pure, mean_pure]
  exact congrArg ind (propext (by simp))
theorem verdict_zero {A rho E f m} {r : Option (Prop × Read) × Mid G} (h : ¬ r.2.Good) : verdict A rho E f m r = 0 := by
  rw [verdict, ind, if_neg]; rintro ⟨_, _, u, _⟩; exact h u
theorem calm_checks (A : Mat) (f : Forgery G) : Calm (liftM (checks (dealing A) f) : MidAct G _) :=
  (calm_hooks A).toHashes.checks calm_laws f
theorem Calm.ext {p : MidAct G α} (h : Calm p) (K : Mid G) : ∀ r ∈ (Common.fixed g (p.run K)).support, Ext K r.2 :=
  fun r hr => (fx_leaves g (h.2 K K ⟨trivial, Ext.refl K⟩) r hr).2
end Flurry.Settle
