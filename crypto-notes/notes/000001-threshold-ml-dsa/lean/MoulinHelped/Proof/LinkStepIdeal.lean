import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import MoulinHelped.Proof.LinkWatch
open Common.Hop
noncomputable section
namespace MoulinHelped.Linking.Step
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
section
variable {I Q α β Z Z' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
theorem fixed_via (r : (z : Z) → Prog Z' V' (V z)) (g : (z : Z) → V z) (g' : (z : Z') → V' z) (h : ∀ z, fixed g' (r z) = .pure (g z))
    (p : Prog Z V β) : fixed g' (p.via r) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact (fixed_bind g' (r z) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem serve_map {γ : Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (f : β → γ) (p : Prog Q R β) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := Law.serve_bind ..
theorem val_le_lost {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (bad : σ → Prop) (Rel : σ → τ → Prop) (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2) (lost : ∀ a s, bad s → fin a s = 0)
    (step : ∀ x s t F F', Rel s t → (∀ r s', bad s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      avg (h x s) F ≤ avg (h' x t) F') (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t) (p : Prog Q R α) :
    ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, bad s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a => exact fun s t r => by rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => exact fun s t r => by rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r; rw [val_ask, val_ask]
    exact step x s t _ (fun r => val h' fin' (k r.1) r.2) r (fun r s' b => zero _ _ b) fun r s' t' u => ih r s' t' u
theorem on_le_lost [∀ z, Countable (V' z)] {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (e : Z → Z')
    (m : (z : Z) → V' (e z) → V z) (inj : Injective e) (law : ∀ z, (ν' (e z)).map (m z) = ν z)
    {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
    {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l' : α → τ → Prog Z' V' Bool}
    (bad : σ → Prop) (Rel : σ → τ → Prop) (all : ∀ g', let g := fun z => m z (g' (e z))
      (∀ F F', (∀ i s t, Rel s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g' f') F') ∧
      (∀ x s, bad s → ∀ r ∈ (fixed g (h x s)).support, bad r.2) ∧ (∀ a s, bad s → fixed g (l a s) true = 0) ∧
      (∀ x s t F F', Rel s t → (∀ r s', bad s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
        avg (fixed g (h x s)) F ≤ avg (fixed g' (h' x t)) F') ∧
      ∀ a s t, Rel s t → fixed g (l a s) true ≤ fixed g' (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν' f' h' l').chance A := by
  rw [chance_on, chance_on, ← Moment.tables.1 _ _ _ _ _ ν ν' e m _ inj law]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν' ((play f h l A).via fun z => m z <$> call (e z)) (play f' h' l' A) (pure false) 1 0 fun g' => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := all g'
    rw [fixed_via _ (fun z => m z (g' (e z))) g' (fun _ => rfl), play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (a1 _ _ fun i s t r => val_le_lost bad Rel a2 a3 a4 a5 (A i) s t r).trans le_self_add
  simpa [lazy_pure] using this
end
variable {G : Setup} {α β : Type} (k : Kit G)
abbrev played : (x : Move G) → GameState G → X (x.Reply × GameState G) := host (mode realHooks fun _ _ _ => pure 0)
def lowI : (y : StepCall G ⊕ SecretCall G) → GameState G × HiddenStore G → Mc (Beneath G y × GameState G × HiddenStore G)
  | .inl (.move x), σ => (fun r => (r.1, r.2, σ.2)) <$> onOra (eagerHost x σ.1)
  | .inl (.fastSign c ts m v), σ => (fun r => (r.1, r.2, σ.2)) <$> onOra (eagerHost (.online (.fastSign c ts m v)) σ.1)
  | .inl (.fastNext c r v), σ => (fun r => (r.1, r.2, σ.2)) <$> onOra (eagerHost (.online (.fastNext c r v)) σ.1)
  | .inl (.reply c r p ..), σ => (fun r => (r.1, r.2, σ.2)) <$> onOra (played (.reply c r p) σ.1)
  | .inl (.next c r p), σ => (fun r => (r.1, r.2, σ.2)) <$> onOra (played (.online (.next c r p)) σ.1)
  | .inr y, σ => (fun r => (r.1, σ.1, r.2)) <$> onCell (σ.2.answer k y)
def filledE (x : Vault G) : (y : StepCall G ⊕ SecretCall G) → GameState G × HiddenStore G × Tabs G → Mc (Beneath G y × GameState G × HiddenStore G × Tabs G)
  | .inl (.fastSign c ts m v), σ => (fun r => (r.1, r.2, σ.2)) <$> onOra (eagerHost (.online (.fastSign c ts m v)) σ.1)
  | .inl (.fastNext c r v), σ => (fun r => (r.1, r.2, σ.2)) <$> onOra (eagerHost (.online (.fastNext c r v)) σ.1)
  | .inl (.move m), σ => filled k x (.inl (.move m)) σ | .inl (.next c r p), σ => filled k x (.inl (.next c r p)) σ
  | .inl (.reply c r p d v), σ => filled k x (.inl (.reply c r p d v)) σ | .inr y, σ => filled k x (.inr y) σ
def halfE (last : α → State G → X Bool) : Game (Party G → Bytes) (Vault.Reply (G := G)) α :=
  .on (laws Ora.law Cell.law) ((fun r => (r.1, ((.init, r.2, []), {}))) <$> HiddenStore.first k)
    (fun x (σ : (GameState G × HiddenStore G × Tabs G) × Watch G) =>
      (fun r => (r.1, r.2, σ.2.note σ.1.1 σ.1.2.1 x r.1)) <$> (x.answer true).serve (filledE k x) σ.1)
    fun a σ => (· && !σ.2.misstep) <$> onOra (last a σ.1.1.2)
def ideal (last : α → State G → X Bool) : Game (Party G → Bytes) (Vault.Reply (G := G)) α :=
  .on (laws Ora.law Cell.law) ((fun r => (r.1, .init, r.2)) <$> HiddenStore.first k) (fun x σ => (x.answer true).serve (lowI k) σ)
    fun a σ => onOra (last a σ.1.2)
instance : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
instance : ∀ z : Cell, Countable z.Ans := fun z => by rcases z with (_ | _ | _) | _ | _ | _ <;> infer_instance
instance : ∀ z, Countable (Two Ora.Ans Cell.Ans z) := fun | .inl _ | .inr _ => inferInstance
abbrev Far := Two (Two Nothing Cell.Ans) Ora.Ans
instance : ∀ z, Countable (Far z) := fun | .inl (.inl _) | .inl (.inr _) | .inr _ => inferInstance
def route : Ora ⊕ Cell → (Empty ⊕ Cell) ⊕ Ora | .inl z => .inr z | .inr c => .inl (.inr c)
def back : (z : Ora ⊕ Cell) → Far (route z) → Two Ora.Ans Cell.Ans z | .inl _, v | .inr _, v => v
variable (g' : (z : _) → Far z)
theorem far_ora (p : X β) : fixed g' (second p) = fixed (fun z => back z (g' (route z))) (onOra p) :=
  (fixed_via _ (fun z => g' (.inr z)) _ (fun _ => rfl) p).trans (fixed_via _ _ _ (fun _ => rfl) p).symm
theorem far_cell (p : Sh β) (z : GameState G) : fixed g' ((right (V₀ := Nothing) (p.via (R' := Two (Move.Reply (G := G)) Cell.Ans)
    fun y => .ask (.inr y) .ret)).serve (under _ eagerHost) z) = (fixed (fun z => back z (g' (route z))) (onCell p)).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask c k ih => exact ih _
theorem far_call (y : StepCall G ⊕ SecretCall G) (s : HiddenStore G) (z : GameState G) :
    fixed g' (((relay k α).inner Nothing (.inl y) s).serve (under _ eagerHost) z) =
      (fixed (fun z => back z (g' (route z))) (lowI k y (z, s))).map fun r => ((r.1, r.2.2), r.2.1) := by
  have one (x : Move G) : fixed g' ((second (eagerHost x z)).bind fun r => .ret ((r.1, s), r.2)) =
      (fixed (fun z => back z (g' (route z))) ((fun r => (r.1, r.2, s)) <$> onOra (eagerHost x z))).map fun r => ((r.1, r.2.2), r.2.1) := by
    rw [fixed_map, PMF.map_comp, ← far_ora]; exact fixed_map ..
  rcases y with (x | ⟨c, r, p, _, _⟩ | ⟨c, r, p⟩ | ⟨c, ts, m, v⟩ | ⟨c, r, v⟩) | y
  exacts [one x, one (.reply c r p), one (.online (.next c r p)), one (.online (.fastSign c ts m v)), one (.online (.fastNext c r v)),
    (far_cell g' _ z).trans (by rw [lowI, fixed_map, PMF.map_comp]; rfl)]
theorem far_low (p : Low G β) (s : HiddenStore G) (z : GameState G) : fixed g' (((p.via (R' := Two (Beneath G) Nothing)
    fun y => .ask (.inl y) .ret).serve ((relay k α).inner Nothing) s).serve (under _ eagerHost) z) =
      (fixed (fun z => back z (g' (route z))) (p.serve (lowI k) (z, s))).map fun r => ((r.1, r.2.2), r.2.1) := by
  induction p generalizing s z with
  | ret a => exact (PMF.pure_map (fun r : β × GameState G × HiddenStore G => ((r.1, r.2.2), r.2.1)) (a, z, s)).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s z)).trans (PMF.map_bind ..).symm
  | ask y f ih =>
    refine (congrArg (fixed g') (Law.serve_bind ..)).trans ((fixed_bind ..).trans ?_)
    refine (congrArg (PMF.bind · _) (far_call k g' y s z)).trans ((PMF.bind_map ..).trans ?_)
    refine Eq.trans ?_ (congrArg (PMF.map _) (fixed_bind ..)).symm
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    exact congrArg _ (funext fun r => ih r.1 r.2.2 r.2.1)
theorem ideal_le (last : α → State G → X Bool) (B : Above G α) :
    (ideal k last).chance B ≤ (eager last).chance (((vault true _ α).comp (relay k α)).run B) := by
  unfold eager; rw [comp_on]
  refine on_le_lost route back (fun a b h => by rcases a with a | a <;> rcases b with b | b <;> simp_all [route])
    (fun z => by rcases z with z | z <;> exact PMF.map_id _) (fun _ => False) (fun s t => t = (((), s.2), s.1)) (fun g' => ?_) B
  refine ⟨fun F F' h => ?_, fun _ _ h => h.elim, fun _ _ h => h.elim, fun x s t F F' r _ h => ?_, fun a s t r => ?_⟩
  · refine le_of_le_of_eq ?_ (congrArg (avg · F') (show _ = ((unif (Party G → Dig)).map fun x =>
      ((fun h => (k.K.gen (x h)).1), (((), ({ seeds := x } : HiddenStore G)), GameState.init))) from PMF.bind_pure_comp ..)).symm
    rw [fixed_map, HiddenStore.first, fixed_map, avg_map, avg_map]
    exact (congrArg (avg · _) (PMF.bind_pure _)).le.trans ((avg_le_avg fun x _ => h _ _ _ rfl).trans_eq (avg_map ..).symm)
  · subst r
    have e := far_low (α := α) k g' (x.answer true) s.2 s.1
    have : fixed g' (Law.nest ((vault true (Party G → Bytes) α).comp (relay k α)).host (under _ eagerHost) x (((), s.2), s.1)) =
        (fixed (fun z => back z (g' (route z))) ((x.answer true).serve (lowI k) s)).map fun r => (r.1, ((), r.2.2), r.2.1) := by
      refine (fixed_map ..).trans ?_
      refine (congrArg (fun p => (fixed g' p).map _) ((serve_map ..).trans (congrArg _
        ((congrArg (Prog.serve _ · _) (serve_map ..)).trans (serve_map ..))))).trans ?_
      refine (congrArg (PMF.map _) ((fixed_map ..).trans (congrArg (PMF.map _) ((fixed_map ..).trans (congrArg (PMF.map _) e))))).trans ?_
      exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))
    refine le_trans ?_ (congrArg (avg · F') this).ge
    exact (avg_le_avg fun r _ => h _ _ _ rfl).trans_eq (avg_map ..).symm
  · subst r; exact (congrArg (· true) (far_ora g' _)).ge
end MoulinHelped.Linking.Step
