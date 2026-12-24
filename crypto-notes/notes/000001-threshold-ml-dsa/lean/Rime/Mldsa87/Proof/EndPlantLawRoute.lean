import Rime.Mldsa87.Proof.EndPlantDefs
import Rime.Mldsa87.Proof.EndPlantWorld
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

theorem within_mono {S S' : Z → Prop} {p : Prog Z V α} (h : Within S p) (l : ∀ z, S z → S' z) : Within S' p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨l z h.1, fun v => ih v (h.2 v)⟩
theorem lazy_bind_apart {S : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (hp : Within S p)
    (hf : ∀ a, Within (fun z => ¬ S z) (f a)) (T : Tab V) :
    lazy ν (p >>= f) T = (lazy ν p T).bind fun a => lazy ν (f a) T := by
  rw [lazy_bind, bind_congr_on fun r hr => lazy_on (hf r.1) (T' := T) (lazyT_off hp r hr), lazy_eq_map p T, PMF.bind_map]
  rfl
theorem lazy_each_apart : ∀ {n : ℕ} (f : Fin n → Prog Z V α) (S : Fin n → Z → Prop), (∀ i, Within (S i) (f i)) →
    (∀ i j z, S i z → S j z → i = j) → ∀ T : Tab V, lazy ν (each n f) T = each n fun i => lazy ν (f i) T
  | 0, _, _, _, _, _ => rfl
  | n + 1, f, S, h, u, T => by
    refine (lazy_bind_apart (h 0) (f := fun a => Fin.cons (α := fun _ => α) a <$> each n fun i => f i.succ)
      (fun a => within_map _ (within_each fun i => within_mono (h i.succ) fun z x y => Fin.succ_ne_zero i (u _ _ z x y))) T).trans
      (congrArg _ (funext fun a => ?_))
    refine (lazy_map _ _ T).trans (congrArg (PMF.map _) ?_)
    exact lazy_each_apart (fun i => f i.succ) (fun i => S i.succ) (fun i => h i.succ)
      (fun i j z x y => Fin.succ_injective _ (u _ _ z x y)) T

variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (b : Bool) (a : Place ρ T)
  (s : Fin ρ.K → Digits ρ × Offsets) (c : Coins ρ) (o : Fin ρ.K → Out)
def zeds : Y ρ T Cn (Fin ρ.K → Pair) :=
  each ρ.K fun k => (chalW a.1 a.2.1 c o k).elim (pure 0) fun ch => deep (.zed a k (s k).1 ch)
def entTail : Y ρ T Cn (EntV ρ) := let d := a.2.1
  if b ∧ Fit O d then do
    let fl ← deep (.fail a)
    let Z ← zeds a s c o
    pure (fun k => (s k).1, fun k => (s k).2, c, o, fun k => (chalW a.1 d c o k).map fun _ => if fl k then none else some (Z k))
  else do
    let r ← deep (.dice a)
    let op (k : Fin ρ.K) := (chalW a.1 d c o k).map fun ch => O.sum d.A #d.a.H ch d.a.e (d.offset k ch) (d.a.d k) (r k)
    pure (fun k => (op k).elim (s k).1 (·.1), fun k => (s k).2, c, o, fun k => (op k).map (·.2))
theorem entRoute_eq : entRoute O b a = deep (.seed a) >>= fun s => deep (.coins a) >>= fun c =>
    (each ρ.K fun k => deep (.own a k)) >>= fun o => entTail O b a s c o := rfl
theorem zed_within {S : Deep ρ T → Prop} (k : Fin ρ.K) (h : ∀ u ch, S (.zed a k u ch)) :
    Within S ((chalW a.1 a.2.1 c o k).elim (pure 0) fun ch => deep (.zed a k (s k).1 ch) : Y ρ T Cn Pair) := by
  cases chalW a.1 a.2.1 c o k with
  | none => trivial
  | some ch => exact within_call (h _ _)
theorem zeds_within {S : Deep ρ T → Prop} (h : ∀ k u ch, S (.zed a k u ch)) : Within S (zeds (Cn := Cn) a s c o) :=
  within_each fun k => zed_within a s c o k (h k)
theorem entTail_within {S : Deep ρ T → Prop} (h₁ : S (.fail a)) (h₂ : ∀ k u ch, S (.zed a k u ch)) (h₃ : S (.dice a)) :
    Within S (entTail O b a s c o) := by
  unfold entTail; dsimp only; split_ifs
  · exact within_bind (within_call h₁) fun _ => within_bind (zeds_within a s c o h₂) fun _ => trivial
  · exact within_bind (within_call h₃) fun _ => trivial
theorem lazy_zeds : lazy (Deep.law O) (zeds a s c o) (fun _ => none) =
    each ρ.K fun k => (chalW a.1 a.2.1 c o k).elim (pure 0) fun ch => a.2.1.law O k (s k).1 ch := by
  refine (lazy_each_apart _ (fun k z => ∃ u ch, z = .zed a k u ch) (fun k => zed_within a s c o k fun u ch => ⟨u, ch, rfl⟩)
    (fun i j z ⟨_, _, x⟩ ⟨_, _, y⟩ => (Deep.zed.inj (x.symm.trans y)).2.1) _).trans (congrArg _ (funext fun k => ?_))
  cases chalW a.1 a.2.1 c o k with
  | none => rfl
  | some ch => exact lazy_call_fresh _ _
theorem lazy_route_ent : lazy (Deep.law O) (entRoute O b a) (fun _ => none) = entLaw O b a := by
  have tail (s c o) : lazy (Deep.law O) (entTail O b a s c o) (fun _ => none) = if b ∧ Fit O a.2.1 then
      (each ρ.K fun _ => Constants.coin O.φ).bind fun fl =>
        (each ρ.K fun k => (chalW a.1 a.2.1 c o k).elim (pure 0) fun ch => a.2.1.law O k (s k).1 ch).map fun Z =>
          (fun k => (s k).1, fun k => (s k).2, c, o, fun k => (chalW a.1 a.2.1 c o k).map fun _ => if fl k then none else some (Z k))
      else (unif (Fin ρ.K → Cn)).map fun r => let d := a.2.1
        let op (k : Fin ρ.K) := (chalW a.1 d c o k).map fun ch => O.sum d.A #d.a.H ch d.a.e (d.offset k ch) (d.a.d k) (r k)
        (fun k => (op k).elim (s k).1 (·.1), fun k => (s k).2, c, o, fun k => (op k).map (·.2)) := by
    unfold entTail; dsimp only; split_ifs
    · refine (lazy_bind_apart (S := (· = Deep.fail a)) (within_call rfl) (fun _ => ?_) _).trans ?_
      · exact within_bind (zeds_within a s c o fun _ _ _ h => by cases h) fun _ => trivial
      refine congrArg₂ PMF.bind (lazy_call_fresh _ _) (funext fun fl => ?_)
      exact (lazy_map _ _ _).trans (congrArg (PMF.map _) (lazy_zeds O a s c o))
    · exact (lazy_map _ _ _).trans (congrArg (PMF.map _) (lazy_call_fresh _ _))
  have own : lazy (Deep.law O) (each ρ.K fun k => deep (.own a k)) (fun _ => none) = unif (Fin ρ.K → Out) :=
    (lazy_own O a ρ.K id injective_id _ fun _ => rfl).trans (unif_each' ρ.K).symm
  have all : lazy (Deep.law O) (entRoute O b a) (fun _ => none) = (unif (Fin ρ.K → Digits ρ × Offsets)).bind fun s =>
      (unif (Coins ρ)).bind fun c => (unif (Fin ρ.K → Out)).bind fun o => lazy (Deep.law O) (entTail O b a s c o) fun _ => none := by
    have off {S : Deep ρ T → Prop} (h₁ : ¬ S (.fail a)) (h₂ : ∀ k u ch, ¬ S (.zed a k u ch)) (h₃ : ¬ S (.dice a)) (s c o) :
        Within (fun z => ¬ S z) (entTail O b a s c o) := entTail_within O b a s c o h₁ h₂ h₃
    rw [entRoute_eq]
    refine (lazy_bind_apart (S := (· = Deep.seed a)) (within_call rfl) (fun s => ?_) _).trans
      (congrArg₂ PMF.bind (lazy_call_fresh _ _) (funext fun s => ?_))
    · exact within_bind (within_call fun h => by cases h) fun c => within_bind (within_each fun _ => within_call fun h => by cases h)
        fun o => off (fun h => by cases h) (fun _ _ _ h => by cases h) (fun h => by cases h) s c o
    refine (lazy_bind_apart (S := (· = Deep.coins a)) (within_call rfl) (fun c => ?_) _).trans
      (congrArg₂ PMF.bind (lazy_call_fresh _ _) (funext fun c => ?_))
    · exact within_bind (within_each fun _ => within_call fun h => by cases h)
        fun o => off (fun h => by cases h) (fun _ _ _ h => by cases h) (fun h => by cases h) s c o
    have w₁ : Within (fun z => ∃ k, z = Deep.own a k) (each ρ.K fun k => deep (.own a k) : Y ρ T Cn (Fin ρ.K → Out)) :=
      within_each fun k => within_call ⟨k, rfl⟩
    have w₂ (o : Fin ρ.K → Out) : Within (fun z => ¬ ∃ k, z = Deep.own a k) (entTail O b a s c o) :=
      off (fun ⟨_, h⟩ => by cases h) (fun _ _ _ ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h) s c o
    exact (lazy_bind_apart w₁ w₂ _).trans (congrArg (PMF.bind · _) own)
  rw [all]
  simp only [tail]
  unfold entLaw
  split_ifs <;> rfl
end Rime.Mldsa87.Ideal
