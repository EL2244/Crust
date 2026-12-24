import MoulinCores.Proof.Wire.Built.Algebra
import MoulinCores.Proof.Wire.FirstBoard.Lift
import MoulinCores.Proof.Wire.Ends.Real

/-! # Built messages: the tables of a build beside those of the model -/
noncomputable section
namespace MoulinCores.Wire.First.Built
open Common Common.KeyOnly Finset Function Classical Mid.Lift
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β : Type}
attribute [-instance] instDecidableEqSum

abbrev Tb (R : Rings p) := Tab (V₀ R)
abbrev law (q : Code R α) (T : Tb R) : PMF (α × Tb R) := lawWith (ro (ν₀ R)) q T
abbrev PoolPads (R : Rings p) := p.Party → p.Party → (Fin 256 → R.Λ .mask) × Twin R
abbrev KitPads (R : Rings p) := p.Party → p.Party → R.Λ .mask × (Fin 64 → R.Λ .pass) × (p.Party → Twin R)
def Plain : Z₀ R → Prop
  | .inr (.hands (.pool _)) | .inr (.hands (.kit _)) | .inr (.pads (.open ..)) => False
  | _ => True
def toPool (t : PoolPads R) : PoolPads R := fun h l => (halve (t h l).1, (t h l).2)
def toKit (t : KitPads R) : KitPads R := fun h l => ((t h l).1, zeta (t h l).2.1, (t h l).2.2)
theorem toPool_bijective : Bijective (toPool (R := R)) := Finite.injective_iff_bijective.1 fun t t' e => funext₂ fun h l =>
  Prod.ext (halve_bijective.1 (congrArg (fun x => (x h l).1) e)) (congrArg (fun x => (x h l).2) e)
theorem toKit_bijective : Bijective (toKit (R := R)) := Finite.injective_iff_bijective.1 fun t t' e => funext₂ fun h l =>
  Prod.ext (congrArg (fun x => (x h l).1) e) (Prod.ext (zeta_bijective.1 (congrArg (fun x => (x h l).2.1) e)) (congrArg (fun x => (x h l).2.2) e))

/-- `U` is the table of the build, and `T` that of the model. -/
structure Tabs (U T : Tb R) : Prop where
  plain : ∀ z, Plain z → U z = T z
  pool : ∀ n, U (.inr (.hands (.pool n))) = (T (.inr (.hands (.pool n)))).map toPool
  kit : ∀ κ, U (.inr (.hands (.kit κ))) = (T (.inr (.hands (.kit κ)))).map toKit
def Grows (T T' : Tb R) : Prop := ∀ z v, T z = some v → T' z = some v
/-- Later tables, with the same pads of Open. -/
structure Keep (U T U' T' : Tb R) : Prop where
  tabs : Tabs U' T'
  opens : ∀ a v, U' (.inr (.pads (.open a v))) = U (.inr (.pads (.open a v))) ∧ T' (.inr (.pads (.open a v))) = T (.inr (.pads (.open a v)))
  grows : Grows T T'
variable {U T U' T' U'' T'' : Tb R}
theorem Keep.refl (h : Tabs U T) : Keep U T U T := ⟨h, fun _ _ => ⟨rfl, rfl⟩, fun _ _ e => e⟩
theorem Keep.trans (a : Keep U T U' T') (b : Keep U' T' U'' T'') : Keep U T U'' T'' :=
  ⟨b.tabs, fun x v => ⟨(b.opens x v).1.trans (a.opens x v).1, (b.opens x v).2.trans (a.opens x v).2⟩, fun z v e => b.grows z v (a.grows z v e)⟩
theorem grows_new {z} (h : T z = none) (v) : Grows T (update T z (some v)) := fun y w e => by
  rwa [update_of_ne (by rintro rfl; rw [h] at e; cases e)]
theorem law_call (z : Z₀ R) (T : Tb R) : law (call z) T = ro (ν₀ R) z T := lawWith_call ..
theorem look_drawn {z : Table R} {v : z.Val} (h : T (.inr z) = some v) : law (look z) T = .pure (v, T) := (lawWith_call _ _ _).trans (ro_some _ h)

theorem step_plain (h : Tabs U T) {z : Z₀ R} (hz : Plain z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Keep U T r.2 r'.2 ∧ r'.2 z = some r'.1) 1 0 (ro (ν₀ R) z U) (ro (ν₀ R) z T) := by
  rcases e : T z with _ | v
  · rw [ro_none _ e, ro_none _ ((h.plain z hz).trans e)]
    refine coupled_maps _ fun v _ => ⟨rfl, ⟨⟨fun y hy => ?_, fun n => ?_, fun κ => ?_⟩, fun a w => ?_, grows_new e v⟩, by simp⟩ <;> dsimp only
    · by_cases k : y = z
      · subst k; simp
      · rw [update_of_ne k, update_of_ne k, h.plain y hy]
    · rw [update_of_ne (by rintro rfl; exact hz), update_of_ne (by rintro rfl; exact hz), h.pool]
    · rw [update_of_ne (by rintro rfl; exact hz), update_of_ne (by rintro rfl; exact hz), h.kit]
    · rw [update_of_ne (by rintro rfl; exact hz), update_of_ne (by rintro rfl; exact hz)]; exact ⟨rfl, rfl⟩
  · rw [ro_some _ e, ro_some _ ((h.plain z hz).trans e)]
    exact Coupled.pure ⟨rfl, .refl h, e⟩
theorem flip_unif {A : Type} [Fintype A] [Nonempty A] {f : A → A} (hf : Bijective f) : Coupled (fun a b => a = f b) 1 0 (unif A) (unif A) :=
  (coupled_unif (Equiv.ofBijective f hf).symm).mono (fun a b e => by rw [← e]; exact ((Equiv.ofBijective f hf).apply_symm_apply a).symm) le_rfl le_rfl
theorem step_pool (h : Tabs U T) (n : ℕ) :
    Coupled (fun r r' => r.1 = toPool r'.1 ∧ Keep U T r.2 r'.2 ∧ r'.2 (.inr (.hands (.pool n))) = some r'.1) 1 0
      (law (look (.hands (.pool n))) U) (law (look (.hands (.pool n))) T) := by
  rcases e : T (.inr (.hands (.pool n))) with _ | v
  · have e' : U (.inr (.hands (.pool n))) = none := by rw [h.pool, e]; rfl
    rw [look, law_call, law_call, ro_none _ e, ro_none _ e']
    refine Coupled.map ((flip_unif toPool_bijective).mono ?_ le_rfl le_rfl)
    rintro _ v rfl
    refine ⟨rfl, ⟨⟨fun y hy => ?_, fun m => ?_, fun κ => ?_⟩, fun a w => ?_, grows_new e v⟩, by simp⟩ <;> dsimp only
    · rw [update_of_ne (by rintro rfl; exact hy), update_of_ne (by rintro rfl; exact hy), h.plain y hy]
    · by_cases k : m = n
      · subst k; simp
      · rw [update_of_ne (by simpa using k), update_of_ne (by simpa using k), h.pool]
    · rw [update_of_ne (by simp), update_of_ne (by simp), h.kit]
    · rw [update_of_ne (by simp), update_of_ne (by simp)]; exact ⟨rfl, rfl⟩
  · rw [look_drawn e, look_drawn (v := toPool v) (by rw [h.pool, e]; rfl)]
    exact Coupled.pure ⟨rfl, .refl h, e⟩
theorem step_kit (h : Tabs U T) (κ : Name) :
    Coupled (fun r r' => r.1 = toKit r'.1 ∧ Keep U T r.2 r'.2 ∧ r'.2 (.inr (.hands (.kit κ))) = some r'.1) 1 0
      (law (look (.hands (.kit κ))) U) (law (look (.hands (.kit κ))) T) := by
  rcases e : T (.inr (.hands (.kit κ))) with _ | v
  · have e' : U (.inr (.hands (.kit κ))) = none := by rw [h.kit, e]; rfl
    rw [look, law_call, law_call, ro_none _ e, ro_none _ e']
    refine Coupled.map ((flip_unif toKit_bijective).mono ?_ le_rfl le_rfl)
    rintro _ v rfl
    refine ⟨rfl, ⟨⟨fun y hy => ?_, fun m => ?_, fun κ' => ?_⟩, fun a w => ?_, grows_new e v⟩, by simp⟩ <;> dsimp only
    · rw [update_of_ne (by rintro rfl; exact hy), update_of_ne (by rintro rfl; exact hy), h.plain y hy]
    · rw [update_of_ne (by simp), update_of_ne (by simp), h.pool]
    · by_cases k : κ' = κ
      · subst k; simp
      · rw [update_of_ne (by simpa using k), update_of_ne (by simpa using k), h.kit]
    · rw [update_of_ne (by simp), update_of_ne (by simp)]; exact ⟨rfl, rfl⟩
  · rw [look_drawn e, look_drawn (v := toKit v) (by rw [h.kit, e]; rfl)]
    exact Coupled.pure ⟨rfl, .refl h, e⟩

/-! ## Code that reads plain cells alone -/
def Calm : Code R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Calm (k b)
  | .ask z k => Plain z ∧ ∀ v, Calm (k v)
theorem Calm.bind {q : Code R α} {f : α → Code R β} (a : Calm q) (b : ∀ x, Calm (f x)) : Calm (q >>= f) := by
  induction q with
  | ret x => exact b x
  | draw l k ih => exact fun x => ih x (a x)
  | ask z k ih => exact ⟨a.1, fun v => ih v (a.2 v)⟩
theorem Calm.map {q : Code R α} (f : α → β) (a : Calm q) : Calm (f <$> q) := a.bind fun _ => trivial
theorem calm_call {z : Z₀ R} (h : Plain z) : Calm (call z : Code R _) := ⟨h, fun _ => trivial⟩
theorem read_plain {z : Z₀ R} (h : Plain z) : read z = call z := by
  rcases z with z | z
  · rfl
  · rcases z with _ | _ | y | _ | _ | _ | _ <;> try rfl
    cases y <;> first | rfl | exact h.elim
theorem Calm.via {q : Code R α} (a : Calm q) : q.via read = q := by
  induction q with
  | ret x => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (a b))
  | ask z k ih =>
    show read z >>= (fun v => (k v).via read) = _
    rw [read_plain a.1]
    exact congrArg (Prog.ask z) (funext fun v => ih v (a.2 v))
theorem Calm.run {q : Code R α} (a : Calm q) (h : Tabs U T) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Keep U T r.2 r'.2) 1 0 (law q U) (law q T) := by
  induction q generalizing U T with
  | ret x => exact Coupled.pure ⟨rfl, .refl h⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b (a b) h
  | ask z k ih =>
    refine coupled_seq (step_plain h a.1) ?_
    rintro ⟨v, U₁⟩ ⟨_, T₁⟩ ⟨rfl, k₁, -⟩
    exact (ih v (a.2 v) k₁.tabs).mono (fun _ _ e => ⟨e.1, k₁.trans e.2⟩) le_rfl le_rfl
theorem calm_early (key : Key) (c : MoulinCores.Code p α) (V : Vault p) : Calm (c.serve (Outer.early (Ends.hashWith (R := R)) key) V) := by
  induction c generalizing V with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b V
  | ask x k ih =>
    refine Calm.bind ?_ fun r => ih r.1 r.2
    rcases x with x | x
    · exact (calm_call (z := .inl x) trivial).map _
    · simp only [Outer.early]; split_ifs
      · exact fun _ => trivial
      · trivial

/-! ## Hidden values -/
def Has (T : Tb R) (κ : Name) (s : Hidden R) : Prop :=
  T (.inr (.screens κ)) = some (s.screen, s.factor) ∧ T (.inr .tagKeys) = some s.tagKeys ∧ T (.inr (.blinds κ.1)) = some s.blind
theorem Has.grow {κ s} (h : Has T κ s) (g : Grows T T') : Has T' κ s := ⟨g _ _ h.1, g _ _ h.2.1, g _ _ h.2.2⟩
theorem Has.left {κ s} (h : Has T κ s) (t : Tabs U T) : Has U κ s :=
  ⟨(t.plain (.inr (.screens κ)) trivial).trans h.1, (t.plain (.inr .tagKeys) trivial).trans h.2.1, (t.plain (.inr (.blinds κ.1)) trivial).trans h.2.2⟩
theorem hidden_drawn {κ s} (h : Has T κ s) : law (hidden κ) T = .pure (s, T) := by
  simp only [hidden, law, lawWith_seq, look_drawn h.1, look_drawn h.2.1, look_drawn h.2.2, PMF.pure_bind, lawWith_pure]
theorem calm_hidden (κ : Name) : Calm (hidden (R := R) κ) := ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
theorem step_hidden (h : Tabs U T) (κ : Name) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Keep U T r.2 r'.2 ∧ Has r'.2 κ r'.1) 1 0 (law (hidden κ) U) (law (hidden κ) T) := by
  simp only [hidden, law, lawWith_seq, look, lawWith_call]
  refine coupled_seq (step_plain h (z := .inr (.screens κ)) trivial) ?_
  rintro ⟨a, U₁⟩ ⟨_, T₁⟩ ⟨rfl, k₁, e₁⟩
  refine coupled_seq (step_plain k₁.tabs (z := .inr .tagKeys) trivial) ?_
  rintro ⟨b, U₂⟩ ⟨_, T₂⟩ ⟨rfl, k₂, e₂⟩
  refine coupled_seq (step_plain k₂.tabs (z := .inr (.blinds κ.1)) trivial) ?_
  rintro ⟨c, U₃⟩ ⟨_, T₃⟩ ⟨rfl, k₃, e₃⟩
  exact Coupled.pure ⟨rfl, (k₁.trans k₂).trans k₃, k₃.grows _ _ (k₂.grows _ _ e₁), k₃.grows _ _ e₂, e₃⟩

end MoulinCores.Wire.First.Built
