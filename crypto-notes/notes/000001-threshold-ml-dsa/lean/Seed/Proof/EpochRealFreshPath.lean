import Seed.Proof.EpochRealFreshCalls
import Seed.Proof.EpochGo
/-! # Two runs whose tails at 0 differ only where a hidden value stands in -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go
open Session.Real (XCall xAnswer)
open scoped ENNReal
variable {w : World} {α : Type} (c : Phase.Real.Code w.keys.keys w.Dg) (x : w.Fixed) (ψ : w.Pr → w.Ss)
  (pk : w.Pr → w.VK)

abbrev Below := List w.SeedCall × (sim x).State w.Lb
abbrev Mid (w : World) := Option (w.Run × Tails w.R) × Finset (Phase.Real.In w.keys.keys w.Dg)
variable {x} in
/-- The session in its world false beside the simulated phase. -/
def low (hide : Bool) (d : w.SeedDraws) (z : (sim x).Draws w.Lb) : (u : w.SeedCall ⊕ (sim x).Call w.Lb) → Below x →
    Two (XCall.Reply w.Y w.Ss) Frame.Call.Reply u × Below x
  | .inl y, t => (xAnswer (signing pk) false w.kem d t.1 y, y :: t.1, t.2)
  | .inr y, t => ((Frame.host hide z y t.2).1, t.1, (Frame.host hide z y t.2).2)
def pay (hide : Bool) (d : w.SeedDraws) (z : (sim x).Draws w.Lb) (p : w.Back α) (m : w.Mid) (t : Below x)
    (G : α → w.Mid → Below x → ℝ≥0∞) : ℝ≥0∞ :=
  go (low pk hide d z) (fun r t => G r.1 r.2 t) (p.serve (middle c x ψ) m) t
def eff (hide : Bool) (o : Fin 205 → Zp) (T : Tails w.R) (u : w.R) : Tails w.R :=
  if hide then Frame.withTail T u o else T
theorem eff_update (hide o) (T : Tails w.R) (u) {j : Zp} (h : j ≠ 0) (v) :
    eff hide o (Function.update T j v) u = Function.update (eff hide o T u) j v := by
  cases hide
  · rfl
  funext i q
  by_cases e : i = j
  · subst e; simp [eff, Frame.withTail, h]
  · simp [eff, Frame.withTail, e]
theorem join_else {β : Type} {c : Prop} [Decidable c] (h : ¬ c) {a : Option β} (e : a = none) :
    Option.join (if c then none else some a) = none := by rw [if_neg h, e]; rfl
theorem point_zero (d : w.SeedDraws) (xs) {r : w.Run} (h : 0 ∉ parties r) :
    (xAnswer (signing pk) false w.kem d xs (onGame (.tailPoint r 0)) : Option (Option _)).join = none := by
  exact join_else (by exact id) (Session.Real.point_off ((Session.Real.expand d).1.2.to _) _ (stateAt pk d xs) false h)
theorem pay_bind {β : Type} (hide d z) (p : w.Back α) (f : α → w.Back β) (m t G) :
    pay c x ψ pk hide d z (p.bind f) m t G =
      pay c x ψ pk hide d z p m t fun a m t => pay c x ψ pk hide d z (f a) m t G :=
  by rw [pay, Prog.serve_bind, go_bind]; rfl
theorem lower_shape (u) : (∃ v, ∀ T, KeysOpen.lowerAt w.Lb w.kem x.1 (w := w.keys) T u = pure v) ∨
    ∃ y f, ∀ T, KeysOpen.lowerAt w.Lb w.kem x.1 (w := w.keys) T u = f <$> KeysOpen.ask w.kem x.1 T y := by
  rcases u with (_ | _ | _ | _) | (_ | _ | _ | _ | _) | _ | _ <;>
    first | exact .inl ⟨_, fun _ => rfl⟩ | exact .inr ⟨_, _, fun _ => rfl⟩

variable {x pk} {h₁ h₂ : Bool} {d : w.SeedDraws} {g : w.FreshSeeds} {f₁ f₂ : w.FreshTails} {e : (sim x).keys.Draws}
  {s : Sealed w.Lb w.C} {o₁ o₂ : Fin 205 → Zp}
local notation "L₁" => low pk h₁ (redo d g f₁) (e, s, o₁)
local notation "L₂" => low pk h₂ (redo d g f₂) (e, s, o₂)
theorem keys_same {σ : (sim x).State w.Lb} {a b u T₁ T₂} (hn : σ.named = some (a, b, u))
    (he : eff h₁ o₁ T₁ u = eff h₂ o₂ T₂ u) (y) : Frame.host h₁ (e, s, o₁) (.keys T₁ y) σ =
      Frame.host h₂ (e, s, o₂) (.keys T₂ y) σ ∧ (Frame.host h₂ (e, s, o₂) (.keys T₂ y) σ).2.named = σ.named := by
  have k : ∀ h o T, Frame.host h (e, s, o) (.keys T y) σ = Frame.host false (e, s, o₁) (.keys (eff h o T u) y) σ :=
    fun h o T => by simp only [Frame.host, hn]; rfl
  refine ⟨by rw [k h₁, k h₂, he], ?_⟩
  simp only [Frame.host, hn]
  split_ifs <;> simp [hn]
theorem sim_same {β : Type} {a b u T₁ T₂} (he : eff h₁ o₁ T₁ u = eff h₂ o₂ T₂ u)
    (q : Prog (Phase.Real.KCall w.keys.keys) (Phase.Real.KCall.Reply w.Sd w.Cn) β) {t : Below x}
    (hn : t.2.named = some (a, b, u)) {G₁ G₂ : β → Below x → ℝ≥0∞}
    (hG : ∀ y σ, σ.named = t.2.named → G₁ y (t.1, σ) = G₂ y (t.1, σ)) :
    go L₁ G₁ (onSim x (q.via (KeysOpen.lowerAt w.Lb w.kem x.1 T₁))) t =
      go L₂ G₂ (onSim x (q.via (KeysOpen.lowerAt w.Lb w.kem x.1 T₂))) t := by
  induction q generalizing t with
  | ret y => exact hG y t.2 rfl
  | draw p k ih => exact congrArg tsum (funext fun y => congrArg _ (ih y hn hG))
  | ask y k ih =>
    rcases lower_shape x y with ⟨v, hv⟩ | ⟨y', f, hv⟩
    · simp only [Prog.via, hv]
      exact ih v hn hG
    · simp only [Prog.via, hv]
      obtain ⟨e1, e2⟩ := keys_same (e := e) (s := s) hn he y'
      change go L₁ G₁ (onSim x ((k (f (Frame.host h₁ (e, s, o₁) (.keys T₁ y') t.2).1)).via _))
        (t.1, (Frame.host h₁ (e, s, o₁) (.keys T₁ y') t.2).2) = go L₂ G₂ (onSim x ((k (f (Frame.host h₂ (e, s, o₂)
          (.keys T₂ y') t.2).1)).via _)) (t.1, (Frame.host h₂ (e, s, o₂) (.keys T₂ y') t.2).2)
      rw [e1]
      exact ih _ (e2.trans hn) fun y σ h => hG y σ (h.trans e2)
variable (h₁ h₂ o₁ o₂) in
def Rel (m₁ m₂ : w.Mid) (t : Below x) : Prop := m₁.2 = m₂.2 ∧ ((m₁.1 = none ∧ m₂.1 = none) ∨ ∃ r T₁ T₂ a b u,
  m₁.1 = some (r, T₁) ∧ m₂.1 = some (r, T₂) ∧ t.2.named = some (a, b, u) ∧ 0 ∉ parties r ∧
    eff h₁ o₁ T₁ u = eff h₂ o₂ T₂ u)
variable (pk d) in
def Ext (t t' : Below x) : Prop := t'.2.named = t.2.named ∧ ∀ r v, Held pk d r v t.1 → Held pk d r v t'.1
theorem seed_same (xs) (y : w.SeedCall) (hy : isTest y = false) :
    xAnswer (signing pk) false w.kem (redo d g f₁) xs y = xAnswer (signing pk) false w.kem (redo d g f₂) xs y := by
  rw [answer_redo _ _ _ _ false _ _ hy, answer_redo _ _ _ _ false _ _ hy]
theorem step_same (u : w.Inner) (hu : loud u = false) {m₁ m₂ t} (hr : Rel h₁ h₂ o₁ o₂ m₁ m₂ t)
    {G₁ G₂ : u.Reply × w.Mid → Below x → ℝ≥0∞} (hG : ∀ a n₁ n₂ t', Rel h₁ h₂ o₁ o₂ n₁ n₂ t' → Ext pk d t t' →
      n₁.1.isSome = m₁.1.isSome → G₁ (a, n₁) t' = G₂ (a, n₂) t') :
    go L₁ G₁ (middle c x ψ u m₁) t = go L₂ G₂ (middle c x ψ u m₂) t := by
  have same := fun a => hG a m₁ m₂ t hr ⟨rfl, fun _ _ => id⟩ rfl
  cases u with
  | seed y =>
    change G₁ (xAnswer _ false _ (redo d g f₁) t.1 y, m₁) (y :: t.1, t.2) =
      G₂ (xAnswer _ false _ (redo d g f₂) t.1 y, m₂) (y :: t.1, t.2)
    rw [seed_same (f₂ := f₂) _ y hu]
    exact hG _ _ _ _ hr ⟨rfl, fun _ _ h => h.cons y⟩ rfl
  | begin => cases hu
  | «seal» y => exact hG _ m₁ m₂ (t.1, _) hr ⟨rfl, fun _ _ => id⟩ rfl
  | sign => exact same _
  | secret => exact same _
  | keys y =>
    obtain ⟨m₁, l₁⟩ := m₁
    obtain ⟨m₂, l₂⟩ := m₂
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨r, T₁, T₂, a, b, u, rfl, rfl, hn, h0, he⟩⟩ := hr
    · exact same _
    have down : ∀ T₁ T₂ (xs : List w.SeedCall), eff h₁ o₁ T₁ u = eff h₂ o₂ T₂ u →
        (∀ r v, Held pk d r v t.1 → Held pk d r v xs) →
        go L₁ G₁ ((fun a => (a.1, some (r, T₁), a.2)) <$> onSim x (KeysOpen.downAt w.Lb w.kem x.1 c x.2 T₁ y l₁))
          (xs, t.2) = go L₂ G₂ ((fun a => (a.1, some (r, T₂), a.2)) <$>
            onSim x (KeysOpen.downAt w.Lb w.kem x.1 c x.2 T₂ y l₁))
          (xs, t.2) := fun T₁ T₂ xs he hx => by
      unfold KeysOpen.downAt
      split_ifs
      · exact hG _ _ _ _ ⟨rfl, .inr ⟨r, T₁, T₂, a, b, u, rfl, rfl, hn, h0, he⟩⟩ ⟨rfl, hx⟩ rfl
      simp only [onSim, via_map]
      simp only [Prog.map_eq, go_bind]
      exact sim_same he _ (t := (xs, t.2)) hn fun y σ h =>
        hG (some y.1) (some (r, T₁), y.2) (some (r, T₂), y.2) (xs, σ)
          ⟨rfl, .inr ⟨r, T₁, T₂, a, b, u, rfl, rfl, h.trans hn, h0, he⟩⟩ ⟨h, hx⟩ rfl
    by_cases hy : ∃ j, y = .act (.corrupt j)
    · obtain ⟨j, rfl⟩ := hy
      have := seed_same (pk := pk) (d := d) (g := g) (f₁ := f₁) (f₂ := f₂) t.1 (onGame (.tailPoint r j)) rfl
      refine down _ _ (_ :: t.1) ?_ fun _ _ h => h.cons _
      change eff _ _ (Option.getD (Option.map _ (Option.join (xAnswer _ false _ (redo d g f₁) t.1
        (onGame (.tailPoint r j))))) _) _ = eff _ _ (Option.getD (Option.map _ (Option.join
          (xAnswer _ false _ (redo d g f₂) t.1 (onGame (.tailPoint r j))))) _) _
      rw [this]
      by_cases hj : j = 0
      · subst hj
        rw [point_zero pk _ _ h0]
        exact he
      · generalize Option.join _ = o
        rcases o with _ | v
        · exact he
        · exact (eff_update _ _ _ _ hj _).trans (he ▸ (eff_update _ _ _ _ hj _).symm)
    · have : ∀ T, pointAt r x T y = pure T := fun T => by
        unfold pointAt
        split
        exacts [absurd ⟨_, rfl⟩ hy, rfl]
      simp only [middle, this]
      exact down T₁ T₂ t.1 he fun _ _ => id
/-- While no tail is tested and the phase is not begun anew, the two runs go alike. -/
theorem path_same (p : w.Back α) (hp : p.Calls loud 0) {P : α → Prop} (hP : Leaves P p) {m₁ m₂ t}
    (hr : Rel h₁ h₂ o₁ o₂ m₁ m₂ t)
    {G₁ G₂ : α → w.Mid → Below x → ℝ≥0∞} (hG : ∀ a n₁ n₂ t', P a → Rel h₁ h₂ o₁ o₂ n₁ n₂ t' → Ext pk d t t' →
      n₁.1.isSome = m₁.1.isSome → G₁ a n₁ t' = G₂ a n₂ t') :
    pay c x ψ pk h₁ (redo d g f₁) (e, s, o₁) p m₁ t G₁ = pay c x ψ pk h₂ (redo d g f₂) (e, s, o₂) p m₂ t G₂ := by
  induction p generalizing m₁ m₂ t with
  | ret a => exact hG a _ _ _ hP hr ⟨rfl, fun _ _ => id⟩ rfl
  | draw q k ih => exact congrArg tsum (funext fun y => congrArg _ (ih y (hp y) (hP y) hr hG))
  | ask u k ih =>
    have hu : loud u = false := by simpa using hp.1
    simp only [pay, Prog.serve, go_bind]
    exact step_same c ψ u hu hr fun a n₁ n₂ t' r' x' i' => ih a (by simpa using hp.2 a) (hP a) r'
      fun b l₁ l₂ t'' p r x i => hG b l₁ l₂ t'' p r ⟨x.1.trans x'.1, fun _ _ h => x.2 _ _ (x'.2 _ _ h)⟩ (i.trans i')
end Seed.EpochReal.World
