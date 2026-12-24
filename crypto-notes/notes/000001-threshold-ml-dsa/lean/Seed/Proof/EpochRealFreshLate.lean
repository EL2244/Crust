import Seed.Proof.EpochRealFreshPath
import Seed.Proof.EpochTools
/-! # The fresh tail of the named row is a hidden uniform value -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go
open Seed.Epoch (avg_congr avg_const avg_draw avg_prod avg_put)
open Session.Real (XCall xAnswer)
open scoped ENNReal
variable {w : World} {α : Type} (c : Phase.Real.Code w.keys.keys w.Dg) {x : w.Fixed} (ψ : w.Pr → w.Ss)
  {pk : w.Pr → w.VK} {d : w.SeedDraws} {g : w.FreshSeeds} {e : (sim x).keys.Draws} {s : Sealed w.Lb w.C}

instance : Fintype w.FreshTails := @Fintype.ofFinite _ Pi.finite
theorem leaves_any {Q : Type} {A : Q → Type} (p : Prog Q A α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem go_avg {Q St T : Type} {A : Q → Type} [Fintype T] (h : (x : Q) → St → A x × St) (G : T → α → St → ℝ≥0∞)
    (p : Prog Q A α) (t : St) :
    (Epoch.avg T fun y => go h (G y) p t) = go h (fun a t => Epoch.avg T fun y => G y a t) p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => simp only [go, avg_draw, ih]
  | ask x k ih => exact ih _ _
def putTail (r : w.Run) (v : w.V) (ft : w.FreshTails) (o : Fin 205 → Zp) : w.FreshTails :=
  Function.update ft r (Function.update (ft r) v fun i => if h : i.val < 205 then o ⟨i, h⟩ else ft r v i)
theorem get_put {r v} (h : 205 ≤ w.p.t v) (ft : w.FreshTails) (o) : Setup.tail205 w.p (putTail r v ft o r v) = o := by
  funext i
  simp [putTail, Setup.tail205, lt_of_lt_of_le i.2 h]
theorem put_put {r v} (ft : w.FreshTails) (o) : putTail r v (putTail r v ft o) (Setup.tail205 w.p (ft r v)) = ft := by
  simp only [putTail, Function.update_idem, Function.update_self, Function.update_eq_self_iff]
  refine funext fun i => ?_
  split_ifs <;> simp [Setup.tail205]

section Begin
variable {f₁ f₂ : w.FreshTails} {o₁ o₂ : Fin 205 → Zp} {r : w.Run} {u : w.R}
  (ho : Setup.tail205 w.p (f₁ r (w.row u)) = o₂)
local notation "L₁" => low pk false (redo d g f₁) (e, s, o₁)
local notation "L₂" => low pk true (redo d g f₂) (e, s, o₂)
include ho
theorem tails_same (l : List w.R) {xs σ} (hx : Held pk d r (w.row u) xs)
    {G₁ G₂ : List (w.R × (Fin 205 → Zp)) → Below x → ℝ≥0∞} (hG : ∀ l₂ xs, l₂.map (·.1) = l →
      G₁ (l₂.map fun y => if y.1 = u then (u, o₂) else y) (xs, σ) = G₂ l₂ (xs, σ)) :
    go L₁ G₁ (l.mapM fun v => (v, ·) <$> tailAt r x u v) (xs, σ) =
      go L₂ G₂ (l.mapM fun v => (v, ·) <$> tailAt r x u v) (xs, σ) := by
  induction l generalizing xs G₁ G₂ with
  | nil => exact hG [] xs rfl
  | cons v l ih =>
    simp only [List.mapM_cons, Prog.bind_eq, go_bind]
    unfold tailAt
    split_ifs with hv
    · subst hv
      have k : ∀ f, ∃ t, xAnswer (signing pk) false w.kem (redo d g f) xs (onGame (.testTail r (w.row v))) =
          some (some t) ∧ t = f r (w.row v) := fun f =>
        (answer_test pk (redo d g f) false xs r (w.row v)).elim (fun a => a.2.imp fun _ a => ⟨a.1, a.2 rfl⟩)
          fun a => absurd ((held_redo _ _ _ _ _ _ _).2 (hx.cons _)) a.1
      obtain ⟨_, k₁, rfl⟩ := k f₁
      obtain ⟨_, k₂, rfl⟩ := k f₂
      change go L₁ (fun a t => G₁ ((v, (Option.map _ (Option.join (xAnswer _ false _ (redo d g f₁) xs
        (onGame (.testTail r (w.row v)))))).getD 0) :: a) t) _ (_ :: xs, σ) = go L₂ (fun a t => G₂ ((v, (Option.map _
          (Option.join (xAnswer _ false _ (redo d g f₂) xs (onGame (.testTail r (w.row v)))))).getD 0) :: a) t) _
            (_ :: xs, σ)
      rw [k₁, k₂]
      refine ih (hx.cons _) fun l₂ ys h => ?_
      have := hG ((v, Setup.tail205 w.p (f₂ r (w.row v))) :: l₂) ys (congrArg _ h)
      simp only [List.map_cons, if_true] at this
      exact (congrArg (fun o => G₁ ((v, o) :: _) _) ho).trans this
    · change go L₁ (fun a t => G₁ ((v, (Option.map _ (Option.join (xAnswer _ false _ (redo d g f₁) xs
        (onGame (.tail r (w.row v)))))).getD 0) :: a) t) _ (_ :: xs, σ) = go L₂ (fun a t => G₂ ((v, (Option.map _
          (Option.join (xAnswer _ false _ (redo d g f₂) xs (onGame (.tail r (w.row v)))))).getD 0) :: a) t) _
            (_ :: xs, σ)
      rw [seed_same (f₂ := f₂) _ _ rfl]
      refine ih (hx.cons _) fun l₂ ys h => ?_
      have := fun o => hG ((v, o) :: l₂) ys (congrArg (v :: ·) h)
      simp only [List.map_cons, if_neg hv] at this
      exact this _
theorem begin_same (h0 : 0 ∉ parties r) {a L} {t : Below x} (hx : Held pk d r (w.row u) t.1) (hn : t.2.named = none)
    {G₁ G₂ : Unit × w.Mid → Below x → ℝ≥0∞}
    (hG : ∀ n₁ n₂ t', Rel false true o₁ o₂ n₁ n₂ t' → G₁ ((), n₁) t' = G₂ ((), n₂) t') :
    go L₁ G₁ (middle c x ψ (.begin r u a) (none, L)) t = go L₂ G₂ (middle c x ψ (.begin r u a) (none, L)) t := by
  simp only [middle, Prog.bind_eq, go_bind]
  refine tails_same ho _ hx fun l xs hl => hG (some (r, _), L) (some (r, _), L) (xs, Frame.begin t.2 _ a u)
    ⟨rfl, .inr ⟨r, _, _, _, a, u, rfl, rfl, by rw [Frame.begin, if_pos hn], h0, funext₂ fun j q => ?_⟩⟩
  simp only [eff, Bool.false_eq_true, if_false, if_true, Frame.withTail]
  by_cases hj : j = 0
  swap
  · simp only [hj, if_false, false_and]
  have : ((fun y : w.R × (Fin 205 → Zp) => decide (y.1 = q.1)) ∘ fun y => if y.1 = u then (u, o₂) else y) =
      fun y => decide (y.1 = q.1) := funext fun y => by by_cases h : y.1 = u <;> simp [h]
  simp only [hj, if_true, true_and, List.find?_map, this]
  rcases hf : l.find? (fun y => decide (y.1 = q.1)) with _ | y
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 (hl ▸ mem_toList.2 (mem_univ q.1))
    exact absurd (decide_eq_true e) (List.find?_eq_none.1 hf y hy)
  · have e : y.1 = q.1 := by simpa using List.find?_some hf
    rw [hf]
    by_cases h : q.1 = u <;> simp [h, e]
end Begin

variable {o₀ : Fin 205 → Zp}
local notation "P₁" ft:max => pay c x ψ pk false (redo d g ft) (e, s, o₀)
local notation "P₂" y:max => pay c x ψ pk true (redo d g (Prod.fst y)) (e, s, Prod.snd y)
theorem Rel.none {h₁ h₂ o₁ o₂ n₁ n₂} {t : Below x} (h : Rel h₁ h₂ o₁ o₂ n₁ n₂ t) (i : n₁.1.isSome = false) :
    n₁ = (none, n₁.2) ∧ n₂ = (none, n₁.2) := by
  obtain ⟨a, ⟨b, c⟩ | ⟨_, _, _, _, _, _, b, -⟩⟩ := h
  · exact ⟨Prod.ext b rfl, Prod.ext c a.symm⟩
  · simp [b] at i
theorem quiet (p : w.Back α) (hp : p.Calls loud 0) {P : α → Prop} (hP : Leaves P p) {L} {t : Below x}
    (hn : t.2.named = none) {G₁ : w.FreshTails → α → w.Mid → Below x → ℝ≥0∞}
    {G₂ : w.FreshTails × (Fin 205 → Zp) → α → w.Mid → Below x → ℝ≥0∞} (hG : ∀ a L t, P a → t.2.named = none →
      (Epoch.avg _ fun ft => G₁ ft a (none, L) t) = Epoch.avg _ fun y => G₂ y a (none, L) t) :
    (Epoch.avg _ fun ft => (P₁ ft) p (none, L) t (G₁ ft)) = Epoch.avg _ fun y => (P₂ y) p (none, L) t (G₂ y) := by
  have k : ∀ h f o G, pay c x ψ pk h (redo d g f) (e, s, o) p (none, L) t G = (P₁ 0) p (none, L) t G :=
    fun h f o G => path_same c ψ p hp hP ⟨rfl, .inl ⟨rfl, rfl⟩⟩ fun a n₁ n₂ t' _ r _ i => by
      rw [(r.none i).2, ← (r.none i).1]
  simp only [k]
  simp only [pay, go_avg]
  exact path_same c ψ p hp hP (G₁ := fun a m t => Epoch.avg _ fun ft => G₁ ft a m t)
    (G₂ := fun a m t => Epoch.avg _ fun y => G₂ y a m t) ⟨rfl, .inl ⟨rfl, rfl⟩⟩ fun a n₁ n₂ t' pa r x i => by
      rw [(r.none i).2, (r.none i).1]
      exact hG a _ t' pa (x.1.trans hn)
theorem late (h0 : 0 ∉ w.keys.keys.base.committee) (ht : ∀ u, 205 ≤ w.p.t (w.row u))
    (G : α × Option w.Run × Bool → ℝ≥0∞) (𝒜 : Prog w.Call Call.Reply α) (n : Bool) (L) {t : Below x}
    (hn : t.2.named = none) : (Epoch.avg _ fun ft => (P₁ ft) (𝒜.serve front (none, n)) (none, L) t fun a _ _ => G a) =
      Epoch.avg _ fun y : w.FreshTails × (Fin 205 → Zp) =>
        (P₂ y) (𝒜.serve front (none, n)) (none, L) t fun a _ _ => G a := by
  induction 𝒜 generalizing n L t with
  | ret a => exact (avg_const _).trans (avg_const _).symm
  | draw q k ih =>
    simp only [pay, Prog.serve, go, avg_draw] at ih ⊢
    exact congrArg tsum (funext fun b => congrArg _ (ih b n L hn))
  | ask y k ih =>
    simp only [Prog.serve, pay_bind]
    by_cases hy : ∀ r u, y ≠ .start r u
    · refine quiet c ψ _ (front_quiet y _ (.inr hy)) (front_leaves y _ (.inr hy)) hn fun a L t pa hn => ?_
      obtain ⟨a, _, n⟩ := a
      obtain rfl := pa
      exact ih a n L hn
    simp only [not_forall, not_not] at hy
    obtain ⟨r, u, rfl⟩ := hy
    rw [front]
    split_ifs with c₁
    · exact ih _ n L hn
    simp only [Prog.bind_eq, pay_bind]
    refine quiet c ψ _ (standing_zero mark_loud r) (leaves_any _) hn fun a L t _ hn => ?_
    split_ifs with c₂
    · exact ih _ n L hn
    simp only [pay_bind]
    have kk : ∀ h f o K, pay c x ψ pk h (redo d g f) (e, s, o) (ask (.seed (onGame (.testTail r (w.row u)))))
        (none, L) t K = K (xAnswer (signing pk) false w.kem (redo d g f) t.1 (onGame (.testTail r (w.row u)))) (none, L)
          (onGame (.testTail r (w.row u)) :: t.1, t.2) := fun _ _ _ _ => rfl
    simp only [kk]
    by_cases hh : Held pk d r (w.row u) (onGame (.testTail r (w.row u)) :: t.1)
    swap
    · have : ∀ f, xAnswer (signing pk) false w.kem (redo d g f) t.1 (onGame (.testTail r (w.row u))) = some none :=
        fun f => (answer_test pk (redo d g f) false t.1 r (w.row u)).elim
          (fun a => absurd ((held_redo _ _ _ _ _ _ _).1 a.1) hh) (·.2)
      simp only [this, Option.join_some, if_true]
      exact ih _ n L hn
    have : ∀ f, ¬ Option.join (xAnswer (signing pk) false w.kem (redo d g f) t.1 (onGame (.testTail r (w.row u)))) =
        none := fun f => (answer_test pk (redo d g f) false t.1 r (w.row u)).elim
          (fun ⟨_, _, a, _⟩ => by rw [a]; nofun) fun a => absurd ((held_redo _ _ _ _ _ _ _).2 hh) a.1
    simp only [this, if_false, pay_bind]
    rw [← avg_put (fun ft : w.FreshTails => Setup.tail205 w.p (ft r (w.row u))) (putTail r (w.row u))
      (get_put (ht u)) put_put, avg_prod]
    refine avg_congr fun ft => avg_congr fun o => ?_
    refine path_same c ψ _ (forM_zero fun _ _ => (Prog.Calls.call_zero rfl 0).map) (leaves_any _)
      ⟨rfl, .inl ⟨rfl, rfl⟩⟩ fun _ n₁ n₂ t' _ r' x' i => ?_
    rw [(r'.none i).2, (r'.none i).1]
    simp only [pay, ask, serve_call]
    refine begin_same c ψ (get_put (ht u) ft o) ((not_not.1 fun a => c₁ (.inr (.inl a))) ▸ h0) (x'.2 _ _ hh)
      (x'.1.trans hn) fun n₁ n₂ t' r' => ?_
    refine path_same c ψ (pk := pk) (d := d) (g := g) (f₁ := putTail r (w.row u) ft o) (f₂ := ft) (e := e) (s := s)
      (G₁ := fun _ m t => (P₁ (putTail r (w.row u) ft o)) ((k true).serve front (some r, n)) m t fun a _ _ => G a)
      (G₂ := fun _ m t => (P₂ (ft, o)) ((k true).serve front (some r, n)) m t fun a _ _ => G a) _
      (follow_zero mark_loud r) (leaves_any _) r' fun _ n₁ n₂ t' _ r' _ _ => ?_
    exact path_same c ψ _ (rest_quiet (k true) (some r, n) nofun) (leaves_any _) r' fun _ _ _ _ _ _ _ _ => rfl
end Seed.EpochReal.World
