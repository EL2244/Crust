import Ml87.Glaze.Moulin.Proof.Engine.BaseSame
-- A copy of `Moulin.Proof.Engine.FormCalc`, cut to what is used here, with no constant changed.
open Common Common.Coin Shared.Circuit Moulin.Base
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β γ σ ι : Type} {c c' e e' : ℝ≥0∞}

def Keeps (h : Network G σ) : Prop := ∀ c s, ∀ r ∈ (h { echo := some .three, coin := some c } s).support, r.1.coin = c
def Under (c e : ℝ≥0∞) (p p' : Steps G α) : Prop := ∀ (σ : Type) (h : Network G σ), Keeps h → ∀ (s : σ) (g : α → σ → ℝ≥0∞),
  (∀ a s, g a s ≤ 1) → worth true h p s g ≤ c * worth true h p' s g + e
def Below (p p' : Steps G α) : Prop := ∀ (σ : Type) (h : Network G σ), Keeps h → ∀ (s : σ) (g : α → σ → ℝ≥0∞),
  worth true h p s g ≤ worth true h p' s g
def Alike (p p' : Steps G α) : Prop := ∀ (σ : Type) (h : Network G σ), Keeps h → ∀ (s : σ) (g : α → σ → ℝ≥0∞),
  worth true h p s g = worth true h p' s g
def Ends {Q : Type} {R : Q → Type} (post : α → Prop) : Coin.Prog Q R (Option α) → Prop
  | .ret a => ∀ x ∈ a, post x
  | .coin _ k => ∀ i, Ends post (k i)
  | .ask _ k => ∀ r, Ends post (k r)

theorem bind_both {x x' : Steps G α} {f g : α → Steps G β} (h : x = x') (hf : ∀ a, f a = g a) : x >>= f = x' >>= g := by
  subst h; exact bind_congr hf
theorem guard_eq {p p' : Prop} {i : Decidable p} {i' : Decidable p'} (h : p ↔ p') :
    (@guard _ _ p i : Steps G Unit) = @guard _ _ p' i' := by
  have := propext h; subst this; congr
theorem ends_iff {Q : Type} {R : Q → Type} {post : α → Prop} {p : Coin.Prog Q R (Option α)} :
    Ends post p ↔ ∀ a, Leaf p (some a) → post a := by
  induction p with
  | ret o => exact ⟨fun h a ha => h a (leaf_pure.1 ha).symm, fun h a ha => h a (leaf_pure.2 (Option.mem_def.1 ha).symm)⟩
  | coin n k ih =>
    exact ⟨fun h a ha => let ⟨i, hi⟩ := Base.leaf_coin.1 ha; (ih i).1 (h i) a hi,
      fun h i => (ih i).2 fun a ha => h a (.coin i ha)⟩
  | ask x k ih =>
    exact ⟨fun h a ha => let ⟨i, hi⟩ := Base.leaf_ask.1 ha; (ih i).1 (h i) a hi,
      fun h i => (ih i).2 fun a ha => h a (.ask i ha)⟩
theorem leaf_congr {Q : Type} {R : Q → Type} {p : Coin.Prog Q R α} {f g : α → Coin.Prog Q R β} (h : ∀ a, Leaf p a → f a = g a) :
    p >>= f = p >>= g := by
  induction p with
  | ret a => exact h a (.ret a)
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i fun a ha => h a (.coin i ha))
  | ask x k ih => exact congrArg (Coin.Prog.ask x) (funext fun i => ih i fun a ha => h a (.ask i ha))
theorem bind_congr_of {post : α → Prop} {p : Steps G α} (hp : Ends post p.run) {f g : α → Steps G β}
    (h : ∀ a, post a → f a = g a) : p >>= f = p >>= g :=
  leaf_congr (p := p.run) fun
    | none, _ => rfl
    | some a, ha => h a (ends_iff.1 hp a ha)

section
variable (h : Network G σ) (s : σ) {p : Steps G α}
theorem worth_mono_of {post : α → Prop} (hp : Ends post p.run) {g g' : α → σ → ℝ≥0∞}
    (hg : ∀ a, post a → ∀ s, g a s ≤ g' a s) : worth true h p s g ≤ worth true h p s g' :=
  mean_mono _ fun
    | ⟨none, _⟩, _ => le_rfl
    | ⟨some a, s'⟩, hr => hg a (ends_iff.1 hp a (leaf_of_flows h s hr)) s'
theorem worth_affine (p : Steps G α) (g : α → σ → ℝ≥0∞) (c e : ℝ≥0∞) :
    worth true h p s (fun a s => c * g a s + e) ≤ c * worth true h p s g + e := by
  unfold worth
  rw [← mean_mul, ← mean_const (flows true h p.run s) e, ← mean_add]
  refine mean_mono _ fun r _ => ?_
  obtain ⟨_ | a, s'⟩ := r
  · exact zero_le
  · simp only [Option.elim_some, mean_const, le_refl]
theorem worth_add (p : Steps G α) (g g' : α → σ → ℝ≥0∞) :
    worth true h p s (fun a s => g a s + g' a s) = worth true h p s g + worth true h p s g' := by
  unfold worth
  rw [← mean_add]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨_ | a, s'⟩ := r
  · exact (add_zero _).symm
  · rfl
theorem worth_zero (p : Steps G α) : worth true h p s (fun _ _ => 0) = 0 :=
  (mean_eq_zero_iff _ _).2 fun
    | ⟨none, _⟩, _ => rfl
    | ⟨some _, _⟩, _ => rfl
theorem worth_mean (p : Steps G α) (μ : PMF β) (g : β → α → σ → ℝ≥0∞) :
    worth true h p s (fun a s => mean μ fun z => g z a s) = mean μ fun z => worth true h p s (g z) := by
  unfold worth
  rw [← mean_comm]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨_ | a, s'⟩ := r
  · exact (mean_const μ 0).symm
  · rfl
theorem worth_quiet (hp : Quiet p.run) (g : α → σ → ℝ≥0∞) :
    worth true h p s g = mean (lawD true p.run) fun o => o.elim 0 (g · s) := by
  unfold worth; rw [flows_quiet h hp, mean_map]
end

section
variable {p p' p'' : Steps G α}
theorem Alike.refl (p : Steps G α) : Alike p p := fun _ _ _ _ _ => rfl
theorem Alike.of_eq (h : p = p') : Alike p p' := h ▸ .refl p
theorem Alike.symm (h : Alike p p') : Alike p' p := fun σ k hk s g => (h σ k hk s g).symm
theorem Alike.trans (h : Alike p p') (h' : Alike p' p'') : Alike p p'' :=
  fun σ k hk s g => (h σ k hk s g).trans (h' σ k hk s g)
theorem Alike.of_same (h : Same true p.run p'.run) : Alike p p' := fun _ k _ s g => h.worth k s g
theorem Alike.below (h : Alike p p') : Below p p' := fun σ k hk s g => (h σ k hk s g).le
theorem Below.refl (p : Steps G α) : Below p p := fun _ _ _ _ _ => le_rfl
theorem Below.trans (h : Below p p') (h' : Below p' p'') : Below p p'' :=
  fun σ k hk s g => (h σ k hk s g).trans (h' σ k hk s g)
theorem Below.under (h : Below p p') : Under 1 0 p p' := fun σ k hk s g _ => by
  rw [one_mul, add_zero]; exact h σ k hk s g
theorem Under.of_dom (h : Dom c e p p') : Under c e p p' := fun σ k _ s g hg => h σ k s g hg
theorem Under.mono (h : Under c e p p') (hc : c ≤ c') (he : e ≤ e') : Under c' e' p p' :=
  fun σ k hk s g hg => (h σ k hk s g hg).trans (by gcongr)
theorem Under.trans (h : Under c e p p') (h' : Under c' e' p' p'') : Under (c * c') (c * e' + e) p p'' :=
  fun σ k hk s g hg => (h σ k hk s g hg).trans (by
    rw [← add_assoc, mul_assoc, ← mul_add]; gcongr; exact h' σ k hk s g hg)
theorem Under.left (h : Below p p') (h' : Under c e p' p'') : Under c e p p'' :=
  fun σ k hk s g hg => (h σ k hk s g).trans (h' σ k hk s g hg)
theorem Under.right (h : Under c e p p') (h' : Below p' p'') : Under c e p p'' :=
  fun σ k hk s g hg => (h σ k hk s g hg).trans (by gcongr; exact h' σ k hk s g)
theorem Alike.bind {f f' : α → Steps G β} (h : Alike p p') (hf : ∀ a, Alike (f a) (f' a)) : Alike (p >>= f) (p' >>= f') :=
  fun σ k hk s g => by
    rw [worth_bind, worth_bind, h σ k hk s]
    exact congrArg _ (funext fun a => funext fun s' => hf a σ k hk s' g)
theorem Alike.bind_of {post : α → Prop} (hp : Ends post p.run) {f f' : α → Steps G β} (hf : ∀ a, post a → Alike (f a) (f' a)) :
    Alike (p >>= f) (p >>= f') := fun σ k hk s g => by
  rw [worth_bind, worth_bind]
  exact le_antisymm (worth_mono_of k s hp fun a ha s' => (hf a ha σ k hk s' g).le)
    (worth_mono_of k s hp fun a ha s' => (hf a ha σ k hk s' g).ge)
theorem Below.bind {f f' : α → Steps G β} (h : Below p p') (hf : ∀ a, Below (f a) (f' a)) : Below (p >>= f) (p' >>= f') :=
  fun σ k hk s g => by
    rw [worth_bind, worth_bind]
    exact (worth_mono k s _ p fun a s' => hf a σ k hk s' g).trans (h σ k hk s _)
theorem Below.bind_of {post : α → Prop} (hp : Ends post p.run) {f f' : α → Steps G β} (hf : ∀ a, post a → Below (f a) (f' a)) :
    Below (p >>= f) (p >>= f') := fun σ k hk s g => by
  rw [worth_bind, worth_bind]
  exact worth_mono_of k s hp fun a ha s' => hf a ha σ k hk s' g
theorem Under.bind_of {post : α → Prop} (hp : Ends post p.run) {f f' : α → Steps G β}
    (hf : ∀ a, post a → Under c e (f a) (f' a)) : Under c e (p >>= f) (p >>= f') :=
  fun σ k hk s g hg => by
    rw [worth_bind, worth_bind]
    exact (worth_mono_of k s hp fun a ha s' => hf a ha σ k hk s' g hg).trans (worth_affine k s p _ c e)
theorem Under.bind_mean {f f' : α → Steps G β} (d : α → ℝ≥0∞) (hf : ∀ a, Under 1 (d a) (f a) (f' a))
    (hd : ∀ (σ : Type) (h : Network G σ) (s : σ), worth true h p s (fun a _ => d a) ≤ e) : Under 1 e (p >>= f) (p >>= f') :=
  fun σ k hk s g hg => by
    rw [worth_bind, worth_bind, one_mul]
    refine (worth_mono k s _ p fun a s' => (hf a σ k hk s' g hg).trans (by rw [one_mul])).trans ?_
    rw [worth_add k s p (fun a s' => worth true k (f' a) s' g) fun a _ => d a]
    gcongr; exact hd σ k s
theorem Under.one (p p' : Steps G α) : Under 1 1 p p' := fun _ k _ s g hg => (worth_le_one k s g p hg).trans le_add_self
end

theorem Alike.swap {q : Steps G α} (hq : Quiet q.run) (p : Steps G β) (k : α → β → Steps G γ) :
    Alike (q >>= fun x => p >>= fun y => k x y) (p >>= fun y => q >>= fun x => k x y) := fun σ h _ s g => by
  simp only [worth_bind, worth_quiet h _ hq]
  rw [worth_mean h s p _ fun o y s' => Option.elim o 0 fun x => worth true h (k x y) s' g]
  refine congrArg _ (funext fun o => ?_)
  cases o
  · exact (worth_zero h s p).symm
  · rfl
theorem Alike.pull {q : Steps G α} (hq : Quiet q.run) (p : Steps G β) {f : β → Steps G γ} {k : α → β → Steps G γ}
    (h : ∀ y, Alike (f y) (q >>= fun x => k x y)) : Alike (p >>= f) (q >>= fun x => p >>= fun y => k x y) :=
  ((Alike.refl p).bind h).trans (Alike.swap hq p k).symm
theorem Alike.law {q : PartyProg G α} {q' : PartyProg G β} (hq : Quiet q) (hq' : Quiet q') (φ : α → β)
    (h : (lawD true q).map φ = lawD true q') (k : β → Steps G γ) :
    Alike (OptionT.lift q >>= fun x => k (φ x)) (OptionT.lift q' >>= k) := .of_same (.run_change hq hq' φ h k)
theorem Alike.drop {q : PartyProg G α} (hq : Quiet q) (p : Steps G β) : Alike (OptionT.lift q >>= fun _ => p) p :=
  .of_same (.run_drop hq p)
theorem Alike.opening (c : Coins G) (f : Coins G → Steps G α) :
    Alike (Engine.opening .three c >>= f) (Engine.opening .three c >>= fun _ => f c) := fun σ h hk s g => by
  unfold Engine.opening
  rw [worth_lift_bind, worth_lift_bind, flows_map, flows_fly, mean_map, mean_map]
  exact mean_congr _ fun r hr => by rw [hk c s r hr]
theorem Below.guard (P : Prop) {_ : Decidable P} (p : Steps G α) : Below (_root_.guard P >>= fun _ => p) p := fun σ h _ s g => by
  rw [worth_guard_bind]; split
  exacts [le_rfl, zero_le]
theorem Below.tested {q : PartyProg G α} {q' : PartyProg G β} (hq : Quiet q) (hq' : Quiet q') (φ : α → β) (P : α → Prop) (P' : β → Prop)
    {_ : DecidablePred P} {_ : DecidablePred P'} (h : ∀ W : β → ℝ≥0∞, mean (lawD true q) (fun x => if P x then W (φ x) else 0) ≤
      mean (lawD true q') fun y => if P' y then W y else 0) (k : β → Steps G γ) :
    Below (OptionT.lift q >>= fun x => _root_.guard (P x) >>= fun _ => k (φ x))
      (OptionT.lift q' >>= fun y => _root_.guard (P' y) >>= fun _ => k y) := fun σ u _ s g => by
  rw [worth_quiet_bind u s g hq, worth_quiet_bind u s g hq']
  simp only [worth_guard_bind]
  exact h fun y => worth true u (k y) s g
theorem Below.tested' {q : PartyProg G α} {q' : PartyProg G β} (hq : Quiet q) (hq' : Quiet q') (φ : α → β) (P : α → Prop) (P' : β → Prop)
    {_ : DecidablePred P} {_ : DecidablePred P'} (h : ∀ W : β → ℝ≥0∞, (mean (lawD true q') fun y => if P' y then W y else 0) ≤
      mean (lawD true q) fun x => if P x then W (φ x) else 0) (k : β → Steps G γ) :
    Below (OptionT.lift q' >>= fun y => _root_.guard (P' y) >>= fun _ => k y)
      (OptionT.lift q >>= fun x => _root_.guard (P x) >>= fun _ => k (φ x)) := fun σ u _ s g => by
  rw [worth_quiet_bind u s g hq, worth_quiet_bind u s g hq']
  simp only [worth_guard_bind]
  exact h fun y => worth true u (k y) s g
theorem worth_lift {q : PartyProg G α} (hq : Quiet q) (h : Network G σ) (s : σ) (g : α → σ → ℝ≥0∞) :
    worth true h (OptionT.lift q) s g = mean (lawD true q) (g · s) := by
  rw [Engine.worth_lift, flows_quiet h hq, mean_map]
end Moulin.Engine.Hiding
