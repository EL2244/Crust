import Ml87.Glaze.Centred.Proof.Plants.Tidy
-- A copy of `Glaze.Centred.Proof.Plants.CommitsTools` at the constants of ML-DSA-87.
/-! # Uniform commitments: programs that touch no point under coin or commit -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Commit
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β α' β' ι σ τ τ' : Type}

/-! ## Programs whose calls are of one kind -/
section Only
variable {Q Q' : Type} {V : Q → Type} {V' : Q' → Type} {P : Q → Prop}
def Only {α : Type} (P : Q → Prop) : Prog Q V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
theorem Only.pure (a : α) : Only P (pure a : Prog Q V α) := trivial
theorem Only.bind {p : Prog Q V α} {f : α → Prog Q V β} (h : Only P p) (hf : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {p : Prog Q V α} (f : α → β) (h : Only P p) : Only P (f <$> p) := h.bind fun _ => trivial
theorem Only.call {x : Q} (h : P x) : Only P (call x : Prog Q V _) := ⟨h, fun _ => trivial⟩
theorem Only.sample (l : PMF α) : Only P (sample l : Prog Q V α) := fun _ => trivial
theorem Only.ite {c : Prop} [Decidable c] {p p' : Prog Q V α} (h : Only P p) (h' : Only P p') : Only P (if c then p else p') := by split <;> assumption
theorem Only.elim {o : Option β} {p : Prog Q V α} {f : β → Prog Q V α} (h : Only P p) (h' : ∀ b, Only P (f b)) : Only P (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem Only.each {n : ℕ} {f : Fin n → Prog Q V α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Only.across [Fintype ι] {f : ι → Prog Q V α} (h : ∀ i, Only P (f i)) : Only P (across f) := (Only.each fun _ => h _).map _
theorem Only.members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q V α} (h : ∀ i, Only P (f i)) : Only P (forMembers S d f) :=
  Only.each fun i => (h i).ite trivial
theorem Only.via {g : (x : Q') → Prog Q V (V' x)} (h : ∀ x, Only P (g x)) (p : Prog Q' V' α) : Only P (p.via g) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact (h x).bind ih
theorem Only.closed (p : Prog Empty Nil α) : Only P (closed p : Prog Q V α) := Only.via (fun x => x.elim) p
end Only

/-! ## The safe -/
abbrev Table (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
def Loud : Low π Γ R₀ → Prop | .pub (.coin ..) | .pub (.commit ..) => True | _ => False
/-- The tables agree off coin and commit, where they hold `W` and `W'`. -/
def Level (W W' T T' : Table π Γ R₀) : Prop := ∀ y, (Loud y → T y = W y ∧ T' y = W' y) ∧ (¬ Loud y → T y = T' y)
theorem Level.run {W W' : Table π Γ R₀} {p : OnLow π Γ R₀ α} (hp : Only (¬ Loud ·) p) {T T'} (h : Level W W' T T') {F F' : α × Table π Γ R₀ → ℝ≥0∞}
    (le : ∀ a T T', Level W W' T T' → F (a, T) ≤ F' (a, T')) : mean (lawWith (ro Low.law) p T) F ≤ mean (lawWith (ro Low.law) p T') F' := by
  induction p generalizing T T' with
  | ret a => simpa [lawWith] using le a T T' h
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b (hp b) h
  | ask y k ih =>
    simp only [lawWith, mean_bind]
    have e := (h y).2 hp.1
    rcases c : T y with _ | v
    · rw [ro_none _ c, ro_none _ (e ▸ c), mean_map, mean_map]
      refine mean_mono _ fun v _ => ih v (hp.2 v) fun y' => ?_
      by_cases d : y' = y
      · subst d; exact ⟨fun l => (hp.1 l).elim, fun _ => by simp⟩
      · simpa only [update_of_ne d] using h y'
    · rw [ro_some _ c, ro_some _ (e ▸ c), mean_pure, mean_pure]; exact ih v (hp.2 v) h
def Calm : Chan π Γ → Prop | .pub y => ¬ Loud (R₀ := 0) (.pub y) | .peek | .put .. => False | _ => True
theorem loud_pub (y : Ora₅ π Γ.ρ) : Loud (R₀ := R₀) (.pub y) ↔ Loud (R₀ := 0) (.pub y) := by cases y <;> rfl
variable {C : Finset (Party Γ.ρ)} {k : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}
theorem only_root (s sid G) : Only (¬ Loud ·) (rootAt (R₀ := R₀) (π := π) (Γ := Γ) k s sid G) := .ite (.ite (.call id) trivial) (.call id)
theorem only_pad (i j cm e) : Only (¬ Loud ·) (padAt C k z u i j cm e) := .elim (.call id) fun _ => .ite (.call id) (.call id)
theorem only_tag (i j cm e b) : Only (¬ Loud ·) (tagAt C k z u i j cm e b) := .elim (.call id) fun _ => .ite (.call id) (.call id)
theorem only_same (sid i j e x) : Only (¬ Loud ·) (sameAt C k z u sid i j e x) := .elim (.call id) fun _ => .ite (.call id) (.call id)
theorem only_code {y : Chan π Γ} (h : Calm y) (b) : Only (¬ Loud ·) (code C k z u y b) := by
  cases y with
  | pub y => exact .map _ (.call (mt (loud_pub y).1 h))
  | peek | put => trivial
  | deal i cm count keys =>
    refine (Only.sample _).bind fun _ => (Only.members fun j => ?_).bind fun _ => trivial
    dsimp only
    split <;> [skip; refine (Only.closed _).bind fun _ => ?_] <;> split <;>
      first
      | exact (Only.sample _).bind fun _ => (Only.sample _).bind fun _ => trivial
      | exact (only_pad ..).bind fun _ => (only_tag ..).bind fun _ => trivial
  | take i cm cms parcels =>
    exact (Only.members fun j => .ite (.pure _) ((only_tag ..).bind fun _ => .ite ((only_pad ..).map _) (.pure _))).bind fun _ => .pure _
  | greet i cm sid =>
    exact (Only.each fun _ => only_root ..).bind fun _ => (Only.members fun j => .elim (.pure _) fun _ => .ite (.sample _) (only_same ..)).bind fun _ => .pure _
  | meet i cm same =>
    refine (Only.members fun j => .ite (.elim (.pure _) fun _ => ?_) (.elim (.pure _) fun _ => (only_root ..).bind fun _ => (only_same ..).bind fun _ => .pure _)).bind fun _ => .pure _
    dsimp only
    split
    · exact (only_root ..).bind fun _ => (only_root ..).bind fun _ => .pure _
    · trivial
  | root => exact .map _ (.call id)
  | use i cm y => exact .map _ (.ite (.call id) ((only_root ..).bind fun _ => by cases y <;> exact .call id))

/-! ## Two programs side by side -/
variable {E : Type} {RE : E → Type} {H : (x : E) → σ → PMF (RE x × σ)}
def Alike (W W' : Table π Γ R₀) (s s' : Safe π Γ R₀ × σ) : Prop := s.1.1 = s'.1.1 ∧ s.2 = s'.2 ∧ Level W W' s.1.2 s'.1.2
def Still : Sub π Γ E → Prop | .safe y => Calm y | _ => True
variable (C k z u H) in
/-- The results are in the relation `L`, and the points under coin and commit stay. -/
def Tracks (L : α → β → Prop) (p : Prog (Sub π Γ E) (Sub.Ans RE) α) (p' : Prog (Sub π Γ E) (Sub.Ans RE) β) : Prop :=
  ∀ W W' s s' V F F', Alike W W' s s' → (∀ a a' t t', L a a' → Alike W W' t t' → F (a, t) ≤ F' (a', t')) →
    val (world C k z u H) V p F s ≤ val (world C k z u H) V p' F' s'
variable {L : α → β → Prop} {L' : α' → β' → Prop} {p : Prog (Sub π Γ E) (Sub.Ans RE) α} {p' : Prog (Sub π Γ E) (Sub.Ans RE) β}
theorem Tracks.pure {a b} (h : L a b) : Tracks C k z u H L (pure a) (pure b) := fun _ _ _ _ _ _ _ al le => by
  rw [val_pure, val_pure]; exact le _ _ _ _ h al
theorem Tracks.bind (h : Tracks C k z u H L p p') {f f'} (h' : ∀ a b, L a b → Tracks C k z u H L' (f a) (f' b)) : Tracks C k z u H L' (p >>= f) (p' >>= f') :=
  fun W W' s s' V F F' al le => by
    rw [val_seq, val_seq]; exact h W W' s s' V _ _ al fun a b t t' l al' => h' a b l W W' t t' V F F' al' le
theorem Tracks.map (h : Tracks C k z u H L p p') {f : α → α'} {f' : β → β'} (h' : ∀ a b, L a b → L' (f a) (f' b)) : Tracks C k z u H L' (f <$> p) (f' <$> p') :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun b => Pure.pure (f' b)) fun a b l => .pure (h' a b l)
theorem Tracks.same (h : Only Still p) : Tracks C k z u H Eq p p := by
  induction p with
  | ret a => exact .pure rfl
  | draw l f ih => exact fun W W' s s' V F F' al le => by rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b (h b) W W' s s' V F F' al le
  | ask x f ih =>
    intro W W' ⟨⟨b, T⟩, s⟩ ⟨⟨b', T'⟩, s'⟩ V F F' ⟨e, e', al⟩ le
    cases e; cases e'
    rw [val_ask, val_ask]
    cases x with
    | stop v => simp [world]
    | ext x => simp only [world, mean_map]; exact mean_mono _ fun r _ => ih r.1 (h.2 _) W W' _ _ V F F' ⟨rfl, rfl, al⟩ le
    | safe y =>
      simp only [world]; split
      · have st (T) : step C k z u y (b, T) = (lawWith (ro Low.law) (code C k z u y b) T).map fun r => (r.1.1, r.1.2, r.2) := by
          cases y <;> first | rfl | exact h.1.elim
        simp only [st, mean_map]
        exact al.run (only_code h.1 b) fun a T T' al' => ih a.1 (h.2 _) W W' _ _ V F F' ⟨rfl, rfl, al'⟩ le
      · simp
theorem Tracks.both {q : Prog (Sub π Γ E) (Sub.Ans RE) τ} (h : Only Still q) {f : τ → α} {f' : τ → β} (l : ∀ a, L (f a) (f' a)) :
    Tracks C k z u H L (f <$> q) (f' <$> q) := (Tracks.same h).map fun a _ e => e ▸ l a
theorem Tracks.seq {q : Prog (Sub π Γ E) (Sub.Ans RE) τ} (h : Only Still q) {f f'} (l : ∀ a, Tracks C k z u H L (f a) (f' a)) :
    Tracks C k z u H L (q >>= f) (q >>= f') := (Tracks.same h).bind fun a _ e => e ▸ l a
theorem Tracks.serve {Q : Type} {V : Q → Type} {g : (x : Q) → τ → Prog (Sub π Γ E) (Sub.Ans RE) (V x × τ)} {g' : (x : Q) → τ' → Prog (Sub π Γ E) (Sub.Ans RE) (V x × τ')}
    {I : τ → τ' → Prop} (h : ∀ x m m', I m m' → Tracks C k z u H (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (g x m) (g' x m')) (q : Prog Q V α) {m m'} (i : I m m') :
    Tracks C k z u H (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (q.serve g m) (q.serve g' m') := by
  induction q generalizing m m' with
  | ret a => exact .pure ⟨rfl, i⟩
  | draw l f ih => exact Tracks.seq (q := sample l) (.sample l) fun b => ih b i
  | ask x f ih => exact (h x m m' i).bind fun r r' e => e.1 ▸ ih r.1 e.2

/-! ## One coordinate of a uniform value -/
section Lens
variable {Ω B : Type} [Fintype Ω] [Nonempty Ω] [Fintype B] [Nonempty B] {get : Ω → B} {set : Ω → B → Ω}
theorem redraw (h₁ : ∀ ω b, get (set ω b) = b) (h₂ : ∀ ω b, set (set ω b) (get ω) = ω) (G : Ω → ℝ≥0∞) :
    mean (Common.unif Ω) G = mean (Common.unif B) fun b => mean (Common.unif Ω) fun ω => G (set ω b) := by
  have inv : Involutive fun p : Ω × B => (set p.1 p.2, get p.1) := fun p => Prod.ext (h₂ ..) (h₁ ..)
  have := mean_unif_equiv inv.toPerm fun p => G p.1
  rw [mean_unif_prod, mean_unif_prod] at this
  rw [mean_comm]
  exact (congrArg _ (funext fun a => (mean_const _ (G a)).symm)).trans this.symm
theorem guess (h₁ : ∀ ω b, get (set ω b) = b) (h₂ : ∀ ω b, set (set ω b) (get ω) = ω) (v : B) :
    mean (Common.unif Ω) (fun ω => ind (get ω = v)) = (Fintype.card B : ℝ≥0∞)⁻¹ := by
  rw [redraw h₁ h₂]; simp only [h₁, mean_const, mean_ind_eq, unif_apply]
end Lens

end Glaze.Game.Generated.Plants.Commit
