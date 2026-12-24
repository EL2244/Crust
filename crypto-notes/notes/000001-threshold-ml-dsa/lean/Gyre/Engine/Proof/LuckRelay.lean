import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Statement.Rules
import Common.Tools.OracleTable
/-! # A host with a hash and pads, as a player of the game Search -/
noncomputable section
namespace Gyre.Engine.Luck
open Common Classical Function
open scoped ENNReal
variable {X Z K F Q α β γ σ : Type} {R : Q → Type}

abbrev Rep (X Z K F : Type) : X ⊕ Z → Type := Two (fun _ : X => K) fun _ : Z => F
abbrev Code (X Z K F : Type) := Prog (Empty ⊕ (X ⊕ Z)) (Two (fun _ : Empty => Unit) (Rep X Z K F))
abbrev Log (X K : Type) := List ((_ : X) × K)
abbrev SRep (X Z K F : Type) := Search.Call.Reply (Z := Z) (X := X) (fun _ => F) (fun _ => K)
abbrev BRep (X Z K F : Type) := Search.Both (Z := Z) (X := X) (fun _ => F) (fun _ => K)

/-- On every path from the log l, the result and the log of calls of the hash meet P. With b nothing is logged. -/
def Paths (b : Bool) : Code X Z K F β → Log X K → (β → Log X K → Prop) → Prop
  | .ret a, l, P => P a l
  | .draw _ k, l, P => ∀ c, Paths b (k c) l P
  | .ask (.inl e) _, _, _ => e.elim
  | .ask (.inr (.inl x)) k, l, P => ∀ y : K, Paths b (k y) (if b then l else ⟨x, y⟩ :: l) P
  | .ask (.inr (.inr _)) k, l, P => ∀ y : F, Paths b (k y) l P
theorem Paths.imp {b : Bool} {c : Code X Z K F β} {l : Log X K} {P P' : β → Log X K → Prop} (h : Paths b c l P)
    (i : ∀ a l', P a l' → P' a l') : Paths b c l P' := by
  induction c generalizing l with
  | ret a => exact i _ _ h
  | draw q k ih => exact fun c => ih c (h c)
  | ask x k ih => rcases x with e | x | z; exacts [e.elim, fun y => ih y (h y), fun y => ih y (h y)]
theorem paths_bind {b : Bool} {c : Code X Z K F β} {f : β → Code X Z K F γ} {l : Log X K} {P : γ → Log X K → Prop} :
    Paths b (c >>= f) l P ↔ Paths b c l fun a l' => Paths b (f a) l' P := by
  induction c generalizing l with
  | ret a => rfl
  | draw q k ih => exact forall_congr' fun c => ih c
  | ask x k ih => rcases x with e | x | z; exacts [e.elim, forall_congr' fun y => ih y, forall_congr' fun y => ih y]
theorem paths_map {b : Bool} {c : Code X Z K F β} {f : β → γ} {l : Log X K} {P : γ → Log X K → Prop} :
    Paths b (f <$> c) l P ↔ Paths b c l fun a l' => P (f a) l' := paths_bind
theorem paths_pure {b : Bool} {a : β} {l : Log X K} {P : β → Log X K → Prop} :
    Paths b (pure a : Code X Z K F β) l P ↔ P a l := Iff.rfl
theorem paths_grow (b : Bool) (c : Code X Z K F β) (l : Log X K) : Paths b c l fun _ l' => l ⊆ l' := by
  induction c generalizing l with
  | ret a => exact List.Subset.refl _
  | draw q k ih => exact fun c => ih c l
  | ask x k ih =>
    rcases x with e | x | z
    · exact e.elim
    · refine fun y => (ih y _).imp fun _ _ h => List.Subset.trans ?_ h
      cases b; exacts [List.subset_cons_self _ _, List.Subset.refl _]
    · exact fun y => ih y l

/-- Calls of the hash become asks or looks, and pads are other oracles. -/
def carry (b : Bool) : (c : Empty ⊕ (X ⊕ Z)) → Prog (Search.Call Z X ⊕ Empty) (Two (SRep X Z K F) fun _ => Unit)
    (Two (fun _ : Empty => Unit) (Rep X Z K F) c)
  | .inl e => e.elim
  | .inr (.inl x) => match b with
    | true => .ask (.inl (.ask x)) .ret
    | false => .ask (.inl (.look x)) .ret
  | .inr (.inr z) => .ask (.inl (.other z)) .ret
def relay (o : Q → Bool) (h : (x : Q) → σ → Code X Z K F (R x × σ)) (s : σ) : Relay R (SRep X Z K F) :=
  ⟨σ, Empty, fun _ => Unit, fun _ => .pure (), s, fun x s => (h x s).via (carry (o x))⟩
def flip (T : Tab (BRep X Z K F)) : Side (Rep X Z K F) | .inl x => T (.inr x) | .inr z => T (.inl z)
theorem flip_hash {i₁ i₂} (T : Tab (BRep X Z K F)) (x : X) (y : K) :
    flip (@update _ _ i₁ T (.inr x) (some y)) = @update _ _ i₂ (flip T) (.inl x) (some y) := by
  funext c; rcases c with x' | z
  · by_cases e : x' = x
    · subst e; simp [flip]
    · simp [flip, e]
  · simp [flip]
theorem flip_pad {i₁ i₂} (T : Tab (BRep X Z K F)) (z : Z) (y : F) :
    flip (@update _ _ i₁ T (.inl z) (some y)) = @update _ _ i₂ (flip T) (.inr z) (some y) := by
  funext c; rcases c with x | z'
  · simp [flip]
  · by_cases e : z' = z
    · subst e; simp [flip]
    · simp [flip, e]

variable (ν : (c : X ⊕ Z) → PMF (Rep X Z K F c)) (ν' : (c : Z ⊕ X) → PMF (BRep X Z K F c))
  (g : Empty → Unit → PMF (Unit × Unit))
theorem inner (e₁ : ∀ x, ν' (.inr x) = ν (.inl x)) (e₂ : ∀ z, ν' (.inl z) = ν (.inr z)) (b : Bool) (c : Code X Z K F β)
    {P : β → Log X K → Prop} {φ : (β × Side (Rep X Z K F)) × Unit → ℝ≥0∞}
    {ψ : ((β × Side (fun _ : Empty => Unit)) × Log X K) × Tab (BRep X Z K F) → ℝ≥0∞}
    (i : ∀ a U l T, P a l → φ ((a, flip T), ()) ≤ ψ (((a, U), l), T)) (l : Log X K) (T : Tab (BRep X Z K F)) U
    (h : Paths b c l P) :
    mean (lawWith g (down ν c (flip T)) ()) φ ≤
      mean (lawWith (ro ν') ((down (fun _ : Empty => PMF.pure ()) (c.via (carry b)) U).serve Search.answer l) T) ψ := by
  induction c generalizing l T with
  | ret a => exact (mean_pure _ _).trans_le ((i a U l T h).trans_eq (mean_pure _ _).symm)
  | draw q k ih =>
    exact (mean_bind _ _ _).trans_le ((mean_mono _ fun c _ => ih c l T (h c)).trans_eq (mean_bind _ _ _).symm)
  | ask x k ih =>
    rcases x with e | x | z
    · exact e.elim
    · have r : mean (lawWith (ro ν') ((down (fun _ : Empty => PMF.pure ()) ((Prog.ask (.inr (.inl x)) k).via (carry b)) U).serve
          Search.answer l) T) ψ = mean (ro ν' (.inr x) T) fun r => mean (lawWith (ro ν') ((down (fun _ : Empty => PMF.pure ())
            ((k r.1).via (carry b)) U).serve Search.answer (if b then l else ⟨x, r.1⟩ :: l)) r.2) ψ := by
        cases b <;> exact mean_bind _ _ _
      rw [r]
      rcases hT : T (.inr x) with _ | y
      · rw [down_none ν k (show flip T (.inl x) = none from hT), ro_none ν' hT, mean_map, e₁]
        refine (mean_bind _ _ _).trans_le (mean_mono _ fun y _ => ?_)
        dsimp only
        refine le_trans (le_of_eq ?_) (ih y _ _ (h y))
        exact congrArg (fun S => mean (lawWith g (down ν (k y) S) ()) φ) (flip_hash T x y).symm
      · rw [down_some ν k (show flip T (.inl x) = some y from hT), ro_some ν' hT, mean_pure]
        exact ih y _ _ (h y)
    · have r : mean (lawWith (ro ν') ((down (fun _ : Empty => PMF.pure ()) ((Prog.ask (.inr (.inr z)) k).via (carry b)) U).serve
          Search.answer l) T) ψ = mean (ro ν' (.inl z) T) fun r => mean (lawWith (ro ν') ((down (fun _ : Empty => PMF.pure ())
            ((k r.1).via (carry b)) U).serve Search.answer l) r.2) ψ := mean_bind _ _ _
      rw [r]
      rcases hT : T (.inl z) with _ | y
      · rw [down_none ν k (show flip T (.inr z) = none from hT), ro_none ν' hT, mean_map, e₂]
        refine (mean_bind _ _ _).trans_le (mean_mono _ fun y _ => ?_)
        dsimp only
        refine le_trans (le_of_eq ?_) (ih y _ _ (h y))
        exact congrArg (fun S => mean (lawWith g (down ν (k y) S) ()) φ) (flip_pad T z y).symm
      · rw [down_some ν k (show flip T (.inr z) = some y from hT), ro_some ν' hT, mean_pure]
        exact ih y _ _ (h y)
theorem outer (e₁ : ∀ x, ν' (.inr x) = ν (.inl x)) (e₂ : ∀ z, ν' (.inl z) = ν (.inr z)) (o : Q → Bool)
    (h : (x : Q) → σ → Code X Z K F (R x × σ)) (s₀ : σ) {Inv : σ → Log X K → Prop} {bad : σ → Prop} {win : Log X K → Prop}
    (keep : ∀ x s l, Inv s l → Paths (o x) (h x s) l fun r l' => Inv r.2 l') (i : ∀ s l, Inv s l → bad s → win l)
    (p : Prog Q R α) (s : σ) (l : Log X K) (T : Tab (BRep X Z K F)) U (hs : Inv s l) :
    mean (lawWith g (down ν (p.serve h s) (flip T)) ()) (fun r => ind (bad r.1.1.2)) ≤
      mean (lawWith (ro ν') (((relay o h s₀).go p s U).serve Search.answer l) T) fun r => ind (win r.1.2) := by
  induction p generalizing s l T U with
  | ret a => exact (mean_pure _ _).trans_le ((ind_mono (i s l hs)).trans_eq
      (mean_pure ((a, l), T) fun r : (α × Log X K) × Tab (BRep X Z K F) => ind (win r.1.2)).symm)
  | draw q k ih =>
    exact (mean_bind _ _ _).trans_le ((mean_mono _ fun c _ => ih c s l T U hs).trans_eq (mean_bind _ _ _).symm)
  | ask x k ih =>
    have e : (relay o h s₀).go (.ask x k) s U = (down (fun _ : Empty => PMF.pure ()) ((h x s).via (carry (o x))) U).bind
        fun r => (relay o h s₀).go (k r.1.1) r.1.2 r.2 := rfl
    rw [Prog.serve, down_bind, lawWith_bind, mean_bind, e, Law.serve_bind, lawWith_bind, mean_bind]
    exact inner ν ν' g e₁ e₂ (o x) (h x s) (fun a U l T hP => ih a.1 a.2 l T U hP) l T U (keep x s l hs)
theorem mean_true (p : PMF Bool) : mean p (fun b => ind (b = true)) = p true := by
  unfold mean; rw [tsum_eq_single true (fun b hb => by simp [ind, hb])]; simp [ind]
theorem anyM_pure {G : Type} {RG : G → Type} (l : List β) (f : β → Bool) :
    (l.anyM fun y => (pure (f y) : Prog G RG Bool)) = pure (l.any f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.anyM, List.any_cons]
    cases f a
    · exact ih
    · rfl
/-- The game with the rare sets A. -/
def target (A : X → Set K) : Search.Game Unit (fun _ : Z => F) fun _ : X => K :=
  ⟨.pure (), fun z => ν (.inr z), fun x => ν (.inl x), fun _ x => pure (A x)⟩
/-- A bad last state, which the log of the host's own calls shows, is at most as likely as a win in Search. -/
theorem bad_le (o : Q → Bool) (h : (x : Q) → σ → Code X Z K F (R x × σ)) (s₀ : σ) (A : X → Set K)
    {Inv : σ → Log X K → Prop} {bad : σ → Prop}
    (keep : ∀ x s l, Inv s l → Paths (o x) (h x s) l fun r l' => Inv r.2 l')
    (i : ∀ s l, Inv s l → bad s → ∃ y ∈ l, y.2 ∈ A y.1) (hs : Inv s₀ []) (p : Prog Q R α) :
    Env.closed.law ((fun y => bad y.2) <$> aside ν (p.serve h s₀)) True ≤
      Search.chance (target ν A) fun _ => (fun _ => ()) <$> (relay o h s₀).run p := by
  have := outer ν (fun | .inl z => ν (.inr z) | .inr x => ν (.inl x)) Env.closed.answer (fun _ => rfl) (fun _ => rfl) o h s₀ keep i p s₀ []
    (fun _ => none) (fun _ => none) hs
  rw [show flip (fun _ => none : Tab (BRep X Z K F)) = fun _ => none from funext fun c => by rcases c with _ | _ <;> rfl] at this
  rw [Env.law_true, aside, serve_keeps]
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · simp only [Env.closed, Env.fixed, mean_pure, mean_lawWith_map]
  · have e (y : (_ : X) × K) : ((fun B => decide (y.2 ∈ B)) <$> Search.others (Y := fun _ : X => K) ((target ν A).rare () y.1)) =
        pure (decide (y.2 ∈ A y.1)) := rfl
    rw [Search.chance, lazy_eq_lawWith, ← mean_true, mean_map, Relay.run_eq]
    simp only [e, anyM_pure]
    refine Eq.symm ((mean_lawWith_sample_seq _ _ _ _ _).trans ((mean_pure () _).trans ((mean_lawWith_seq _ _ _ _ _).trans ?_)))
    rw [serve_map]
    refine (mean_lawWith_map _ _ _ _ _).trans (congrArg _ (funext fun r => (mean_lawWith_pure _ _ _ _).trans ?_))
    simp
end Gyre.Engine.Luck
