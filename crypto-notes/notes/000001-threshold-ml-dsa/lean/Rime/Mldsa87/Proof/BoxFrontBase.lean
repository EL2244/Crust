import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.BoxPlan
import Rime.Proof.Box.GuardMix
open Common.Hop Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open Rime.Mldsa87.Tokens (Head Shown drawn)
open scoped ENNReal
variable {I Q Q' α β Z σ τ : Type} {R : Q → Type} {V : Z → Type}
theorem val_dead {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} {dead : σ → Prop}
    (stay : ∀ x s, dead s → ∀ r ∈ (h x s).support, dead r.2) (lost : ∀ a s, dead s → fin a s = 0) (p : Prog Q R α) :
    ∀ s, dead s → val h fin p s = 0 := by
  induction p with
  | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
  | draw q k ih => exact fun s b => by rw [val_draw]; exact le_antisymm (avg_zero (fun c _ => (ih c s b).le) _) zero_le
  | ask x k ih =>
    intro s b; rw [val_ask]
    exact le_antisymm (avg_zero (fun r hr => (ih r.1 r.2 (stay x s b r hr)).le) _) zero_le
structure Next {γ : Type} (Rel : σ → τ → Prop) (dead : σ → Prop) (dead' : τ → Prop) (F : γ × σ → ℝ≥0∞) (F' : γ × τ → ℝ≥0∞) : Prop where
  (left : ∀ r s, dead s → F (r, s) = 0) (right : ∀ r t, dead' t → F' (r, t) = 0) (same : ∀ r s t, Rel s t → F (r, s) = F' (r, t))
theorem on_eq [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (Rel : σ → τ → Prop) (dead : σ → Prop) (dead' : τ → Prop)
    (stay : ∀ g x s, dead s → ∀ r ∈ (fixed g (h x s)).support, dead r.2) (lost : ∀ g a s, dead s → fixed g (l a s) true = 0)
    (stay' : ∀ g x t, dead' t → ∀ r ∈ (fixed g (h' x t)).support, dead' r.2) (lost' : ∀ g a t, dead' t → fixed g (l' a t) true = 0)
    (first : ∀ g F F', Next Rel dead dead' F F' → avg (fixed g f) F = avg (fixed g f') F')
    (step : ∀ g x s t F F', Rel s t → Next Rel dead dead' F F' → avg (fixed g (h x s)) F = avg (fixed g (h' x t)) F')
    (last : ∀ g a s t, Rel s t → fixed g (l a s) true = fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A = (Game.on ν f' h' l').chance A := by
  have key (g) : fixed g (play f h l A) true = fixed g (play f' h' l' A) true := by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run]
    have same (p : Prog Q R α) : ∀ s t, Rel s t → val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s =
        val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l' a s) true) p t := by
      induction p with
      | ret a => intro s t e; rw [val_ret, val_ret]; exact last g a s t e
      | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s t e)
      | ask x k ih =>
        intro s t e; rw [val_ask, val_ask]
        exact step g x s t _ _ e ⟨fun r s e => val_dead (stay g) (lost g) (k r) s e, fun r t e => val_dead (stay' g) (lost' g) (k r) t e,
          fun r => ih r⟩
    exact first g _ _ ⟨fun i s e => val_dead (stay g) (lost g) (A i) s e, fun i t e => val_dead (stay' g) (lost' g) (A i) t e,
      fun i => same (A i)⟩
  have le (p p' : Prog Z V Bool) (e : ∀ g, fixed g p true = fixed g p' true) :
      lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by rw [e, one_mul]; exact le_self_add.trans le_self_add
  rw [chance_on, chance_on, le_antisymm (le _ _ key) (le _ _ fun g => (key g).symm)]
theorem serve_keeps {g : (z : Z) → V z} {h : (x : Q) → τ → Prog Z V (R x × τ)} {P : τ → Prop}
    (hP : ∀ y t, P t → ∀ r ∈ (fixed g (h y t)).support, P r.2) (p : Prog Q R α) :
    ∀ t, P t → ∀ r ∈ (fixed g (p.serve h t)).support, P r.2 := by
  induction p with
  | ret a => intro t e r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact e
  | draw q k ih => intro t e r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b t e r hr
  | ask x k ih =>
    intro t e r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind g (h x t) _).subst (motive := fun q => r ∈ q.support) hr)
    exact ih b.1 b.2 (hP x t e b hb) r hr

variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) (H : Mat → PMF (Head ρ)) (serves : Mldsa87.Bound 13 → Prop)
abbrev Both' (ρ : Row) (W : World ρ.n) := Low ρ W ⊕ Fin W.qC × Dig
abbrev Both'.Ans : Both' ρ W → Type := Two Low.Ans fun _ => Mixes ρ × Dig
def place : Both' ρ W → Deep ρ W
  | .inl (.f y) => .f y | .inl (.gm h) => .gm h | .inl (.offsets tk mu) => .offsets tk mu | .inr z => .entry z.1 z.2
def back : (z : Both' ρ W) → (place z).Ans → z.Ans
  | .inl (.f _), v => v | .inl (.gm _), v => v | .inl (.offsets ..), v => v | .inr _, v => v
def route (z : Both' ρ W) : D ρ W z.Ans := back z <$> call (place z)
omit C' in
theorem route_keeps (T : Tools) (p : Prog (Both' ρ W) Both'.Ans β) :
    lazy Deep.law (p.via route) (fun _ => none) = lazy (laws Low.law fun _ => unif (Mixes ρ × Dig)) p fun _ => none :=
  T.tables.1 _ _ _ _ _ _ _ place back p
    (by rintro ((_ | _ | _) | ⟨_, _⟩) ((_ | _ | _) | ⟨_, _⟩) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _)
def tok : (y : Tokens.Call ρ W.qC ⊕ Low ρ W) → Shown ρ W.qC → D ρ W (Two Tokens.Call.Reply Low.Ans y × Shown ρ W.qC)
  | .inl (.show θ), s => (fun r => ((r.1.D, r.1.d), r.2)) <$> sample (s.head H θ)
  | .inl (.ct θ mu), s => (fun v => (v.2, s)) <$> deep (.entry θ mu)
  | .inl (.digits θ mu k), s => (fun v => (v.1 k, s)) <$> deep (.entry θ mu)
  | .inl (.ask θ mu), s => do
    let r ← sample (s.head H θ); let v ← deep (.entry θ mu)
    if θ ∉ s.asked ∧ Tokens.Passes v.1 v.2 then (some ·, { r.2 with asked := insert θ s.asked }) <$> sample (r.1.late v.1)
    else pure (none, r.2)
  | .inr (.f y), s => (·, s) <$> deep (.f y)
  | .inr (.gm h), s => (·, s) <$> deep (.gm h)
  | .inr (.offsets tk mu), s => (·, s) <$> deep (.offsets tk mu)
abbrev Above (ρ : Row) (W : World ρ.n) := Front ρ W ((Fin W.qC → Body ρ) × (Fin W.qC → Fin ρ.K → Vec 7 Fq))
def Served (s : Shown ρ W.qC) : Prop := Lat.Good ρ.V s.A ∧ ∀ θ, ∀ h ∈ s.heads θ, ∀ k, serves (h.d k)
theorem drawn_eq (T : Tools) (B : Caller ρ W) : (drawn H serves).chance ((toTokens C').run B) = (Game.on Deep.law
    (sample (unif Mat) >>= fun A => (fun r => (r.1.1, r.1.2, r.2)) <$> ((toTokens C').first A).serve (tok H) ⟨A, fun _ => none, ∅⟩)
    (Law.nest (toTokens C').host (tok H))
    fun o s => (fun r => r.1 && decide (Lat.Good ρ.V r.2.A ∧ ∀ θ, ∀ h ∈ r.2.heads θ, ∀ k, serves (h.d k))) <$>
      ((toTokens C').last o s.1).serve (tok H) s.2).chance B := by
  rw [drawn, comp_on]
  refine Eq.trans (on_via (ν := laws Low.law fun _ => unif (Mixes ρ × Dig)) route (route_keeps T) _ _ _ _).symm ?_
  generalize hh : Hop.under (toTokens C').V _ = u
  have e : (fun y t => (u y t).via route) = tok H := by
    subst hh; funext y t
    rcases y with (_ | _ | _ | ⟨θ, mu⟩) | (_ | _ | _)
    all_goals first
      | rfl
      | refine congrArg (Prog.draw _) (funext fun r => congrArg (Prog.ask _) (funext fun v => ?_))
        show Prog.via route (Prog.via _ (if _ then _ else _)) = if _ then _ else _
        split_ifs with c₁ c₂ c₂
        · rfl
        · exact absurd c₁ c₂
        · exact absurd c₂ c₁
        · rfl
  have e₀ {β : Type} (p : Prog (Tokens.Call ρ W.qC ⊕ (toTokens C').Z) (Two Tokens.Call.Reply (toTokens C').V) β) (t) : (p.serve u t).via route = p.serve (tok H) t := by
    exact (Hop.via_serve route u p t).trans (congrArg (p.serve · t) e)
  congr 2
  · funext x s; exact (Hop.via_map ..).trans (congrArg _ (e₀ _ _))
  · funext o s; exact (Hop.via_bind ..).trans (by rw [e₀]; rfl)
end Rime.Mldsa87.Box
