import Rime.BoundSessions.Proof.Agreement.KeyPlan
import Rime.BoundSessions.Proof.Agreement.OldKeyDrawLogic
import Rime.BoundSessions.Proof.KeyGeneration.DrawWorth
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' calls)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Cell Low Op Op.Reply Op.isOra answer ask base hash pub refuse route serve start step)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.Keygen.Couple (Cq avg_add avg_beside beside cq_ite cq_pure fresh ind_le lazy_val tabled val_add val_bind val_const val_map val_mono val_pure val_sample val_serve val_via)
end Rime.BoundSessions.Agreement.Keygen.Couple
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.BoundSessions.Keygen.Couple (Host Idle Stays answer_cases lawOf mixed mixed_self opening through)
end Rime.BoundSessions.Agreement.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {S S' : Type} (C' : PieceSet G) (ld : Party G) (c : Event)
def ending (o : Option Dealt.Output) (s : Box' T) : Low T Bool := if s.won then pure true else if s.lost then pure false else
  match o, s.group with
  | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
  | _, _ => pure false
def worth (lv : ℕ) (h : Host T S) (t : S) (B : Caller T) : ℝ≥0∞ :=
  val h (fun b _ => indB b) (play (opening T) (answer C' ld lv) (ending c) B) t
def closing (h : Host T S) (a : Option Dealt.Output) (u : Box' T × S) : ℝ≥0∞ := val h (fun b _ => indB b) (ending c a u.1) u.2
def worth₂ (lv : ℕ) (h k : Host T S) (t : S) (B : Caller T) : ℝ≥0∞ :=
  avg (unif (Key × Dig × Mat)) fun x => val (mixed C' ld lv h k) (closing c h) (B ()) (fresh T x, t)
theorem worth_eq (lv : ℕ) (h : Host T S) (t : S) (B : Caller T) : worth C' ld c lv h t B = worth₂ C' ld c lv h h t B := by
  simp only [worth, worth₂, mixed_self, play, opening, val_pure, val_bind, val_sample, val_serve]; rfl
theorem boxed_worth (lv : ℕ) (B : Caller T) :
    (boxed C' ld lv T c).chance B = (worth C' ld c lv (tabled (lawOf T)) (fun _ => none) B).toReal := by
  rw [worth, ← lazy_val]; exact chance_on ..
theorem worth_le_one (lv : ℕ) (h : Host T S) (t : S) (B : Caller T) : worth C' ld c lv h t B ≤ 1 :=
  (val_mono h (fun b _ => ind_le b) _ t).trans (val_const ..).le
variable {C' ld}
theorem worth_le {lv lv' : ℕ} {h k : Host T S} {h' k' : Host T S'} (I : (S' → ℝ≥0∞) → Prop)
    (idle : ∀ p s, I fun u => val (mixed C' ld lv' h' k') (closing c h') p (s, u)) (Rel : Box' T → S → S' → Prop) (Ψ : Box' T → ℝ≥0∞) {t₀ t₀'} {d : ℝ≥0∞}
    (start : ∀ x, Rel (fresh T x) t₀ t₀' ∧ Ψ (fresh T x) ≤ d)
    (pub : ∀ s z, Cq h h' (Rel s) (fun _ => Rel s) (ask C' ld lv s z) (ask C' ld lv' s z))
    (hash : ∀ s y, Cq h h' (Rel s) (fun _ => Rel s) (base (.f y)) (base (.f y)))
    (step : ∀ s x, ¬ x.isOra → ¬ s.lost → ¬ s.won → Stays (C' := C') (ld := ld) lv lv' k k' Rel Ψ I s x) (B : Caller T) :
    worth₂ C' ld c lv h k t₀ B ≤ worth₂ C' ld c lv' h' k' t₀' B + d := by
  have one (p : Prog (Op T) Op.Reply (Option Dealt.Output)) (u) : val (mixed C' ld lv h k) (closing c h) p u ≤ 1 :=
    (val_mono _ (fun a u => (val_mono h (fun b _ => ind_le b) _ _).trans (val_const ..).le) p u).trans (val_const ..).le
  have dead (p : Prog (Op T) Op.Reply (Option Dealt.Output)) : ∀ s t, s.lost → ¬ s.won → val (mixed C' ld lv h k) (closing c h) p (s, t) = 0 := by
    induction p with
    | ret a => intro s t l w; rw [val_ret]; simp [closing, ending, l, w, val_pure, indB]
    | draw q f ih => intro s t l w; rw [val_draw]; simp [ih _ s t l w, avg]
    | ask x f ih =>
      intro s t l w; rw [val_ask, mixed, avg_beside]
      refine answer_cases C' ld lv lv s (fun o ρ p _ => ∀ F : ρ × Box' T → S → ℝ≥0∞, (∀ r u, F (r, s) u = 0) → val (if o then h else k) F p t = 0)
        (fun z F e => ?_) (fun x _ F e => ?_) x _ fun r u => ih r s u l w
      · rw [val_map]; exact (congrArg (val _ · _ t) (funext₂ e)).trans (val_const ..)
      · rw [refuse, if_pos (Or.inl l), val_pure, e]
  have main (p : Prog (Op T) Op.Reply (Option Dealt.Output)) : ∀ s t t', Rel s t t' →
      val (mixed C' ld lv h k) (closing c h) p (s, t) ≤ val (mixed C' ld lv' h' k') (closing c h') p (s, t') + Ψ s := by
    induction p with
    | ret a =>
      intro s t t' r; rw [val_ret, val_ret]
      refine le_trans ?_ le_self_add
      refine (show Cq h h' (Rel s) (fun _ => Rel s) (ending c a s) (ending c a s) from ?_) t t' _ _ r fun _ _ _ _ => le_rfl
      refine cq_ite (fun _ => cq_pure fun _ _ r => r) fun _ => cq_ite (fun _ => cq_pure fun _ _ r => r) fun _ => ?_
      split
      · exact cq_verdict (hash s)
      · exact cq_pure fun _ _ r => r
    | draw q f ih =>
      intro s t t' r; rw [val_draw, val_draw, ← avg_const q (Ψ s), ← avg_add]; exact avg_le_avg fun b _ => ih b s t t' r
    | ask x f ih =>
      intro s t t' r; rw [val_ask, val_ask, mixed, mixed, avg_beside, avg_beside]
      refine answer_cases C' ld lv lv' s (fun o ρ p p' => ∀ (F : ρ × Box' T → S → ℝ≥0∞) (F' : ρ × Box' T → S' → ℝ≥0∞),
        (∀ a u, F a u ≤ 1) → (∀ a, I (F' a)) → (∀ a u, a.2.lost → ¬ a.2.won → F a u = 0) →
        (∀ a u u', Rel a.2 u u' → F a u ≤ F' a u' + Ψ a.2) →
        val (if o then h else k) F p t ≤ val (if o then h' else k') F' p' t' + Ψ s)
        (fun z F F' _ _ _ e => ?_) (fun x n F F' b i z e => ?_) x _ _ (fun a u => one ..) (fun a => idle (f a.1) a.2) (fun a u => dead _ _ _) fun a u u' => ih _ _ _ _
      · rw [val_map, val_map, ← val_add]; exact pub s z t t' _ _ r fun a u u' => e (a, s) u u'
      · by_cases f : s.lost ∨ s.won
        · rw [refuse, refuse, if_pos f, if_pos f, val_pure, val_pure]; exact e (none, s) t t' r
        · rw [refuse, refuse, if_neg f, if_neg f, val_map, val_map]
          exact step s x n (fun l => f (.inl l)) (fun w => f (.inr w)) t t' _ _ r (fun _ _ => b ..) (fun _ => i _)
            (fun u => z _ u rfl fun w => f (.inr w)) fun a u u' => e (some a.1, a.2) u u'
  rw [worth₂, worth₂, ← avg_const (unif (Key × Dig × Mat)) d, ← avg_add]
  exact avg_le_avg fun x _ => (main (B ()) _ _ _ (start x).1).trans (add_le_add le_rfl (start x).2)

theorem idle_tabled (lv : ℕ) (p) (s : Box' T) : Idle (tabled (lawOf T)) fun u =>
    val (mixed C' ld lv (tabled (lawOf T)) (tabled (lawOf T))) (closing c (tabled (lawOf T))) p (s, u) := fun β q t => by
  have e (u) : val (mixed C' ld lv (tabled (lawOf T)) (tabled (lawOf T))) (closing c (tabled (lawOf T))) p (s, u) =
      lazy (lawOf T) (p.serve (answer C' ld lv) s >>= fun r => ending c r.1 r.2) u true := by
    rw [lazy_val, val_bind, val_serve, mixed_self]; rfl
  simp only [e]
  rw [← extra q, lazy_val, val_bind]; simp only [lazy_val]

variable (C' ld) {Q' Z₀ Z σ : Type} {R' : Q' → Type} {V₀ : Z₀ → Type} {V : Z → Type}
def routed (lv : ℕ) (ν₀ : (z : Z₀) → PMF (V₀ z)) (ρ : Bool → (z : Ora T ⊕ Cell G) → Prog (Q' ⊕ Z₀) (Two R' V₀) (Below T z)) :
    Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit R' Bool :=
  ⟨Box' T, Z₀, V₀, ν₀, fun _ => (opening T).via (ρ true), fun x s => (answer C' ld lv x s).via (ρ x.isOra), fun a s => (ending c a s).via (ρ true)⟩
theorem routed_worth (lv : ℕ) (ν₀ : (z : Z₀) → PMF (V₀ z)) (ρ : Bool → (z : Ora T ⊕ Cell G) → Prog (Q' ⊕ Z₀) (Two R' V₀) (Below T z))
    (ν : (z : Z) → PMF (V z)) (g : (x : Q') → σ → Prog Z V (R' x × σ)) (s : σ) (B : Caller T) :
    (Hop.box ν s g fun _ => True).chance ((routed C' ld c lv ν₀ ρ).run B) =
      (worth₂ C' ld c lv (through ν₀ (ρ true) ν g) (through ν₀ (ρ false) ν g) (fun _ => none, s, fun _ => none) B).toReal := by
  have m : mixed C' ld lv (through ν₀ (ρ true) ν g) (through ν₀ (ρ false) ν g) =
      beside (beside (beside (tabled ν) g) (keeps ν₀)) fun x s => (answer C' ld lv x s).via (ρ x.isOra) := by
    funext x u
    have v {α : Type} (p : Low T α) (r) (u) : lawWith (through ν₀ r ν g) p u = lawWith (beside (beside (tabled ν) g) (keeps ν₀)) (p.via r) u := by
      induction p generalizing u with
      | ret a => rfl
      | draw q k ih => simp only [Prog.via, lawWith, ih]
      | ask z k ih => simp only [Prog.via, lawWith, ih, lawWith_bind]; rfl
    have e : (if x.isOra then through ν₀ (ρ true) ν g else through ν₀ (ρ false) ν g) = through ν₀ (ρ x.isOra) ν g := by
      cases x.isOra <;> rfl
    rw [mixed, e]; exact congrArg (PMF.map _) (v ..)
  rw [Hop.box, chance_on, lazy_val, play, pure_bind, val_bind, val_serve, Layer.run, aside, val_map, val_serve, worth₂, m]
  simp only [val_pure, decide_true, Bool.and_true]
  congr 1
  refine (val_bind (beside (beside (tabled ν) g) (keeps ν₀)) _ ((opening T).via (ρ true)) _ _).trans ?_
  refine (val_via ..).trans ((val_bind _ _ (sample (unif (Key × Dig × Mat))) _ _).trans ((val_sample ..).trans ?_))
  refine congrArg _ (funext fun x => (val_pure ..).trans ((val_bind ..).trans ((val_serve ..).trans ?_)))
  exact congrArg (val _ · _ _) (funext₂ fun a u => val_via ..)
theorem routed_profile {lv : ℕ} {ν₀ : (z : Z₀) → PMF (V₀ z)} {ρ : Bool → (z : Ora T ⊕ Cell G) → Prog (Q' ⊕ Z₀) (Two R' V₀) (Below T z)}
    {o' : Q' → Bool} {w : ℕ → ℕ} (e : ∀ s z k, Weigh o' k ((ask C' ld lv s z).via (ρ true)) (w k)) :
    (routed C' ld c lv ν₀ ρ).Profile Op.isOra o' w := by
  intro x s o
  cases x
  case pub z => exact ⟨_, Hop.via_map (ρ true) _ _, e s z⟩
  all_goals simp [Op.isOra] at o
end Rime.BoundSessions.Agreement.Keygen.Couple
