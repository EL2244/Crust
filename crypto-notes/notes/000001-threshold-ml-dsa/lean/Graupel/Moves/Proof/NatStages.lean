import Graupel.Adaptive.Keys.Statement.Layers
import Graupel.Adaptive.Whole.Proof.HopTools
import Graupel.Adaptive.Whole.Proof.Sim
/-! # Whole runs under a judgement, with states that have lost, and layers in three stages -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (staged)
open Graupel.Proof.Up (Fix beside)
open scoped ENNReal
variable {I I' I'' Q Q' Q₀ Z Z' C D σ σ' τ τ' μ μ' α β β' : Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type} {V : Z → Type} {V' : Z' → Type}

/-- The rest of a run: the host h serves the caller p from the state s, and the last step l follows. -/
abbrev onward (h : (x : Q₀) → σ → Prog Q R (R₀ x × σ)) (l : α → σ → Prog Q R β) (p : Prog Q₀ R₀ α) (s : σ) : Prog Q R β :=
  p.serve h s >>= fun r => l r.1 r.2
section
variable {h : (x : Q₀) → σ → Prog Q R (R₀ x × σ)} {l : α → σ → Prog Q R β} {h' : (x : Q₀) → σ' → Prog Q' R' (R₀ x × σ')}
  {l' : α → σ' → Prog Q' R' β'}
theorem onward_ask (x : Q₀) (k : R₀ x → Prog Q₀ R₀ α) (s : σ) : onward h l (.ask x k) s = h x s >>= fun r => onward h l (k r.1) r.2 :=
  Law.bind_assoc (h x s) _ _
/-- Two hosts whose steps keep a graded relation, unless the left state has lost. The caller's calls weigh c. -/
theorem judge_onward {j : Judge R R'} {c : Q₀ → ℕ} {Rel : ℕ → σ → σ' → j.W → Prop} {Dead : σ → j.W → Prop} {post : β → β' → j.W → Prop}
    {b : ℕ} (less : ∀ k k' s s' w, k ≤ k' → Rel k' s s' w → Rel k s s' w)
    (lost : ∀ p p' s s' w, Dead s w → j.J w (onward h l p s) (onward h' l' p' s') post)
    (step : ∀ x k s s' w, ¬ Dead s w → Rel (k + c x) s s' w →
      j.J w (h x s) (h' x s') fun a a' w => Dead a.2 w ∨ a.1 = a'.1 ∧ Rel k a.2 a'.2 w)
    (last : ∀ a s s' w, ¬ Dead s w → Rel b s s' w → j.J w (l a s) (l' a s') post) (p : Prog Q₀ R₀ α) :
    ∀ K s s' w, Whole.Costs c p K → Rel (b + K) s s' w → j.J w (onward h l p s) (onward h' l' p s') post := by
  induction p with
  | ret a => exact fun K s s' w _ r => (Classical.em _).elim (lost _ _ s s' w) fun d => last a s s' w d (less _ _ _ _ _ (Nat.le_add_right ..) r)
  | draw d f ih => exact fun K s s' w u r => j.draw d fun a m => ih a K s s' w (u a m) r
  | ask x f ih =>
    refine fun K s s' w u r => (Classical.em _).elim (lost _ _ s s' w) fun d => ?_
    rw [onward_ask, onward_ask]
    refine j.bind (step x (b + (K - c x)) s s' w d (less _ _ _ _ _ (by have := u.1; omega) r)) ?_
    rintro ⟨a, t⟩ ⟨a', t'⟩ w (d | ⟨rfl, r⟩)
    exacts [lost _ _ _ _ _ d, ih a _ t t' w (u.2 a) r]
theorem costs_zero (p : Prog Q R α) : Whole.Costs (fun _ => 0) p 0 := by
  induction p with
  | ret => trivial
  | draw d f ih => exact fun a _ => ih a
  | ask x f ih => exact ⟨le_rfl, ih⟩
variable {H : (x : Q) → μ → PMF (R x × μ)} {H' : (x : Q') → μ' → PMF (R' x × μ')} {fin : β → μ → ℝ≥0∞} {fin' : β' → μ' → ℝ≥0∞}
/-- The order on the values of two runs. -/
def Ordered (fin : β → μ → ℝ≥0∞) (fin' : β' → μ' → ℝ≥0∞) (b : β) (b' : β') (w : μ × μ') : Prop := fin b w.1 ≤ fin' b' w.2
theorem val_le_of {p : Prog Q R β} {p' : Prog Q' R' β'} {t t'} (u : (simJudge H H').J (t, t') p p' (Ordered fin fin')) :
    val H fin p t ≤ val H' fin' p' t' := u _ _ fun _ _ l => l
/-- A state that has lost stays so and ends with the value 0, so its run lies below any run. -/
theorem sim_lost {Dead : σ → μ → Prop} (stay : ∀ x s t, Dead s t → ∀ r ∈ (lawWith H (h x s) t).support, Dead r.1.2 r.2)
    (zero : ∀ a s t, Dead s t → ∀ r ∈ (lawWith H (l a s) t).support, fin r.1 r.2 = 0) (p : Prog Q₀ R₀ α) (q : Prog Q' R' β') (s w)
    (d : Dead s w.1) : (simJudge H H').J w (onward h l p s) q (Ordered fin fin') := by
  have all (p : Prog Q₀ R₀ α) : ∀ s t, Dead s t → ∀ r ∈ (lawWith H (onward h l p s) t).support, fin r.1 r.2 = 0 := by
    induction p with
    | ret a => exact zero a
    | draw e f ih =>
      intro s t d r m; obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact ih a s t d r m
    | ask x f ih =>
      intro s t d r m; rw [onward_ask, lawWith_seq] at m; obtain ⟨a, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact ih a.1.1 _ _ (stay x s t d a u) r m
  exact Sim.all fun a m b _ => (all p s w.1 d a m).trans_le zero_le
end
/-- One program through two routes whose routines agree. What holds at its leaves holds of the result. -/
theorem judge_via {j : Judge R R'} {T : ℕ → j.W → Prop} {r : (z : Z) → Prog Q R (V z)} {r' : (z : Z) → Prog Q' R' (V z)}
    (h : ∀ z, j.Still T 0 (r z) (r' z)) {p : Prog Z V α} {A : α → Prop} (l : Leaves A p) (k w) (u : T k w) :
    j.J w (p.via r) (p.via r') fun a a' w => a = a' ∧ A a ∧ T k w := by
  induction p generalizing w with
  | ret a => exact j.ret ⟨rfl, l, u⟩
  | draw d f ih => exact j.draw d fun a _ => ih a (l a) w u
  | ask z f ih => exact j.bind (h z k w u) fun a _ w e => e.1 ▸ ih a (l a) w e.2
/-- The worth of a layer over a box at fixed tables is the value of its whole run. -/
theorem worth_play (M : Fix I' R' β) (L : Layer I R α I' R' β) (g A) : (M.under L g).worth A =
    avg M.first fun y => val (beside g M.host) M.fin (play (L.first y.1) L.host L.last A) y.2 := by
  have run (p : Prog Q R α) : ∀ s t, val (M.under L g).host (M.under L g).fin p (s, t) =
      val (beside g M.host) M.fin (onward L.host L.last p s) t := by
    induction p with
    | ret a => exact fun _ _ => val_ret ..
    | draw d f ih => exact fun s t => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s t)).trans (val_draw ..).symm)
    | ask x f ih =>
      intro s t
      refine (val_ask ..).trans ((Up.avg_under ..).trans ?_)
      rw [onward_ask, Hops.Tool.Hyb.val_bind]
      exact congrArg (val _ · _ t) (funext₂ fun r t => ih r.1 r.2 t)
  refine (Up.first_under ..).trans (congrArg _ (funext fun y => ?_))
  rw [play, Hops.Tool.Hyb.val_bind]
  exact congrArg (val _ · _ y.2) (funext₂ fun r t => run ..)
/-- A count of the whole run is a count of the calls below the layer. -/
theorem costs_play {w : Q' → ℕ} (L : Layer I R α I' R' β) {A i n} {q : Prog _ (Two R' L.V) β'} {post}
    (u : (countJudge (Whole.sided w 0)).J n (play (L.first i) L.host L.last A) q post) : Whole.Costs w (L.run A i) n :=
  costs_aside _ (Spent.costs u)

/-! ## Three stages -/
section
variable {j : Judge (Two R V) (Two R' V')} (Pre : ℕ → Bool → τ → τ' → j.W → Prop) (Post : ℕ → Bool × σ → Bool × σ' → j.W → Prop)
/-- The relation Pre before the change, which reads whether the choice was made, and Post after it. -/
def Staging (k : ℕ) : Bool × τ ⊕ Bool × σ → Bool × τ' ⊕ Bool × σ' → j.W → Prop
  | .inl t, .inl t', w => t.1 = t'.1 ∧ Pre k t.1 t.2 t'.2 w
  | .inr s, .inr s', w => Post k s s' w
  | _, _, _ => False
variable {Pre Post} (less : ∀ k k' b t t' w, k ≤ k' → Pre k' b t t' w → Pre k b t t' w)
  (less' : ∀ k k' s s' w, k ≤ k' → Post k' s s' w → Post k s s' w)
include less less'
theorem staging_less : ∀ k k' s s' w, k ≤ k' → Staging Pre Post k' s s' w → Staging Pre Post k s s' w := by
  rintro k k' (_ | _) (_ | _) w l r
  exacts [⟨r.1, less _ _ _ _ _ _ l r.2⟩, r, r, less' _ _ _ _ _ l r]
variable {ν : (z : Z) → PMF (V z)} {host : (x : Q₀) → σ → Prog (Q ⊕ Z) (Two R V) (R₀ x × σ)} {last : α → σ → Prog (Q ⊕ Z) (Two R V) β}
  {lost : β} {first : I' → Prog (Q ⊕ Z) (Two R V) (I × τ)} {early : (x : Q₀) → τ → Prog (Q ⊕ Z) (Two R V) (R₀ x × τ)}
  {choose : C → τ → Prog (Q ⊕ Z) (Two R V) (Adaptive.After.Bodies × τ)} {move : D → τ → Prog (Q ⊕ Z) (Two R V) (Bool × σ)}
  {ν' : (z : Z') → PMF (V' z)} {host' : (x : Q₀) → σ' → Prog (Q' ⊕ Z') (Two R' V') (R₀ x × σ')}
  {last' : α → σ' → Prog (Q' ⊕ Z') (Two R' V') β'} {lost' : β'} {first' : I'' → Prog (Q' ⊕ Z') (Two R' V') (I × τ')}
  {early' : (x : Q₀) → τ' → Prog (Q' ⊕ Z') (Two R' V') (R₀ x × τ')} {choose' : C → τ' → Prog (Q' ⊕ Z') (Two R' V') (Adaptive.After.Bodies × τ')}
  {move' : D → τ' → Prog (Q' ⊕ Z') (Two R' V') (Bool × σ')} {c : (Q₀ ⊕ D) ⊕ C → ℕ} {Dead : Bool × τ ⊕ Bool × σ → j.W → Prop}
/-- The steps of two layers in three stages keep the relation, if the steps of each stage do. -/
theorem staged_step
    (e : ∀ x k b t t' w, ¬ Dead (.inl (b, t)) w → Pre (k + c (.inl (.inl x))) b t t' w →
      j.J w (early x t) (early' x t') fun a a' w => Dead (.inl (b, a.2)) w ∨ a.1 = a'.1 ∧ Pre k b a.2 a'.2 w)
    (ch : ∀ y k t t' w, ¬ Dead (.inl (false, t)) w → Pre (k + c (.inr y)) false t t' w →
      j.J w (choose y t) (choose' y t') fun a a' w => Dead (.inl (true, a.2)) w ∨ a.1 = a'.1 ∧ Pre k true a.2 a'.2 w)
    (mv : ∀ d k t t' w, ¬ Dead (.inl (true, t)) w → Pre (k + c (.inl (.inr d))) true t t' w →
      j.J w (move d t) (move' d t') fun a a' w => Dead (.inr a) w ∨ Post k a a' w)
    (ho : ∀ x k b s b' s' w, ¬ Dead (.inr (b, s)) w → Post (k + c (.inl (.inl x))) (b, s) (b', s') w →
      j.J w (host x s) (host' x s') fun a a' w => Dead (.inr (b, a.2)) w ∨ a.1 = a'.1 ∧ Post k (b, a.2) (b', a'.2) w) :
    ∀ x k s s' w, ¬ Dead s w → Staging Pre Post (k + c x) s s' w →
      j.J w ((staged ν host last lost first early choose move).host x s) ((staged ν' host' last' lost' first' early' choose' move').host x s')
        fun a a' w => Dead a.2 w ∨ a.1 = a'.1 ∧ Staging Pre Post k a.2 a'.2 w := by
  intro x k s s' w d r
  have same := staging_less less less' k _ s s' w (Nat.le_add_right ..) r
  rcases s with ⟨b, t⟩ | ⟨b, s⟩ <;> rcases s' with ⟨b', t'⟩ | ⟨b', s'⟩
  · obtain ⟨rfl, r⟩ : b = b' ∧ _ := r
    rcases x with (x | y) | y
    · exact j.map (e x k b t t' w d r) fun _ _ _ u => u.imp_right fun u => ⟨u.1, rfl, u.2⟩
    · cases b
      exacts [j.ret (.inr ⟨rfl, same⟩), j.map (mv y k t t' w d r) fun _ _ _ u => u.imp_right fun u => ⟨rfl, u⟩]
    · cases b
      exacts [j.map (ch y k t t' w d r) fun _ _ _ u => u.imp_right fun u => ⟨congrArg some u.1, rfl, u.2⟩, j.ret (.inr ⟨rfl, same⟩)]
  · exact r.elim
  · exact r.elim
  · rcases x with (x | y) | y
    exacts [j.map (ho x k b s b' s' w d r) fun _ _ _ u => u, j.ret (.inr ⟨rfl, same⟩), j.ret (.inr ⟨rfl, same⟩)]
end
end Graupel.Reshare.Moves
