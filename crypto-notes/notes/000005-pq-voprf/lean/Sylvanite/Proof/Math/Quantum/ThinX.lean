import Sylvanite.Proof.Math.Quantum.ThinDefs
import Sylvanite.Proof.Math.Quantum.Partial
/-! The extractor's successful runs as a game on the linked oracle. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Quantum Quantum.Piece
open Sylvanite.Comp hiding pure
variable {St Tab Wit Coins Msg Part Leaf X D Lk Q₂ Y α σ : Type} {R₂ : Q₂ → Type}
  {RY : Y → Type} [Fintype X] [Nonempty X] [Fintype D] [Inhabited D] [DecidableEq D]
  [Fintype Lk] [DecidableEq Lk] [Inhabited Lk] [DecidableEq (QL St Msg Leaf D Lk)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  [DecidableEq (Q St Msg Leaf D)] [DecidableEq (Tree Leaf D)]
  {M : Reg (Q St Msg Leaf D ⊕ Q₂)} {DT : Finset (Tree Leaf D)}
  {P : Iop St Tab Coins Msg Part Leaf X} {Rel : St → Tab → Prop}
  {ε : ℕ → ℝ≥0∞} {a : ℕ} (r : Rbr P Rel ε a) (K : Rules St Tab Leaf D) (wit : St → Tab → Wit)

variable (Lk) in
/-- One call, with the second oracle fixed. `none` ends the game when extraction fails. -/
noncomputable def xgame (H₂ : ∀ q, R₂ q) (g : ∀ y, σ → PMF (RY y × σ)) :
    ∀ x : XQry M R₂ Part X Y, σ → GameX (AL St Msg Leaf D X Lk) (linkReg Lk M.left) Tab
      (Option (XAns RY (Option Wit) x × σ))
  | .inl (.act I), s => (fun j => some (j, s)) <$>
      callX (.inl (.inl (.act (M := linkReg Lk M.left) (I.first _))))
  | .inl (.query q), s => (fun j => some (j, s)) <$> (do
      callX (.inl (.inl (.query (step₁ (q.left H₂)))))
      callX (.inl (.inl (.query (step₂ (q.left H₂)))))
      callX (.inl (.inl (.query (step₃ (q.left H₂))))))
  | .inr (.inl (.inl q)), s => (fun a => some (a, s)) <$> readsX (linkQ q)
  | .inr (.inl (.inr q)), s => pure (some (H₂ q, s))
  | .inr (.inr (.inl v)), s => (fun o => if o.1 == o.2.isSome then some (o.2.map (wit v.1), s)
      else none) <$> verX r K v
  | .inr (.inr (.inr y)), s => some <$> coin (g y s)

variable {H₂ : ∀ q, R₂ q} {hash : ∀ q, Comp (Q₂ ⊕ Y) (SumR R₂ RY) (R₂ q)}
  {g : ∀ y, σ → PMF (SumR R₂ RY y × σ)}

theorem wp_xstep (hh : ∀ q s, (hash q).run g s = PMF.pure (H₂ q, s))
    (h₁ : ∀ q s, g (.inl q) s = PMF.pure (H₂ q, s)) (x : XQry M R₂ Part X Y) (s L ψ)
    {F : XAns RY (Option Wit) x × XState St Msg Leaf D X Lk → σ → _ → ℝ≥0∞}
    (h : ∀ a L s φ, F (a, L, false) s φ = 0) :
    wp ((xstep (Lk := Lk) r K wit x (L, true)).sim (kstep hash g) s) (fun o φ => F o.1 o.2 φ) ψ =
    wp ((xgame Lk r K wit H₂ (fun y => g (.inr y)) x s).sim coX L)
      (fun o φ => o.1.elim 0 fun a => F (a.1, o.2, true) a.2 φ) ψ := by
  rcases x with (I | q) | (q | q) | v | y
  · refine Finset.sum_congr rfl fun j _ => congrArg (F _ _) ?_
    exact (congrArg (Matrix.mulVec · ψ) (onLeft_xreg _)).trans (onDb_mulVec ψ)
  · have e₁ : ∀ (f : Unit × σ → _) φ, wp ((mixed₁ Lk q).co hash g L s) f φ =
        f ((), s) (cquery L (step₁ (q.left H₂)) φ) := fun f φ => by
      have key : ∀ H', (∀ w c, (mixed₁ Lk q).rgt w = some c → H' c = H₂ c) →
          (mixed₁ Lk q).q H' = step₁ (q.left H₂) := fun H' e => by
        have : ((mixed₁ Lk q).q H').σ = ((mixed₁ Lk q).q H₂).σ := funext fun G => Equiv.ext fun w =>
          (mixed₁ Lk q).reads G _ _ w (e w)
        show step₁ (q.left H') = _
        unfold step₁
        congr 1
      unfold Mixed.co
      split
      · rename_i e
        rw [wp_map, wp_apply, Mixed.any, key _ fun w c e' => by simp [e] at e']
      · obtain ⟨H', e, hH⟩ := run_readAll (hh · s) M.D.toRight.toList
        rw [e, wp_sample, ex_pure, wp_map, wp_apply, key H' fun w c e' =>
          hH c (Finset.mem_toList.2 ((mixed₁ Lk q).dom w c e'))]
    have e₂ : ∀ q' (f : Unit × σ → _) φ, wp ((Mixed.ofQuery (D₂ := M.D.toRight) q').co hash g L s)
        f φ = f ((), s) (cquery (M := linkReg Lk M.left) L q' φ) := fun q' f φ => by
      rw [Mixed.co, if_pos (show ∀ w, (Mixed.ofQuery q').rgt w = none from fun _ => rfl), wp_map,
        wp_apply]; rfl
    refine ((wp_sim_map ..).trans (wp_run hash g _ _ _ _)).trans ?_
    simp only [xgame, wp_sim_map, wp_sim_bind, wp_mixed, e₁, e₂, callX, sim_ask, coX, co,
      wp_map, wp_apply]
    rw [step₂_left q H₂ fun _ => Classical.arbitrary _, step₃_left q H₂ fun _ => Classical.arbitrary _]
    simp only [Option.elim_some]
  · simp only [xstep, xgame, wp_sim_map]
    refine Eq.trans (congrArg (wp _ · ψ) ?_)
      (wp_algX (D₂ := M.D.toRight) hash g _ L s (fun a s φ => F (a.1, a.2, true) s φ) ψ)
    funext o φ
    rcases o with ⟨_ | a, t⟩
    · exact h ..
    · rfl
  · simp only [xstep, wp_sim_map, sim_ask, kstep, wp_coin, h₁, ex_pure]
    rfl
  · simp only [xstep, xgame, wp_sim_map]
    refine Eq.trans (congrArg (wp _ · ψ) ?_) ((wp_algX (D₂ := M.D.toRight) hash g _ L s
      (fun a s φ => F (a.1.2.map (wit v.1), a.2, a.1.1 == a.1.2.isSome) s φ) ψ).trans
      (congrArg (wp _ · ψ) ?_))
    · funext o φ
      rcases o with ⟨_ | a, t⟩
      · exact h ..
      · simp
    · funext o φ
      cases e : o.1.1 == o.1.2.isSome <;> simp [h]
  · simp only [xstep, xgame, wp_sim_map, sim_ask, kstep, wp_coin, sim_coin, wp_map]
    rfl

theorem wp_ends {B Z τ β : Type} [Fintype B] {RZ : Z → Type} {c : Comp Z RZ β} {E : β → Prop}
    (hc : c.Ends E) (k : ∀ z, τ → KProg B (RZ z × τ)) {f : β × τ → Vec B → ℝ≥0∞}
    (h : ∀ o φ, E o.1 → f o φ = 0) (t ψ) : wp (c.sim k t) f ψ = 0 := by
  induction hc generalizing t ψ with
  | pure a ha => exact h _ _ ha
  | query q c _ ih => rw [wp_sim_query]; simp only [ih, wp_zero]
  | sample p c _ ih => rw [wp_sim_sample]; simp only [ih, ex_const]

theorem ends_dead (A : Comp (XQry M R₂ Part X Y) (XAns RY (Option Wit)) α) (L) :
    (A.sim (xstep (Lk := Lk) r K wit) (L, false)).Ends fun o => o.2.2 = false := by
  induction A generalizing L with
  | pure a => exact .pure _ rfl
  | sample p c ih => exact .sample _ _ fun b => ih b L
  | query x c ih =>
    have : (xstep (Lk := Lk) (RY := RY) r K wit x (L, false)).Ends fun o => o.2.2 = false := by
      rcases x with (I | q) | (q | q) | v | y <;> refine Ends.bind' _ fun o => .pure _ ?_ <;>
        first | rfl | (cases o <;> rfl)
    refine this.bind ?_
    rintro ⟨a, L', _⟩ rfl
    exact ih a L'

theorem wp_xrun (hh : ∀ q s, (hash q).run g s = PMF.pure (H₂ q, s))
    (h₁ : ∀ q s, g (.inl q) s = PMF.pure (H₂ q, s))
    (A : Comp (XQry M R₂ Part X Y) (XAns RY (Option Wit)) α) (v : α × σ → ℝ≥0∞) (s L ψ) :
    wp ((A.sim (xstep (Lk := Lk) r K wit) (L, true)).sim (kstep hash g) s)
      (Quantum.out fun o => if o.1.2.2 then v (o.1.1, o.2) else 0) ψ =
    xval (A.simE (xgame Lk r K wit H₂ fun y => g (.inr y)) s) (·.elim 0 v) L ψ := by
  induction A generalizing s L ψ with
  | pure a => rfl
  | sample p c ih => exact ex_congr _ fun b _ => ih b s L ψ
  | query x c ih =>
    rw [sim_query, wp_sim_bind, wp_xstep r K wit hh h₁ x s L ψ (F := fun a s φ =>
      wp (((c a.1).sim (xstep (Lk := Lk) r K wit) a.2).sim (kstep hash g) s)
        (Quantum.out fun o => if o.1.2.2 then v (o.1.1, o.2) else 0) φ) fun a L s φ =>
      wp_ends (ends_dead r K wit (c a) L) _ (fun o φ e => by simp [Quantum.out, e]) ..]
    refine Eq.trans (congrArg (wp _ · ψ) ?_) (wp_sim_bind coX _ _ L _ ψ).symm
    funext o φ
    rcases o with ⟨_ | a, L'⟩
    · simp [Quantum.out]
    · exact ih ..

end Sylvanite.Nizk
