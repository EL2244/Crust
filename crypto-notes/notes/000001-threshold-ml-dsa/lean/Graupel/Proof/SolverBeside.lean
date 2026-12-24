import Common.Hops.Proof.LawComp
import Common.Hops.Proof.LawVal
import Graupel.Statement.Reductions.Lifting
import Quantum.Proof.BaseServe
open Common.Hop
noncomputable section
namespace Graupel.Proof.Solver
open Classical Function Common Quantum
open Common (Layer Game Sends onBelow Nothing)
open Common.Hop (Weigh raise)
variable {I Q α I' Q' α' Z β σ : Type} {R : Q → Type} {V : Z → Type} {o : Q → Bool}

theorem lazy_congr [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V α} (h : ∀ g, fixed g p = fixed g p') :
    lazy ν p (fun _ => none) = lazy ν p' fun _ => none := by
  ext a
  have point (μ : PMF α) : ∑' b, μ b * (if b = a then 1 else 0) = μ a := by
    rw [tsum_eq_single a fun b hb => by simp [hb]]; simp
  rw [← point, ← point]
  exact le_antisymm (averaged _ _ _ _ ν p p' _ _ fun g => by rw [h g]) (averaged _ _ _ _ ν p' p _ _ fun g => by rw [h g])

theorem chance_beside (Γ : Game I R α) (ν : (z : Z) → PMF (V z)) (P : I → Prog (Q ⊕ Z) (Two R V) α) :
    (beside Γ ν).chance P = Γ.chance fun i => aside ν (P i) := by
  refine congrArg odds ?_
  show aside (laws ν Γ.ν) (right (Γ.first ()) >>= fun y => (P y.1).serve (Γ.inner V) y.2 >>= fun r => right (Γ.last r.1 r.2)) = _
  rw [Layer.run, aside_down, aside_down, ← beside_none]
  refine (congrArg (Prog.bind · _) (down_bind ..)).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (down_bind ..)).symm)
  rw [down_right, Law.map_bind, Law.bind_assoc, Law.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  refine (congrArg (Prog.bind · _) (down_bind ..)).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (down_bind ..)).symm)
  rw [Law.bind_assoc, Law.bind_assoc, down_inner Γ ν _ fun r T => (down _ (right (Γ.last r.1 r.2)) T).bind fun r => .ret r.1,
    aside_down, Law.serve_bind, down_bind, Law.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  rw [down_right]
  exact Law.map_bind ..

theorem fixed_weigh (g : (z : Z) → V z) {f : Prog (Empty ⊕ Z) (Two Nothing V) β} {o' : Empty → Bool} {k m : ℕ}
    (w : Weigh o' k f m) : ∃ r, fixed g (raise f) = .pure r := by
  induction f generalizing m with
  | ret a => exact ⟨a, rfl⟩
  | draw p c ih => exact w.elim
  | ask y c ih =>
    rcases y with e | z
    · exact e.elim
    · exact ih (g z) (w.2 (g z))
theorem chance_still {P P' : I → Prog Q R α} (law : ∀ i (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s, Still o host →
    lawWith host (P i) s = lawWith host (P' i) s) (Γ : Game I R α) (h : Host o Γ) : Γ.chance P = Γ.chance P' := by
  obtain ⟨⟨c, pr⟩, count⟩ := h
  have still (g : (z : Γ.Z) → Γ.V z) : Still o fun x s => fixed g (raise (Γ.host x s)) := fun x s hx => by
    obtain ⟨f, e, w⟩ := pr x s hx
    obtain ⟨r, e'⟩ := fixed_weigh g (w 0)
    exact ⟨r, show fixed g (raise (Γ.host x s)) = _ by rw [e, raise_map, fixed_map, e', PMF.pure_map]⟩
  have le {P P' : I → Prog Q R α} (law : ∀ i (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s, Still o host →
      lawWith host (P i) s = lawWith host (P' i) s) :
      lazy Γ.ν (Γ.play P) (fun _ => none) true ≤ lazy Γ.ν (Γ.play P') (fun _ => none) true := by
    have := averaged _ _ _ _ Γ.ν (Γ.play P) (Γ.play P') indB indB fun g => by
      refine le_of_eq ((avg_true _).trans (Eq.trans ?_ (avg_true _).symm))
      refine ((fixes _ _ _ _ _ _ _ Γ.ν _ _ _ P).1 g).trans (Eq.trans ?_ ((fixes _ _ _ _ _ _ _ Γ.ν _ _ _ P').1 g).symm)
      exact congrArg _ (funext fun y => by rw [val, val, law _ _ _ _ (still g)])
    exact (avg_true _).symm.trans_le (this.trans_eq (avg_true _))
  rw [chance_eq, chance_eq, le_antisymm (le law) (le fun i σ host s u => (law i σ host s u).symm)]
theorem stands_of_law {ν : (z : Z) → PMF (V z)} {B : Attacker I (Q ⊕ Z) (Two R V) α} {P : I → Prog Q R α}
    (law : ∀ i (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s, Still o host →
      lawWith host (alone ν B i) s = lawWith host (P i) s) : Stands o ν B P :=
  ⟨law, fun Γ h => (chance_beside Γ ν _).trans (chance_still law Γ h)⟩

variable (host : (x : Q) → σ → PMF (R x × σ))
def drawing : (y : Q ⊕ Z) → σ → Prog Z V (Two R V y × σ)
  | .inl x, s => .draw (host x s) .ret
  | .inr z, s => .ask z fun v => .ret (v, s)
def fixing (g : (z : Z) → V z) : (y : Q ⊕ Z) → σ → PMF (Two R V y × σ)
  | .inl x, s => host x s
  | .inr z, s => .pure (g z, s)
theorem lazy_drawing (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) (T : Side V) :
    lazy ν (p.serve (drawing host) s) T = lawWith host (Prod.fst <$> down ν p T) s := by
  induction p generalizing s T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s T)
  | ask y k ih =>
    rcases y with x | z
    · exact congrArg (host x s).bind (funext fun r => ih r.1 r.2 T)
    · show lazy ν (.ask z fun v => (k v).serve (drawing host) s) T = _
      cases e : T z with
      | some v => rw [lazy_ask_some _ e, down_some _ k e]; exact ih v s T
      | none => rw [lazy_ask_none _ e, down_none _ k e]; exact congrArg (ν z).bind (funext fun v => ih v s _)
theorem fixed_drawing (g : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    fixed g (p.serve (drawing host) s) = lawWith (fixing host g) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask y k ih =>
    rcases y with x | z
    · exact congrArg (host x s).bind (funext fun r => ih r.1 r.2)
    · exact (ih (g z) s).trans (PMF.pure_bind (g z, s) fun r => lawWith (fixing host g) (k r.1) r.2).symm
theorem law_aside [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog (Q ⊕ Z) (Two R V) α} (hs : Still o host)
    (s : σ) (law : ∀ h : (y : Q ⊕ Z) → σ → PMF (Two R V y × σ), Still (oracles o) h → lawWith h p s = lawWith h p' s) :
    lawWith host (aside ν p) s = lawWith host (aside ν p') s := by
  rw [aside, aside, serve_keeps, serve_keeps, ← lazy_drawing, ← lazy_drawing]
  refine lazy_congr ν fun g => ?_
  rw [fixed_drawing, fixed_drawing]
  refine law _ ?_
  rintro (x | z) t hx
  exacts [hs x t hx, ⟨g z, rfl⟩]
end Graupel.Proof.Solver
