import Common.Hops.Proof.LawVia
/-! # Plays: a winning probability of a game is the distribution of its code on lazy tables -/
noncomputable section
namespace Common.Hop
open Classical Function
open scoped ENNReal
variable {I Q α Z β : Type} {R : Q → Type} {V : Z → Type}

/-- Side oracles drawn as they are read are lazy tables. -/
theorem fixed_serve_keeps (ν : (z : Z) → PMF (V z)) (g : (e : Empty) → Nothing e) (p : Prog (Empty ⊕ Z) (Two Nothing V) β)
    (T : Tab V) : fixed g (p.serve (keeps ν) T) = lazyT ν (raise p) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with e | z
    · exact e.elim
    · show fixed g ((keeps ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2) = lazyT ν (.ask z fun r => raise (k r)) T
      cases h : T z with
      | some v =>
        rw [lazyT_ask_some _ h]
        simp only [keeps, h]
        exact ih v T
      | none =>
        rw [lazyT_ask_none _ h]
        simp only [keeps, h]
        show fixed g ((((fun v => (v, update T z (some v))) <$> sample (ν z)) : Prog Empty Nothing _) >>= _) = _
        rw [fixed_bind, fixed_map]
        simp only [sample]
        rw [show fixed g (.draw (ν z) .ret : Prog Empty Nothing (V z)) = ν z from PMF.bind_pure _, PMF.bind_map]
        exact congrArg _ (funext fun v => ih v _)
theorem fixed_aside (ν : (z : Z) → PMF (V z)) (g : (e : Empty) → Nothing e) (p : Prog (Empty ⊕ Z) (Two Nothing V) β) :
    fixed g (aside ν p) = lazy ν (raise p) fun _ => none := by
  rw [aside, fixed_map, fixed_serve_keeps, lazy_eq_map]
theorem chance_eq (Γ : Game I R α) (A : I → Prog Q R α) :
    Γ.chance A = (lazy Γ.ν (Γ.play A) (fun _ => none) true).toReal := by
  unfold Game.chance odds Layer.run
  rw [fixed_aside]
  unfold Game.play play
  simp only [raise_bind, raise_serve]
theorem chance_law (Γ : Game I R α) (A : I → Prog Q R α) {μ : PMF Bool} (h : lazy Γ.ν (Γ.play A) (fun _ => none) = μ) :
    Γ.chance A = (μ true).toReal := h ▸ chance_eq Γ A
theorem chance_congr {I' Q' α' : Type} {R' : Q' → Type} {Γ : Game I R α} {Γ' : Game I' R' α'} {A A'}
    (h : lazy Γ.ν (Γ.play A) (fun _ => none) = lazy Γ'.ν (Γ'.play A') fun _ => none) : Γ.chance A = Γ'.chance A' :=
  (chance_law Γ A h).trans (chance_eq Γ' A').symm
theorem plays : Plays := ⟨fun _ _ _ => ⟨raise_lower, lower_raise⟩, fun _ _ _ _ Γ A => chance_eq Γ A⟩
end Common.Hop
