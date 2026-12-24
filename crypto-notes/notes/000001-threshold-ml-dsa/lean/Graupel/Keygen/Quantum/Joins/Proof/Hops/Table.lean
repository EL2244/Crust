import Graupel.Keygen.Quantum.Joins.Statement.Late
import Graupel.Keygen.Quantum.Proof.Acts
/-! # A table in the state of a host, against private oracles -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Common _root_.Graupel.Keygen.Joins
section
variable {Q Q' Z α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
  {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {g : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)} (φ : τ → Tab V → σ)
/-- The host h keeps in its state the table of the oracles that g calls. -/
theorem serve_table (step : ∀ x t T, h x (φ t T) = (fun r => (r.1.1, φ r.1.2 r.2)) <$> (g x t).serve (keeps ν) T) (p : Prog Q R α) (t T) :
    p.serve h (φ t T) = (fun r => (r.1.1, φ r.1.2 r.2)) <$> (p.serve g t).serve (keeps ν) T := by
  rw [serve_serve_pair, Functor.map_map]
  exact (serve_abs (fun u : τ × Tab V => φ u.1 u.2) (fun x u => by rw [step, Functor.map_map]) p (t, T)).symm
theorem aside_table (step : ∀ x t T, h x (φ t T) = (fun r => (r.1.1, φ r.1.2 r.2)) <$> (g x t).serve (keeps ν) T)
    {l : α → σ → Prog Q' R' β} {l' : α → τ → Prog (Q' ⊕ Z) (Two R' V) β}
    (last : ∀ a t T, l a (φ t T) = Prod.fst <$> (l' a t).serve (keeps ν) T) (p : Prog Q R α) (t) :
    (p.serve h (φ t fun _ => none) >>= fun r => l r.1 r.2) = aside ν (p.serve g t >>= fun r => l' r.1 r.2) := by
  rw [serve_table ν φ step, bind_map_left, aside, serve_seq, _root_.map_bind]
  exact congrArg _ (funext fun r => last ..)
/-- A step that reads no private oracle and leaves the table as it is. -/
theorem step_up {x t T} {p : Prog Q' R' (R x × τ)} (e : h x (φ t T) = (fun r => (r.1, φ r.2 T)) <$> p) :
    h x (φ t T) = (fun r => (r.1.1, φ r.1.2 r.2)) <$> (up p).serve (keeps ν) T := by rw [keeps_up, Functor.map_map, e]
/-- A translation of the calls below may stand inside or outside the table. -/
theorem via_keeps (r : (x : Q) → Prog Q' R' (R x)) (p : Prog (Q ⊕ Z) (Two R V) α) (T) : (p.serve (keeps ν) T).via r =
    (p.via fun | .inl x => up (r x) | .inr z => (.ask (.inr z) .ret : Prog (Q' ⊕ Z) (Two R' V) _)).serve (keeps ν) T := by
  rw [via_serve, serve_via]
  congr 1; funext x T
  rcases x with x | z
  · rw [keeps_up]; simp only [keeps, via_map]; exact congrArg _ (bind_pure (r x))
  · rcases e : T z with _ | v <;> simp only [keeps, e, Prog.serve] <;> rfl
end
/-- A marked move of a game that answers as Answers asks is a routine that leans, under each naming n of the oracles of signing by one marked call. -/
theorem Answers.leans {O D α Q' : Type} {RO : O → Type} {R' : Q' → Type} {F : Later O RO D α} {ρ : Routing O RO} (u : Answers F ρ) {o' : Q' → Bool}
    (n : Oracle → Q') (m : (z : Oracle) → R' (n z) → z.Ans) (mark : ∀ z, o' (n z)) (x s) (hx : F.isOracle x) :
    ∃ f, Leans o' f 1 ∧ ((F.answer x s).via ρ.route).via (fun | .inl z => up (.ask (n z) fun y => .ret (m z y)) | .inr z => .ask (.inr z) .ret) =
      (·, s) <$> (f : Prog (Q' ⊕ ρ.Z) (Two R' ρ.V) _) := by
  obtain ⟨f, a, e⟩ := u x s hx
  refine ⟨_, ?_, by rw [e, via_map]⟩
  rcases f with b | _ | ⟨z, k⟩
  · trivial
  · exact a.elim
  have last (y) : ∃ b, k y = .ret b := by
    have := a.2.2 y
    generalize k y = p at this
    rcases p with b | _ | _
    exacts [⟨b, rfl⟩, this.elim, absurd this.2.1 (lt_irrefl 0)]
  choose b hb using last
  obtain rfl : k = fun y => .ret (b y) := funext hb
  rcases z with z | z
  exacts [⟨mark z, fun y => ⟨_, rfl⟩⟩, ⟨one_pos, fun _ => trivial⟩]
end Graupel.Keygen.Quantum.Joins
