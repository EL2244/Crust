import Graupel.Keygen.Quantum.Proof.Early.Named
/-! # Both forms of the tosses, by Born's rule -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Classical Common _root_.Quantum Graupel.Keygen.Program.Quantum

theorem byBorn {Z : Type} {W : Z → Type} {S : Regs} {ψ : S.Basis → ℂ} {q d k : ℕ} (ν : (z : Z) → PMF (W z)) {t : Tree S Z W Prop} {p : Prog Z W Prop}
    (one : mass ψ = 1) (u : Plays (fun _ => false) (Law.Plain (fun _ => true) · k) ψ q d 0 p t) : ByBorn ν t ψ ((Env.random ν).Pr p) := by
  refine ⟨Lifting.tabled_random _ _, fun T => ?_⟩
  have e := Lifting.born _ _ _ _ _ _ T ⟨S, ψ, fun _ : Unit => t⟩ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) ⟨one, fun _ => u.caps⟩
  rw [Env.Pr, (Prog.Same.of_alike u.alike).env_law]
  refine congrArg ENNReal.toReal (.trans ?_ e)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
  rfl
theorem played : Played := fun P 𝒜 q d h u => by
  have side {Z : Type} {W : Z → Type} {k} (ν : (z : Z) → PMF (W z)) {g : (x : Call P) → State P → Prog Z W (x.Ans × State P)}
      (pw : Law.Pointwise (· matches .G _) (fun _ => true) k g) :
      ByBorn ν (under (𝒜.tree ()) g (.init P)) 𝒜.start ((Env.random ν).Pr (Prod.fst <$> (𝒜.shadow ()).serve g (.init P))) :=
    byBorn (q := q) (d := d) (k := 1 * k) ν u.1 ⟨shadow_serve (fun a _ => .ret a) (u.2 ()) (fun _ v => stays_plain pw v) _ _,
      caps_serve _ (u.2 ()) (fun _ s v => plain_served pw v s) _⟩
  refine ⟨side (k := 1) _ ?_, side (k := 2) _ ?_⟩ <;> rintro (x | _ | _ | _) z hx <;> try cases hx
  exacts [⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, ⟨look z x, Graupel.Keygen.Quantum.Early.plain_look z x, rfl⟩]
end MoulinUnaided.EngineWire.Tosses.Lifted
