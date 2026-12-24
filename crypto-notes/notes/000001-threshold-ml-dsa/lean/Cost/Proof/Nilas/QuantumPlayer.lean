import Cost.Statement.Nilas
/-! # The player of the shadow of a quantum adversary is the shadow of a quantum player -/
noncomputable section
namespace Cost.Nilas.Through
open Classical Common _root_.Nilas Quantum
variable {Q α β : Type} {R R' : Q → Type} {S : Regs} (u : (x : Q) → R' x → R x)
def through (p : Prog Q R α) : Prog Q R' α := p.via fun x => u x <$> call x
theorem through_bind (p : Prog Q R α) (f : α → Prog Q R β) : through u (p.bind f) = (through u p).bind fun a => through u (f a) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext fun r => ih _)
theorem through_each : ∀ (n : ℕ) (f : Fin n → Prog Q R α), through u (each n f) = each n fun i => through u (f i)
  | 0, _ => rfl
  | n + 1, f => by
    refine (through_bind u _ _).trans (congrArg _ (funext fun a => (through_bind u _ _).trans ?_))
    rw [through_each n]; rfl
theorem shadow_tree : ∀ (t : Tree S Q R α) ψ, (reading u t).shadow ψ = through u (t.shadow ψ)
  | .ret _, _ => rfl
  | .draw _ k, ψ => congrArg _ (funext fun b => shadow_tree (k b) ψ)
  | .ask x k, ψ => congrArg _ (funext fun r => shadow_tree (k (u x r)) ψ)
  | .act _ op k, ψ => congrArg _ (funext fun o => shadow_tree (k o) _)
  | .layer l f k, ψ => by
    have e : every (fun x => through u (f x)) = through u (every f) := by
      refine Eq.symm ((through_bind u _ _).trans ?_)
      rw [through_each]; rfl
    refine Eq.trans ?_ (through_bind u _ _).symm
    rw [← e]
    exact congrArg _ (funext fun v => shadow_tree k _)
theorem plain_through {o : Q → Bool} : ∀ {p : Prog Q R α} {j}, Law.Plain o p j → Law.Plain o (through u p) j
  | .ret _, _, h => h
  | .draw .., _, h => h
  | .ask _ _, _, h => ⟨h.1, h.2.1, fun _ => plain_through (h.2.2 _)⟩
theorem caps_tree {o : Q → Bool} {j} : ∀ (t : Tree S Q R α) {q d h}, t.Caps o (Law.Plain o · j) q d h → (reading u t).Caps o (Law.Plain o · j) q d h
  | .ret _, _, _, _, c => c
  | .draw _ k, _, _, _, c => fun b hb => caps_tree (k b) (c b hb)
  | .ask _ k, _, _, _, c => ⟨c.1, fun _ => caps_tree (k _) (c.2 _)⟩
  | .act _ _ k, _, _, _, c => ⟨c.1, fun i => caps_tree (k i) (c.2 i)⟩
  | .layer _ _ k, _, _, _, c => ⟨fun x => plain_through u (c.1 x), c.2.1, c.2.2.1, caps_tree k c.2.2.2⟩
variable {P : Params} {L : ℕ}
theorem quantum_players (A : Attacker ((Rho × Mat) × List (stock L).PK) (Move P (stock L)) Move.Reply (Output (stock L))) :
    (quantumPlayer A).shadow = player A.shadow ∧ ∀ o j q d h, A.Caps o j q d h → (quantumPlayer A).Caps o j q d h :=
  ⟨funext fun i => shadow_tree unseen (A.tree i) A.start, fun _ _ _ _ _ c => ⟨c.1, fun i => caps_tree unseen _ (c.2 i)⟩⟩
theorem claim : QuantumPlayers := fun _ _ A => quantum_players A
end Cost.Nilas.Through
