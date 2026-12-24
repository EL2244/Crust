import Fips204.ReadsOn.Proof.Tools
/-! Longer answers, and games from code with one count for each step. -/
noncomputable section
namespace ReadsOn
open Common Common.Hop Classical
variable {I Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-- The first 256 of L uniform bytes are uniform. -/
theorem unif_first {L : ℕ} (h : 256 ≤ L) : (unif (Fin L → Fin 256)).map (fun o (i : Fin 256) => o (i.castLE h)) = unif Out := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← Ladder.unif_fst (α := Out) (β := Fin k → Fin 256), ← unif_map_equiv (Fin.appendEquiv 256 k).symm, PMF.map_comp]
  rfl
/-- A game that answers an oracle call by one call, and makes at most w calls of H in each other step. -/
theorem within_on (H : HashAt ν) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {o : Q → Bool}
    {w N : ℕ} {v : Gains} {A : I → Prog Q R α}
    (one : ∀ x, o x → ∃ (z : Z) (u : V z → R x), ∀ s, lower (h x s) = .ask (.inr z) fun r => .ret (u r, s))
    (first : Law.Calls H.isH f w) (step : ∀ x s, ¬ o x → Law.Calls H.isH (h x s) w) (last : ∀ a s, Law.Calls H.isH (l a s) w)
    (b : v.Bounds o A) (n : Sends o A N) :
    WithinGames (Game.on ν f h l) H o A ((Game.on ν f h l).chance A + max 0 (v.search 1 (w * (N + 2)) (1 / 2 ^ 425))) := by
  refine within_gains (Γ := Game.on ν f h l) H (fun x s e => ?_) b ((owns _ _ _ _ _ _ _ _ (Game.on ν f h l) o _ A N n).1 (fun _ => True) w
    ⟨fun _ => spends_of (calls_lowered first) (leaves_true _), fun x s e _ => spends_of (calls_lowered (step x s e)) (leaves_true _),
      fun a s _ => calls_lowered (last a s)⟩) le_rfl
  obtain ⟨z, u, e⟩ := one x e
  exact ⟨.ask (.inr z) fun r => .ret (u r), e s, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end ReadsOn
