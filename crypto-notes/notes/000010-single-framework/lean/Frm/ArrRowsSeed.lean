import Frm.ArrRows
namespace Frm.Arr
open Comp Lean.Grind

section
variable {K Pb In Sl X O HX HY A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O]
/-- x for an activation of a party, 0 for a call at the MPC layer, y for a call of H. -/
def tri {N M : Type} (x y : Nat) : N ⊕ (M ⊕ HX) → Nat := Sum.elim (fun _ => x) (Sum.elim (fun _ => 0) fun _ => y)
/-- The same on the adversary's interface of the system that a configuration names. -/
def weigh : (a : Arr) → (w : World a) → (E : Env a K X O) → (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) → (uY : List HY) →
    (S : Src (Fin a.N) Pb X A C) → (D : Src (Fin a.N) Pb (Fin a.N → X) A' C') → ∀ τ G, Nat → Nat → (build a w E Γ uY S D τ G).A' → Nat
  | ⟨_, .echo, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _ => tri
  | ⟨_, .late, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _ => tri
  | ⟨_, .quorum _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _ => tri
  | ⟨_, .sum, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _ => tri
  | ⟨_, .gated, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _ => tri
theorem cost_below {N D M M' B B' : Type} (σ : Simu M B M' B') (x y : Nat) {c : N ⊕ (M' ⊕ HX) → Nat} (h : ∀ q, c q = tri x y q) :
    ((σ.left HX HY).right N D).Cost (tri x y) c :=
  Simu.Cost.right _ (Simu.Cost.left _ (fun t q => by
    rw [show (fun m => c (.inr (.inl m))) = fun _ => 0 from funext fun _ => h _]; exact budget_zero _ _)
    fun _ => Nat.le_of_eq (h _)) fun _ => Nat.le_of_eq (h _)
/-- **Calls of the simulator of a configuration with openings**: for each activation at most L calls of H, one bind and one opn. -/
theorem build_cost {a : Arr} (h1 : a.form ≠ .sum) (h2 : a.form ≠ .gated) (w : World a) (E : Env a K X O)
    {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (uY : List HY) (S : Src (Fin a.N) Pb X A C)
    (D : Src (Fin a.N) Pb (Fin a.N → X) A' C') (τ G) (h b o : Nat) :
    (build a w E Γ uY S D τ G).σ.Cost (weigh a w E Γ uY S D τ G (h * L + (b + o)) h) (iCost h b o fun _ => 0) := by
  obtain ⟨c, f, e, N, T, g, f', e', m, out⟩ := a
  cases f with
  | echo =>
    exact (cost_below _ _ _ fun q => by rcases q with _ | (_ | _) | _ <;> rfl).comp (simRun_cost hL _ _ h b o fun _ => 0)
  | late =>
    exact (cost_below _ _ _ fun q => by rcases q with _ | (_ | _ | _) | _ <;> rfl).comp (Late.sim_cost hL _ _ _ h b o fun _ => 0)
  | quorum v =>
    exact (cost_below _ _ _ fun q => by rcases q with _ | (_ | _ | _) | _ <;> rfl).comp (Late.sim_cost hL _ _ _ h b o fun _ => 0)
  | sum => exact absurd rfl h1
  | gated => exact absurd rfl h2
end

section
open Frm.Sig
variable {K X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
theorem seeded_fits {a : Arr} (ho : a.cls.once = true) (hd : a.cls.depthOne = false) : Fits a K (Lin K) (seeded S) :=
  ⟨ho.symm, fun h => absurd (hd.symm.trans h) nofun, fun s p m vs => by
    unfold seeded; dsimp only; split
    · intro φ e; cases e
      exact ⟨fun _ _ r => Prod.ext (zero_lin r) rfl, fun _ _ h => by rw [h (2 * s + 2) (by simp)]⟩
    · intro y φ e; cases e
      refine ⟨fun u v r => Prod.ext (zero_lin r) ?_, fun _ _ h => by
        rw [h (2 * s + 2) (by simp), h (2 * s + 1) (by simp), h 0 (by simp)]⟩
      have := three_lin (K := K) (u (2 * s + 1)) (u (2 * s + 2)) (u 0) (v (2 * s + 1)) (v (2 * s + 2)) (v 0) 1 (S.chal y) r
      simp only [Mod.one_smul] at this
      exact this
    · exact fun _ e => (nomatch e), rfl⟩
def hashes {Pt A : Type} (c : A → Nat) : SH Pt In HX ⊕ A → Nat | .inl (.hash _) => 1 | .inl _ => 0 | .inr x => c x
end
end Frm.Arr
