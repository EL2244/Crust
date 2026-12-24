import Rime.Mldsa87.Proof.BoxFrontRel
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open Rime.Mldsa87.Tokens (Head Shown)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {H : Mat → PMF (Head ρ)} {serves : Mldsa87.Bound 13 → Prop}
theorem Ok.keep {s s₁ : Front ρ W (Kept ρ W)} {t} (ok : Ok serves s t) (hk : s₁.k = s.k) (hx : s₁.x.head = s.x.head)
    (hb : s₁.book = s.book) : Ok serves s₁ t :=
  ⟨hk ▸ ok.A, ok.served, fun θ h e => hx ▸ ok.heads θ h e, fun θ i S e => ok.lead θ i S (hb ▸ e),
    fun θ e => ok.fresh θ (hb ▸ e), fun θ e => hb ▸ ok.asked θ e, hb ▸ ok.book⟩
theorem rel_down {s₁ : Front ρ W (Kept ρ W)} {t} (h : s₁.lost = false → Ok serves s₁ t) : Rel serves s₁ (down s₁, t) :=
  ⟨fun e => .inl e, fun e => ⟨rfl, h e⟩⟩
def deepAns (live : Fin W.qC → Bool) : (x : Call ρ W) → D ρ W x.Reply
  | .f y => deep (.f y)
  | .gm h => deep (.gm h)
  | .ct tk mu => if live tk then (·.2) <$> deep (.entry tk mu) else pure 0
  | .digits tk mu k => if live tk then (·.1 k) <$> deep (.entry tk mu) else pure 0
  | .offset tk mu k => if live tk then (· k) <$> deep (.offsets tk mu) else pure (Classical.arbitrary _)
  | .tries | .deal _ | .commit .. | .ask .. | .askOff .. => pure none
  | .load .. | .activate .. => pure false
theorem eqv_oracle (g) (x : Call ρ W) (s : Front ρ W (Kept ρ W)) (t) (ok : Ok serves s t)
    (hx : ∀ i S, x ≠ .commit i S) (ha : ∀ n tk mu, x ≠ .ask n tk mu) (ho : ∀ n ct c, x ≠ .askOff n ct c)
    (hq : x ≠ .tries) (hd : ∀ img, x ≠ .deal img) (hl : ∀ i E, x ≠ .load i E) (hv : ∀ tk total lists, x ≠ .activate tk total lists) :
    Eqv Dead (Dead' serves) (Rel serves) (fixed g (holding C' true H serves x s))
      (fixed g (Law.nest (toTokens C').host (tok H) x (down s, t))) := by
  have e₁ : holding C' true H serves x s = (·, s) <$> deepAns (fun tk => (s.book.slots tk).isSome) x := by
    cases x with
    | ct tk mu | digits tk mu k | offset tk mu k => simp only [holding, common, deepAns] <;> split_ifs <;> rfl
    | f | gm => rfl
    | _ => simp_all
  have e₂ : Law.nest (toTokens C').host (tok H) x (down s, t) =
      (fun v => (v, down s, t)) <$> deepAns (fun tk => (s.book.slots tk).isSome) x := by
    cases x with
    | ct tk mu | digits tk mu k | offset tk mu k =>
      show _ <$> Prog.serve _ ((·, down s) <$> overTokens _ _) t = _
      simp only [overTokens, deepAns, show (down s).book = s.book from rfl] <;> split_ifs <;> rfl
    | f | gm => rfl
    | _ => simp_all
  rw [e₁, e₂, fixed_map, fixed_map]
  exact eqv_map fun _ _ => ⟨rfl, .inl (rel_down fun _ => ok)⟩
end Rime.Mldsa87.Box
