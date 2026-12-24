import Sylvanite.Proof.Math.Passwords.Aided.Defs
import Sylvanite.Proof.Math.Passwords.BridgeOk
/-! Tools for the obligations `Fair` and `Linear` of any protocol. -/
namespace Sylvanite.Pw
open Final
open Sylvanite.Comp hiding pure
variable {G α β : Type} {RG : G → Type}

/-- Sets the flag of every session. -/
def flagged : Maps ℕ ℕ ℕ ℕ Tagged ℕ := ⟨id, (·, true), id⟩
/-- The calls of servers. -/
def serverPrice : Price := { gen := 1, corrupt := 1, eval := 1 }

/-- The count of Finalize, from the costs. -/
theorem fins_of_spa {P : α → Prop} {c : Acts G RG ℕ Tagged ℕ α} {n}
    (h : Spa { fin := 1 } (fun _ => 0) P c n) : SP Act.fins Act.tagged (fun _ => True) c n := by
  induction c generalizing n with
  | pure a => trivial
  | sample p k ih => exact fun b e => ih b (h b e)
  | query q k ih =>
    rcases q with _ | (_ | _ | _ | (_ | _ | _ | _ | _ | _)) | _
    case blind => exact ⟨h.1, fun r _ => ih r (h.2 r trivial)⟩
    all_goals exact ⟨h.1, fun r e => ih r (h.2 r e)⟩

/-- Counting keeps a game linear if it keeps the relation. -/
theorem Shaped.charged {g : Game G RG α} (Z : Shaped g) (τ : ∀ {K St SK}, ℕ → g.σ K St SK → g.σ K St SK) (fee : G → ℕ)
    (init : ∀ {K S SK}, Lin (K := K) (St := S) (SK := SK) Z.Rel {} g.init g.init)
    (step : ∀ {K S SK} q (s : g.σ K S SK) s' T, Z.Rel s s' T →
      Lin (fun o o' T' => o.1 = o'.1 ∧ Z.Rel o.2 o'.2 T') T (g.step q s) (g.step q s'))
    (tick : ∀ {K St SK K' St' SK'} (F : Maps K St SK K' St' SK') n s, τ n (Z.map F s) = Z.map F (τ n s))
    (tick' : ∀ {K St SK} n (s : g.σ K St SK), Z.held (τ n s) = Z.held s)
    (judge : ∀ {K St SK K' St' SK'} (F : Maps K St SK K' St' SK') a s, g.judge a (Z.map F s) = g.judge a s) :
    (g.charged τ fee).Linear := fun K S SK =>
  have t n (s : g.σ K S SK) s' T : Z.Rel s s' T → Z.Rel (τ n s) (τ n s') T := fun ⟨s₀, a, b, o⟩ =>
    ⟨τ n s₀, a ▸ tick .., b ▸ tick .., tick' n s₀ ▸ o⟩
  ⟨Z.Rel, init, fun q _ _ T h => step q _ _ T (t _ _ _ _ h), t, fun a _ _ _ ⟨s₀, e, e', _⟩ => by
    show g.judge _ _ = g.judge _ _
    rw [e, e', judge, judge]⟩

end Sylvanite.Pw
