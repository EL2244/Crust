import Sylvanite.Spec.Passwords.ArgonThief
import Sylvanite.Proof.Math.Passwords.Yard.PlaysKit
import Sylvanite.Proof.Math.Passwords.ArgonMean
import Sylvanite.Proof.Math.Passwords.Aided.Mid
/-! A layer that asks the game for Argon2id. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model
open Sylvanite.Comp hiding pure
variable {Leak G G' K St SK α β γ δ : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}

theorem Cast.argued_adv (C : Cast G RG G' RG') (T : Scheme Bytes H Leak) (hard hard') (A : Adv M Leak _ _ α) :
    C.argued.adv T hard A = C.argued.adv T hard' A := by
  have : C.argued.handler (M := M) T hard = C.argued.handler T hard' := by
    funext q s
    rcases q with q | (q | a) | q
    · rfl
    · simp only [Cast.handler, Cast.argued, sim_subst]
      congr 2; funext a s
      rcases a with _ | (_ | _ | _ | _) | _ <;> rfl
    · rfl
    · rfl
  rw [Cast.adv, Cast.adv, Cast.raw, Cast.raw, this]

/-- The same calls, on the answers that fit. -/
inductive Twofold (Ψ : α → β → Prop) : Hushed K St SK α → Hushed K St SK β → Prop
  | pure {a b} : Ψ a b → Twofold Ψ (.pure a) (.pure b)
  | sample {ι : Type} (p : PMF ι) {k k'} : (∀ r ∈ p.support, Twofold Ψ (k r) (k' r)) → Twofold Ψ (.sample p k) (.sample p k')
  | query (c) {k k'} : (∀ r, c.fit r → Twofold Ψ (k r) (k' r)) → Twofold Ψ (.query (.inl c) k) (.query (.inl c) k')
  | again (x) {k k'} : (∀ r, Twofold Ψ (k r) (k' r)) → Twofold Ψ (.query (.inr x) k) (.query (.inr x) k')

namespace Twofold
variable {Φ : α → β → Prop} {Ψ : γ → δ → Prop}
theorem bind {c : Hushed K St SK α} {c'} (h : Twofold Φ c c') {f f'} (hf : ∀ a b, Φ a b → Twofold Ψ (f a) (f' b)) :
    Twofold Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | sample p _ ih => exact .sample p ih
  | query c _ ih => exact .query c ih
  | again x _ ih => exact .again x ih
theorem of_bis {p : Hon K St SK α} {p'} (h : Bis Φ p p') : Twofold Φ (aloud p) (aloud p') := by
  induction h with
  | pure h => exact .pure h
  | query q _ ih => exact .query q fun r _ => ih r
  | sample p _ ih => exact .sample p fun r _ => ih r
theorem of_again {x k} {l : Hushed K St SK β} (h : Twofold Φ (.query (.inr x) k) l) :
    ∃ k', l = .query (.inr x) k' ∧ ∀ r, Twofold Φ (k r) (k' r) := by
  cases h with | again _ f => exact ⟨_, rfl, f⟩
end Twofold

theorem Echo.tw {Φ : α → β → Prop} {Ψ : β → γ → Prop} {c : Hon K St SK α} {h} (e : Echo Φ c h) :
    ∀ {l}, Twofold Ψ h l → Echo (fun a z => ∃ b, Φ a b ∧ Ψ b z) c l := by
  induction e with
  | pure x => intro l f; cases f; exact .pure ⟨_, x, ‹_›⟩
  | sample p _ ih => intro l f; cases f with | sample _ f => exact .sample p fun r e => ih r e (f r e)
  | query q _ ih => intro l f; cases f with | query _ f => exact .query q fun r e => ih r e (f r e)
  | extra q s _ ih => intro l f; cases f with | query _ f => exact .extra q s fun r e => ih r e (f r e)
  | again pk kref _ ih =>
    intro l f
    cases f with | query _ f =>
    rename_i k'
    choose k'' e y using fun r => (f r trivial).of_again
    obtain rfl : k' = _ := funext e
    exact .again pk kref (k' := k'') fun r => ih r (y r r)

/-- `E d s t`: `t` has counted at least `d` less than `s`. -/
structure Game.Trails (g : Game G RG α) (mild : G → Prop) (K St SK : Type) where
  E : ℕ → g.σ K St SK → g.σ K St SK → Prop
  refl : ∀ s, E 0 s s
  charge : ∀ {s t} n, E 0 s t → E n (g.tick n s) t
  pay : ∀ {d s t}, E (d + 1) s t → E d s (g.tick 1 t)
  drop : ∀ {d s t}, E d s t → E 0 s t
  step : ∀ {d s t} q, d = 0 ∨ mild q → E d s t → Bis (fun o o' => o.1 = o'.1 ∧ E d o.2 o'.2) (g.step q s) (g.step q t)
  judge : ∀ {s t} a, E 0 s t → g.judge a s → g.judge a t

variable {g : Game G RG α} {mild : G → Prop} (L : g.Trails mild K St SK)

open Classical in
theorem trail_route {P : γ → Prop} (p : Acts G RG K St SK γ) : ∀ {n d s t}, Spa { hard := 1 } (fun _ => 0) P p n → n ≤ d →
    (n = 0 ∨ Spa {} (fun q => if mild q then 0 else 1) (fun _ => True) p 0) → L.E d s t →
    Twofold (fun o o' => o.1 = o'.1 ∧ P o.1 ∧ L.E 0 o.2 o'.2) (p.sim (Act.over g) s)
      ((p.subst Act.route).sim (Act.over g.exposed) t) := by
  induction p with
  | pure a => exact fun x _ _ e => .pure ⟨rfl, x, L.drop e⟩
  | sample p k ih => exact fun x z u e => .sample p fun b h => ih b (x b h) z (u.imp_right (· b h)) e
  | query a f ih =>
    intro n d s t x z u e
    have u' b (h : a.fit b) : n - Act.weight { hard := 1 } (fun _ => 0) a = 0 ∨
        Spa {} (fun q => if mild q then 0 else 1) (fun _ => True) (f b) 0 :=
      u.imp (by omega) fun y => by simpa using y.2 b h
    rw [subst_query, sim_query]; erw [sim_bind]
    cases a with
    | game q =>
      obtain ⟨d', z, m, e⟩ : ∃ d', n ≤ d' ∧ (d' = 0 ∨ mild q) ∧ L.E d' s t := by
        rcases u with rfl | y
        · exact ⟨0, le_rfl, .inl rfl, L.drop e⟩
        · exact ⟨d, z, .inr (by by_contra h; simpa [Act.weight, h] using y.1), e⟩
      simp only [Act.route, Act.over, bind_map_left]
      erw [over_game, bind_map_left]
      refine (Twofold.of_bis (bis_tally₂ (L.step q m e) 0)).bind ?_
      rintro ⟨⟨a, s'⟩, m⟩ ⟨⟨_, t'⟩, _⟩ ⟨⟨rfl, e⟩, rfl⟩
      exact ih _ (x.2 _ trivial) (by omega) (u' _ trivial) e
    | again pk kref => exact .again _ fun b => ih _ (x.2 _ trivial) (by omega) (u' _ trivial) e
    | own c =>
      rcases c with _ | _ | ⟨c, y, v⟩ | _
      case hard =>
        have : 1 ≤ n := x.1
        obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        exact .query (.hard c y v) fun b h => ih _ (x.2 _ h) (show n - 1 ≤ d by omega) (u' _ h) (L.pay e)
      all_goals exact .query _ fun b h => ih _ (x.2 _ h) (by omega) (u' _ h) e

open Classical in
/-- The charge for a call pays for the layer's calls of Argon2id. -/
def Cast.Echoes.argued {C : Cast G RG G' RG'} {m : Game G' RG' α} (P : C.Echoes m g K St SK)
    (τ : ∀ {K St SK}, ℕ → m.σ K St SK → m.σ K St SK) (fee : G' → ℕ)
    (hτ : ∀ n s w t, P.R s w t → P.R (τ n s) w (g.tick n t)) (c : C.Costs { hard := 1 } (fun _ => 0) fee K St SK)
    {y} (c' : C.Costs {} (fun q => if mild q then 0 else 1) y K St SK) (hy : ∀ q, fee q = 0 ∨ y q = 0) :
    C.argued.Echoes (m.charged τ fee).exposed g.exposed K St SK where
  R s w t := ∃ u, P.R s w u ∧ L.E 0 u t ∧ c.I w ∧ c'.I w
  init := let ⟨s, t, a, b, r⟩ := P.init; ⟨s, t, a, b, t, r, L.refl _, c.init, c'.init⟩
  tick _ _ := rfl
  judge a _ _ _ := fun ⟨_, r, e, _⟩ x => L.judge a e (P.judge a _ _ _ r x)
  step := by
    rintro (q | a) s w t ⟨u, r, e, i, i'⟩
    · have y := c'.step q w i'
      refine ((P.step q _ w _ (hτ (fee q) _ _ _ r)).tw (trail_route L _ (P := fun o => c.I o.2 ∧ c'.I o.2)
        (((c.step q w i).and y).mono (fun _ => id) le_rfl) le_rfl
        ((hy q).imp_right fun z => (z ▸ y).mono (fun _ _ => trivial) le_rfl) (L.charge _ e))).mono ?_
      rintro _ ⟨_, _⟩ ⟨⟨_, _⟩, ⟨a, b⟩, rfl, x, z⟩
      exact ⟨a, _, b, z, x⟩
    · exact .query (.hard ..) fun _ _ => .pure ⟨rfl, _, hτ 1 _ _ _ r, L.pay (L.charge 1 e), i, i'⟩

theorem Cast.Costs.route {a : Price} {x : G → ℕ} {z : ℕ} {P : γ → Prop} {p : Acts G RG K St SK γ} {n}
    (h : Spa { a with hard := z } x P p n) : Spa a (Sum.elim x fun _ => z) P (p.subst Act.route) n := by
  refine SP.subst (fun b => ?_) h
  rcases b with _ | (_ | _ | _ | (_ | _ | _ | _ | _ | _)) | _
  case hard => exact (Spa.game ..).map (fun _ _ => trivial) le_rfl
  all_goals exact SP.ask _

/-- Each call of Argon2id weighs `z`. -/
def Cast.Costs.argued {C : Cast G RG G' RG'} {a : Price} {x y} {z : ℕ} (c : C.Costs { a with hard := z } x y K St SK) :
    C.argued.Costs a (Sum.elim x fun _ => z) (Sum.elim y fun _ => z) K St SK where
  I := c.I
  init := c.init
  step
    | .inl q, w, i => Cast.Costs.route (c.step q w i)
    | .inr _, _, i => (Spa.game ..).map (fun _ _ => i) le_rfl

end Sylvanite.Pw
