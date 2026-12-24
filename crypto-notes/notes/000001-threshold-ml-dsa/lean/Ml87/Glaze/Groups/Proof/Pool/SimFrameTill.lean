import Ml87.Glaze.Groups.Proof.Pool.SimTools
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimFrameTill` for keys on small groups.
/-! # Two programs under two hosts, and the values of the hosts below the upper layer -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
theorem Sim.members {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)}
    {Bad : σ → Prop} {Inv : σ → τ → Prop} (stays : Stays h Bad) {Γ : Setting} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    {f' : Party Γ.ρ → Prog Q' R' α} (c : ∀ l ∈ S, Sim h h' Bad Inv (f l) (f' l)) :
    Sim h h' Bad Inv (forMembers S d f) (forMembers S d f') := Sim.each stays fun l => by
  by_cases e : l ∈ S
  · simpa only [if_pos e] using c l e
  · simpa only [if_neg e] using Sim.pure d

variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ)
abbrev LowSt (Γ : Setting) := CoinSt Γ × BaseSt Γ
/-- The coins and the base of the last hybrid. -/
abbrev lowL := lower C true true true
/-- The oracles and resources of the simulator, for the caller `c`. -/
def lowR (c : Option (Party Γ.ρ)) := under (checkHost Qa Qs) (below ν C c)
def LowSt.Bad (a : LowSt Γ) : Prop := a.2.Bad
variable {ν}
theorem low_stays : Stays (lowL C) LowSt.Bad := fun y t ht => under_keeps (P := BaseSt.Bad) (base_stays C true true) y t ht
theorem lowL_keyed (x : KeyOp Γ) (a : LowSt Γ) :
    lawWith (lowL C) (keyed x) a = (keyHost C true x a.2.1).map fun r => (r.1, a.1, r.2, a.2.2) := by
  simp only [keyed, lawWith_call, lower, under, coinLayer, lawWith_map, base, PMF.map_comp]; rfl
theorem lowL_sec (x : SecOp Γ) (a : LowSt Γ) :
    lawWith (lowL C) (sec x) a = (secHost x a.2.2.1).map fun r => (r.1, a.1, a.2.1, r.2, a.2.2.2) := by
  simp only [sec, lawWith_call, lower, under, coinLayer, lawWith_map, base, PMF.map_comp]; rfl
theorem lowL_toss (x : TossOp Γ) (a : LowSt Γ) :
    lawWith (lowL C) (toss x) a = (tossHost true x a.2.2.2).map fun r => (r.1, a.1, a.2.1, a.2.2.1, r.2) := by
  simp only [toss, lawWith_call, lower, under, coinLayer, lawWith_map, base, PMF.map_comp]; rfl
theorem lowL_coin (x : CoinOp Γ) (a : LowSt Γ) : lawWith (lowL C) (coin x) a =
    (lawWith (base C true true) (coinLayer (R := Rest.Ans) C true (.inl x) a.1) a.2).map fun r => (r.1.1, r.1.2, r.2) :=
  lawWith_call ..
/-- A call of the session by a member, and one by the network. -/
theorem lowL_own (i) (x : Run Γ) (a : LowSt Γ) : lawWith (lowL C) (coin (.own i x)) a = (owning C i a.1 x).map fun r => (r.1, r.2, a.2) := by
  rw [lowL_coin]; simp only [coinLayer, lawWith_sample, PMF.map_comp]; rfl
theorem lowL_net (x : Late.Net Γ) (a : LowSt Γ) : lawWith (lowL C) (coin (.net x)) a =
    ((late Γ).net (· ∈ C) x a.1.coins).map fun r => (r.1, { a.1 with coins := r.2 }, a.2) := by
  rw [lowL_coin]; simp only [coinLayer, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
section
variable {σ : Type} (h : (x : Move (scheme Γ)) → σ → PMF (x.Reply × σ)) (z : Ora₂ Γ) (g : Stand Γ) (γ : σ)
theorem law_read : lawWith h (g.read False z) γ =
    (peek (g.table z) z.law).map fun v => ((v, { g with table := update g.table z (some v) }), γ) := by
  simp only [Stand.read, peek, if_false]
  rcases e : g.table z with _ | v
  · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]; rw [← e, update_eq_self]
theorem law_readHidden : lawWith h (g.read True z) γ =
    (peek (g.hidden z) z.law).map fun v => ((v, { g with hidden := update g.hidden z (some v) }), γ) := by
  simp only [Stand.read, peek, if_true]
  rcases e : g.hidden z with _ | v
  · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]; rw [← e, update_eq_self]
theorem law_call (c) (x : Late.Net Γ ⊕ Ask₂ Γ) : lawWith h (g.call ν C c x) γ =
    (ideal₂ (fun _ => ν) (late Γ) (· ∈ C) c x g.ideal).map fun r => ((r.1, { g with ideal := r.2 }), γ) := by
  simp only [Stand.call, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
end
theorem lowR_ora₂ (c) (z : Ora₂ Γ) (b : Stand Γ × Game₁ Γ) : lawWith (lowR ν C Qa Qs c) (ora₂ z) b =
    (lawWith (checkHost Qa Qs) (below ν C c (.inl (.inr (.inr z))) b.1) b.2).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem lowR_run₂ (i) (x : Run Γ) (b : Stand Γ × Game₁ Γ) : lawWith (lowR ν C Qa Qs (some i)) (run₂ x) b =
    ((late Γ).own (· ∈ C) i x b.1.ideal.1).map fun r => (r.1, { b.1 with ideal := (r.2, b.1.ideal.2) }, b.2) := by
  refine (lawWith_call ..).trans ((congrArg (PMF.map _) (law_call C _ b.1 b.2 (some i) (.inr (.inl x)))).trans ?_)
  simp only [ideal₂, Option.elim_some, PMF.map_comp]; rfl
/-- A call of the board, which the simulator passes on as the call `y`. -/
theorem lowR_post₂ (c) {x : Post Γ} (b : Stand Γ × Game₁ Γ) (e : below ν C c (.inr (.inr x)) b.1 = b.1.call ν C c (.inr (.inr x))) :
    lawWith (lowR ν C Qa Qs c) (post₂ x) b =
      (board (fun _ => ν) (· ∈ C) c x b.1.ideal.2).map fun r => (r.1, { b.1 with ideal := (b.1.ideal.1, r.2) }, b.2) := by
  refine (lawWith_call ..).trans ((congrArg (fun p => PMF.map _ (lawWith _ p _)) e).trans
    ((congrArg (PMF.map _) (law_call C _ b.1 b.2 c (.inr (.inr x)))).trans ?_))
  simp only [ideal₂, PMF.map_comp]; rfl

end Glaze.Game.Joined.Hybrid
