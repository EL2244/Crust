import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeRoundHear
/-! # A coin -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω ω₁ : Table c.p lock} {k : Notes c} {T T' : Tab c} {t t' : Trace c} {e : Entry c} {n : ℕ}
  {w : Where c} {B B' : Back c} {τ : Bool} {pk : Rho × Vec 6 Fq} {s s' : Rec c}

theorem round_front {z v} (h : cut z = 16) (g : Go D.u true (frontAt 16 z) t v t') : v = fun i : Fin 16 => D.O.values z.1 z.2 i := by
  rw [frontAt, dif_pos h] at g
  obtain ⟨f, g', rfl⟩ := go_map.1 g
  obtain rfl := (go_fresh.1 g').1 rfl
  funext i
  have a : i.val < 2 ^ 30 := by omega
  have b : i.val < cut z := by rw [h]; exact i.2
  simp only [Lot.O, oraclesOf, dif_pos a, Lot.g, lead, dif_pos b]
  rfl
/-- A coin of a batch, at the point of its name. -/
theorem round_coin {ρ V tag v rid} (g : Go D.u true (cached w (.inr (.coin (.inl (ρ, V), tag))) T) t (v, T') t')
    (hw : ∀ z a b, Go D.u true (w.coinIn V tag) a z b → z = coinPoint D T ρ rid V tag) (nm : RidIs D k ρ rid) (one : ∀ r, RidIs D k ρ r → r = rid)
    (prior : (∀ i, tag ≠ .coin i) → (priorCoin T ρ V).isSome) (ok : CoinsOk D k T) :
    (v = fun i : Fin 16 => D.O.values (coinPoint D T ρ rid V tag).1 (coinPoint D T ρ rid V tag).2 i) ∧ CoinsOk D k T' := by
  rcases go_cached.1 g with ⟨y, e, rfl, e', -⟩ | ⟨e, y, g', rfl, e'⟩
  · obtain ⟨r, h1, -, h3⟩ := ok _ _ _ _ e
    rw [e']; exact ⟨one r h1 ▸ h3, ok⟩
  have le := (cached_le g).1
  obtain ⟨z, t₁, g1, g2⟩ := go_bind.1 (show Go D.u true (w.coinIn V tag >>= frontAt 16) t _ t' from g')
  obtain rfl := hw _ _ _ g1
  have val := round_front (by cases tag <;> simp [cut, coinPoint, coinInput]) g2
  have keep {ρ' rid' V' tag'} (p : (∀ i, tag' ≠ .coin i) → (priorCoin T ρ' V').isSome) :
      coinPoint D T' ρ' rid' V' tag' = coinPoint D T ρ' rid' V' tag' ∧ ((∀ i, tag' ≠ .coin i) → (priorCoin T' ρ' V').isSome) := by
    have same (n : ∀ i, tag' ≠ .coin i) : priorCoin T' ρ' V' = priorCoin T ρ' V' := by
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (p n); exact (le _ _ hr).trans hr.symm
    refine ⟨?_, fun n => same n ▸ p n⟩
    cases tag' <;> simp only [coinPoint] <;> rw [same nofun]
  refine ⟨val, fun ρ' V' tag' v' h => ?_⟩
  by_cases m : (Oracle.coin (.inl (ρ', V'), tag') : Oracle c.p lock) = .coin (.inl (ρ, V), tag)
  · cases m
    rw [e', update_self] at h; cases h
    exact ⟨rid, nm, (keep (rid' := rid) prior).2, by rw [(keep prior).1]; exact val⟩
  · rw [e', update_of_ne m] at h
    obtain ⟨r, h1, h2, h3⟩ := ok _ _ _ _ h
    exact ⟨r, h1, (keep (rid' := r) h2).2, by rw [(keep h2).1]; exact h3⟩
theorem round_toss_coin {O key tag f} (h : (skel c e.t).run e.y.view = .coin tag f) : toss O key n e = (do
    let _ ← move (.toss (.inl n))
    let r ← move (.coin (.inl (e.rid, Input.hashed e.y.view), tag))
    pure ({ e with y := e.y.after [.coin r] }, some (coinInput e.y tag, r))) := by
  obtain ⟨_, hb, -⟩ := Plan.map_eq_coin ((blank_skel (O := O) (key := key) e).trans h)
  unfold toss
  rw [hb]
theorem round_toss_none {O key} (h : ∀ tag f, (skel c e.t).run e.y.view ≠ .coin tag f) : toss O key n e = pure (e, none) := by
  unfold toss
  split
  · rename_i tag f hb
    exact absurd ((blank_skel (O := O) (key := key) e).symm.trans (by rw [hb]; rfl)) (h _ _)
  · rfl
attribute [local irreducible] Helper.node Proc.signAt in
theorem round_toss (W : Steady.Places D.u τ Grows w) (sol : Solid ω B) (u₀ : Up (D.cor e) D.zero (tableOf ω B.C) n pk B.s e) {x}
    (h : Go D.u τ (serveT (serve ω w) (moves (toss blank D.zero n e)) B) t (x, B') t') :
    B'.C = B.C ∧ Grows t t' ∧ Solid ω B' ∧ ∃ y', x.1 = { e with y := y' } ∧
      ((y' = e.y ∧ B'.T = B.T ∧ ∀ tag f, (skel c e.t).run e.y.view ≠ .coin tag f) ∨ ∃ tag f r t₁, (skel c e.t).run e.y.view = .coin tag f ∧
        y' = e.y.after [.coin r] ∧ Go D.u τ (cached w (.inr (.coin (.inl (e.rid, Input.hashed e.y.view), tag))) B.T) t (r, B'.T) t₁) ∧
      ∀ C' pk, B.C.Le C' → Up (D.cor e) D.zero (tableOf ω C') n pk B.s e →
        Up (D.cor e) D.zero (tableOf ω C') n pk B'.s x.1 ∧ Moved n B.s B'.s [] := by
  rw [go_moves] at h
  by_cases coin : ∃ tag f, (skel c e.t).run e.y.view = .coin tag f
  swap
  · rw [round_toss_none fun tag f q => coin ⟨tag, f, q⟩] at h
    obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 h
    exact ⟨rfl, .refl _, sol, _, rfl, .inl ⟨rfl, rfl, fun tag f q => coin ⟨tag, f, q⟩⟩, fun _ _ _ u => ⟨u, .refl u.proc⟩⟩
  obtain ⟨tag, f, hs⟩ := coin
  rw [round_toss_coin hs] at h
  obtain ⟨sol', -, -, did⟩ := did_moves (by exact quiet_seq rfl fun _ => quiet_seq rfl fun _ => trivial) sol h
  obtain ⟨_, B₁, t₁, h1, h⟩ := serves_bind.1 h
  obtain ⟨r, B₂, t₂, h2, h⟩ := serves_bind.1 h
  obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 h
  obtain ⟨c1, g1⟩ := (go_back rfl rfl).1 (serves_call.1 h1)
  obtain ⟨c2, g2⟩ := (go_back rfl rfl).1 (serves_call.1 h2)
  obtain ⟨f', hn, -⟩ := Plan.map_eq_coin ((node_skel' (O := D.cor e) (key := D.zero) (ω := tableOf ω B.C) (pk := pk) e).trans hs)
  rw [show (answer H GyreHelped.expand slots (tableOf ω B.C) (.toss (.inl n)) B.s : Host c _) = _ from proc_step u₀.proc (.toss (.inl n))] at g1
  obtain ⟨y, g1, -⟩ := serves_map.1 g1
  unfold stepOf stepPlan at g1
  rw [hn] at g1
  dsimp only at g1
  rw [if_neg (by simp [procOf])] at g1
  obtain ⟨r₁, g1, -⟩ := serves_map.1 g1
  replace g1 := serves_call.1 g1
  obtain ⟨r₂, g3, q⟩ := serves_map.1 g2
  obtain rfl : r₂ = r := congrArg Prod.fst q
  obtain ⟨-, v, hv, rfl⟩ := cached_le g1
  rcases go_cached.1 (serves_call.1 g3) with ⟨v', hv', rfl, q1, rfl⟩ | ⟨no, -⟩
  swap
  · cases hv.symm.trans no
  obtain rfl := Option.some.inj (hv.symm.trans hv')
  refine ⟨c2.trans c1, steady_grows.back W _ _ _ _ _ _ (serves_call.1 h1), sol', _, rfl, .inr ⟨tag, f, _, _, hs, rfl, q1 ▸ g1⟩, fun C' pk le u => ?_⟩
  have d := did 0 B₂.T C' (.refl _) ((c2.trans c1) ▸ le)
  rw [← round_toss_coin (O := D.cor e) (key := D.zero) hs] at d
  obtain ⟨y', e1, -, -, u', m, -⟩ := toss_spec u d
  exact ⟨u', m⟩
end Refine.GyreHelpedBatch.Play.Hashed
