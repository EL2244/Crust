import Nunatak.Engine.Proof.Delivers.BesideDone
/-! # A false coin and a false end are refused

Up to the body that holds the changed value the exchange is the honest one. The true value meets the honest signer's test
there, so the changed value does not. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

/-- Signer `m` shows coin `k` in body `T + 1 - m + 2 k` of the exchange, and in no earlier one. -/
def CoinTurn (T m k : ℕ) : Prop :=
  (T + 1 - m + 2 * k) % 2 = m ∧ (turn T (T + 1 - m + 2 * k)).1.c = k ∧
  Cnt.Coin T (turn T (T + 1 - m + 2 * k)).1 (turn T (T + 1 - m + 2 * k)).2 ∧
  ∀ k' < T + 1 - m + 2 * k, k' % 2 = m → (turn T k').1.c = k → ¬ Cnt.Coin T (turn T k').1 (turn T k').2
instance (T m k : ℕ) : Decidable (CoinTurn T m k) := by unfold CoinTurn; infer_instance
theorem coinTurn_short : ∀ m < 2, ∀ k < 5, CoinTurn 15 m k := by decide +kernel
theorem coinTurn_long : ∀ m < 2, ∀ k < 5, CoinTurn 31 m k := by decide +kernel
attribute [local irreducible] Ex.tr Ex.trc turn Ex.T

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)
theorem who_iff (k : ℕ) (j : Signer) : who k = j ↔ k % 2 = j.val := by
  rw [who_eq]
  rcases signer_cases j with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
theorem bodyCount_eq (e : Ex F M) (j : Signer) : bodyCount e.rq.plan j = (e.T + 13) / 2 - j.val := by
  rw [show e.T = if 0 < e.rq.plan.fresh then 31 else 15 from (e.total_eq 0).symm.trans (total_cases (e.I 0)), bodyCount]
  split <;> rfl
theorem body_coin (e : Ex F M) (k : ℕ) : (e.body o k).coin.isSome ↔ Cnt.Coin e.T (turn e.T k).1 (turn e.T k).2 := by
  rw [Ex.body, next_coin, ← e.cnt_tr₁ o, ← e.cnt_tr₂ o, ← e.total_eq (who k)]
  refine Iff.trans ?_ (sendsCoin_iff (e.I (who k)) (e.at' (who k) (e.tr o k).1 (e.tr o k).2))
  split <;> simp [*]
theorem body_fin (e : Ex F M) {k : ℕ} (hk : k ≤ e.T + 11) : (e.body o k).fin.isSome ↔ e.T + 10 ≤ k := by
  rw [← (e.turn_at hk).2.2.2.2.2.2.1, Ex.body, next_fin, ← e.cnt_tr₁ o, ← e.cnt_tr₂ o]
  refine Iff.trans ?_ (sendsEnd_iff (e.at' (who k) (e.tr o k).1 (e.tr o k).2))
  split <;> simp [*]

namespace Ctx
variable [EarlyRule] {G : Ctx F M} (W : World) {me : Signer} {rq : Request} {sd : Sid}
/-- The change first touches body `k`, which the honest signer then refuses. -/
theorem on_first_change (K : Known) (hG : G.c = ⟨rq.plan.roles (roleOf me), true⟩) (ok : rq.plan.Ok) {change : Change F M}
    (hs : Shapely (change (G.liar me rq sd))) {k : ℕ} (hk : who k = me) (hT : k ≤ (G.exTrue o rq sd).T + 11)
    (same : ∀ k' < k, who k' = me → change (G.liar me rq sd) ((G.exTrue o rq sd).at' me ((G.exTrue o rq sd).tr o k').1
      ((G.exTrue o rq sd).tr o k').2) ((G.exTrue o rq sd).body o k') = (G.exTrue o rq sd).body o k')
    (hn : ∀ x : RunState F M, Takes o ((G.exTrue o rq sd).I (1 - me)) ((G.exTrue o rq sd).P (1 - me)) x
      ((G.exTrue o rq sd).body o k) → ¬ Takes o ((G.exTrue o rq sd).I (1 - me)) ((G.exTrue o rq sd).P (1 - me)) x
        (change (G.liar me rq sd) ((G.exTrue o rq sd).at' me ((G.exTrue o rq sd).tr o k).1 ((G.exTrue o rq sd).tr o k).2)
          ((G.exTrue o rq sd).body o k)))
    {z₀ z : RState F M} {st : Protocol.State M}
    (hz : z.runs = z₀.runs ++ [G.runAt o me (change (G.liar me rq sd)) rq sd me.val]) (kz : Keeps z₀ z)
    {took : RunState F M → Prop} (h : ∀ x : RunState F M, cnt x.theirs = (turn (G.exTrue o rq sd).T k).1 → took x) :
    On o (fun x => RefusedWith took z₀ st (some (rq, sd, x.1), x.2))
      ((G.bodiesFrom o W me change rq sd z₀.runs.length 22 me.val).serve (G.eng W) (z, st)) := by
  have H := honest_ex o K ok (trueOld_true (G := G) rq sd)
  have eq := Ex.trc_eq (e := G.exTrue o rq sd) (o := o) same
  refine on_refusal o W (hG ▸ signer_at _ _) hs hk hT (fun k' hk' hj => ?_) (fun ht => ?_) hz kz (h _ (Ex.cnt_trc₁ o _ hs k))
  · rw [Ex.takenc_of_eq hj (eq k' hk'.le), same k' hk' hj]
    exact Ex.takes_body K H (show k' ≤ (G.exTrue o rq sd).T + 11 by omega)
  · have t := Ex.takes_body K H hT
    rw [Ex.takenc_of_eq hk (eq k le_rfl)] at ht
    rw [who, hk] at t ht
    exact hn _ t ht
end Ctx

theorem falseCoinRefused (K : Known) : FalseCoinRefused := by
  intro _ W F M Fpr key a s piece me n plan k d z st h hk
  let G : Ctx F M := ⟨⟨plan.roles (roleOf me), true⟩, a, s, piece, Fpr, key⟩
  refine leaves_aside _ fun o => Ctx.on_beside (G := G) o W K n rfl h ?_
  rintro rq sd z' rfl hz kz -
  by_cases hd : d.2 = ((seedOf F M Fpr key rq.plan.roles (pieceOf (1 - me)) sd).coinKeys (1 - me)).1 * d.1
  · exact on_mono o (on_true o _) fun x _ => ⟨rq, sd, x.1, rfl, fun h' => absurd hd h'⟩
  obtain ⟨c1, c2, c3, c4⟩ : CoinTurn (G.exTrue o rq sd).T me.val k := by
    rcases (G.exTrue o rq sd).T_cases with e | e <;> rw [e]
    exacts [coinTurn_long _ me.isLt k hk, coinTurn_short _ me.isLt k hk]
  have hT : (G.exTrue o rq sd).T + 1 - me.val + 2 * k ≤ (G.exTrue o rq sd).T + 11 := by omega
  have out (k' : ℕ) : Inputs.coinsOut ((G.exTrue o rq sd).at' me ((G.exTrue o rq sd).tr o k').1 ((G.exTrue o rq sd).tr o k').2) =
      (turn (G.exTrue o rq sd).T k').1.c := congrArg Cnt.c ((G.exTrue o rq sd).cnt_tr₁ o k')
  refine on_mono o (Ctx.on_first_change o W K rfl h.1 (change := shiftCoin k d) (fun x b => ?_) ((who_iff _ _).2 c1) hT
    (fun k' hk' hj => ?_) (fun x t t' => ?_) hz kz fun x hx => ?_) fun x hx => ⟨rq, sd, x.1, rfl, fun _ => hx⟩
  · unfold shiftCoin
    split
    · simp only [Body.shape, Option.map_map]; rfl
    · rfl
  · unfold shiftCoin
    split
    · next e =>
      have := mt (body_coin o _ k').1 (c4 k' hk' ((who_iff _ _).1 hj) ((out k').symm.trans e))
      rw [Option.not_isSome_iff_eq_none] at this
      rw [this, Option.map_none, ← this]
    · rfl
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((body_coin o _ _).2 c3)
    rw [shiftCoin, if_pos ((out _).trans c2)] at t'
    have e1 := (t.2.2.2.2.1 y hy).2.2
    have e2 := (t'.2.2.2.2.1 (y + d) (congrArg (Option.map (· + d)) hy)).2.2
    rw [Prod.snd_add, Prod.fst_add, e1] at e2
    refine hd ?_
    have e3 : (((G.exTrue o rq sd).I (1 - me)).seedD ((G.exTrue o rq sd).I (1 - me)).sid) =
        seedOf F M Fpr key rq.plan.roles (pieceOf (1 - me)) sd :=
      (congrFun (congrFun (G.exOf_seed o 0 rq sd fun _ => trueRoundings Fpr key rq.plan) (pieceOf (1 - me))) sd).trans
        (G.seeds_here rq sd _)
    rw [e3, show ((G.exTrue o rq sd).I (1 - me)).me = 1 - me from rfl] at e2
    linear_combination e2
  · refine ⟨(congrArg Cnt.c hx).trans c2, ?_⟩
    have e1 : x.theirs.length = _ := (congrArg Cnt.n hx).trans ((G.exTrue o rq sd).turn_at hT).2.2.2.2.2.2.2.2.1
    have e2 : bodyCount rq.plan me = _ := bodyCount_eq (G.exTrue o rq sd) me
    have := me.isLt
    have := (G.exTrue o rq sd).T_cases
    omega

theorem falseEndRefused (K : Known) : FalseEndRefused := by
  intro _ W F M Fpr key a s piece me n plan d z st h hd
  let G : Ctx F M := ⟨⟨plan.roles (roleOf me), true⟩, a, s, piece, Fpr, key⟩
  refine leaves_aside _ fun o => Ctx.on_beside (G := G) o W K n rfl h ?_
  rintro rq sd z' rfl hz kz -
  have hm := me.isLt
  have hT := (G.exTrue o rq sd).T_cases
  refine Ctx.on_first_change o W K rfl h.1 (change := shiftEnd d) (fun x b => ?_) (k := (G.exTrue o rq sd).T + 11 - me.val)
    ((who_iff _ _).2 (by omega)) (by omega) (fun k' hk' hj => ?_) (fun x t t' => ?_) hz kz fun x hx => ?_
  · simp only [shiftEnd, Body.shape, Option.map_map]; rfl
  · rw [who_iff] at hj
    have := mt (body_fin o (G.exTrue o rq sd) (k := k') (by omega)).1 (by omega)
    rw [Option.not_isSome_iff_eq_none] at this
    rw [shiftEnd, this, Option.map_none, ← this]
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
      ((body_fin o (G.exTrue o rq sd) (k := (G.exTrue o rq sd).T + 11 - me.val) (by omega)).2 (by omega))
    have e1 := (t.2.2.2.2.2.2 y hy).2
    have e2 := (t'.2.2.2.2.2.2 (y + d) (congrArg (Option.map (· + d)) hy)).2
    exact hd (add_eq_left.1 (e2.trans e1.symm))
  · have e1 : x.theirs.length = _ := (congrArg Cnt.n hx).trans
      ((G.exTrue o rq sd).turn_at (k := (G.exTrue o rq sd).T + 11 - me.val) (by omega)).2.2.2.2.2.2.2.2.1
    have e2 : bodyCount rq.plan me = _ := bodyCount_eq (G.exTrue o rq sd) me
    omega
end Nunatak.Engine.Delivery
