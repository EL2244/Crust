import Ml87.Glaze.Centred.Game.Proof.Honest.PoolSteps
import Ml87.Glaze.Centred.Game.Proof.Pool.Field
-- A copy of `Glaze.Centred.Game.Proof.Honest.PoolRounds` at the constants of ML-DSA-87.
/-! # The honest run with the pool: the seven steps, and the sums of shares -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} {α β γ : Type}

/-! ## Sums -/
/-- The MACs of the values are true. -/
def Sound (x : Coin) : Prop := x.2.2.2.1 = x.1 • x.2.2.1 ∧ ∀ j, x.2.2.2.2 j = x.2.1 j • x.2.2.1
theorem sound_values {ρ : Row} {n : ℕ} {x : Fin n → Coin} (hx : x ∈ (each n fun _ => ρ.values).support) (m) : Sound (x m) := by
  rw [← pi_eq_each, PMF.mem_support_iff, pi_apply, prod_ne_zero_iff] at hx
  have := (PMF.mem_support_iff ..).2 (hx m (mem_univ _))
  simp only [Row.values, bind, PMF.mem_support_bind_iff] at this
  obtain ⟨_, -, _, -, _, -, e⟩ := this
  rw [(PMF.mem_support_pure_iff ..).1 e]
  exact ⟨rfl, fun _ => rfl⟩
/-- With true MACs and true links the check shares sum to zero. -/
theorem sum_check {ι : Type} (S : Finset ι) (c : ι → Coin) (lam r) (sound : Sound (∑ i ∈ S, c i)) :
    ∑ i ∈ S, (c i).check lam (∑ i ∈ S, (c i).link lam) r = 0 := by
  have link : ∑ i ∈ S, (c i).link lam = (∑ i ∈ S, c i).link lam :=
    (map_sum (AddMonoidHom.mk' (Coin.link · lam) fun a b => funext fun j => by simp only [Coin.link, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring) c S).symm
  refine (map_sum (AddMonoidHom.mk' (Coin.check · lam _ r) fun a b => ?_) c S).symm.trans ?_
  · simp only [Coin.check, ← sum_add_distrib, ← Hybrid.Ext.mul_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    exact sum_congr rfl fun j _ => congrArg _ (by module)
  · rw [AddMonoidHom.mk'_apply, Coin.check]
    refine sum_eq_zero fun j _ => ?_
    rw [link, sound.1, sound.2, Coin.link, ← Hybrid.Ext.mul_zero (r j)]
    exact congrArg _ (by module)
def pairOf (K : Party Γ.ρ → Party Γ.ρ → B32) (i l : Party Γ.ρ) : B32 := K (min i l) (max i l)
theorem sum_pads {G : Type} [AddCommGroup G] (S : Finset (Party Γ.ρ)) (r : Party Γ.ρ → Party Γ.ρ → G) :
    ∑ i ∈ S, signed S i (fun l => r (min i l) (max i l)) = 0 :=
  sum_signed S (fun i l => r (min i l) (max i l)) fun i l => by rw [min_comm, max_comm]

variable {g : Table₂ Γ} {bad : Party Γ.ρ → Prop} {δ : Party Γ.ρ → Score} {i : Party Γ.ρ} {pair : Party Γ.ρ → B32} {id : B32}
  {p : Round Γ} {tr : Bytes} {Z : Type} {z : Z}
theorem sum_coinOf {S size K u n} (hn : n < size) :
    ∑ i ∈ S, coinOf g δ id S size (pairOf K i) i u n = ∑ i ∈ S, u n i + (∑ i ∈ S, δ i, 0) := by
  simp only [coinOf, padded, if_pos hn, sum_add_distrib, pairOf, sum_pads S fun a b => g.G (.pads (K a b) id a b n), add_zero, add_right_inj]
  exact Prod.ext (by simp only [Prod.fst_sum]) (by simp only [Prod.snd_sum, sum_const_zero])

/-! ## Steps 2 to 7 -/
section Next
variable {L : Low Γ Z}
theorem low_accept {z : Ideal Γ} {r e} (he : z.bound r = some e) : low g bad δ i (.inr (.accept r)) z = .pure ((), z) := by
  simp only [low, ideal₂, he, Option.some_or]
  rw [← he, update_eq_self]; rfl
theorem next_two {lines} (h : p.step = 1) (own : lines i = p.own)
    (accept : ∀ l ∈ p.set, L (.inr (.accept (id, l, (lines l).1))) z = .pure ((), z)) :
    lawWith L (p.next tr pair i (.pool2 id lines)) z = .pure (some (.secret p.secret, { p with step := 2, lines }), z) := by
  simp only [Round.next, h, own, and_self, if_true]
  rw [lawWith_seq, (reads_still _ _).members (v := fun _ => ()) fun l hl => (low_ask _).trans (accept l hl), PMF.pure_bind, lawWith_pure]
variable [Tabled g L]
def tossed₂ (g : Table₂ Γ) (tr : Bytes) (id : B32) (p : Round Γ) (secrets : Party Γ.ρ → B32) : Dig :=
  g.G (.toss tr p.order.sn id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, secrets l)))
theorem next_three {secrets} (h : p.step = 2) (opens : ∀ l ∈ p.set, g.G (.tossCommit id l (secrets l)) = (p.lines l).2.1) :
    lawWith L (p.next tr pair i (.pool3 id secrets)) z =
      .pure (some (.links ((List.range p.size).map fun n => (p.coins n).link (g.G (.link (tossed₂ g tr id p secrets)))),
        { p with step := 3, seed := tossed₂ g tr id p secrets, lam := g.G (.link (tossed₂ g tr id p secrets)) }), z) := by
  simp only [Round.next]
  rw [lawWith_seq, low_members _ _ (fun l => g.G (.tossCommit id l (secrets l))) fun _ => low_ora _, PMF.pure_bind,
    if_pos ⟨h, fun l hl => (if_pos hl).trans (opens l hl)⟩]
  simp only [lawWith_seq, low_ora, PMF.pure_bind, lawWith_pure, tossed₂]
/-- The check share. -/
def shareOf (g : Table₂ Γ) (id : B32) (pair : Party Γ.ρ → B32) (i : Party Γ.ρ) (p : Round Γ) (secrets : Party Γ.ρ → B32) : Ext :=
  let seed := g.G (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, secrets l)))
  ∑ n : Fin p.size, (p.coins n).check p.lam (p.links n) (g.G (.weights seed n)) + signed p.set i fun l =>
    g.G (.checkPad (pair l) id (g.G (.view p.seed seed ((List.range p.size).map p.links))) (min i l) (max i l))
theorem next_five {secrets} (h : p.step = 4) (opens : ∀ l ∈ p.set, g.G (.checkCommit id l (secrets l)) = (p.lines l).2.2) :
    lawWith L (p.next tr pair i (.pool5 id secrets)) z = (Common.unif B32).map fun salt =>
      let share := shareOf g id pair i p secrets; let commit := g.G (.shareCommit id i share salt)
      (some (.commit commit, { p with step := 5, share, salt, commit }), z) := by
  simp only [Round.next]
  rw [lawWith_seq, low_members _ _ (fun l => g.G (.checkCommit id l (secrets l))) fun _ => low_ora _, PMF.pure_bind,
    if_pos ⟨h, fun l hl => (if_pos hl).trans (opens l hl)⟩, lawWith_seq, low_ora, PMF.pure_bind, lawWith_seq,
    (reads_still _ _).each (f := fun n : Fin p.size => ora₂ (.weights _ n)) fun _ => low_ora _, PMF.pure_bind, lawWith_seq, low_ora,
    PMF.pure_bind, lawWith_seq, low_members _ (fun l => ora₂ (.checkPad (pair l) id _ (min i l) (max i l))) _ fun _ => low_ora _,
    PMF.pure_bind, lawWith_sample_seq]
  dsimp only
  rw [signed_congr]
  simp only [lawWith_seq, low_ora, PMF.pure_bind, lawWith_pure]
  rfl
theorem next_seven {o} (h : p.step = 6) (opens : ∀ l ∈ p.set, g.G (.shareCommit id l (o l).1 (o l).2) = p.commits l) :
    lawWith L (p.next tr pair i (.pool7 id o)) z =
      .pure (some (.inner .done, { p with step := if ∑ l ∈ p.set, (o l).1 = 0 then 7 else 8 }), z) := by
  simp only [Round.next]
  rw [lawWith_seq, low_members _ _ (fun l => g.G (.shareCommit id l (o l).1 (o l).2)) fun _ => low_ora _, PMF.pure_bind, lawWith_pure,
    if_pos ⟨h, fun l hl => (if_pos hl).trans (opens l hl)⟩]
end Next

/-! ## Step 1 -/
variable {step : Steps Γ} {zero : Prop} (hs : Trusts step zero) {J : Job Γ} {s : State₂ Γ}
/-- The pool at member `i` after the first step. -/
def first (g : Table₂ Γ) (J : Job Γ) (coins : ℕ → Coin) (i : Party Γ.ρ) (a : Draw J) : Round Γ :=
  { set := J.S, order := J.B, coins, step := 1, own := (a.2.1, g.G (.tossCommit J.id i a.2.2.1), g.G (.checkCommit J.id i a.2.2.2)),
    secret := a.2.2.1, checkSecret := a.2.2.2 }
def leaves (coins : ℕ → Coin) (e : Fin J.B.size → Listed) (n : ℕ) : Option Leaf :=
  ((numbered e n).map (·.1)).map (·, (coins n).1, (coins n).2.1)
/-- What the first step says and leaves at the member, once the shares are taken. -/
def seated (g : Table₂ Γ) (J : Job Γ) (coins : ℕ → Coin) (i : Party Γ.ρ) (s : State₂ Γ) (a : Draw J) : Said₂ Γ × State₂ Γ :=
  if ∀ n, (a.1 n).1.Fits then (.line (first g J coins i a).own, (s.1.1,
      { s.1.2.1 with pools := update s.1.2.1.pools J.id (some { set := J.S, order := J.B }) },
      { s.1.2.2 with listed := fun x => if x.1 = J.id then numbered a.1 x.2 else s.1.2.2.listed x }),
      update s.2 J.id (some (first g J coins i a)))
  else (.inner .refused, s.1, update s.2 J.id (some { set := J.S, order := J.B, coins }))
include hs
theorem move_join {L : Party Γ.ρ → Low Γ Z} [Tabled g (L i)] {d} {U : PMF γ} {u : γ → ℕ → Coin} {z' : γ → Z}
    (take : L i (.inr (.take J.id J.S J.B)) z = U.map fun a => (some (u a), z' a)) (hi : i ∈ J.S) (ls : Γ.Δ.listed J.S J.B.row)
    (fresh : s.1.2.1.pools J.id = none) (key : s.1.2.2.key = d.heldBy i) : move L step (.inr (.pool1 J.id J.S J.B)) i s z =
    U.bind fun a => let coins := padded g J.id J.S J.B.size s.1.2.2.pair i (u a)
      (each _ fun _ => listed (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))).bind fun e => if ∀ n, (e n).1.Fits then
        (L i (.inr (.commit J.id (leaves coins e))) (z' a)).bind fun r => (Common.unif B32).bind fun x =>
          (Common.unif B32).map fun x' => (seated g J coins i s (e, r.1, x, x'), r.2)
      else .pure (seated g J coins i s (e, 0), z' a) := by
  rw [move_inner hs (sent := fun _ => none) (x' := .inr (.join J.id J.S J.B)) (F := fun r => if r.1 = .done then .line ((r.2.2 J.id).elim 0 (·.own)) else .inner .refused)
    (fun _ _ e => by cases e) (by simp only [step₂, outer, via_map, via_call]), step_join fresh hi ls, mid_join take, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  simp only [Function.comp, if_true, key, rest_heldBy, PMF.map_bind]
  refine congrArg _ (funext fun e => ?_)
  by_cases fits : ∀ n, (e n).1.Fits
  · rw [if_pos fits, if_pos fits, mid_enter (update_self ..)]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, seated, if_pos fits, if_true, update_self, update_idem, Option.elim_some, key]
    rfl
  · simp only [seated, if_neg fits, PMF.pure_map, reduceCtorEq, if_false]
theorem move_one {z : Ideal Γ} {last tk sh d} (hc : z.coins J.id = some ⟨J.S, J.B, last, 0, tk, sh⟩) (hi : i ∈ J.S) (ls : Γ.Δ.listed J.S J.B.row) (new : i ∉ tk)
    (fresh : s.1.2.1.pools J.id = none) (key : s.1.2.2.key = d.heldBy i) : move (low g bad δ) step (.inr (.pool1 J.id J.S J.B)) i s z =
    (sh.elim (Coins.deal ⟨J.S, J.B, last, 0, tk, sh⟩) pure).bind fun u => (draws J d i).map fun a =>
      let coins := coinOf g δ J.id J.S J.B.size s.1.2.2.pair i u
      let z : Ideal Γ := { z with coins := update z.coins J.id (some ⟨J.S, J.B, last, 0, insert i tk, some u⟩) }
      (seated g J coins i s a, if ∀ n, (a.1 n).1.Fits then
        { z with bound := update z.bound (J.id, i, a.2.1) ((z.bound (J.id, i, a.2.1)).or (some (some (some i, leaves coins a.1)))) } else z) := by
  rw [move_join hs (L := low g bad δ) ((congrArg _ (ideal_take hc hi new)).trans (PMF.map_comp ..)) hi ls fresh key]
  refine congrArg _ (funext fun u => ?_)
  simp only [draws, PMF.map_bind]
  refine congrArg _ (funext fun e => ?_)
  split_ifs with fits
  · simp only [low, ideal₂, Option.elim_some, PMF.bind_map, PMF.map_comp, Function.comp_def, if_pos fits]
    rfl
  · simp only [PMF.map_comp, Function.comp_def, seated, if_neg fits]
    simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]
    rfl

end Glaze.Game.Run
