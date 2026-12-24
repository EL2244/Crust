import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyMoves
import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadySeats
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyMovesLow` at the constants of ML-DSA-87.
/-! # Shifts commute with single calls of the lower layers -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {C : Finset (Party Γ.ρ)} (a : Moves Γ) (m : Party Γ.ρ → B32 → Ext)

/-! ## Keys -/
theorem hidden_moved (z : Ora₂ Γ) (k : KeySt Γ) :
    (movedKeys a k).readHidden z = (k.readHidden z).map fun r => (movedPad a z r.1, movedKeys a r.2) := by
  have e : z.law.map (movedPad a z) = z.law := by
    cases z
    case checkPad => exact unif_map_equiv (Equiv.addRight _)
    all_goals exact PMF.map_id _
  simp only [KeySt.readHidden, movedKeys, ro_moved (movedPad a) e, PMF.map_comp]; rfl
theorem padHost_moved (x : PadOp Γ) (k : KeySt Γ) :
    padHost C true x (movedKeys a k) = (padHost C true x k).map fun r => (r.1, movedKeys a r.2) := by
  unfold padHost
  dsimp only
  split_ifs
  · rw [PMF.pure_map]
  · exact hidden_moved ..
  · simp only [KeySt.readPub, PMF.map_comp]; rfl
/-- The shift of the answer to a call on the keys. -/
def movedKey (C : Finset (Party Γ.ρ)) (a : Moves Γ) : (x : KeyOp Γ) → x.Ans → x.Ans
  | .check id v i l, y => y + if i ≠ l ∧ i ∉ C ∧ l ∉ C then a.1 (id, v, min i l, max i l) else 0
  | _, y => y
theorem keyHost_moved (x : KeyOp Γ) (k : KeySt Γ) :
    keyHost C true x (movedKeys a k) = (keyHost C true x k).map fun r => (movedKey C a x r.1, movedKeys a r.2) := by
  cases x <;> simp only [keyHost, movedKey]
  case check id v i l =>
    by_cases h₁ : i = l
    · simp [h₁, PMF.pure_map]
    by_cases h₂ : i ∉ C ∧ l ∉ C
    · simp only [h₁, h₂, if_false, if_true, and_self, not_false_eq_true, ne_eq]; exact hidden_moved ..
    · simp only [h₁, h₂, if_false, and_false, add_zero, KeySt.readPub, PMF.map_comp]; rfl
  case known => split_ifs; exacts [padHost_moved .., by rw [PMF.pure_map]]
  case key => rw [PMF.pure_map]; rfl
  all_goals try split_ifs
  all_goals simp only [KeySt.readPub, KeySt.readOra, PMF.map_comp, PMF.pure_map]
  all_goals rfl
theorem maps_keyed (x : KeyOp Γ) (t : LowSt Γ) :
    Maps (low C) (keyed x) t (keyed x) (movedLow a m t) fun r => (movedKey C a x r.1, movedLow a m r.2) := .call <| by
  rw [low_key, low_key, PMF.map_comp]
  exact (congrArg _ (keyHost_moved a x t.keys)).trans (PMF.map_comp ..)

/-! ## Secrets and tosses -/
theorem still_toss (x : TossOp Γ) : Still (low C) (movedLow a m) (toss x) := fun t => .call <| by
  rw [low_toss, low_toss, PMF.map_comp]; rfl
theorem still_ask (z : Point Γ) : Still (low C) (movedLow a m) (sec (.ask z)) := fun t => .call <| by
  simp only [low_sec, late_ask, secHost, PMF.map_comp]; rfl
theorem still_seen : Still (low C) (movedLow a m) (sec .seen) := fun t => by
  rw [Maps, law_seen, law_seen, PMF.pure_map]; rfl
theorem still_oracle (z : Ora₂ Γ) : Still (low C) (movedLow a m) (oracle z) := by
  cases z
  case tossCommit | checkCommit | shareCommit => exact still_ask a m _
  case pads key id i l n => exact maps_keyed a m (.pub (.pads key id i l n))
  case checkPad key id v i l => exact maps_keyed a m (.pub (.checkPad key id v i l))
  all_goals exact still_toss a m _
theorem maps_make {h : Name Γ} {t : LowSt Γ} (x : Ext) (h₁ : t.sec.names h = none) (h₂ : t.sec.made h = none) :
    Maps (low C) (sec (.make h x)) t (sec (.make h (x + onShare m h))) (movedLow a m t) fun r => (r.1, movedLow a m r.2) := by
  rw [Maps, law_make x h₁ h₂, law_make (t := movedLow a m t) _ h₁ (congrArg (Option.map _) h₂), PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun d => ?_)
  simp only [comp, LowSt.withMade, movedLow, movedBase, movedSec, LowSt.keys, LowSt.sec, LowSt.toss, Prod.mk.injEq, SecSt.mk.injEq,
    true_and, and_true]
  funext g; by_cases e : g = h
  · subst e; simp
  · simp [e]
theorem maps_show {h : Name Γ} {t : LowSt Γ} {x : Ext} {d : Dig} (h₁ : t.sec.names h = none) (h₂ : t.sec.made h = some (x, d))
    (z : onShare m h = 0) : Maps (low C) (sec (.show h)) t (sec (.show h)) (movedLow a m t) fun r => (r.1, movedLow a m r.2) := by
  rw [Maps, law_show h₁ h₂, law_show (t := movedLow a m t) (x := x) (d := d) h₁ ((congrArg (Option.map _) h₂).trans (by simp [z])),
    PMF.map_comp]
  rfl

/-! ## Coins -/
theorem maps_coin {x : CoinOp Γ} {t : LowSt Γ} {f : x.Ans → x.Ans}
    (e : Maps (lateBase C true true) (coinLayer (R := Rest.Ans) C true (.inl x) t.1) t.2
      (coinLayer (R := Rest.Ans) C true (.inl x) (movedAll a t.1)) (movedBase a m t.2)
        fun r => ((f r.1.1, movedAll a r.1.2), movedBase a m r.2)) :
    Maps (low C) (coin x) t (coin x) (movedLow a m t) fun r => (f r.1, movedLow a m r.2) := .call <| by
  rw [low_coin, low_coin, PMF.map_comp]
  exact (congrArg _ e).trans (PMF.map_comp ..)
theorem still_pad (x : PadOp Γ) : Still (lateBase C true true) (movedBase a m) (padCall x) := fun b => by
  rw [Maps, base_pad, base_pad, PMF.map_comp]
  exact (congrArg _ (padHost_moved a x b.1)).trans (PMF.map_comp ..)
theorem movedAll_update (c : CoinSt Γ) (id : B32) (P : Coins Γ) :
    movedAll a { c with coins := update c.coins id (some P) } =
      { movedAll a c with coins := update (movedAll a c).coins id (some (movedCoins a id P)) } := by
  simp only [movedAll, CoinSt.mk.injEq, and_true]
  funext id'; by_cases e : id' = id
  · subst e; simp
  · simp [e]
theorem still_make (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) (last : Party Γ.ρ) (v : ℕ → Party Γ.ρ → Coin) :
    Still (low C) (movedLow a m) (coin (.make id S B last v)) := fun t => maps_coin a m (f := fun y => y) <| by
  refine .drawn fun φ => ?_
  have e : (movedAll a t.1).coins id = none ↔ t.1.coins id = none := by simp [movedAll]
  simp only [ideal₂, e, mean_pure']
  split_ifs
  · rw [movedAll_update]; rfl
  · rfl
theorem still_touch (i : Party Γ.ρ) (id : B32) (l : Party Γ.ρ) (n : ℕ) : Still (low C) (movedLow a m) (coin (.touch i id l n)) :=
  fun t => maps_coin a m (f := fun y => y) ((still_pad a m _ t.2).map fun _ _ => rfl)
theorem still_named (id : B32) : Still (low C) (movedLow a m) (coin (.named id)) := fun t => by
  rw [Maps, law_named, law_named, PMF.pure_map]
  congr 2
  simp only [named, movedLow, movedAll]
  cases t.1.coins id <;> rfl
theorem still_share (i : Party Γ.ρ) (id : B32) (n : ℕ) : Still (low C) (movedLow a m) (coin (.share i id n)) :=
  fun t => maps_coin a m (f := fun y => y) <| by
    simp only [coinLayer, movedAll, cell, if_true]
    rcases t.1.coins id with _ | P
    · exact .pure rfl
    refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure rfl
    rcases t.1.real (id, n) with _ | v
    · exact ((Still.sample _).map _ _).map fun _ _ => rfl
    · exact .pure rfl
theorem maps_link {i : Party Γ.ρ} {id : B32} (lam : Four) {t : LowSt Γ} {P : Coins Γ} (hP : t.1.coins id = some P) (dealt : P.shares ≠ none)
    (ok : i ∉ C ∧ i ∈ P.taken ∧ (t.1.lam (id, i)).getD lam = lam) :
    Maps (low C) (coin (.link i id lam)) t (coin (.link i id lam)) (movedLow a m t)
      fun r => (fun n => r.1 n + triple lam (gain a id P n i), movedLow a m r.2) :=
  maps_coin a m (x := .link i id lam) (f := fun y n => y n + triple lam (gain a id P n i)) <| by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 dealt
    simp only [coinLayer, movedAll, hP]
    refine .ite Iff.rfl (fun _ => ?_) fun n => absurd ok n
    refine (Maps.each (m := movedBase a m) (g := fun n y => y + gain a id P n i) (fun n b => ?_) t.2).map fun r _ => ?_
    · refine (Still.members (fun l => still_pad a m _) b).map fun r _ => Prod.ext ?_ rfl
      simp only [movedCoins, hv, Option.map_some, Option.elim, Pi.add_apply]; abel
    · refine Prod.ext (Prod.ext (funext fun n => ?_) rfl) rfl
      by_cases h : n < P.order.size
      · simp only [movedCoins, dif_pos h, triple_add]
      · refine (congrArg (· + _) (dif_neg h)).trans (Eq.trans ?_ (dif_neg h).symm)
        rw [gain, if_neg fun c => h c.2, zero_add]
        simp [triple, Coin.link, Prod.ext_iff, funext_iff]
theorem values_bump {ρ : Row} (d : Ext) : ρ.values.map (fun x => x + bump x d) = ρ.values := ext_mean fun φ => by
  simp only [Row.values, mean_map, mean_bind', mean_pure']
  refine mean_congr _ fun c _ => mean_congr _ fun μ _ => Eq.trans ?_ (mean_unif_equiv (Equiv.addRight d) _)
  refine mean_congr _ fun Δ _ => congrArg φ ?_
  simp [bump, Prod.ext_iff, funext_iff]
theorem deal_moved {P : Coins Γ} (last : P.last ∈ P.set) (id : B32) (i : Party Γ.ρ) :
    P.deal.map (fun v => v + gain a id (took P i v)) = P.deal := ext_mean fun φ => by
  simp only [Coins.deal, mean_map, mean_bind', mean_pure']
  conv_rhs => rw [← each_kept (g := fun n x => x + bump x (a.2 (id, Fin.ofNat _ n))) fun _ => values_bump _, mean_map]
  refine mean_congr _ fun x _ => congrArg φ (funext fun n => funext fun l => ?_)
  by_cases h : n < P.order.size
  · by_cases e : l = P.last
    · subst e
      simp only [Pi.add_apply, gain, took, total, h, dif_pos, update_self, and_self, if_true, Option.elim]
      rw [sum_update_of_mem last, sdiff_singleton_eq_erase, ← add_assoc, add_comm (P.named n P.last), add_assoc,
        add_sum_erase _ (P.named n) last, sub_add_cancel]; abel
    · simp [gain, took, h, e]
  · simp [gain, took, h]
theorem maps_take (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) {t : LowSt Γ} (ht : ∀ P ∈ t.1.coins id, Dealt C P) :
    Maps (low C) (coin (.take i id S B)) t (coin (.take i id S B)) (movedLow a m t) fun r => (r.1, movedLow a m r.2) :=
  maps_coin a m (f := fun y => y) <| by
    refine .drawn fun φ => ?_
    rcases hP : t.1.coins id with _ | P
    · have : (movedAll a t.1).coins id = none := by simp [movedAll, hP]
      simp only [ideal₂, hP, this, mean_pure']
    have : (movedAll a t.1).coins id = some (movedCoins a id P) := by simp [movedAll, hP]
    simp only [ideal₂, hP, this]
    by_cases c : P.set = S ∧ P.order = B ∧ i ∈ S ∧ i ∉ P.taken
    swap
    · rw [if_neg c, if_neg (by exact c), mean_pure', mean_pure']
    rw [if_pos c, if_pos (by exact c)]
    have law : (movedCoins a id P).shares.elim (movedCoins a id P).deal pure =
        (P.shares.elim P.deal pure).map fun v => v + gain a id (took P i v) := by
      rcases e : P.shares with _ | v <;> simp only [movedCoins, e, Option.map_none, Option.map_some, Option.elim]
      · exact (deal_moved a (ht P hP).last id i).symm
      · rw [gain_congr a (P := took P i v) (P' := P) id rfl rfl fun n => by simp [total, took, e]]
        exact (PMF.pure_map (fun v => v + gain a id (took P i v)) v).symm
    simp only [law, mean_bind', mean_map, mean_pure', movedAll_update]
    refine mean_congr _ fun v _ => congrArg φ (Prod.ext (Prod.ext ?_ rfl) rfl)
    by_cases hi : i ∈ C
    · have : i ≠ (took P i v).last := fun e => (ht P hP).honest (by rw [e] at hi; exact hi)
      simp [gain, this]
    · simp [hi]

end Glaze.Game.Hybrid.Links
