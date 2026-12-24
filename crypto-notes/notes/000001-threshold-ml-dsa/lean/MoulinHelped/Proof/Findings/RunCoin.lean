import MoulinHelped.Proof.Findings.DealSum
import MoulinHelped.Proof.Findings.RunFlow
import MoulinHelped.Proof.Redraw.Quad
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Find
open Classical Finset
open Moulin (Fp)
variable {G : Setup} {t : Task G} {o : Party G → PartyState G}

theorem dealers_nodes (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : Nodes t.dealers.toFinset :=
  ⟨((hG.2 t.committee).1.injOn).mono (fun j hj => by
    have := (seats_facts hG ht hn).2.2.2.1 j (List.mem_toFinset.1 hj)
    exact ht.1 this), fun i _ => hG.1 i⟩

theorem dealers_card (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : #t.dealers.toFinset = 2 * t.f + 1 := by
  have h := seats_facts hG ht hn
  rw [List.toFinset_card_of_nodup h.2.2.1, h.2.1]

theorem through_congr {s : Finset (Party G)} {v v' : Party G → Vals} (h : ∀ j ∈ s, v j = v' j) (e : ℕ) :
    MoulinMajority.through G.point s v e = MoulinMajority.through G.point s v' e := by
  unfold MoulinMajority.through; exact Finset.sum_congr rfl fun j hj => by rw [h j hj]

theorem curve_zero (f : ℕ) (c : ℕ → Vals) : curve f c 0 = c 0 := by
  simp [curve, Finset.sum_range_succ', pow_succ]

theorem coin_ends (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) {x : Party G → PartyState G → Vals} {r : Broadcast G} (L : List (Broadcast G))
    (hfit : ∃ cx : ℕ → Vals, ∀ j ∈ t.dealers.toFinset, x j (o j) = curve t.f cx (G.point j))
    (hl : ∀ j ∈ t.dealers.toFinset, r.list j = x j (o j)) (j : Party G) :
    Ends (openCoin t j (x j)) (r :: L) 1 (wide (MoulinMajority.through G.point t.dealers.toFinset (fun j => x j (o j)) 0)) := by
  obtain ⟨cx, hcx⟩ := hfit
  have hex : ∃ c, ∀ j ∈ t.dealers.toFinset, r.list j = curve t.f c (G.point j) := ⟨cx, fun j hj => (hl j hj).trans (hcx j hj)⟩
  unfold openCoin listing
  show Ends (fitted t.dealers.toFinset t.f r.list >>= fun c => pure (wide (c 0))) L 0 _
  have hfit : fit G.point t.dealers.toFinset t.f r.list = some hex.choose := dif_pos hex
  unfold fitted
  rw [hfit]
  show wide (hex.choose 0) = _
  congr 1
  rw [through_congr (v' := fun j => curve t.f hex.choose (G.point j)) (fun j hj => (hl j hj).symm.trans (hex.choose_spec j hj)) 0,
    through_curve (dealers_nodes hG ht hn) (by rw [dealers_card hG ht hn]; omega), curve_zero]

theorem points_onCurve (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Agree t o) :
    ∃ c : Bool → ℕ → Vals, ∀ b, ∀ j ∈ t.dealtTo b, t.plan.points t j (o j) b = curve t.f (c b) (G.point j) :=
  ⟨fun b => (points_curve hG ht hn hA b).choose, fun b => (points_curve hG ht hn hA b).choose_spec⟩

theorem curve_lin (Λ : Vals →+ Vals) (hΛ : ∀ (a : Twin) (v : Vals), Λ (a • v) = a • Λ v) (f : ℕ) (c : ℕ → Vals) (e : ℕ) :
    Λ (curve f c e) = curve f (fun k => Λ (c k)) e := by
  simp only [curve, map_sum, hΛ]

theorem totals_eq (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) {c : Bool → ℕ → Vals}
    (hc : ∀ b, ∀ j ∈ t.dealtTo b, t.plan.points t j (o j) b = curve t.f (c b) (G.point j)) :
    totals t o = fun b n => (c b 0 n).1 := by
  funext b n
  have sub : ∀ j ∈ t.core b, j ∈ t.dealtTo b := fun j hj => by
    unfold Task.core at hj
    exact (List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))).1
  have nodes : Nodes (t.core b) := ⟨((hG.2 t.committee).1.injOn).mono (fun j hj =>
    ht.1 ((seats_facts hG ht hn).2.2.2.2 b |>.2.2.2.1 j (sub j hj))), fun i _ => hG.1 i⟩
  unfold totals
  rw [through_congr (v' := fun j => curve t.f (c b) (G.point j)) (fun j hj => hc b j (sub j hj)) 0,
    through_curve nodes (by rw [core_card hG ht hn b]; omega), curve_zero]

theorem summing_ends (n : ℕ) (R : Fold) (x : Party G → PartyState G → ℕ → Kp) (r : Broadcast G)
    (L : List (Broadcast G)) (j : Party G) :
    Ends (foldRound t j n R (x j)) (r :: L) 1 (fun m => (wide (skip (8 * m.val, 0) r.sum)).1) := rfl

theorem summing_value (hA : Agree t o) (n : ℕ) (R : Fold) (x : Party G → PartyState G → ℕ → Kp)
    (g₀ : ℕ → Kp) (r : Broadcast G)
    (hr : r.sum = ∑ j ∈ t.dealers.toFinset, (o j).padded t j n (16 * R.len - 16) (flatten (x j (o j))))
    (hq : ∀ m, ∑ j ∈ t.dealers.toFinset, (weightIn t.dealers.toFinset j).1 • x j (o j) m = g₀ m)
    (m : ℕ) (hm : 8 * m + 8 ≤ 16 * R.len - 16) : (wide (skip (8 * m, 0) r.sum)).1 = g₀ m := by
  have hk : ∀ k < 16 * R.len - 16, (r.sum k).1 = flatten g₀ k := by
    intro k hk
    have hpad := congrFun (pads_cancel hA (s := t.dealers.toFinset) (subset_refl _) (.opening (.ofNat 32 n))) k
    have hp' : ∑ j ∈ t.dealers.toFinset, (padOver j t.dealers.toFinset (o j).streams (.opening (.ofNat 32 n)) k).1 = 0 := by
      have := congrArg Prod.fst hpad
      rw [Finset.sum_apply, Prod.fst_sum] at this
      simpa using this
    rw [hr]
    simp only [PartyState.padded, Finset.sum_apply, Prod.fst_sum, cut, if_pos hk, Pi.add_apply, Prod.fst_add, Finset.sum_add_distrib,
      Pi.smul_apply, smul_eq_mul, ofP, Prod.fst_mul]
    rw [hp', add_zero]
    exact Quad.sum_quads _ _ _ k (hq (k / 8))
  simp only [wide, skip]
  rw [← LinearEquiv.symm_apply_apply coords (g₀ m)]
  congr 1
  funext c
  rw [hk (8 * m + c) (by have := c.isLt; omega)]
  simp only [flatten]
  have e1 : (8 * m + c) / 8 = m := by have := c.isLt; omega
  have e2 : (Fin.ofNat 8 (8 * m + c.val) : Fin 8) = c := by ext; simp
  rw [e1, e2]

theorem masked_sum (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) {c : Bool → ℕ → Vals}
    (hc : ∀ b, ∀ j ∈ t.dealtTo b, t.plan.points t j (o j) b = curve t.f (c b) (G.point j))
    (R : Fold) {Cl : Dealt → InnerProduct} (hC : ClaimAffine Cl)
    {ρ : Dealt → ℕ → Kp} (hρ : ∀ m, Check.Affine fun v => ρ v m) (m : ℕ) :
    ∑ j ∈ t.dealers.toFinset, (weightIn t.dealers.toFinset j).1 •
      R.masked (Cl (fun b n => (t.plan.points t j (o j) b n).1)) (ρ (fun b n => (t.plan.points t j (o j) b n).1)) m =
      R.masked (Cl (totals t o)) (ρ (totals t o)) m := by
  have nodes := dealers_nodes hG ht hn
  have h := (Quad.masked R hC hρ m t.f c).at_zero nodes.1 (fun a ha => (nodes.2 a ha).2)
    (by rw [dealers_card hG ht hn])
  rw [totals_eq hG ht hn hc, ← Quad.onCurve_zero, ← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e : (fun b n => (t.plan.points t j (o j) b n).1) = Quad.onCurve t.f c (G.point j) := by
    funext b n
    rw [hc b j ((seats_facts hG ht hn).2.2.2.2 b |>.2.2.2.2 j (List.mem_toFinset.1 hj))]
  rw [e, weightIn, if_pos hj]

def selCoin (S : ℕ) (w : Bool) : Vals →+ Vals where
  toFun v n := (if n < 8 then (v (S + n)).1 else 0, if w ∧ n < 16 then (v n).2 else 0)
  map_zero' := by funext n; simp
  map_add' a b := by funext n; ext <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> split_ifs <;> simp

theorem selCoin_smul (S : ℕ) (w : Bool) (a : Twin) (v : Vals) : selCoin S w (a • v) = a • selCoin S w v := by
  funext n
  ext <;> simp only [selCoin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, Prod.snd_mul] <;>
    split_ifs <;> simp

theorem coin_values (j : Party G) (ow : PartyState G) (k : ℕ) (w : Bool) :
    narrow (t.plan.quad (t.plan.eval t j ow) k, if w then (wide (t.plan.points t j ow false)).2 else 0) =
      selCoin (t.plan.signs + t.plan.masks + k) w (t.plan.points t j ow false) := by
  funext n
  cases w <;> ext <;> simp [narrow, Plan.quad, selCoin, Plan.eval, cell, wide, Moulin.Engine.nth]

theorem coin_values_t (j : Party G) (ow : PartyState G) (k : ℕ) :
    narrow (t.plan.quad (t.plan.eval t j ow) k, (wide (t.plan.points t j ow false)).2) =
      selCoin (t.plan.signs + t.plan.masks + k) true (t.plan.points t j ow false) := by
  simpa using coin_values (t := t) j ow k true

theorem coin_values_f (j : Party G) (ow : PartyState G) (k : ℕ) :
    narrow (t.plan.quad (t.plan.eval t j ow) k, 0) =
      selCoin (t.plan.signs + t.plan.masks + k) false (t.plan.points t j ow false) := by
  simpa using coin_values (t := t) j ow k false

theorem coin_fit (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) {c : Bool → ℕ → Vals}
    (hc : ∀ b, ∀ j ∈ t.dealtTo b, t.plan.points t j (o j) b = curve t.f (c b) (G.point j)) (S : ℕ) (w : Bool) :
    ∃ cx : ℕ → Vals, ∀ j ∈ t.dealers.toFinset, selCoin S w (t.plan.points t j (o j) false) = curve t.f cx (G.point j) :=
  ⟨fun k => selCoin S w (c false k), fun j hj => by
    rw [hc false j ((seats_facts hG ht hn).2.2.2.2 false |>.2.2.2.2 j (List.mem_toFinset.1 hj)),
      curve_lin (selCoin S w) (selCoin_smul S w)]⟩

theorem coin_value_fst (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) {c : Bool → ℕ → Vals}
    (hc : ∀ b, ∀ j ∈ t.dealtTo b, t.plan.points t j (o j) b = curve t.f (c b) (G.point j)) (S : ℕ) (w : Bool)
    {X : Party G → PartyState G → Vals} (hX : ∀ j ow, X j ow = selCoin S w (t.plan.points t j ow false)) :
    (wide (MoulinMajority.through G.point t.dealers.toFinset (fun j => X j (o j)) 0)).1 =
      ofCoords (fun k : Fin 8 => totals t o false (S + k)) := by
  have e1 : MoulinMajority.through G.point t.dealers.toFinset (fun j => X j (o j)) 0 = selCoin S w (c false 0) := by
    rw [through_congr (v' := fun j => curve t.f (fun k => selCoin S w (c false k)) (G.point j)) (fun j hj => by
        rw [hX, hc false j ((seats_facts hG ht hn).2.2.2.2 false |>.2.2.2.2 j (List.mem_toFinset.1 hj)),
          curve_lin (selCoin S w) (selCoin_smul S w)]) 0,
      through_curve (dealers_nodes hG ht hn) (by rw [dealers_card hG ht hn]; omega), curve_zero]
  rw [e1, totals_eq hG ht hn hc]
  simp [wide, selCoin]

end MoulinHelped.Find
