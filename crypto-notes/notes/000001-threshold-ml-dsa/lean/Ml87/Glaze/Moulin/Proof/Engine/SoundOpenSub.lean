import Ml87.Glaze.Moulin.Proof.Engine.SoundOpenLin
import Ml87.Glaze.Moulin.Proof.Engine.SoundRing
-- A copy of `Moulin.Proof.Engine.SoundOpenSub`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
variable {G : Setup} {D : Scene G} {j : Party G} {V : Field G → O} {w : Part G → O}
attribute [local irreducible] strand low fold lift Z onCo uncell invQ

theorem err_sub (γ1 γ2 : O) (B : Field G → O) (za zb : Part G → O) (l : Relation G) :
    Cong l.mod (D.err γ1 B za l - D.err γ2 B zb l) ((γ1 - γ2) * D.b B l - D.map (fun p => za p - zb p) l) := by
  unfold Scene.err
  refine ((cong_cen _ _).sub (cong_cen _ _)).trans (cong_of_eq ?_)
  rw [show (fun p => za p - zb p) = za - zb from rfl, (lin_map D l).sub]; ring
theorem Line.mod_dvd (l : Relation G) : l.mod ∣ Q := by
  cases l with
  | cl c => show (if c.val < 4 then Q else if c.val < 8 then QK else if c.val < 12 then Q0 else Q) ∣ Q; split_ifs; exacts [dvd_rfl, QK_dvd_Q, Q0_dvd_Q, dvd_rfl]
  | ko r => exact QK_dvd_Q
  | _ => exact Q0_dvd_Q
theorem Ξ_bridge_congr (c : Fin 36) (hc : c.val < 12) (ym : Fin 6 → O) {v v' : Slot G → O}
    (h : ∀ s, D.Has (c / 4) s → v s = v' s) (sk sk' : O) (lk lk' : Fin 1 → O) :
    D.Ξ c ym v sk lk = D.Ξ c ym v' sk' lk' := by
  unfold Scene.Ξ; rw [if_pos hc, if_pos hc]
  congr 1
  exact sum_congr rfl fun s hs => by rw [h s (mem_filter.1 hs).2]
theorem Ξ_bridge_add (c : Fin 36) (hc : c.val < 12) (ym ym' : Fin 6 → O) (v v' : Slot G → O) (sk : O) (lk : Fin 1 → O) :
    D.Ξ c (ym + ym') (v + v') sk lk = D.Ξ c ym v sk lk + D.Ξ c ym' v' sk lk := by
  unfold Scene.Ξ; rw [if_pos hc, if_pos hc, if_pos hc]
  simp only [Pi.add_apply, lift_add, sum_add_distrib]; ring
theorem Ξ_lane (c : Fin 36) (hc : ¬ c.val < 12) (ym ym' : Fin 6 → O) (v v' : Slot G → O) (sk : O) (lk : Fin 1 → O) :
    D.Ξ c ym v sk lk = D.Ξ c ym' v' sk lk := by
  unfold Scene.Ξ; rw [if_neg hc, if_neg hc]
theorem shownSide_first (hV : First D V) : shownSide D.V = shownSide V := by
  funext s
  cases s with
  | ph k => exact congrArg _ (hV _ rfl).1
  | e0 r => exact (hV _ rfl).1
  | e1 r => exact (hV _ rfl).1
  | e2 i e => exact (hV _ rfl).1
  | e3 g => exact (hV _ rfl).1
  | _ => rfl
theorem secret_congr {w' : Part G → O} (h : ∀ p, Fixed D p → w' p = w p) (i : ℕ) (s : Slot G) (hs : D.Has i s) :
    D.secret w' s = D.secret w s := by
  have hsk := h .sk trivial; have huk := h .uk trivial
  cases s with
  | ph k => simp only [Scene.secret, hsk]
  | sk => exact hsk
  | uk => exact huk
  | e0 r => simp only [Scene.secret, hsk]
  | e1 r => simp only [Scene.secret, hsk, huk]
  | rk i' e => exact h _ hs.2
  | e2 i' e => simp only [Scene.secret, Scene.plain, h (.rk i' _) hs.2]
  | e3 g =>
    simp only [Scene.secret, Scene.plain, hsk, huk]
    congr 2
    exact sum_congr rfl fun i' hi' => sum_congr rfl fun e _ => by rw [h (.rk i' e) hi']

theorem subtracts : Subtracts := by
  intro G D j V w hD hV hw ⟨c, c', za, zb, hne, ha, hb⟩
  have hT := hD.card
  have hg : Gap (challenge c - challenge c') := ⟨c, c', hne, rfl⟩
  obtain ⟨δ, -, hδ⟩ := hg.inv
  set γ := challenge c - challenge c' with hγ
  let z : Part G → O := fun p => za p - zb p
  let lk : Fin 1 → O := fun r => δ * z (.lk r)
  obtain ⟨ia, ⟨ua, sa, ua', ka, ca, uba, cba⟩, cla, koa⟩ := ha
  obtain ⟨ib, ⟨ub, sb, ub', kb, cb, ubb, cbb⟩, clb, kob⟩ := hb
  have hT' : 4600 * D.T ≤ 4600 * 128 := Nat.mul_le_mul_left _ hT
  have hmiss (l : Relation G) (hl : l.mod = Q0) (hs : (Field.line l).step = 1) (hb : ∀ B : Field G → O, D.b B l = B (.line l))
      (hm : ∀ z, D.map z l = D.plain z l) {b : ℕ} (h1 : size (D.err (challenge c) D.V za l) ≤ b)
      (h2 : size (D.err (challenge c') D.V zb l) ≤ b) (hbq : 4 * b < Q0) : size (miss D V γ z l) ≤ 2 * b := by
    have e := err_sub (D := D) (challenge c) (challenge c') D.V za zb l
    rw [hl, hb, hm, (hV _ hs).1] at e
    unfold miss
    rw [cen_congr e.symm, cen_self ((Nat.mul_le_mul_left 2 (size_sub _ _)).trans_lt (by omega))]
    exact (size_sub _ _).trans (by omega)
  have hz (p : Part G) {b : ℕ} (h1 : size (za p) ≤ b) (h2 : size (zb p) ≤ b) : size (z p) ≤ 2 * b :=
    (size_sub _ _).trans (by omega)
  have hop : Opening D V γ z := {
    gap := hg
    ua := fun i hi e => ⟨In.sub (by norm_num) (ia i e) (ib i e), hz _ (ua i hi e).1 (ub i hi e).1,
      hmiss _ rfl rfl (fun _ => rfl) (fun _ => rfl) (ua i hi e).2 (ub i hi e).2 (by norm_num)⟩
    keys := ⟨(hz _ sa sb).trans (by omega), (hz _ ua' ub').trans (by omega), (hz _ ka kb).trans (by omega)⟩
    ub := fun g => (hmiss _ rfl rfl (fun _ => rfl) (fun _ => rfl) (uba g) (ubb g) (by norm_num; omega)).trans (by omega)
    ca := (hmiss _ rfl rfl (fun _ => rfl) (fun _ => rfl) ca cb (by norm_num; omega)).trans (by omega)
    cb := fun g => ⟨(hz _ (cba g).1 (cbb g).1).trans (by omega),
      (hmiss _ rfl rfl (fun _ => rfl) (fun _ => rfl) (cba g).2 (cbb g).2 (by norm_num; omega)).trans (by omega)⟩ }
  let w' : Part G → O := fun p => if Fixed D p then w p else δ * z p
  have hw'f (p : Part G) (hp : Fixed D p) : w' p = w p := if_pos hp
  have hw'lk (r : Fin 1) : w' (.lk r) = lk r := if_neg id
  have hw' (p : Part G) : Cong Q (γ * w' p) (z p) := by
    by_cases hp : Fixed D p
    · rw [hw'f p hp]; exact hw γ z hop p hp
    · simp only [w', if_neg hp]
      have := hδ.mul (Cong.refl Q (z p)); rwa [one_mul, mul_assoc] at this
  have hmap (l : Relation G) : Cong Q (γ * D.map w' l) (D.map z l) := by
    rw [← (lin_map D l).mul _ hg.in128]; exact (lin_map D l).cong hw'
  have hcl (k : Fin 36) : Cong (Relation.cl (G := G) k).mod (D.b D.V (.cl k)) (D.map w' (.cl k)) := by
    have e := err_sub (D := D) (challenge c) (challenge c') D.V za zb (.cl k)
    rw [cla k, clb k, sub_zero] at e
    exact hg.cancel (Line.mod_dvd _) ((cong_sub_zero.1 e.symm).trans ((hmap _).of_dvd (Line.mod_dvd _)).symm)
  have hide' (k : Fin 42) : D.hide w' k = D.hide w k := by
    unfold Scene.hide; rw [hw'f .ck trivial, hw'f (.cn k) trivial]
  have hcm (g : Fin 42) : D.V (.cm g) = V (.cm g) := (hV (.cm g) rfl).1
  refine ⟨γ, z, lk, hop, fun r => ?_, fun r => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have := hδ.mul (Cong.refl Q (z (.lk r))); rwa [one_mul, mul_assoc] at this
  · refine ⟨(hz _ (koa r).1 (kob r).1).trans (by omega), D.err (challenge c) D.V za (.ko r) - D.err (challenge c') D.V zb (.ko r),
      (size_sub _ _).trans (by have := (koa r).2; have := (kob r).2; omega), ?_⟩
    exact err_sub (D := D) (challenge c) (challenge c') D.V za zb (.ko r)
  · have e := hcl k
    simp only [Scene.b, Scene.map, if_pos hk, hide', shownSide_first hV, hcm] at e
    rw [Ξ_bridge_congr k hk _ (fun s hs => secret_congr hw'f _ s hs) _ 0 _ 0] at e
    have e2 : (fun g : Fin 6 => mask D V w (g.castAdd 36)) = (fun g => V (.cm (g.castAdd 36))) + fun g => -D.hide w (g.castAdd 36) := by
      funext g; simp only [mask, Pi.add_apply, sub_eq_add_neg]
    have e3 : full D V w = shownSide V + D.secret w := rfl
    rw [e2, e3, Ξ_bridge_add k hk]
    refine cong_sub_zero.1 ((cong_of_eq ?_).trans (cong_sub_zero.2 e))
    simp only [mask]; ring
  · have hk' : ¬ k.val < 12 := by omega
    have e := hcl k
    have hmod : (Relation.cl (G := G) k).mod = Q := by
      show (if k.val < 4 then Q else if k.val < 8 then QK else if k.val < 12 then Q0 else Q) = Q
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Scene.b, Scene.map, if_neg hk', hide', hcm, hmod, sub_zero] at e
    rw [hw'f .sk trivial, show (fun r => w' (.lk r)) = lk from funext hw'lk, Ξ_lane k hk' _ 0 _ 0] at e
    refine cong_sub_zero.1 ((cong_of_eq ?_).trans (cong_sub_zero.2 e))
    simp only [mask]; ring
end Moulin.Engine.Sound
