import Ml87.Glaze.Moulin.Proof.Engine.FactsGamma
import Ml87.Glaze.Moulin.Proof.Engine.FactsMaps
import Ml87.Glaze.Moulin.Proof.Engine.FormAlgMid
-- A copy of `Moulin.Proof.Engine.FormAlgTau`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G)
attribute [local irreducible] cen pos upload co poly onCo strand uncell cell near lift low fold six

theorem bridge_cong {M : ℕ} {c : Fin 36} (hc : c.val < 12) {ym ym' : Fin 6 → O} {v v' : Slot G → O} (sk sk' : O)
    (lk lk' : Fin 1 → O) (hy : ∀ g, Cong M (ym g) (ym' g)) (hv : ∀ s, D.Has (c / 4) s → Cong M (v s) (v' s)) :
    Cong M (D.Ξ c ym v sk lk) (D.Ξ c ym' v' sk' lk') := by
  unfold Scene.Ξ
  rw [if_pos hc, if_pos hc]
  exact (Cong.sum _ fun g _ => (hy g).map _ (lift_add _)).add
    (Cong.sum _ fun s hs => (hv s (mem_filter.1 hs).2).map _ (lift_add _))
theorem lane_eq {c : Fin 36} (hc : ¬ c.val < 12) (ym ym' : Fin 6 → O) (v v' : Slot G → O) (sk : O) (lk : Fin 1 → O) :
    D.Ξ c ym v sk lk = D.Ξ c ym' v' sk lk := by
  unfold Scene.Ξ
  rw [if_neg hc, if_neg hc]
theorem mod_dvd (c : Fin 36) : (Relation.cl (G := G) c).mod ∣ Q := by
  show (if c.val < 4 then Q else if c.val < 8 then QK else if c.val < 12 then Q0 else Q) ∣ Q
  split_ifs
  exacts [dvd_rfl, QK_dvd_Q, Q0_dvd_Q, dvd_rfl]
abbrev bridgeMod (i : ℕ) : ℕ := if i = 2 then Q0 else if i = 1 then QK else Q
theorem mod_bridge {c : Fin 36} (hc : c.val < 12) : (Relation.cl (G := G) c).mod = bridgeMod (c.val / 4) := by
  show (if c.val < 4 then Q else if c.val < 8 then QK else if c.val < 12 then Q0 else Q) = _
  unfold bridgeMod
  split_ifs <;> first | rfl | omega
variable (x : FirstDraws G) (X : Fin 86 → O) (ym : Fin 3 → Fin 256 → ℤ) (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O)
  (u : Field G → O) (g : Fin 2 → O)
def allW : Part G → O := withLk (g - own x) (coverW X x.w)
def allE : Relation G → O := withKo (g - own x) (coverE X x.e)
theorem shown_own (ko : Fin 1 → O) (cl : Fin 36 → O) (i : ℕ) (s : Slot G) (hs : D.Has i s) :
    Cong (bridgeMod i) (shownSide (fields (D.first (full x X ym cu gm) (padded u 0)) ko cl) s)
      (view D x s - D.secret (allW x X g) s) := by
  rw [cong_iff_red]
  cases s with
  | ph k =>
    obtain ⟨rfl, hk⟩ := hs
    have e : D.first (full x X ym cu gm) (padded u 0) (.ct k) = upload (D.s.a k * x.w .sk + x.nz k + 0) := if_pos hk
    show red Q ((π0 : ℤ) • D.first (full x X ym cu gm) (padded u 0) (.ct k)) =
      red Q (x.nz k - cen π0 (pos Q (D.s.a k * x.w .sk + x.nz k)) - -(D.s.a k * x.w .sk))
    rw [e, add_zero, cong_iff_red.1 (upload_cong _)]
    exact congrArg _ (by ring)
  | sk => exact congrArg _ (sub_self (x.w .sk)).symm
  | uk => exact congrArg _ (sub_self (x.w .uk)).symm
  | rk i e => exact congrArg _ (sub_self (x.w (.rk i e))).symm
  | e0 r =>
    obtain rfl : i = 1 := hs
    show red QK (pos QK (D.s.ka r * x.w .sk + x.e0 r + 0)) = red QK (x.e0 r - -(D.s.ka r * x.w .sk))
    rw [red_pos]; exact congrArg _ (by ring)
  | e1 r =>
    obtain rfl : i = 1 := hs
    show red QK (pos QK (Γ • (x.w .sk) - D.s.ka r * x.w .uk + x.e1 r + 0)) =
      red QK (x.e1 r - -(Γ • (x.w .sk) - D.s.ka r * x.w .uk))
    rw [red_pos]; exact congrArg _ (by ring)
  | e2 k e =>
    obtain ⟨rfl, -⟩ := hs
    show red Q0 (pos Q0 (D.plain (allW x X g) (.ua k e) + x.e (.ua k e) + 0)) =
      red Q0 (x.e (.ua k e) - -D.plain (allW x X g) (.ua k e))
    rw [red_pos]; exact congrArg _ (by ring)
  | e3 k =>
    obtain rfl : i = 2 := hs
    show red Q0 (pos Q0 (D.plain (allW x X g) (.ub k) + x.e (.ub k) + 0)) =
      red Q0 (x.e (.ub k) - -D.plain (allW x X g) (.ub k))
    rw [red_pos]; exact congrArg _ (by ring)
theorem shown_padded : shownSide (padded u 0) = 0 := funext fun s => by
  cases s <;> rfl
theorem first_cm (k : Fin 42) : red Q (D.first (full x X ym cu gm) (padded u 0) (.cm k)) =
    red Q (D.hide (allW x X g) k + Fin.append (six ym) gm k + u (.cm k)) := red_pos _ _
theorem claim_own (c : Fin 36) : Cong (Relation.cl (G := G) c).mod
    (D.b (fields (D.first (full x X ym cu gm) (padded u 0)) (koOwn D x g) (clOwn D x g ym gm)) (.cl c))
    (D.map (allW x X g) (.cl c) + D.b (padded u 0) (.cl c)) := by
  set m := D.first (full x X ym cu gm) (padded u 0)
  have h1 := red_of_dvd (mod_dvd (G := G) c) (first_cm D x X ym cu gm u g (c.natAdd 6))
  rw [Fin.append_right] at h1
  have h2 : red (Relation.cl (G := G) c).mod (clOwn D x g ym gm c) = red _ (D.Ξ c (six ym) (view D x) (x.w .sk)
    (fun r => allW x X g (.lk r)) + gm c) := red_pos _ _
  show Cong _ (clOwn D x g ym gm c - m (.cm (c.natAdd 6)) - if c.val < 12 then
      D.Ξ c (fun k => m (.cm (k.castAdd 36))) (shownSide (fields m (koOwn D x g) (clOwn D x g ym gm))) 0 0 else 0)
    (D.Ξ c (fun k => -D.hide (allW x X g) (k.castAdd 36)) (D.secret (allW x X g)) (x.w .sk) (fun r => allW x X g (.lk r)) -
      D.hide (allW x X g) (c.natAdd 6) + (0 - u (.cm (c.natAdd 6)) - if c.val < 12 then
      D.Ξ c (fun k => u (.cm (k.castAdd 36))) (shownSide (padded u 0)) 0 0 else 0))
  rw [cong_iff_red, shown_padded]
  split_ifs with hc
  · have h3 := bridge_cong D (M := (Relation.cl (G := G) c).mod) hc (ym := fun k => m (.cm (k.castAdd 36)))
      (ym' := fun k => D.hide (allW x X g) (k.castAdd 36) + six ym k + u (.cm (k.castAdd 36)))
      (v := shownSide (fields m (koOwn D x g) (clOwn D x g ym gm))) (v' := view D x - D.secret (allW x X g)) 0 0 0 0
      (fun k => cong_iff_red.2 (by
        have := red_of_dvd (mod_dvd (G := G) c) (first_cm D x X ym cu gm u g (k.castAdd 36))
        rwa [Fin.append_left] at this))
      fun s hs => mod_bridge (G := G) hc ▸ shown_own D x X ym cu gm u g _ _ _ s hs
    have h4 := Ξ_add D c (fun k => D.hide (allW x X g) (k.castAdd 36) + six ym k + u (.cm (k.castAdd 36)))
      (fun k => -D.hide (allW x X g) (k.castAdd 36)) (view D x - D.secret (allW x X g)) (D.secret (allW x X g)) 0 (x.w .sk) 0
      fun r => allW x X g (.lk r)
    have h5 := Ξ_add D c (six ym) (fun k => u (.cm (k.castAdd 36))) (view D x) 0 (x.w .sk) 0 (fun r => allW x X g (.lk r)) 0
    rw [sub_add_cancel, zero_add, zero_add, show ((fun k : Fin 6 => D.hide (allW x X g) (k.castAdd 36) + six ym k +
      u (.cm (k.castAdd 36))) + fun k => -D.hide (allW x X g) (k.castAdd 36)) = six ym + fun k => u (.cm (k.castAdd 36)) from
      funext fun k => by simp only [Pi.add_apply]; ring] at h4
    rw [add_zero, add_zero, add_zero, h4] at h5
    have h6 := congrArg (red (Relation.cl (G := G) c).mod) h5
    rw [cong_iff_red] at h3
    simp only [map_add, map_sub, map_zero] at h1 h2 h6 ⊢
    linear_combination h2 - h1 - h3 - h6
  · rw [lane_eq D hc _ (fun k => -D.hide (allW x X g) (k.castAdd 36)) _ (D.secret (allW x X g))] at h2
    simp only [map_add, map_sub, map_zero] at h1 h2 ⊢
    linear_combination h2 - h1
theorem line_own (hx : ∀ c, x.e (.cl c) = 0) (l : Relation G) : Cong l.mod
    (D.b (fields (D.first (full x X ym cu gm) (padded u 0)) (koOwn D x g) (clOwn D x g ym gm)) l)
    (D.map (allW x X g) l + allE x X g l + D.b (padded u 0) l) := by
  cases l with
  | cl c =>
    rw [show allE x X g (.cl c) = 0 from hx c, add_zero]
    exact claim_own D x X ym cu gm u g c
  | ko r =>
    show Cong _ (koOwn D x g r) (koOwn D x g r + 0)
    rw [add_zero]; exact .refl _ _
  | _ => exact cong_pos Q0 _
theorem tau_cong {y y' : Relation G → O} (h : ∀ l, Cong l.mod (y l) (y' l)) : tau y = tau y' := funext fun l => by
  cases l with
  | ko r => exact cut_congr 47 (h (.ko r))
  | _ => exact pos_congr (h _)
theorem answers_own (zk : Fin 86 → O) (mask : Fin 2 → O) (mw : Part G → O) (γ : O) :
    withLk (γ • (g - own x) + mask) (coverW zk (mw + γ • x.w)) =
      withLk mask (coverW (zk - γ • X) mw) + γ • allW x X g := funext fun p => by
  cases p <;> simp only [withLk, coverW, allW, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nth_add, nth_sub,
    nth_mul] <;> ring
theorem noises_own (zk : Fin 86 → O) (mask : Fin 2 → O) (me : Relation G → O) (γ : O) (l : Relation G) :
    withKo (γ • (g - own x) + mask) (coverE zk (me + γ • x.e)) l =
      withKo mask (coverE (zk - γ • X) me - γ • D.b (padded u 0)) l + γ * (allE x X g l + D.b (padded u 0) l) := by
  cases l with
  | ko r =>
    simp only [withKo, allE, nth_add, nth_mul, show D.b (padded u 0) (.ko r) = 0 from rfl]; ring
  | _ =>
    simp only [withKo, coverE, allE, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nth_sub, nth_mul]; ring
theorem tau_form (hx : ∀ c, x.e (.cl c) = 0) (zk : Fin 86 → O) (mask : Fin 2 → O) (mw : Part G → O) (me : Relation G → O)
    (c : Coin3) : let γ := challenge c; let zl := γ • (g - own x) + mask
    tau (D.map (withLk mask (coverW (zk - γ • X) mw)) + withKo mask (coverE (zk - γ • X) me - γ • D.b (padded u 0))) =
      tau (D.map (withLk zl (coverW zk (mw + γ • x.w))) + withKo zl (coverE zk (me + γ • x.e)) -
        γ • D.b (fields (D.first (full x X ym cu gm) (padded u 0)) (koOwn D x g) (clOwn D x g ym gm))) := by
  intro γ zl
  refine tau_cong fun l => ?_
  have h := cong_iff_red.1 (line_own D x X ym cu gm u g hx l)
  rw [cong_iff_red, Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, answers_own x X g,
    noises_own D x X u g, lineMap_add, lineMap_mul D (In_gamma c)]
  simp only [map_add, map_sub, map_mul] at h ⊢
  linear_combination red l.mod γ * h
end Moulin.Engine.Hiding
