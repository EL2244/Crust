import ByRun.Sim
import ByRun.Static
import ByRun.Red
import Model.SG.Top
import Moulin.JTop
/-! From refinement to security, counted by run. -/
namespace Threshold.Moulin.ByRun
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.Fig Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop}

attribute [local irreducible] rprog in
theorem to_model (hR : Refines code room Rep) {W : Num → Com} (hW : ∀ d, (W d).Fit) (A : Adv XQ) (L : Lim) {q : Nat}
    (h0 : A.Budget Cmd.isXof q) (h1 : A.Budget Cmd.isCall L.n) (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r)
    (h4 : A.Budget Cmd.isKeygen L.g) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameP code W E pad A) ind) ≤
      rplay (setup W hW) L.cap L.n false (Borne (setup W hW)) (advR code room W (setup W hW) A) (rforged (SG.Spent (setup W hW) L.g))
        (boxSys K codec L.k L.r) + ((q + 2 ^ 31 * L.n + 2 ^ 15 * (2 * L.n) : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  generalize hc : ((q + 2 ^ 31 * L.n + 2 ^ 15 * (2 * L.n) : Nat) : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (by decide +kernel))
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (gameP code W E pad A) ind ≤
      ((model code room W (setup W hW) L A E pad).out (boxSys K codec L.k L.r)).E ind + c := fun E pad hE hp => by
    have b := advR_budget code room W (setup W hW) _ hR.cost A q L.n h0 h1 E
    have f := ((hopFair K codec (setup W hW) L.cap L.n false (Borne (setup W hW)) _
      (fun E => (A.via (red code room W (setup W hW) E pad) .init).map fun r => forgery r.1 r.2) (rforged (SG.Spent (setup W hW) L.g))
      (SK.onlyH_forged _)).2 E _ _ _ (b.2.1 pad (Orc.goodPads_supp hp).1) (b.2.2.1 pad (Orc.goodPads_supp hp).1) (b.2.2.2 pad (Orc.goodPads_supp hp).1)).2.2.1
    refine Rat.le_trans (game_le (hW := hW) hR hE hp A h1 h2 h3 h4) ?_
    rw [← unbox, ← hc]
    exact Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (coll_le codec L.k L.r _ _ f))
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (gameP code W E pad A) ind) ≤
      ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (advR code room W (setup W hW) A) (rforged (SG.Spent (setup W hW) L.g)) E).out
        (boxSys K codec L.k L.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold model rprog advR Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)

attribute [local irreducible] forger koH in
theorem secure_of (hR : Refines code room Rep) : Secure code (reduce code room) := by
  intro m W A q n k r g γ hW hm hγ hq hn h0 h1 h2 h3 h4
  obtain ⟨δ, G⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b : RWithin (advR code room W (setup W hW) A) (q + 2 ^ 31 * n) (q + 2 ^ 31 * n) (2 * n) n :=
    advR_budget code room W (setup W hW) _ hR.cost A q n h0 h1
  have S := sealed62 K
  have s1 := SG.forges (hops2 K) holds1025 tier62 true codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) (Lim.cap ⟨n, k, r, g / m⟩) m ⟨n, k, r⟩ δ γ G
    ⟨hm.1, e ▸ stays_setup hW hm.2⟩ rfl _ _ _ _ (by simp only [Lim.cap]; omega)
    (by dsimp only; omega) (by omega) (by omega) false _ b
  have s2 := ((S.2.1 codec (setup W hW) (Lim.cap ⟨n, k, r, g / m⟩) ⟨n, k, r⟩ _ _ _ _ (by dsimp only; omega)).1 false _ b).2.1
  have s3 := S.2.2 codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (Borne (setup W hW)) _ _ (rforged (SG.Spent (setup W hW) g))
    _ _ _ _ (SK.onlyH_forged _) b
  simp only [reduce, e]
  refine ⟨?_, fun sb M t => (s2 sb M t).mono (by omega), (budget_two s3.1 s3.2.1).mono (by omega)⟩
  have t1 := to_pt code W hW _ hR.cost_le A q n h0 h1
  have t2 := to_model hR hW A ⟨n, k, r, g⟩ h0 h1 h2 h3 h4
  have t3 := small_le (SK.γ_nonneg G) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * n)) (a := q + 2 ^ 33 * (n + 1)) (x := q + 2 ^ 31 * n + 57) (n := n)
    (c := k * r) (by omega) (by omega) (by omega)
  have t4 := factor_le (m := q + 2 ^ 31 * n + 2 ^ 10) (by omega)
  have x0 : 0 ≤ envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameP code W E pad A) ind :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  have t5 := Rat.mul_le_mul_of_nonneg_right t4 x0
  have t6 : (0 : Rat) ≤ 1 / 2 ^ 278 + ((q + 2 ^ 31 * n + 57 : Nat) : Rat) / 2 ^ 528 :=
    Rat.add_nonneg (by decide +kernel) (Rat.div_def .. ▸ Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel))
  rw [Rat.add_assoc] at s1
  replace s1 := more Rat.natCast_nonneg (seeds_le (a := q + 2 ^ 33 * (n + 1)) (n := n) rfl (by omega) _ _) s1
  rw [← Rat.add_assoc] at s1
  simp only [rsucc, storeLoss, if_true, roLoss, hard, kemGap, Lim.cap] at s1 t2
  simp only [advKem, Lim.cap]
  generalize delta γ _ n (k * r) = D at *
  generalize fac (q + 2 ^ 31 * n + 2 ^ 10) = F at *
  generalize (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameP code W E pad A) ind) = X at *
  generalize succ (codeMachine code) W Fips.verify A = S₀ at *
  refine final t1 t5 t6 (Rat.le_trans t2 (Rat.add_le_add_right.2 s1)) t3
end Threshold.Moulin.ByRun
