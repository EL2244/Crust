import MoulinCores.Witness.Engine.When.Truth

/-! # The tests pass together on some path -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Circuits Point
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named

/-- The point has a zero nonce, zero dithers, `ξ' = 16 c s₂`, `y = 0` and `y' = c s₂`. -/
theorem testsMet (good : ProgramsGood) : TestsMet := by
  intro p F C' X c a₀ g msg k ε N H T key fit s1 hc x small hw room
  have ⟨J, _, _, ha, _, _, _, s2, kt⟩ := fit
  have ok := J.frame
  have ft := fit_sampleInBall _ hc
  have valid := zero_signs s1 s2 H msg
  have b₁ : size (scale (sampleInBall (H (commitment H key.pub.pk msg 0))) (Common.low key.pub.2)) ≤ 49 * 4096 := size_scale_challenge_int _ (size_low_le _)
  have b₂ : size (scale (sampleInBall (H (commitment H key.pub.pk msg 0))) key.2.2) ≤ 49 * 4 := size_scale_challenge_int _ s2
  simp only [Valid, accepts, verify_fixed, pure_bind] at valid
  replace valid := of_eq_true (Prog.ret.inj valid)
  generalize hcd : sampleInBall (H (commitment H key.pub.pk msg 0)) = ch at hc ft valid b₁ b₂
  let n : Nonce := ⟨⟨0, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, (0 : Pieces (Fin 256 → Short)) U - 0⟩, 0, 0⟩
  obtain ⟨E, hE, hb⟩ := coin_passes (verdict coinTail) J.profile.scale ft (shifts _ ch s1 kt ft) n rfl rfl 0
  obtain ⟨cb, -, hcb⟩ := (PMF.mem_support_map_iff _ _ _).1 (ok.circuits.2.2.2.2.1.symm ▸ hE)
  obtain ⟨nb, -, hnb⟩ := (PMF.mem_support_map_iff _ _ _).1 (ok.circuits.2.1.2.symm ▸ (entry_support (x := 0)).2 (by simp))
  obtain ⟨ξ, ξ0, ξE⟩ := exists_dealt (C' := C') ok c 0 a₀ (16 * scale ch (modq key.2.2))
  obtain ⟨j₀, hj₀⟩ : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  let a : Program → F.Sources × F.Values
    | .attempts => ({ (default : F.Sources) with xi := fun c => ξ c.2.1 c.2.2 }, 0)
    | .nonces => ({ (default : F.Sources) with bits := fun _ _ b => nb (some b), sign := fun _ _ => (nb none).val }, 0)
    | .kits => ({ (default : F.Sources) with coin := fun _ => cb }, 0)
  let y₀ (j : p.Party) : Pair := if j = j₀ then (0, scale ch key.2.2) else 0
  obtain ⟨hash, t, ap, ht⟩ := exists_names (C' := C') c g a
  have core (g salt i) : coreValue (order c .attempts g salt) (handOf (C' := C') key (a .attempts)).t (handOf (C' := C') key (a .attempts)).car a₀ i =
      (16 * scale ch (modq key.2.2)) i := (if_pos ⟨⟨rfl, ha.trans_lt Nat.one_pos⟩, rfl⟩).trans
    ((sum_congr rfl fun d _ => congrArg _ (part_hand key _ _ rfl _ (ξ0 _ d))).trans (ξE i))
  have dz (j l i b) : part (handOf (C' := C') key (a .attempts)).t j (·.1.dither a₀ l i b) = 0 := part_hand key _ _ rfl _ fun _ => rfl
  have sumW {w : p.Party → Vec 6 Fq} (h : ∀ j ∈ p.signers c, w j = image key.1.2 (y₀ j)) : ∑ j ∈ p.signers c, w j = scale ch (modq key.2.2) := by
    rw [sum_eq_single j₀ (fun j hj ne => by rw [h j hj, show y₀ j = 0 from if_neg ne, image_zero]) fun z => (z hj₀).elim, h _ hj₀,
      show y₀ j₀ = _ from if_pos rfl, Common.image, modq_zero, app_zero, zero_add, modq_scale]
  obtain ⟨m, hm, o, rid, e, x', hx, cl, link⟩ := runs_meet (all := false) (N := N) (H := H) (T := T) good fit ap g t y₀ fun _ salt w hw' => by
    intro o P h e e'
    have has : o.Has .attempts a₀ := ⟨rfl, ha.trans_lt Nat.one_pos⟩
    simp only [P, h, o, ht, privately_terms has, ownTerm_own, summed_terms _ _ has, core, dz, sum_add_distrib, sumW hw']
    funext i
    simp only [Circuits.number, ZMod.val_zero, mul_zero, sum_const_zero, Nat.cast_zero, zero_mul, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
      Pi.ofNat_apply, Pi.zero_apply]
    change _ = (0 : Fq)
    linear_combination -(scale ch (modq key.2.2) i) * sixteen_inv
  obtain ⟨V, hd, gs, salt, a', e₂, e₁, ⟨ea, fl⟩, -, sh, ⟨n₁, n₂, n₃⟩, kit, di, -, pt, notes, rd⟩ := truth fit cl
  obtain rfl : a' = a := funext fun k => (ea k).trans (ht ..)
  obtain ⟨r, hr⟩ := (lawWith (step X N H T hash key) (after c key.pub msg fun i => (Order.sumOfCells a₀ x'.1 i / 2 ^ (p.r - 4) : ℕ)) x'.2).support_nonempty
  refine ⟨hash, t, ap, m, hm, _, e, r, by rw [e, ending]; exact mem_lawWith_seq.2 ⟨x', hx, hr⟩, V, ?_⟩
  rw [step_eq, after, show Honest.late = lateOn _ _ from funext fun x => by rcases x with _ | _ | _ <;> rfl] at hr
  obtain ⟨D, hD⟩ := after_desk _ _ r hr
  rw [hD]
  refine ⟨⟨sh.points, sh.nonce, sh.coin⟩, ?_⟩
  obtain ⟨f₁, f₂⟩ := fl rfl
  obtain ⟨d, rd⟩ := rd f₂
  have lt : flat p < Common.q := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    ((Nat.pow_le_pow_right two_pos (show p.r₂ ≤ 13 by have := ok.engine.1.sizes; omega)).trans (by norm_num))
  have low : V.low key (2, 0) ch = fun _ => (x : Fq) := funext fun i => by
    simp only [Vault.low, pt, core, Pi.sub_apply, Profile.moved, Order.sumOfCells, Order.reply, f₁, ZMod.val_cast_of_lt lt, x]
    push_cast; ring
  have arc : (V.tries (2, 0)).arc = 0 := funext fun i => by
    rw [rd.arc ft s2 (low ▸ hw i), low, di, ZMod.val_cast_of_lt small]
    simp only [dz, Circuits.number, ZMod.val_zero, mul_zero, sum_const_zero, Nat.cast_zero, zero_sub, Pi.zero_apply, neg_eq_zero, x, Nat.cast_mul]
    exact mul_eq_zero_of_left (by decide) _
  have y0 : ∑ j ∈ p.signers c, x'.2.1.noise (2, 0) j = 0 := sum_eq_zero fun j hj => by
    rw [(link rfl j hj).2]; simp only [y₀]; split_ifs <;> exact modq_zero
  have yW : ∑ j ∈ p.signers c, ((m.2.2.records rid).bind (·.priv j)).elim 0 (· a₀) = scale ch (modq key.2.2) := sumW fun j hj =>
    Eq.trans (by dsimp only; cases (m.2.2.records rid).bind (·.priv j) <;> rfl) (link rfl j hj).1
  have nx : (V.nonces (1, 0)).x = 0 := n₁.trans (funext fun i => (congrArg _ (funext fun
    | none => (congrArg (parity (n := 16)) (tot_hand key (a .nonces) (·.1.sign a₀ i) rfl)).trans (parity_val (nb none))
    | some b => tot_hand key (a .nonces) (·.1.bits a₀ i b) rfl)).trans hnb)
  have nn : V.nonces (1, 0) = n := by
    have := sh.nonce.2.2.1
    generalize V.nonces (1, 0) = n' at *
    obtain ⟨⟨_, _⟩, _, _⟩ := n'
    dsimp only at nx n₂ n₃ this
    subst nx n₂ n₃ this; rfl
  simp only [Tests, trueSig, signature, arc, hcd, y0, yW, low, app_zero, sub_zero]
  refine ⟨fun j hj l hl => (notes j hj l hl).trans (congrArg some (f₂ l hl)), hc, hw, ?_, by simpa [signature] using valid.1.1, ?_,
    by simpa [signature] using valid.2⟩
  · rw [Vault.masked, sh.nonce.1, nn, kit]; exact hcb ▸ hb
  · have : centred (scale ch (modq key.2.2)) = scale ch key.2.2 := by rw [← modq_scale]; exact centred_modq _ (b₂.trans (by norm_num))
    have b₃ : size (scale ch (Common.low key.pub.2) - scale ch key.2.2) ≤ size (scale ch (Common.low key.pub.2)) + size (scale ch key.2.2) :=
      size_le_iff.2 fun i => (Int.natAbs_sub_le _ _).trans (add_le_add (size_le_iff.1 le_rfl i) (size_le_iff.1 le_rfl i))
    rw [this]; omega

end MoulinCores.Run.Honest
