import Model.S2.Sharp3
import Model.S2.PkCount
import Model.S2.Join
namespace E2E.S2
open MM Fields Classical Skel Skel.Dist Skel.Q E2E.RO E2E.RO.Open E2E.QM
variable {K : Kem1} {R : Reg' K} {α : Type}

/-- The bound of the real game when y bounds the game over the ideal store, with n = qR + 2^15 qM calls of the store. -/
def totalS (c : Caps2) (γ e₁ e₂ e₃ kem y : Rat) (q qR qM qA : Nat) : Rat :=
  facD e₁ e₃ q (qR + 2 ^ 15 * qM) * (facB e₁ e₂ e₃ q (255 * qA) (qR + 2 ^ 15 * qM) *
    (y + collP q (qR + 2 ^ 15 * qM) + errS γ e₁ e₂ e₃ q qR (qR + 2 ^ 15 * qM) (2 ^ 15 * qM) (256 * qM)) + kem +
    errD γ e₁ e₃ q (qR + 2 ^ 15 * qM) (c.nk * c.cm) (255 * qA))
theorem errS_nn {γ e₁ e₂ e₃ : Rat} (hγ : 0 ≤ γ) (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃) (q r n m nc : Nat) :
    0 ≤ errS γ e₁ e₂ e₃ q r n m nc := by
  have f : (0 : Rat) ≤ 4 := by decide
  exact A (A (δBox_nonneg hγ ..) (M (inv1 h₁ (by decide)) (M (nn _) (M f (A (w_nn _) (M (nn _) (w_nn _)))))))
    (M (A (A (M (inv1 h₃ (by decide)) (M (nn _) (w_nn _))) (M (inv1 h₁ (by decide)) (M (nn _) (w_nn _))))
      (M (inv1 h₂ (by decide)) (w_nn _))) (M f (nn _)))
attribute [local irreducible] envLaw tabs errD errS readAll gameT idealT realT plainT realU kemQ in
theorem to_idealS (hp : Hops K) (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named gap : Bool) (A : Adv2 R α)
    {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) {δ γ : Rat} (G : K.toKem.Good δ γ) {qH q qR qM qA : Nat}
    (hA : Within2 A qH q qR qM qA) : Ev fun zs => ∀ e₁ e₂ e₃ : Rat, 0 < e₁ → 0 < e₂ → 0 < e₃ → qsucc pr cd U cap c named A fin ≤
      totalS c γ e₁ e₂ e₃ (kemQ pr cd U cap c named A fin gap δ γ qA) (spare R zs (idealVal pr cd U cap c named A fin)) q qR qM qA := by
  have n := hp.count R pr U cap c named α A fin hf qH q qR qM qA hA
  have r := ev_around (R := R) fun E h τ => hp.real R pr cd U cap c named α A fin hf E h τ
  have k := hp.kem R pr cd U cap c named gap α A fin δ γ G qA fun E h => (n E h).2.2.2.2.2
  have p := ev_around (R := R) fun E h τ => hp.pub cd R.snd c.nk c.cm q _ (gameT pr U cap c named A fin E h) (n E h).1 (n E h).2.2.1 τ
  have z : Ev fun zs : List (Call K) => ∀ x ∈ R.snd.pts, x ∈ zs := ⟨R.snd.pts, fun _ _ h => h⟩
  refine (((r.and k).and p).and z).mono fun zs hn ⟨⟨⟨r, k⟩, p⟩, z⟩ e₁ e₂ e₃ h₁ h₂ h₃ => ?_
  have hγ := SK.γ_nonneg G
  have one : (0 : Rat) ≤ 1 := by decide
  have s : spare R zs (idealVal pr cd U cap c named A fin) = around R fun E h τ =>
      mean R.snd zs (idealT cd c.nk c.cm true (gameT pr U cap c named A fin E h) [] ({ τ := τ }, {})) := by
    unfold spare idealVal around mean
    rw [E_comm]
    exact E_congr _ fun E => E_comm _ _ _
  rw [s]
  exact ar (around_le (F := fun _ E h τ => val (univ Big) [] (realU cd c.nk c.cm (gameT pr U cap c named A fin E h) { τ := τ })) (zs := zs)
      (G := fun zs E h τ => mean R.snd zs (realT cd c.nk c.cm (gameT pr U cap c named A fin E h) (· ∈ zs) [] ({ τ := τ }, {}))) one Rat.le_refl
      fun E a u b => by rw [Rat.add_zero, Rat.one_mul]; exact r E a u b)
    (around_le (F := fun zs E h τ => mean R.snd zs (realT cd c.nk c.cm (gameT pr U cap c named A fin E h) (· ∈ zs) [] ({ τ := τ }, {})))
      (G := fun zs E h τ => mean R.snd zs (plainT cd c.nk c.cm (gameT pr U cap c named A fin E h) true (· ∈ zs) [] ({ τ := τ }, {})))
      (facD_nn h₁ h₃ ..) (errD_nn hγ h₁ h₃ ..) fun E _ u _ =>
        hp.draw cd δ γ G e₁ e₃ h₁ h₃ R.snd c.nk c.cm q _ _ _ (n E u.1).1 (n E u.1).2.2.1 (n E u.1).2.2.2.2.2 zs hn u.2) k
    (around_le (F := fun zs E h τ => mean R.snd zs (plainT cd c.nk c.cm (gameT pr U cap c named A fin E h) false (· ∈ zs) [] ({ τ := τ }, {})))
      (G := fun zs E h τ => mean R.snd zs (idealT cd c.nk c.cm false (gameT pr U cap c named A fin E h) [] ({ τ := τ }, {})))
      (facB_nn h₁ h₂ h₃ ..) (errS_nn hγ h₁ h₂ h₃ ..) fun E _ u _ =>
        hopBoxS K cd δ γ G e₁ e₂ e₃ h₁ h₂ h₃ R.snd c.nk c.cm q _ _ _ _ _ _ (n E u.1).1 (n E u.1).2.1
          (pk_count pr U cap c named A hf hA E u.1) (n E u.1).2.2.1 (n E u.1).2.2.2.1
          (n E u.1).2.2.2.2.1 zs hn z u.2)
    (around_le (F := fun zs E h τ => mean R.snd zs (idealT cd c.nk c.cm false (gameT pr U cap c named A fin E h) [] ({ τ := τ }, {})))
      (G := fun zs E h τ => mean R.snd zs (idealT cd c.nk c.cm true (gameT pr U cap c named A fin E h) [] ({ τ := τ }, {}))) one (collP_nn ..)
      fun E a u b => by rw [Rat.one_mul]; exact p E a u b)
    (facD_nn h₁ h₃ ..) (facB_nn h₁ h₂ h₃ ..)
theorem total_monoS (c : Caps2) {γ e₁ e₂ e₃ kem y y' : Rat} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃) (h : y ≤ y') (q qR qM qA : Nat) :
    totalS c γ e₁ e₂ e₃ kem y q qR qM qA ≤ totalS c γ e₁ e₂ e₃ kem y' q qR qM qA :=
  Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left
    (Rat.add_le_add_right.2 (Rat.add_le_add_right.2 h)) (facB_nn h₁ h₂ h₃ ..)))) (facD_nn h₁ h₃ ..)

end E2E.S2
