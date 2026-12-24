import LowerBounds.Aggregate.Shared.Statement
import LowerBounds.Aggregate.Shared.Proof.Collide
import LowerBounds.Aggregate.Proof.Lensed
/-! # Digests, spread and returned values in the shared world, and the size bound -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common Common.Regularity
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 14000
variable {N L : ℕ} {M : Type} (who seed : Fin N → Fin N)

/-- The input of the key digest at place `j`. -/
def World.pkAt (w : World N M) (j : Fin N) : Rho × Vec 6 (Fin 1024) := (w.share who seed).pk j

def partsS (j : Fin N) : Lens (World N M) Parts where
  get w := (w.expandA (w.rho (seed (who j))), w.s1 (who j), w.s2 (who j), w.ball)
  set w p := { w with expandA := update w.expandA (w.rho (seed (who j))) p.1, s1 := update w.s1 (who j) p.2.1,
                      s2 := update w.s2 (who j) p.2.2.1, ball := p.2.2.2 }
  get_set := by simp
  set_get := by simp
  set_set := by simp
def matS (c : Fin N) : Lens (World N M) Mat :=
  ⟨fun w => w.expandA (w.rho c), fun w A => { w with expandA := update w.expandA (w.rho c) A }, by simp, by simp, by simp⟩
def s1S (a : Fin N) : Lens (World N M) (Vec 5 (Fin 9)) :=
  ⟨fun w => w.s1 a, fun w s => { w with s1 := update w.s1 a s }, by simp, by simp, by simp⟩
def trS (j : Fin N) : Lens (World N M) Dig where
  get w := w.tr (w.pkAt who seed j)
  set w b := { w with tr := update w.tr (w.pkAt who seed j) b }
  get_set w b := update_self (w.pkAt who seed j) b w.tr
  set_get w := by simp
  set_set w b b' := congrArg (fun t => { w with tr := t }) (update_idem (a := w.pkAt who seed j) b b' w.tr)
def muS (j : Fin N) (m : M) : Lens (World N M) Dig where
  get w := w.mu (w.tr (w.pkAt who seed j), m)
  set w b := { w with mu := update w.mu (w.tr (w.pkAt who seed j), m) b }
  get_set w b := update_self (w.tr (w.pkAt who seed j), m) b w.mu
  set_get w := by simp
  set_set w b b' := congrArg (fun t => { w with mu := t }) (update_idem (a := (w.tr (w.pkAt who seed j), m)) b b' w.mu)

variable [Fintype M]

/-- Two distinct keys have one public key with probability at most `2^-256`. -/
theorem Pr_pk {i j : Fin N} (hij : who i ≠ who j) :
    (Pr fun w : World N M => w.pkAt who seed i = w.pkAt who seed j) ≤ 1 / 2 ^ 256 := by
  by_cases hs : seed (who i) = seed (who j)
  · have h1 : (Pr fun w : World N M => ¬ Wide (sval (w.s1 (who i)) - sval (w.s1 (who j)))) ≤ 1 / 2 ^ 500 :=
      (s1S (who i)).Pr_le fun w => by
        simp only [s1S, update_self, update_of_ne hij.symm]
        exact Pr_narrow _
    have h2 : (Pr fun w : World N M => Wide (sval (w.s1 (who i)) - sval (w.s1 (who j))) ∧
        high (tOf (w.expandA (w.rho (seed (who j)))) (w.s1 (who i)) (w.s2 (who i))) =
          high (tOf (w.expandA (w.rho (seed (who j)))) (w.s1 (who j)) (w.s2 (who j)))) ≤ 1 / 2 ^ 269 :=
      (matS (seed (who j))).Pr_le fun w => by
        simp only [matS, update_self]
        by_cases hw : Wide (sval (w.s1 (who i)) - sval (w.s1 (who j)))
        · exact (Pr_mono fun A hA => hA.2).trans (Pr_high_eq hw _ _)
        · exact (Pr_mono (F := fun _ => False) fun A hA => hw hA.1).trans (Pr_false.trans_le (by positivity))
    refine (Pr_mono fun w hw => (Classical.em _).symm.imp_right fun a => ⟨a, ?_⟩).trans
      ((Pr_or _ _).trans ((add_le_add h1 h2).trans (by norm_num)))
    have e1 := toKey_t ((partsS who seed i).get w)
    have e2 := toKey_t ((partsS who seed j).get w)
    simp only [partsS] at e1 e2
    rw [← hs, ← e1, hs, ← e2]
    have := congrArg Prod.snd hw
    rw [← hs]
    rw [← hs] at e2
    exact this.trans (by simp only [World.pkAt, World.pk, World.key, World.share, Key.pub, toKey, hs])
  · have h1 : (Pr fun w : World N M => w.rho (seed (who i)) = w.rho (seed (who j))) ≤ 1 / Fintype.card Rho :=
      (World.rhoAt (seed (who i))).Pr_le fun w => Pr_le_inv fun a b ha hb => by
        simp only [World.rhoAt, update_self, update_of_ne (Ne.symm hs)] at ha hb; rw [ha, hb]
    rw [card_Rho] at h1
    exact (Pr_mono fun w hw => congrArg Prod.fst hw).trans h1

theorem Pr_same_shared {i j : Fin N} {m m' : M} (hij : who i = who j → m ≠ m') :
    (Pr fun w : World N M => (w.share who seed).digest i m = (w.share who seed).digest j m') ≤ 1 / 2 ^ 255 := by
  have h2 : (Pr fun w : World N M => w.pkAt who seed i ≠ w.pkAt who seed j ∧
      w.tr (w.pkAt who seed i) = w.tr (w.pkAt who seed j)) ≤ 1 / Fintype.card Dig :=
    (trS who seed i).Pr_le fun w => Pr_le_inv fun a b ha hb => by
      have e : ∀ c : Dig, (w.pkAt who seed i ≠ w.pkAt who seed j ∧ update w.tr (w.pkAt who seed i) c (w.pkAt who seed i) =
          update w.tr (w.pkAt who seed i) c (w.pkAt who seed j)) → c = w.tr (w.pkAt who seed j) := fun c h => by
        rw [← update_of_ne h.1.symm c w.tr, ← h.2, update_self]
      exact (e a ha).trans (e b hb).symm
  have h3 : (Pr fun w : World N M => (w.tr (w.pkAt who seed i), m) ≠ (w.tr (w.pkAt who seed j), m') ∧
      (w.share who seed).digest i m = (w.share who seed).digest j m') ≤ 1 / Fintype.card Dig :=
    (muS who seed i m).Pr_le fun w => Pr_le_inv fun a b ha hb => by
      have e : ∀ c : Dig, ((w.tr (w.pkAt who seed i), m) ≠ (w.tr (w.pkAt who seed j), m') ∧
          update w.mu (w.tr (w.pkAt who seed i), m) c (w.tr (w.pkAt who seed i), m) =
          update w.mu (w.tr (w.pkAt who seed i), m) c (w.tr (w.pkAt who seed j), m')) →
          c = w.mu (w.tr (w.pkAt who seed j), m') := fun c h => by
        rw [← update_of_ne h.1.symm c w.mu, ← h.2, update_self]
      exact (e a ha).trans (e b hb).symm
  rw [card_Dig] at h2 h3
  by_cases hm : m = m'
  · have h1 := Pr_pk (M := M) who seed fun e => hij e hm
    refine (Pr_mono fun w hw => ?_).trans (((Pr_or _ _).trans (add_le_add h1 ((Pr_or _ _).trans
      (add_le_add h2 h3)))).trans (by norm_num))
    by_cases a : w.pkAt who seed i = w.pkAt who seed j
    · exact .inl a
    by_cases b : w.tr (w.pkAt who seed i) = w.tr (w.pkAt who seed j)
    · exact .inr (.inl ⟨a, b⟩)
    · exact .inr (.inr ⟨fun e => b (congrArg Prod.fst e), hw⟩)
  · exact (Pr_mono fun w hw => ⟨fun e => hm (congrArg Prod.snd e), hw⟩).trans (h3.trans (by norm_num))

section
variable {A : Scheme Key W1 Seed Signature M Dig N} (l : Fin N → Lens A.Ω Parts)
  (h : ∀ ω j, A.key ω j = toKey ((l j).get ω))
include h
omit [Fintype M]

theorem spread_of : A.Spread signer (1 / 2 ^ 6000) (1 / 2 ^ 295) := fun j => by
  let l' : Lens (A.Ω × Nonce) Mat := Lens.fst.comp ((l j).comp Lens.fst)
  refine le_trans (Pr_mono fun p hp hA => ?_) ((l'.Pr_get fun A => ¬ fine A ≤ 1 / 2 ^ 100).trans_le Pr_fine)
  have hA' : fine (A.key p.1 j).A ≤ 1 / 2 ^ 100 := by rw [h]; exact hA
  generalize A.key p.1 j = k at hp hA'
  have h1 := mass_le k (signer.commit k p.2)
  have c0 : 0 ≤ cellShare := pow_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) _
  have h2 : cellShare * (1 + fine k.A) ≤ cellShare * 2 :=
    mul_le_mul_of_nonneg_left (add_le_add_right (hA'.trans (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)) 1 |>.trans
      (by norm_num)) c0
  rw [mul_comm cellShare 2] at h2
  unfold Signer.mass at hp
  rw [signer_commit] at hp h1
  exact absurd (h1.trans (h2.trans cellShare_le)) (not_le.2 hp)

theorem returns_of : A.Returns signer L (1 / 2 ^ 6140) (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) := fun j => by
  let l' : Lens ((A.Ω × (W1 → Seed)) × (Fin L → Nonce)) (Parts × (W1 → Seed)) := Lens.fst.comp (l j).beside
  have h1 := (l'.Pr_get fun p => ¬ Good (toKey p.1) p.2).trans_le Pr_bad
  refine Pr_mono_inst h1 fun p hp g => ?_
  obtain ⟨s, -, hs⟩ := hp
  have g' : Good (A.key p.1.1 j) p.1.2 := by rw [h]; exact g
  exact absurd (returns_le g' L _) (not_le.2 hs)
end

variable {who seed} {Ω₀ : Type} {A : Design M N L} {e : A.Ω ≃ World N M × Ω₀}

omit [Fintype M] in
theorem Shared.key_eq (h : Shared A e who seed) (ω : A.scheme.Ω) (j : Fin N) :
    A.scheme.key ω j = toKey (((world A e).comp (partsS who seed j)).get ω) := congrFun (h.key ω.1) j

theorem Shared.digests (h : Shared A e who seed) {pick : Rho → M} (hp : Injective pick) :
    A.scheme.Digests pick (N * N / 2 ^ 255) (1 / 2 ^ 255) := by
  have hd : ∀ ω : A.scheme.Ω, A.scheme.digest ω = (((world A e).get ω).share who seed).digest := fun ω => h.digest ω.1
  refine ⟨?_, fun j guess => ?_⟩
  · let ms := A.msg (Classical.arbitrary _)
    have hm : ∀ (ω : A.scheme.Ω) j, A.scheme.mu ω j = (((world A e).get ω).share who seed).digest j (ms j) := fun ω j => by
      rw [Scheme.mu, hd, show A.scheme.msg ω = ms from h.msg _ _]
    calc _ ≤ Pr fun ω : A.scheme.Ω => ∃ i j, i ≠ j ∧ (((world A e).get ω).share who seed).digest i (ms i) =
            (((world A e).get ω).share who seed).digest j (ms j) :=
          Pr_mono fun ω hω => by
            obtain ⟨i, j, h1, h2⟩ := not_injective_iff.1 hω
            exact ⟨i, j, h2, by rw [← hm, ← hm, h1]⟩
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) / 2 ^ 255 :=
          (Pr_exists_fin _).trans (sum_le_sum fun i _ => (Pr_exists_fin _).trans (sum_le_sum fun j _ => by
            by_cases hij : i = j
            · exact (Pr_mono (F := fun _ => False) fun ω hω => hω.1 hij).trans (Pr_false.trans_le (by positivity))
            · exact (Pr_mono fun ω hω => hω.2).trans (((world A e).Pr_get fun w =>
                (w.share who seed).digest i (ms i) = (w.share who seed).digest j (ms j)).trans_le
                  (Pr_same_shared who seed (h.apart _ i j hij)))))
      _ = _ := by simp; ring
  · have := Pr_guess (fun (ω : A.scheme.Ω) f => (((world A e).get ω).share who seed).digest j (pick f))
      (fun f => (world A e).comp (muS who seed j (pick f))) (fun _ _ => rfl) (fun ω f d f' hf => by
        simp only [Lens.comp, Lens.get_set]
        exact update_of_ne (fun e => hf (hp (congrArg Prod.snd e))) _ _) guess
    rw [card_Rho, card_Dig] at this
    simp only [hd]
    exact this.trans (by norm_num)

theorem size65_shared_holds : Size65Shared := by
  intro M Ω₀ _ _ N L A e who seed pick T Q QV R len δ ε hN hL hp hS hR hSound p hp0
  have hH := hedging_holds signer A pick R T Q QV len δ ε hR hSound
  simp only [card_Rho, card_Dig] at hH
  have key := size_of_returns signer A.scheme pick L T Q QV len _ _ _ _ _ _ _ _ hN (by positivity) (by positivity) hH
    (hS.digests hp) (spread_of _ hS.key_eq) (returns_of _ hS.key_eq)
  exact finish hN hL rfl hp0 fun p' e h0 => by subst e; exact key h0
end LowerBounds.Aggregate.MLDSA
