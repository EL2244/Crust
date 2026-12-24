import Quantum.Borrow.Statement.Near
import Quantum.Borrow.Proof.Bytes
import Quantum.Borrow.Proof.Residues
import Quantum.Lift.Proof.Further
/-! # Values that blocks give only nearly: proofs -/
noncomputable section
namespace Quantum.Borrow
open Classical Common Common.Ladder Function Lifting
variable {Z : Type} {V : Z → Type}

theorem games : Games := by
  intro I Q Z α R V _ ν ν' e F A j q d n sh ⟨c, _, w, s⟩
  obtain ⟨u, t⟩ := trims _ _ _ _ (A.inside c) _ _ q d n False w
  let : ∀ c : Bytes ⊕ Z, Fintype (Two (fun _ => Out) V c) := fun
    | .inl _ => (Fintype.ofFinite Out : Fintype Out)
    | .inr z => (inferInstance : Fintype (V z))
  have eq (μ : (z : Z) → PMF (V z)) : (World.romWith μ).Pr (F A.shadow ()) =
      (World.romWith μ).Pr (((A.inside c).trimmed (fun _ => true) False n).shadow ()) := pr_eq_of_same (Ladder.Same.trans (s ()) (t ()))
  rw [eq, eq]
  rcases sh with ⟨δ, h0, near, rfl⟩ | ⟨ε, h0, near | near, rfl⟩
  · exact Weights.tilted _ _ _ j q d n u (fun | .inl _ => unif Out | .inr z => ν z) (fun | .inl _ => unif Out | .inr z => ν' z) δ h0 fun
      | .inl _, v => by rw [sub_self, abs_zero]; exact mul_nonneg h0 ENNReal.toReal_nonneg
      | .inr z, v => near z v
  · exact Weights.mixed _ _ _ j q d n u (fun | .inl _ => unif Out | .inr z => ν z) (fun | .inl _ => unif Out | .inr z => ν' z) ε h0 fun
      | .inl _, v => mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith)
      | .inr z, v => near z v
  · rw [abs_sub_comm]
    exact Weights.mixed _ _ _ j q d n u (fun | .inl _ => unif Out | .inr z => ν' z) (fun | .inl _ => unif Out | .inr z => ν z) ε h0 fun
      | .inl _, v => mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith)
      | .inr z, v => near z v
theorem around_near [∀ z, Fintype (V z)] {ν ν' : (z : Z) → PMF (V z)} {e} (sh : Share ν ν' e) {I α σ : Type} {j q d h n : ℕ}
    {A : Attacker I (Bytes ⊕ Z) (Two (fun _ => Out) V) α} (u : A.Caps (fun _ => true) j q d h)
    (pre : (World.romWith ν).Prog (I × σ)) (post : α → σ → (World.romWith ν).Prog Prop) (h₀ : Law.Calls (fun _ => true) pre 0)
    (h₁ : ∀ a s, Law.Calls (fun _ => true) (post a s) n) : let game := pre >>= fun y => A.shadow y.1 >>= (post · y.2)
    |(World.romWith ν').Pr game - (World.romWith ν).Pr game| ≤ e (2 * j * q + h + n) := by
  have := games _ _ _ _ _ _ ν ν' e (fun p _ => pre >>= fun y => p y.1 >>= (post · y.2)) A j q d _ sh
    (drawn u (fun _ => pre) post (fun _ => h₀) h₁ fun _ _ => rfl)
  rwa [Nat.cast_add, ← add_assoc] at this
theorem problemsNear : ProblemsNear := by
  intro Z V _ ν k name read apart e j q d h ρ W D Fit sh
  obtain ⟨p1, p2, p3, p4, p5⟩ := problems Z V k name read apart
  have hk (y) : (W.hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  refine ⟨fun χ A u => ?_, fun b₁ b₂ A u => ?_, fun b₁ b₂ A u => ?_, fun full χ ω A u => ?_, fun full χ L ω N A u hN => ?_⟩
  · have one {S : Type} (μ : PMF S) (f : Rho × Mat → S → Vec 6 Fq) :
        let game : W.Prog Prop := .draw (unif (Rho × Mat)) fun a => .draw μ fun s => A.shadow (a, f a s)
        |(World.romWith (ρ.cell (unif Out))).Pr game - W.Pr game| ≤ e D := by
      have a := around_near sh u (n := 0) (.draw (unif (Rho × Mat)) fun a => .draw μ fun s => .ret ((a, f a s), ()))
        (fun r _ => pure r) (fun _ _ _ _ => trivial) fun _ _ => trivial
      have eq : ((.draw (unif (Rho × Mat)) fun a => .draw μ fun s => .ret ((a, f a s), ()) : W.Prog _) >>= fun y =>
          A.shadow y.1 >>= fun r => pure r) = .draw (unif (Rho × Mat)) fun a => .draw μ fun s => A.shadow (a, f a s) :=
        congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun s => bind_pure _))
      simp only [Nat.cast_zero, add_zero] at a
      exact eq ▸ a
    refine (congrArg (|· - _|) (p1 χ (curry A.shadow)).symm).trans_le ?_
    exact (fun (a b a' b' x : ℝ) (u : |a' - a| ≤ x) (v : |b' - b| ≤ x) => (abs_le.2 ⟨by linarith [abs_le.1 u, abs_le.1 v],
      by linarith [abs_le.1 u, abs_le.1 v]⟩ : |a' - b' - (a - b)| ≤ 2 * x)) _ _ _ _ _ (one χ fun a s => image a.2 s) (one (unif _) fun _ t => t)
  · have a := around_near sh u (n := 0) (.draw (unif (Rho × Mat)) fun a => .ret (a, a)) (fun r a => pure (r ≠ 0 ∧
      a.2.app r.1 + r.2 = 0 ∧ size (centred r.1) ≤ b₁ ∧ size (centred r.2) ≤ b₂)) (fun _ _ => trivial) fun _ _ => trivial
    simp only [Nat.cast_zero, add_zero] at a
    exact (congrArg (|· - _|) (p2 b₁ b₂ A.shadow).symm).trans_le a
  · have a := around_near sh u (n := 2) (.draw (unif (Rho × Mat)) fun a => .draw (unif (Vec 6 Fq)) fun t => .ret ((a, t), a, t))
      (fun r i => challengeOf W.hash r.1 r.2.1 >>= fun y => pure (r.1.length = 64 ∧ size (centred r.2.2) ≤ b₁ ∧
        size (centred ((fun k => (523776 * (r.2.1 k).val : Fq)) - (i.1.2.app r.2.2 - scale y.2 i.2))) ≤ b₂))
      (fun _ _ _ _ => trivial) fun _ _ => ⟨Nat.one_le_of_lt one_lt_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    exact (congrArg (|· - _|) (p3 b₁ b₂ (curry A.shadow)).symm).trans_le a
  · have a := around_near sh u (n := 4) (.draw (unif (Rho × Mat)) fun a => .draw χ fun s =>
      .ret ((a, shown full (image a.2 s)), a, shown full (image a.2 s))) (fun r i => accepts W.hash ω (.of i.1 i.2) r.1 r.2)
      (fun _ _ _ _ => trivial) fun _ _ => law_calls (calls_accepts _ _ _ hk _)
    exact (congrArg (|· - _|) (p4 full χ ω A.shadow).symm).trans_le a
  · intro B x
    let Γ := W.mldsa full χ L ω
    have key (φ : (Bytes × Sig) × List (Bytes × Option Sig) → Prop) :
        let game := Γ.keygen >>= fun k => (A.shadow k.1).serve (Γ.oracle k.2) [] >>= fun r =>
          (· ∧ φ r) <$> accepts W.hash ω (.of k.1.1 k.1.2) r.1.1 r.1.2
        |(World.romWith (ρ.cell (unif Out))).Pr game - W.Pr game| ≤ x := by
      let c : Code ((Rho × Mat) × Vec 6 Fq) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Sig) Unit (Two (fun _ : Bytes => Out) V) Prop :=
        ⟨(Γ.PK × Γ.SK) × List (Bytes × Option Sig), fun _ => (fun k => (k.1, k, [])) <$> Γ.keygen,
          fun y s => (fun r => (r.1, s.1, r.2)) <$> Γ.oracle s.1.2 y s.2,
          fun r s => (· ∧ φ (r, s.2)) <$> accepts W.hash ω (.of s.1.1.1 s.1.1.2) r.1 r.2⟩
      have own (y s) (hy : ¬ Sum.isLeft y) : Law.Calls (fun _ => true) (c.host y s) (2 * L + 2) := by
        rcases y with y | m
        · cases hy rfl
        · exact Law.calls_map.2 (Law.calls_map.2 (law_calls (mul_one (2 * L + 2) ▸ Prog.Calls.sign (k := 1) hk ω L _ _ m)))
      have pw : Law.Pointwise Sum.isLeft (fun _ => true) 1 c.host := fun y s hy => by
        rcases y with y | m
        · exact ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
        · cases hy
      obtain ⟨w, same⟩ := (serve _ _ _ _ _ _ _ _ A c Sum.isLeft (fun _ => true) q d h 0 ((2 * L + 2) * N) 4
        (fun _ a _ s _ => own_of_calls (m := (!Sum.isLeft ·)) (fun _ h => by simpa using h) own (hN _) _)
        fun r s => Law.calls_map.2 (law_calls (calls_accepts _ _ _ hk _))).1 1 u pw
      have := games _ _ _ _ _ _ ν _ e c.run A 1 q d _ sh ⟨c, fun _ _ => rfl, w, same⟩
      have run : c.run A.shadow () = Γ.keygen >>= fun k => (A.shadow k.1).serve (Γ.oracle k.2) [] >>= fun r =>
          (· ∧ φ r) <$> accepts W.hash ω (.of k.1.1 k.1.2) r.1.1 r.1.2 :=
        (Law.map_bind (fun k : Γ.PK × Γ.SK => (k.1, k, [])) Γ.keygen fun y => (A.shadow y.1).serve c.host y.2 >>= fun r =>
          c.last r.1 r.2).trans (congrArg Γ.keygen.bind (funext fun k =>
          (carried (fun k : Γ.PK × Γ.SK => Γ.oracle k.2) k (A.shadow k.1) [] c.last).symm))
      rw [run] at this
      exact this.trans (le_of_eq (congrArg e (by push_cast; ring)))
    exact ⟨(congrArg (|· - _|) (p5 full χ L ω A.shadow).1.symm).trans_le (key fun r => r.1.1 ∉ r.2.map Prod.fst),
      (congrArg (|· - _|) (p5 full χ L ω A.shadow).2.symm).trans_le (key fun r => (r.1.1, some r.1.2) ∉ r.2)⟩
theorem readers : Readers := by
  refine ⟨fun T _ _ M k _ e t => ?_, ?_⟩
  · have : NeZero ((256 ^ 256) ^ k) := ⟨by positivity⟩
    let n : (Fin k → Out) ≃ Fin ((256 ^ 256) ^ k) := (Equiv.piCongrRight fun _ => finFunctionFinEquiv).trans finFunctionFinEquiv
    have a := residues.1 ((256 ^ 256) ^ k) M (e.symm t)
    have l : (residue e <$> each k fun _ => unif Out) = ((fun x : Fin ((256 ^ 256) ^ k) => Fin.ofNat M x) <$> unif _).map e := by
      rw [← unif_pi, ← Ladder.unif_map_equiv n]
      simp only [PMF.monad_map_eq_map, PMF.map_comp]; rfl
    have r (p : PMF (Fin M)) : p.map e t = p (e.symm t) := by
      rw [PMF.map_apply, tsum_eq_single (e.symm t) fun b hb => if_neg fun h => hb (by rw [h, e.symm_apply_apply])]; simp
    have u : unif T t = unif (Fin M) (e.symm t) := by simp [Fintype.card_congr e.symm]
    rw [l, r, u]; exact_mod_cast a
  · have c : Fintype.card Mat = 8380417 ^ 7680 := by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    have le : ((8380417 : ℝ)) ^ 7680 ≤ (2 ^ 23) ^ 7680 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [c, div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat, one_mul, show (256 : ℝ) = 2 ^ 8 by norm_num]
    refine (mul_le_mul_of_nonneg_right le (by positivity)).trans (le_of_eq ?_)
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
end Quantum.Borrow
