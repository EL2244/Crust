import Refine.Nilas.Proof.Stock.Join
import Nilas.Proof.Quantum
import Fips204.Proof.Derived.TopQuantum
/-! # The forger's calls and gains, and the loss at the bounds of the code -/
noncomputable section
namespace Refine.Nilas.Code
open Common Common.Hop Fips204 Fips204.Derived Nilas.Layers Nilas.Plan
open _root_.Nilas (Bounded byOracle toEuf)
set_option exponentiation.threshold 600

/-! ## The model's forger -/
section Model
variable {P : Nilas.Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.Sig] {qI : ℕ} (hI : Bounded I qI) (n p : ℕ)
  {c : Bytes ⊕ Bytes → Bool} {kH kS : ℕ} (hH : ∀ y, (c (.inl y)).toNat ≤ kH) (hS : ∀ m, (c (.inr m)).toNat ≤ kS)
theorem calls_aside {Q Z α : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {o : Q → Bool}
    {t : Prog (Q ⊕ Z) (Two R V) α} {m : ℕ} (h : t.Calls (onBelow o) m) : (aside ν t).Calls o m := by
  rw [← one_mul m]
  refine (Prog.Calls.serve (fun x T => ?_) h _).map
  rcases x with x | z
  · rw [one_mul]; exact (Prog.Calls.call x).map
  · unfold keeps; dsimp only; split
    exacts [trivial, fun _ => trivial]
include hH
omit [Inhabited I.Sig] in
theorem calls_hash {α} {t : Common.P α} {m : ℕ} (h : t.Calls (fun _ => true) m) :
    (t.via fun y => call (R := Nilas.Layers.Below P I) (.inl (.inl y))).Calls (onBelow c) (kH * m) :=
  Prog.Calls.via (fun y => (Prog.Calls.call _).mono (by simpa using hH y)) h
omit [Inhabited I.Sig] in
theorem calls_point (keys x) : (byOracle P I p keys (.inl x)).Calls (onBelow c) kH := by
  cases x with
  | h y => exact (Prog.Calls.call (R := Nilas.Layers.Below P I) (.inl (.inl y))).mono (hH y)
  | _ => exact Prog.Calls.call_zero rfl _
include hI
omit [Inhabited I.Sig] in
theorem calls_start (pk) : (eufFirst P I n p pk).Calls (onBelow c) (n * (kH * qI)) :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ => calls_hash hH hI.1)
    (fun _ => trivial) le_rfl
include hS
omit [Inhabited I.Sig] in
theorem calls_move (a keys) {x : Nilas.Move P I} (hx : ¬ x.isOracle) (g) :
    ((eufHost P I p a x g).via (byOracle P I p keys)).Calls (onBelow c) (kH * (P.T + 5 + qI) + kS) := by
  have two (y) : (byOracle P I p keys (.inr y)).Calls (onBelow c) (kS + kH * qI) := by
    unfold byOracle
    dsimp only
    refine Prog.Calls.ite ((Prog.Calls.call _).mono ((hS _).trans (by omega))) ?_
    split
    · exact (calls_hash hH (hI.2.1 _ _)).mono (by omega)
    · trivial
  have all (x) (hx : ¬ x.isOracle) : ((Nilas.host P I a x g).via (byOracle P I p keys)).Calls (onBelow c)
      (kH * (P.T + 5 + qI) + kS) :=
    (Prog.Calls.via_two (o := Sum.isLeft) (k := kH) (k' := kS + kH * qI)
      (fun | .inl x => calls_point p hH keys x | .inr y => two y)
      (calls_full (kP := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl) a hx g)
      (calls_full (kP := 0) (kS := 1) (fun _ => le_rfl) (fun _ => le_rfl) a hx g)).mono (by unfold Nilas.Plan.cost; ring_nf; rfl)
  cases x with
  | corrupt q =>
    unfold eufHost
    dsimp only
    split
    · trivial
    · exact all _ hx
  | _ => exact all _ hx
omit hI hH hS in
theorem euf_point (x s) : (eufLayer P I n p).host (.point x) s = (·, s) <$> byOracle P I p [] (.inl x) :=
  point_playing _ _ _ (f := fun x => byOracle P I p [] (.inl x)) (fun k x g => by refine (point_via _ k.2.1 x g).trans ?_; cases x <;> rfl) x s
theorem calls_toEuf {B : Nilas.Adversary P I} {q qS : ℕ} (h1 : ∀ i, (B i).Calls Nilas.Move.isOracle q)
    (h2 : ∀ i, (B i).Calls (fun x => !x.isOracle) qS) (pk) :
    (toEuf P I n p B pk).Calls c (n * (kH * qI) + (kH * q + (kH * (P.T + 5 + qI) + kS) * qS)) := by
  rw [toEuf_eq]
  refine calls_aside _ ((calls_start hI n p hH pk).bind fun y => Prog.Calls.bind_le (b := 0)
    (Prog.Calls.serve_two (fun x s => ?_) (h1 _) (h2 _) _) (fun r => ⟨le_rfl, fun _ => trivial⟩) le_rfl)
  split
  · cases x <;> try contradiction
    rw [euf_point]; exact (calls_point p hH _ _).map
  · next hx => exact (calls_move hI p hH hS _ _ hx _).map
theorem own_toEuf {B : Nilas.Adversary P I} {qS : ℕ} (h2 : ∀ i, (B i).Calls (fun x => !x.isOracle) qS) :
    (eufLayer P I n p).Own Nilas.Move.isOracle (onBelow c) B (n * (kH * qI) + (kH * (P.T + 5 + qI) + kS) * qS) := by
  refine (Hop.owns _ _ _ _ _ _ _ _ (eufLayer P I n p) _ _ B qS fun i => (h2 i).law).2.1
    (fun _ m => (kH * (P.T + 5 + qI) + kS) * m) _ ⟨fun pk => ?_, fun x s m hx => ?_, fun a s m => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  · exact Law.spends_of_calls (calls_start hI n p hH pk).law (by omega) fun _ _ h => by omega
  · exact Law.spends_of_calls (calls_move hI p hH hS _ _ hx _).map.law (Nat.le_mul_of_pos_right _ m.succ_pos)
      fun _ _ h => by rw [Nat.mul_succ, Nat.add_sub_cancel] at h; exact h
omit hI hH hS in
theorem profile_euf : (eufLayer P I n p).Profile Nilas.Move.isOracle Sum.isLeft (max · 1) := by
  intro x s hx
  cases x <;> try contradiction
  next x =>
  refine ⟨_, euf_point n p x s, fun k => ?_⟩
  cases x with
  | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
  | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
end Model

/-! ## The forger against the standard -/
variable {Λ : Layout} {Y : Setting} {G : Stream}
theorem calls_around {F : Y.I.Forger (Bytes × Bytes)} {c : Bytes ⊕ Bytes → Bool} (hc : ∀ y y', c (.inl y) = c (.inl y')) {m : ℕ}
    (h : ∀ pk, (F pk).Calls c m) (pk) : (around Λ F pk).Calls c m := by
  rw [← one_mul m]
  refine Prog.Calls.via ?_ (h _)
  rintro (y | m) <;> rw [one_mul]
  · rw [hc y (Λ.e.symm y).1]; exact (Prog.Calls.call (R := RealReplies) (.inl (Λ.e.symm y).1)).map
  · exact (Prog.Calls.call (R := RealReplies) (.inr m)).map
theorem gains_around {F : Y.I.Forger (Bytes × Bytes)} {v : Gains} (hv : v.Bounds Sum.isLeft F) :
    (v.under id 0).Bounds Sum.isLeft fun pk : Bytes × Vector R 6 => around Λ F pk.1 := by
  let r : (x : Bytes ⊕ Bytes) → Prog (Bytes ⊕ Bytes) RealReplies (Two (fun _ => Out) (fun _ => Option Bytes) x) := fun
    | .inl y => (fun (o : Long) i => o (finProdFinEquiv ((Λ.e.symm y).2, i))) <$> call (R := RealReplies) (.inl (Λ.e.symm y).1)
    | .inr m => Option.map (.replicate 32 0 ++ ·) <$> call (R := RealReplies) (.inr m)
  let up {α : Type} (t : Prog (Bytes ⊕ Bytes) RealReplies α) : Prog ((Bytes ⊕ Bytes) ⊕ Empty) (Two RealReplies Nothing) α :=
    t.via fun x => call (R := Two RealReplies Nothing) (.inl x)
  let L : Layer Bytes (Two (fun _ => Out) fun _ => Option Bytes) (Bytes × Bytes) (Bytes × Vector R 6) RealReplies (Bytes × Bytes) :=
    ⟨Unit, Empty, Nothing, fun e => e.elim, fun pk => pure (pk.1, ()), fun x s => (·, s) <$> up (r x), fun a _ => pure a⟩
  have keep {α : Type} (t : Prog (Bytes ⊕ Bytes) RealReplies α) (T) : (up t).serve (keeps L.ν) T = (·, T) <$> t := by
    induction t with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  have run : L.run F = fun pk => around Λ F pk.1 := funext fun pk => by
    show aside _ ((F pk.1).serve (fun x s => (·, s) <$> up (r x)) () >>= fun r => pure r.1) = (F pk.1).via r
    rw [serve_still, bind_map_left, bind_pure, ← via_via, aside, keep, Functor.map_map]
    exact id_map _
  rw [← run]
  refine (Hop.passes _ _ _ _ _ _ _ _ L Sum.isLeft Sum.isLeft id ?_).1 ⟨()⟩ F v 0 (fun pk => ?_) hv
  · rintro (y | m) s hx
    · exact ⟨_, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    · cases hx
  · show L.Mine _ _ (F pk.1) () 0
    induction F pk.1 with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x k ih =>
      rcases x with y | m
      · exact (if_pos rfl).mpr fun r => ih r
      · exact (if_neg nofun).mpr ⟨le_rfl, fun r => ih _⟩

/-- The step back to the ideal game, for a forger with the gains of a quantum adversary at one call a point. -/
theorem root_le {F' : Forger} {v : Gains} {q d h N : ℕ} (hv : v.Bounds Sum.isLeft fun pk : Bytes × Vector R 6 => F' pk.1)
    (hF : Sends Sum.isLeft (fun pk : Bytes × Vector R 6 => F' pk.1) N)
    (e1 : v.hideX 1 = (Gains.quantum q d h).hideX 1) (e2 : v.hideE 1 = (Gains.quantum q d h).hideE 1)
    (e3 : v.search 1 = (Gains.quantum q d h).search 1) :
    √(againstStandard G ml65 F') ≤ √(againstIdeal G F' + Fips204.inner G Mldsa.used q d h N) + Fips204.outer q d N := by
  let F : RealForger := fun pk => F' pk.1
  have n := (Hops.hop_near false false G (b := Mldsa.used) hv hF (by decide) fun μ hμ => by
    rw [e1, e2]; exact gains_nonneg μ hμ).1
  have i := game1_le_search (strong := false) (full := false) (G := G) (b := Mldsa.used) F (by decide) (by decide) hv hF
  rw [Hops.hopX, Hops.hopE, e1, e2, ← Hops.hopX, ← Hops.hopE] at n
  rw [e3] at i
  rw [standardIsReal, realChance_eq, ← Fips204.inner_eq, ← outer_eq (h := h)]
  exact chains.2.2.1 _ _ _ _ _ _ _ (by
    have : againstIdeal G F' = (world G Mldsa.used).euf65 false Mldsa.used.tries (toIdeal false Mldsa.used.tries G Mldsa.used F) := rfl
    simp only [Bool.false_eq_true, if_false] at i
    linarith) le_rfl n

theorem loss_le {qH qS : ℕ} (hH : qH ≤ 2 ^ 128) (hS : qS ≤ 2 ^ 64) :
    loss G Mldsa.used qH qS 1000 ≤ matrixFails G Mldsa.used + 1 / 2 ^ 126 := by
  have hk : keyFails Mldsa.used ≤ 11 / 2 ^ 256 := keyFails_least
  have hb : ballFails Mldsa.used ≤ 1 / 2 ^ 340 := by
    rw [Fips204.ballFails_eq]
    have e := (Count.ballExact ml65 (.inr (.inl rfl)) Mldsa.used 1024 [] (by decide) (by decide)).1
    have e' : ballOn ml65 Mldsa.used 1024 [] none ≤ 1 / 2 ^ 340 := by rw [e]; exact (Count.rare.1 256 (by decide)).2.1
    exact (ENNReal.toReal_mono (by simp) e').trans_eq (by simp)
  have b0 : 0 ≤ ballFails Mldsa.used := ENNReal.toReal_nonneg
  have H : (qH : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hH
  have S : (qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hS
  simp only [loss]
  push_cast
  have t : (11 : ℝ) / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 + ((2 ^ 64) * 1000 + 2 ^ 128 + 1) * (1 / 2 ^ 340) +
      (2 ^ 128 + 2 ^ 64 + 1) * (2 / 2 ^ 256 + (11 + 2 ^ 64) / 2 ^ 512) ≤ 1 / 2 ^ 126 := by norm_num
  calc _ ≤ matrixFails G Mldsa.used + 11 / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 +
        ((2 ^ 64) * 1000 + 2 ^ 128 + 1) * (1 / 2 ^ 340) +
        (2 ^ 128 + 2 ^ 64 + 1) * (2 / 2 ^ 256 + (11 + 2 ^ 64) / 2 ^ 512) := by gcongr
    _ ≤ _ := by linarith
end Refine.Nilas.Code
