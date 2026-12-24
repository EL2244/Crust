import Nunatak.Engine.Keygen.Proof.Wire.Hops
import Nunatak.Engine.Keygen.Proof.Hybrids
/-! # The hybrids over the runs and the keys, on the byte game -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Finset Function Common Common.Channels Nunatak.Protocol
open Hybrids hiding shared_random shared_real pair_random pair_real kem_step isStart host_congr serve_host_congr real_eq sim_eq
  last_eq shared_eq pair_eq planted cca_eq kem_le chance
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb ω : Type} {L : ℕ} [Fintype Yb] [Nonempty Yb] (C : Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Tag) (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party) (expandA : Rho → Mat)

section Steps
variable (o : (x : Call G κ) → ω → PMF (x.Reply × ω))
/-- The values of run `k` drawn at the start, as in the game with the ideal link. -/
theorem kem_step (k : ℕ) (km : KemMode G κ Empty fun e => e.elim) (K : Plant κ → Str32)
    (g : Plant κ → (y : κ.CT) → Unit → PMF (Option Str32 × Unit)) (B : Adversary G κ Yb) (w : ω) :
    ∃ f : Plant κ → ℝ≥0∞, wins (both o noCalls) (play C nm Mac F c expandA (modeL k km) (fun _ => .byRecord) B) (w, ()) = mean (unif _) f ∧
      (∀ z, f z ≤ 1) ∧ ∀ z, Fits km (K z) z →
        f z = wins (both o (g z)) (play C nm Mac F c expandA (ccaModes k z.ek z.ct (K z)) (fun _ => .byRecord) B) (w, ()) := by
  simp only [play, wins_serve]
  refine early_mix (unif _) _ (fun s => s.1.length ≤ k) (fun x s => (∃ ρ, x = .inr (.start ρ)) ∧ s.1.length = k) ?_ ?_ B
    (Nat.zero_le k)
  · rintro x ⟨s, w, ⟨⟩⟩ hs nt
    have tie (z : Plant κ) (km' : KemMode G κ Empty fun e => e.elim) (K : Str32) (fits : Fits km' K z)
        (g : (y : κ.CT) → Unit → PMF (Option Str32 × Unit)) : (plainSides o noCalls g).Tie
        (fun a u a' u' => a = a' ∧ u = u' ∧ a.2.length ≤ k) (host C nm Mac F c expandA (modeL k km') (fun _ => .byRecord) x s) (w, ())
        (host C nm Mac F c expandA (ccaModes k z.ek z.ct K) (fun _ => .byRecord) x s) (w, ()) := by
      by_cases hx : ∀ ρ, x ≠ .inr (.start ρ)
      · refine ((more_kem Mac F c expandA o fits g (· ≤ k)).ask C nm x hx (rel_self hs hs w)).mono ?_
        rintro ⟨a, s⟩ u ⟨_, s'⟩ u' ⟨rfl, h⟩
        obtain ⟨rfl, e⟩ := eq_of_rel h
        exact ⟨rfl, e⟩
      · obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by simpa using hx
        have : s.length ≠ k := fun e => nt ⟨⟨ρ, rfl⟩, e⟩
        simp only [host, Keygen.host, Run.draw, bind_assoc, pure_bind]
        refine .sample _ fun _ => .sample _ fun _ => .sample _ fun _ => .pure ⟨rfl, rfl, ?_⟩
        simp only [List.length_append, List.length_singleton]
        dsimp only at hs
        omega
    have modes : host C nm Mac F c expandA (modeL k km) (fun _ => .byRecord) x s = host C nm Mac F c expandA (modeL k .uniform) (fun _ => .byRecord) x s :=
      host_congr C nm Mac F c expandA x fun j hj => by simp only [modeL, if_pos (lt_of_lt_of_le hj hs)]
    refine ⟨fun z fits => ext_mean fun φ => ?_, fun r hr => ?_⟩
    · simp only [under, mean_map]
      exact (tie z km _ fits (g z) _ _ (fun _ => trivial) (by rintro _ _ _ _ ⟨rfl, rfl, -⟩; rfl)).symm
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      let z : Plant κ := Classical.arbitrary _
      have := tie z .uniform _ (.inr ⟨rfl, rfl⟩) (g z) (fun y => ind (¬ y.1.2.length ≤ k)) (fun _ => 0) (fun _ => trivial)
        (by rintro _ _ _ _ ⟨rfl, rfl, h⟩; exact ind_neg (not_not.2 h))
      rw [mean_const, mean_ind_eq_zero, ← modes] at this
      exact not_not.1 (this y hy)
  · rintro _ ⟨s, w, ⟨⟩⟩ - ⟨⟨ρ, rfl⟩, hk⟩ q
    dsimp only at hk
    let run (fresh : Party → Str32) (coins : Party → Party → κ.Coins) (key : Str32) : Run G κ (Yb × Link L) :=
      ⟨ρ, coins, fun i => .init i ρ (fresh i), key, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩
    refine ⟨fun z => mean (unif (Party → Str32)) fun fresh => mean (unif (Party → Party → κ.Coins)) fun coins =>
      mean (unif Str32) fun key => wins (under (both o noCalls) (host C nm Mac F c expandA (modeL k km) (fun _ => .byRecord))) (q ())
        (s ++ [plant c z (run fresh coins key)], w, ()), ?_,
      fun z => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => wins_le_one _ _, fun z fits => ?_⟩
    · simp only [under, host, Keygen.host, Run.draw, bind_assoc, pure_bind, mean_map, mean_lawWith_sample_seq, mean_lawWith_pure]
      rw [mean_comm (unif (Plant κ))]
      refine mean_congr _ fun fresh _ => ?_
      rw [mean_setCoin (hi c) (lo c), mean_unif_prod]
      simp only [mean_unif_prod]
      rw [mean_comm (unif κ.Coins) (unif κ.Coins)]
      refine mean_congr _ fun b _ => ?_
      rw [mean_setCoin (lo c) (hi c)]
      refine mean_congr _ fun a _ => ?_
      rw [mean_comm]
      exact mean_congr _ fun u _ => mean_congr _ fun cs _ => (mean_const (unif Str32) _).symm
    · simp only [under, host, Keygen.host, Run.draw, bind_assoc, pure_bind, mean_map, mean_lawWith_sample_seq, mean_lawWith_pure]
      refine mean_congr _ fun fresh _ => mean_congr _ fun coins _ => mean_congr _ fun key _ => ?_
      refine (wins_serve ..).symm.trans (Eq.trans ?_ (wins_serve ..))
      refine (more_kem Mac F c expandA o fits (g z) (k < ·)).wins_eq C nm (fun ρ s s' w t t' h => ?_) (q ()) ?_
      · unfold Run.draw
        have := h.2.2.1
        refine .sample _ fun _ => .sample _ fun _ => .sample _ fun _ => .pure (h.append (by omega) ?_ fun _ _ _ _ l => l)
        rw [KemLoc, if_neg (by omega)]
      · have base : Hybrids.Rel (fun n _ _ => True) (KemLoc c z k) s (w, ()) s (w, ()) := rel_self (P := fun _ => True) hk.le trivial w
        have := base.append (v := ()) (v' := ()) trivial (r := plant c z (run fresh coins key)) (r' := run fresh coins key)
          (by rw [KemLoc, if_pos hk]; exact ⟨rfl, fun _ => rfl, nofun, nofun, nofun⟩) fun _ _ _ _ l => l
        exact ⟨this.1, this.2.1, by simp [hk], this.2.2.2⟩

variable (B : Adversary G κ Yb)
theorem shared_random (w : ω) : wins (both o noCalls) (play C nm Mac F c expandA (fun _ => modeV) (fun _ => .byRecord) B) (w, ()) =
    wins (both o (tabled (N := PrfCall ℕ))) (play C nm Mac F c expandA modeS (fun _ => .byRecord) B) (w, fun _ => none) :=
  (more_shared_random Mac F c expandA o).wins_eq C nm (shared_random_start o) B
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ h => by simp at h⟩
theorem shared_real (w : ω) : wins (both o noCalls) (play C nm Mac F c expandA (fun _ => modeU) (fun _ => .byRecord) B) (w, ()) =
    wins (both o (keyed (H := ℕ) F)) (play C nm Mac F c expandA modeS (fun _ => .byRecord) B) (w, fun _ => none) :=
  (more_shared_real Mac F c expandA o).wins_eq C nm (shared_real_start F o) B
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ h => by simp at h⟩
theorem pair_random (w : ω) : wins (both o noCalls) (play C nm Mac F c expandA (fun _ => .sim) (fun _ => .byRecord) B) (w, ()) =
    wins (both o (tabled (N := PrfCall (ℕ × Str64)))) (play C nm Mac F c expandA modeP (fun _ => .byRecord) B)
      (w, fun _ => none) :=
  (more_pair_random Mac F c expandA o).wins_eq C nm (pair_random_start o) B
    ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ h => by simp at h⟩
theorem pair_real (w : ω) : wins (both o noCalls) (play C nm Mac F c expandA (fun _ => modeV) (fun _ => .byRecord) B) (w, ()) =
    wins (both o (keyed (H := ℕ × Str64) F)) (play C nm Mac F c expandA modeP (fun _ => .byRecord) B) (w, fun _ => none) :=
  (more_pair_real Mac F c expandA o).wins_eq C nm (pair_real_start F c o) B
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ h => by simp at h⟩
end Steps

variable (B : Adversary G κ Yb)
/-- The chance of the guess in the game with the given modes and no outer calls. -/
def odds (mode : ℕ → Mode G κ (Yb × Link L) Empty fun e => e.elim) : ℝ :=
  (wins (both (ro Call.law) noCalls) (play C nm Mac F c expandA mode (fun _ => .byRecord) B) (fun _ => none, ())).toReal

theorem real_eq : realPr C nm Mac F c expandA B = odds C nm Mac F c expandA B (modeH 0) :=
  wins_plain Call.law _ (fun _ => rfl) _
theorem sim_eq : simPr C nm Mac F c expandA B = odds C nm Mac F c expandA B fun _ => .sim := by
  exact wins_plain Call.law _ (fun _ => rfl) _
theorem last_eq {n : ℕ} (hn : B.Calls isStart n) : odds C nm Mac F c expandA B (modeH n) = odds C nm Mac F c expandA B fun _ => modeU := by
  unfold odds play
  rw [serve_host_congr C nm Mac F c expandA (n := n) (mode₁ := modeH n) (mode₂ := fun _ => modeU) (fun j hj => if_pos hj) B hn (by simp)]
theorem shared_eq : prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfShared C nm Mac F c expandA B) =
    odds C nm Mac F c expandA B (fun _ => modeU) - odds C nm Mac F c expandA B fun _ => modeV := by
  unfold prfMany odds toPrfShared
  rw [pr_underKeys, pr_random, wins_aside _ _ _ (fun _ => rfl) fun _ => rfl, wins_aside _ _ _ (fun _ => rfl) fun _ => rfl,
    shared_real, shared_random]
  rfl
theorem pair_eq : prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfPair C nm Mac F c expandA B) =
    odds C nm Mac F c expandA B (fun _ => modeV) - odds C nm Mac F c expandA B fun _ => .sim := by
  unfold prfMany odds toPrfPair
  rw [pr_underKeys, pr_random, wins_aside _ _ _ (fun _ => rfl) fun _ => rfl, wins_aside _ _ _ (fun _ => rfl) fun _ => rfl,
    pair_real, pair_random]
  rfl

/-- The chance of the solver's guess with the challenge on the planted values and the secret `K`. -/
def planted (k : ℕ) (z : Plant κ) (K : Str32) : ℝ≥0∞ :=
  wins (both (ro Call.law) (decapsHost z)) (play C nm Mac F c expandA (ccaModes k z.ek z.ct K) (fun _ => .byRecord) B) (fun _ => none, ())
theorem cca_eq (k : ℕ) : κ.drawn.cca .closed (toCca C nm Mac F c expandA B k) =
    (mean (unif (Plant κ)) fun z => planted C nm Mac F c expandA B k z (κ.encaps z.ek z.2.1).2).toReal -
      (mean (unif (Plant κ)) fun z => planted C nm Mac F c expandA B k z z.2.2).toReal := by
  have one (z : Plant κ) (K : Str32) (v : (x : Empty ⊕ κ.CT) → Prog Empty (fun _ => Unit) (Two (fun _ => Unit) (fun _ => Option Str32) x))
      (hv : ∀ y, v (.inr y) = if y = z.ct then pure none else some <$> pure (κ.decaps (κ.keygen z.1).2 y)) :
      mean (lawWith shut ((toCca C nm Mac F c expandA B k (z.ek, z.ct, K)).via v) ()) (fun r => ind r.1) =
        planted C nm Mac F c expandA B k z K := by
    refine (congrArg (fun p => mean p fun r => ind r.1) (lawWith_via v _ ())).trans ?_
    refine (wins_aside Call.law _ _ (fun _ => rfl) (fun _ => rfl) _ _).trans ?_
    unfold planted
    congr 2
    funext y t
    rw [hv, decapsHost]
    split <;> rfl
  simp only [Common.Kem.cca, pr_closed, wins, Kem.drawn, bind_map_left, mean_lawWith_sample_seq, mean_unif_prod]
  refine congrArg₂ (· - ·) (congrArg ENNReal.toReal ?_) (congrArg ENNReal.toReal ?_) <;>
    refine mean_congr _ fun a _ => mean_congr _ fun b _ => mean_congr _ fun u _ => ?_
  · exact one (a, b, u) _ _ fun _ => rfl
  · exact one (a, b, u) _ _ fun _ => rfl
theorem kem_le (k : ℕ) : |odds C nm Mac F c expandA B (modeH k) - odds C nm Mac F c expandA B (modeH (k + 1))| ≤
    κ.fails + |κ.drawn.cca .closed (toCca C nm Mac F c expandA B k)| := by
  have e₁ : modeH (G := G) (κ := κ) (Yb := Yb × Link L) k = modeL k .real := funext fun j => by
    unfold modeH modeL; split_ifs <;> rfl
  have e₂ : modeH (G := G) (κ := κ) (Yb := Yb × Link L) (k + 1) = modeL k .uniform := funext fun j => by
    unfold modeH modeL; split_ifs <;> first | rfl | omega
  obtain ⟨f, f₁, f₂, f₃⟩ := kem_step C nm Mac F c expandA (ro Call.law) k .real (fun z => (κ.encaps z.ek z.2.1).2) decapsHost B
    fun _ => none
  obtain ⟨g, g₁, -, g₃⟩ := kem_step C nm Mac F c expandA (ro Call.law) k .uniform (fun z => z.2.2) decapsHost B fun _ => none
  have a := abs_mean_sub_le_bad (unif (Plant κ)) (g := fun z => planted C nm Mac F c expandA B k z (κ.encaps z.ek z.2.1).2)
    (ok := fun z => κ.decaps (κ.keygen z.1).2 z.ct = (κ.encaps z.ek z.2.1).2) f₂ (fun _ => wins_le_one _ _)
    fun z hz => f₃ z (.inl ⟨rfl, rfl, hz⟩)
  have b : (mean (unif (Plant κ)) fun z => ind (¬ κ.decaps (κ.keygen z.1).2 z.ct = (κ.encaps z.ek z.2.1).2)).toReal =
      κ.fails := by
    unfold Kem.fails
    simp only [mean_unif_prod, Plant.ct, Plant.ek, mean_const]
  have d : g = fun z => planted C nm Mac F c expandA B k z z.2.2 := funext fun z => g₃ z (.inr ⟨rfl, rfl⟩)
  rw [b] at a
  rw [cca_eq, odds, odds, e₁, e₂, f₁, g₁, d]
  exact (abs_sub_le _ _ _).trans (add_le_add_left a _)

/-- **The hybrids over the runs and the keys**, on the byte game. -/
theorem hybrids {n : ℕ} (hn : B.Calls isStart n) : |realPr C nm Mac F c expandA B - simPr C nm Mac F c expandA B| ≤
    ∑ k ∈ range n, (κ.fails + |κ.drawn.cca .closed (toCca C nm Mac F c expandA B k)|) +
      |prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfShared C nm Mac F c expandA B)| +
      |prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfPair C nm Mac F c expandA B)| := by
  have chain (m : ℕ) : |odds C nm Mac F c expandA B (modeH 0) - odds C nm Mac F c expandA B (modeH m)| ≤
      ∑ k ∈ range m, (κ.fails + |κ.drawn.cca .closed (toCca C nm Mac F c expandA B k)|) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ]; exact (abs_sub_le _ _ _).trans (add_le_add ih (kem_le C nm Mac F c expandA B m))
  have h := chain n
  rw [last_eq C nm Mac F c expandA B hn] at h
  rw [real_eq, sim_eq, shared_eq, pair_eq]
  refine (abs_sub_le _ (odds C nm Mac F c expandA B fun _ => modeV) _).trans ?_
  have := abs_sub_le (odds C nm Mac F c expandA B (modeH 0)) (odds C nm Mac F c expandA B fun _ => modeU) (odds C nm Mac F c expandA B fun _ => modeV)
  linarith

end Nunatak.Engine.Keygen.Wire
