import MoulinHelped.Witness.PackedCoordinator.LoadBase
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {T : Table G} {δ : Row → ℕ → Pair}
  {P : List (SessionId G × (Party G → OutputShares))} {s₀ : State G}

theorem curve_fst' (f : ℕ) (c : ℕ → Vals) (e k : ℕ) : (curve f c e k).1 = ∑ m ∈ range (f + 1), (e : Moulin.Fp) ^ m * (c m k).1 := by
  simp [curve, Prod.fst_sum]
theorem curve_snd' (f : ℕ) (c : ℕ → Vals) (e k : ℕ) : (curve f c e k).2 = ∑ m ∈ range (f + 1), (e : Fq) ^ m * (c m k).2 := by
  simp [curve, Prod.snd_sum]

theorem share_lineH (c : ℕ → Vals) (hin : ∀ j ∈ t.holders, (j, key, curve (ta t key).f c (G.point j)) ∈ s₀.stored)
    (hall : ∀ x ∈ s₀.stored, x.2.2 = curve (ta t key).f c (G.point x.1)) :
    ∀ j ∈ t.holders, (s₀.share (ta t key) j).getD 0 = curve (ta t key).f c (G.point j) := by
  intro j hj
  have hsome : (s₀.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome := List.find?_isSome.2 ⟨_, hin j hj, by simp⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have hym := List.mem_of_find?_eq_some hy
  have hyp := List.find?_some hy
  simp only [decide_eq_true_eq] at hyp
  obtain ⟨hy1, -⟩ := hyp
  have hold : j ∈ (ta t key).parties := hj
  simp only [State.share, if_pos hold, hy, Option.map_some, Option.getD_some]
  rw [hall y hym, hy1]

theorem kept_lineH {rH : ℕ → Broadcast G} (ht : Ok t) (htrue : TrueUpTo t (γH t rH T δ) (oH t rH T δ) 17) :
    ∃ c : ℕ → Vals, ∀ j ∈ t.holders, ∀ n < 2816, (pointsOf t (oH t rH T δ) true j (rest t true + n)).1 =
      (curve t.f c (G.point j) (rest t true + n)).1 := by
  obtain ⟨c, hc⟩ := trueFit G t ht _ _ 17 (by omega) htrue true
  refine ⟨c, fun j hj n hn => ?_⟩
  have hjs : j ∈ dealtTo t true := by show j ∈ t.holders.sort (· ≤ ·); rw [mem_sort]; exact hj
  have h := congrFun (hc j hjs) (rest t true + n)
  have hcount : (count t true).1 = rest t true + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 + t.macCount.1 := rfl
  have hp : rest t true + n < place t true (min 17 10 + 1) := by
    rw [show min 17 10 + 1 = 11 by rfl]
    have := place_le (t := t) (b := true) 3
    rw [place_three] at this; omega
  simp only [cut, if_pos hp] at h
  have h1 := congrArg Prod.fst h
  simp only [degree, if_true] at h1
  exact h1

theorem points18H (ht : Ok t) (hg : Goes t (γH t (rF g t key L T δ) T δ) 17) {j : Party G} (hj : j ∉ G.corrupt) (b : Bool) (p : ℕ) :
    points t j (ownT T (runK t T δ (hvF g t key L T δ) 18 j)) b p = pointsOf t (oH t (rF g t key L T δ) T δ) b j p := by
  show _ = points t j (oH t (rF g t key L T δ) T δ j) b p
  refine points_congr ?_ ?_
  · rw [ownA_keys hv_alike hj]; exact (build_keys _ _ _ _ 17 j).symm
  · show (runK t T δ (hvF g t key L T δ) 18 j).own.1.received b j p = _
    rw [runK_own_succ]
    have hl : (runK t T δ (hvF g t key L T δ) 17 j).transcript.past.length = 17 := by rw [runK_dg]; simp [DK, LK_length]
    show (runK t T δ (hvF g t key L T δ) 17 j).transcript.task.receives _ _ _ b j p = _
    rw [hl, runK_dg]
    have h18 : place t b (17 + 1) = place t b 11 := place_high (by omega)
    rw [show (DK t (hvF g t key L T δ) 17).task = t from rfl, hands_keep ht.packed (by rw [h18]; omega) _ _ j,
      runA_handed hv_alike ht (n := 17) le_rfl (hg.mono (by omega)) j b]
    rfl

theorem passedQH (hPn : P.lookup (ridK t (hvF g t key L T δ)) = none) :
    ((passedAfter (ldP g t key L T δ P) (ridK t (hvF g t key L T δ))).lookup (ridK t (hvF g t key L T δ))).getD 0 = 0 := by
  have hP : ldP g t key L T δ P = P ++ [(ridK t (hvF g t key L T δ), 0)] := by
    simp only [ldP, passedAfter, hPn, Option.isSome_none, Bool.false_eq_true, if_false]
  have hl : (ldP g t key L T δ P).lookup (ridK t (hvF g t key L T δ)) = some 0 := by
    rw [hP, List.lookup_append, hPn]; simp [List.lookup]
  simp only [passedAfter, hl, Option.isSome_some, if_true, Option.getD_some]

theorem ldOwn_m (hPn : P.lookup (ridK t (hvF g t key L T δ)) = none) (j : Party G) (n : ℕ) : ldOwn g t key L T δ P s₀ j .keyMask n =
    ((if n < 2816 then (points t j (ownT T (runK t T δ (hvF g t key L T δ) 18 j)) true (rest t true + n)).1 else 0), 0) := by
  have hq := passedQH (g := g) (t := t) (key := key) (L := L) (T := T) (δ := δ) hPn
  have e1 : ldOwn g t key L T δ P s₀ j .keyMask = (κF g t key L T δ).out j (ownT T (runK t T δ (hvF g t key L T δ) 18 j)) .keyMask := by
    simp only [ldOwn, Function.update_of_ne (show Output.keyMask ≠ Output.key by intro h; cases h), ldE, entryAtK]
    rw [hq]
    funext n'
    simp only [Pi.add_apply, Pi.single_apply, if_neg (show Output.keyMask ≠ Output.pad by intro h; cases h)]
    simp
  rw [e1]
  show (eval t j (ownT T (runK t T δ (hvF g t key L T δ) 18 j)) (below 2816 (keptValue t) n), (0 : Fq)) = _
  unfold below
  split_ifs
  · rfl
  · simp [eval]

theorem keep_lineH (ht : Ok t) (hC : G.corrupt = ∅) (hfta : (ta t key).f = t.f) (hg : Goes t (γH t (rF g t key L T δ) T δ) 17)
    (htrue : TrueUpTo t (γH t (rF g t key L T δ) T δ) (oH t (rF g t key L T δ) T δ) 17)
    (hPn : P.lookup (ridK t (hvF g t key L T δ)) = none) (c : ℕ → Vals)
    (hin : ∀ j ∈ t.holders, (j, key, curve (ta t key).f c (G.point j)) ∈ s₀.stored)
    (hall : ∀ x ∈ s₀.stored, x.2.2 = curve (ta t key).f c (G.point x.1)) :
    ∃ A : ℕ → Vals, ∀ j ∈ t.holders, ldOwn g t key L T δ P s₀ j .key - ldOwn g t key L T δ P s₀ j .keyMask =
      curve (ta t key).f A (G.point j) := by
  obtain ⟨cm0, hc⟩ := kept_lineH ht htrue
  let cm : ℕ → Vals := fun k n => ((if n < 2816 then (cm0 k (rest t true + n)).1 else 0), 0)
  refine ⟨fun k => cut (2944, 1280) (c k) - cm k, fun j hj => ?_⟩
  have hm : ldOwn g t key L T δ P s₀ j .keyMask = curve (ta t key).f cm (G.point j) := by
    funext n
    rw [ldOwn_m hPn]
    apply Prod.ext
    · rw [curve_fst']
      simp only [cm]
      split_ifs with h
      · rw [points18H ht hg (by simp [hC]) true, hc j hj n h, curve_fst', hfta]
      · simp
    · rw [curve_snd']; simp [cm]
  have hcut : cut (2944, 1280) (curve (ta t key).f c (G.point j)) = curve (ta t key).f (fun k => cut (2944, 1280) (c k)) (G.point j) := by
    simp only [curve, ← cutL_apply, map_sum, map_smul]
  rw [show ldOwn g t key L T δ P s₀ j .key = cut (2944, 1280) ((s₀.share (ta t key) j).getD 0) by simp only [ldOwn, Function.update_self],
    share_lineH c hin hall j hj, hcut, hm]
  simp only [curve, ← Finset.sum_sub_distrib, smul_sub]
end MoulinHelped.Packed.CoordinatorWitness.Run
