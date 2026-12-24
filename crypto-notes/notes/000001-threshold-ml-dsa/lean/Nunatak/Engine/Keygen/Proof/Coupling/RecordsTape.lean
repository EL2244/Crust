import Nunatak.Engine.Keygen.Proof.Completes.Proofs
/-! # What a verifier sees of an honest proof, as a one-to-one image of a stream

The levels of an honest prover and the first verifier's pair are read from a one-to-one image of the stream `ST₁`
(`mask`), and the second verifier's pair from a one-to-one image of `pv` (`lastValue`). So two sets of tables whose images
agree show the same values to the verifier that lacks the stream. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} (q : Fin 3) (pts : Fin 5 → G.E)

theorem draws_shape : Check.draws (shape q).sum ≤ 128 := by
  obtain ⟨-, a, b, -⟩ := Check.draws_rows
  rcases Honest.shape_sum q with h | h <;> rw [h] <;> omega

/-- The place of `pu` in the stream `ST₁`. -/
def puAt : Fin 128 := ⟨Check.offset (shape q).sum 4, by have := draws_shape q; unfold Check.draws at this; omega⟩

theorem seq_puAt (r : Tape G) : seq r (Check.offset (shape q).sum 4) = r (puAt q) := dif_pos (puAt q).isLt

/-- The first entry of a verifier's pair, with `p` at node 0 of its last polynomial; `p` itself if the last point is a
node. -/
def lastValue (c : ℕ → G.E) (tab : ℕ → Fq) (p : G.E) : G.E :=
  if Check.IsNode G.nodes (pts 4) then p
  else Check.takeAt G.nodes 0 (Check.width (shape q).sum 4)
    (Check.ext p (Check.vecAt G.φ G.nodes (shape q) c tab pts 4).1) (pts 4)

theorem lastValue_injective (c : ℕ → G.E) (tab : ℕ → Fq) : Injective (lastValue q pts c tab) := by
  intro p p' h
  unfold lastValue at h
  split_ifs at h with hn
  · exact h
  · have hW : 2 * Check.width (shape q).sum 4 < 2 ^ 16 := Honest.fits_shape q 4 (by simp)
    rw [Check.takeAt_ext _ _ p, Check.takeAt_ext _ _ p'] at h
    exact mul_left_cancel₀ (Check.lag_zero_ne _ Honest.nodes_inj (by omega) hn) (add_right_cancel h)

variable (u v : ℕ → Fq) (w : ℕ → G.E) (pv : G.E)

/-- The image of the stream `ST₁` that holds the first entry of the first verifier's pair at the place of `pu`, and each
value of the levels at the place of the draw that masks it. -/
def mask (r : Tape G) : Tape G := fun j =>
  if j = puAt q then lastValue q pts (fun s => w (Check.rel (shape q) s)) u (r (puAt q))
  else Check.value G.φ G.nodes (shape q) u v w (fun _ => r (puAt q)) pv pts (Check.lvl (shape q).sum j)
    (G.nodes (Check.nodeAt (shape q).sum (Check.lvl (shape q).sum j) (Check.posIn (shape q).sum j))) - r j

theorem mask_injective : Injective (mask q pts u v w pv) := by
  intro r r' h
  have e0 : r (puAt q) = r' (puAt q) := by
    have := congrFun h (puAt q)
    simp only [mask, if_true] at this
    exact lastValue_injective q pts _ _ this
  funext j
  by_cases hj : j = puAt q
  · rw [hj]; exact e0
  · have := congrFun h j
    simp only [mask, if_neg hj, e0] at this
    exact sub_right_injective this

/-- The levels are read from the image of the stream. -/
theorem level_eq_mask (l₁ l₂ : ℕ → Fq) (r : Tape G) (i : Fin 5) (p : ℕ) :
    Check.level G.φ G.nodes (shape q) u v l₁ l₂ w (seq r) pv pts i p =
      if p < Check.count (shape q).sum i then seq (mask q pts u v w pv r) (Check.place (shape q).sum i p) else 0 := by
  unfold Check.level
  by_cases hp : p < Check.count (shape q).sum i
  · rw [if_pos hp, if_pos hp]
    obtain ⟨h1, h2, -⟩ := Check.place_lt (shape q).sum i p i.isLt hp
    have h3 : Check.place (shape q).sum i p < 128 := h1.trans_le (draws_shape q)
    show _ - seq r (Check.place (shape q).sum i p) = _
    rw [seq, seq, dif_pos h3, dif_pos h3, mask, if_neg fun e => h2 (congrArg Fin.val e)]
    simp only [Check.lvl_place _ i p i.isLt hp, Check.posIn_place _ i p i.isLt hp]
    rw [Check.value_st G.φ G.nodes (shape q) u v w pv pts _ _ (st₁' := fun _ => r (puAt q)) (seq_puAt q r)]
  · rw [if_neg hp, if_neg hp]

variable {q pts u v w pv} {u' v' l₁ l₁' l₂ l₂' : ℕ → Fq}

/-- Two first verifiers' tables and streams with one image give the same levels. -/
theorem level_of_mask {r r' : Tape G} (h : mask q pts u v w pv r = mask q pts u' v w pv r') :
    Check.level G.φ G.nodes (shape q) u v l₁ l₂ w (seq r) pv pts =
      Check.level G.φ G.nodes (shape q) u' v l₁' l₂' w (seq r') pv pts := by
  funext i p; rw [level_eq_mask, level_eq_mask, h]

/-- If the relations hold for both, they give the same pair of the first verifier too. -/
theorem pair₁_of_mask {r r' : Tape G} (hh : Check.Holds (shape q) u v l₁ l₂) (hh' : Check.Holds (shape q) u' v l₁' l₂)
    (h : mask q pts u v w pv r = mask q pts u' v w pv r') (hn : ¬ Check.IsNode G.nodes (pts 4)) :
    Check.pair₁ G.φ G.nodes (shape q) u l₁ w (seq r) pts = Check.pair₁ G.φ G.nodes (shape q) u' l₁' w (seq r') pts := by
  have t := Check.complete G.φ G.nodes Honest.nodes_inj (shape q) (Honest.fits_shape q) u v l₁ l₂ hh w (seq r) pv pts
  have t' := Check.complete G.φ G.nodes Honest.nodes_inj (shape q) (Honest.fits_shape q) u' v l₁' l₂ hh' w (seq r') pv pts
  have e : (Check.pair₁ G.φ G.nodes (shape q) u l₁ w (seq r) pts).1 =
      (Check.pair₁ G.φ G.nodes (shape q) u' l₁' w (seq r') pts).1 := by
    have := congrFun h (puAt q)
    simp only [mask, if_true, lastValue, if_neg hn] at this
    simpa only [Check.pair₁, Check.pairOf, seq_puAt] using this
  refine Prod.ext e ?_
  rw [Check.snd_of_test t, Check.snd_of_test t', e, level_of_mask (l₁' := l₁') (l₂' := l₂) h]

/-- Two second verifiers' tables and values `pv` with one image give the same pair of the second verifier on the honest
levels, if the relations hold for both. -/
theorem pair₂_of_last {st : ℕ → G.E} {pv' : G.E} (hh : Check.Holds (shape q) u v l₁ l₂)
    (hh' : Check.Holds (shape q) u v' l₁ l₂') (h : lastValue q pts (fun _ => 1) v pv = lastValue q pts (fun _ => 1) v' pv')
    (hn : ¬ Check.IsNode G.nodes (pts 4)) :
    Check.pair₂ G.φ G.nodes (shape q) v l₂ w (Check.level G.φ G.nodes (shape q) u v l₁ l₂ w st pv pts) pv pts =
      Check.pair₂ G.φ G.nodes (shape q) v' l₂' w (Check.level G.φ G.nodes (shape q) u v' l₁ l₂' w st pv' pts) pv' pts := by
  have t := Check.complete G.φ G.nodes Honest.nodes_inj (shape q) (Honest.fits_shape q) u v l₁ l₂ hh w st pv pts
  have t' := Check.complete G.φ G.nodes Honest.nodes_inj (shape q) (Honest.fits_shape q) u v' l₁ l₂' hh' w st pv' pts
  have e : (Check.pair₂ G.φ G.nodes (shape q) v l₂ w (Check.level G.φ G.nodes (shape q) u v l₁ l₂ w st pv pts) pv pts).1 =
      (Check.pair₂ G.φ G.nodes (shape q) v' l₂' w (Check.level G.φ G.nodes (shape q) u v' l₁ l₂' w st pv' pts) pv'
        pts).1 := by
    simp only [lastValue, if_neg hn] at h
    exact h
  refine Prod.ext e ?_
  unfold Check.test at t t'
  rw [e] at t
  linear_combination t' - t

end Nunatak.Engine.Keygen.Couple
