import Refine.GlazeNamed.Proof.Game.Prove
import Refine.Glaze.Proof.Releases
import Common.Tools.Ring
/-! # Lemmas for Answer -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

namespace Late
variable {G : Game} {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {i : Party G.ρ}

/-- The strings that replies reads, each after its length. -/
theorem replies_eq (place : ℕ) : ∀ (n : ℕ) {m t : Bytes} {rs : List Bytes},
    ((List.range n).mapM fun l => if l = place then pure [] else Parse.string : Parse (List Bytes)) m = some (rs, t) →
    rs.length = n ∧ m = ((List.range n).map fun l => if l = place then [] else le 4 (rs[l]!).length ++ rs[l]!).flatten ++ t
  | 0, m, t, rs, h => by obtain ⟨rfl, rfl⟩ := Parse.pure_some.1 h; simp
  | n + 1, m, t, rs, h => by
    rw [List.range_succ, List.mapM_append] at h
    simp only [List.mapM_cons, List.mapM_nil, Parse.bind_some, Parse.pure_some] at h
    obtain ⟨xs, u, h1, _, _, ⟨x, v, h2, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := h
    obtain ⟨len, e⟩ := replies_eq place n h1
    refine ⟨by simp [len], ?_⟩
    rw [e, List.range_succ, List.map_append, List.flatten_append, List.append_assoc]
    congr 1
    · exact congrArg _ (List.map_congr_left fun l hl => by
        rw [getElem!_pos (xs ++ [x]) l (by simp at hl ⊢; omega), List.getElem_append_left (by simpa [len] using hl),
          getElem!_pos xs l (by simpa [len] using hl)])
    · have : (xs ++ [x])[n]! = x := by simp [← len]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, this]
      split at h2
      · obtain ⟨-, rfl⟩ := Parse.pure_some.1 h2; simp [*]
      · rw [if_neg ‹_›]; exact Parse.string_eq h2
theorem across_erase {S : Finset (Party G.ρ)} (f : Party G.ρ → Bytes) :
    (across (S.erase i) f).flatten = (across S fun j => if j = i then [] else f j).flatten := by
  unfold across
  induction List.finRange G.ρ.N with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, Finset.mem_erase] at ih ⊢
    by_cases h1 : a = i <;> by_cases h2 : a ∈ S <;> simp [h1, h2, ← ih] <;> simp [h1 ▸ h2, ← ih]
theorem range_places {α : Type} [Inhabited α] {S : Finset (Party G.ρ)} (F : ℕ → α) :
    (List.range S.card).map F = across S fun j => F (placeOf S j) := by
  rw [← across_get (S := S) (x := (List.range S.card).map F) (by simp)]
  exact across_congr fun j hj => by simp [placeOf_lt hj]
theorem nega_comm (a b : Fin 256 → ℤ) (k : Fin 256) : ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * b e =
    ∑ e, (if e ≤ k then b (k - e) else -b (k - e)) * a e := by
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : (k - e ≤ k) ↔ e ≤ k := by rw [Fin.le_def, Fin.le_def, Fin.sub_def]; dsimp only; omega
  simp only [Equiv.subLeft_apply, this, sub_sub_cancel]
  split <;> ring
/-- The response of the code is that of the game. -/
theorem bare_eq {y : List R} {d share : Pair} (c : Chal) (hy : Flat y d) (hD : κ.scale = G.ρ.D)
    (hs : ∀ x, share.1 x = (κ.share[x.val / 256]!)[x.val % 256]!) (x : Fin (5 * 256)) :
    Pool.bare κ (chal c) y x = (Common.modq d.1 + timesShare (Γ := G) c share) x := by
  have e : (Mldsa.intProduct κ.share[x.val / 256]! (chal c))[x.val % 256]! = Common.scale c share.1 x := by
    rw [getElem!_pos (Mldsa.intProduct _ _) (x.val % 256) (Nat.mod_lt _ (by norm_num)), Mldsa.intProduct, Vector.getElem_ofFn, Common.scale, Common.ringMul]
    have := nega_comm (fun j => (κ.share[x.val / 256]!)[j]) c x.modNat
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (this.trans (Finset.sum_congr rfl fun e _ => ?_))
    · simp only [chal, Fin.getElem_fin, Vector.getElem_ofFn]; rfl
    · rw [hs]
      have h1 : (finProdFinEquiv (x.divNat, e)).val / 256 = x.val / 256 := by simp [finProdFinEquiv]; omega
      have h2 : (finProdFinEquiv (x.divNat, e)).val % 256 = e.val := by simp [finProdFinEquiv]
      rw [h1, h2, getElem!_pos _ e.val e.isLt]; rfl
  rw [Pool.bare, e, ← hy.1, hD, timesShare, ← Common.modq_scale]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Common.modq, mul_comm]
  norm_cast

end Late

end Refine.Glaze.Play
