import Gyre.Async.Proof.Arith.SignsHint
import Gyre.Async.Proof.Arith.SignsRuns
import Gyre.Async.Proof.Circuit.Plan
open Gyre.Async.Arith Common

noncomputable section
namespace Gyre.Async.Circuit.Accepted
open Classical Finset

variable {H : Bytes → Out} {vs : List (List Fq)}

theorem prepared_drawn (hp : PrepareDist) {A : Arith.Mat} {r : Ready Fq} (h : Runs H (prepare A) vs (some r)) :
    ∃ (lam' : Vec 6 Fq) (u : Vec 6 (ZMod 16)), Within r.lam (-288) 287 ∧ Within lam' (-9) 8 ∧
      r.x = xOf A r.xi (A.app r.lam - lam') u ∧ r.e = digits r.d (w1Of r.d r.x u) + 1 := by
  obtain ⟨r₀, -, l⟩ := leaf_bind.1 ((Signs.path_whole h).leaf_of_eqv (hp A))
  obtain ⟨o, _ | rd⟩ := r₀
  · cases leaf_pure.1 l
  · obtain ⟨r', l, e⟩ := leaf_map.1 l
    obtain rfl : r = r' := Option.some.inj (Prod.mk.inj e).2
    obtain ⟨⟨lam, lam', xi, u⟩, hm, l⟩ := leaf_bind.1 l
    obtain rfl := leaf_pure.1 l
    obtain ⟨a, ha, hm⟩ := leaf_bind.1 hm
    obtain ⟨b, hb, hm⟩ := leaf_bind.1 hm
    obtain ⟨c, -, hm⟩ := leaf_bind.1 hm
    obtain ⟨d, -, hm⟩ := leaf_bind.1 hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ : lam = a ∧ lam' = b ∧ xi = c ∧ u = d := by simpa using leaf_pure.1 hm
    exact ⟨lam', u, fun i => by simpa using leaf_box ha i, fun k => by simpa using leaf_box hb k, rfl, rfl⟩

theorem finish_opens {A : Arith.Mat} {t : Vec 6 Fq} {s1 : Vec 5 Fq} {r : Ready Fq} {mu : Bytes} {e psi psi' lam : List Fq}
    (h : Runs H (finish A t s1 r mu) [e, psi, psi', lam] none) :
    let w1 : Vec 6 (ZMod 16) := fun k =>
      ((nth (pack 308 5 16 (r.e - 1)) (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (r.d k).val
    let c := Arith.sampleInBall (H (ctOf H mu w1))
    e = List.ofFn (pack 308 5 16 (r.e - 1)) ∧ psi = List.ofFn (r.xi + 8 • Arith.scale c s1) ∧
      lam = List.ofFn (pack 640 2 1024 (r.lam + const 288)) ∧
      accepts t c (w1, r.xi + 8 • Arith.scale c s1, r.x - 16 • Arith.scale c (t - A.app s1)) := by
  intro w1 c
  unfold finish at h
  obtain ⟨vs1, e1, h⟩ := Signs.runs_reveal h
  obtain ⟨vs2, e2, h⟩ := Signs.runs_reveal (Signs.runs_hash (Signs.runs_hash h))
  obtain ⟨vs3, e3, h⟩ := Signs.runs_reveal h
  have ht : (fun i => t i • (1 : Fq)) = t := by funext i; simp
  rw [ht] at h
  rw [e2, e3] at e1
  simp only [List.cons.injEq] at e1
  obtain ⟨he, hpsi, -, rfl⟩ := e1
  dsimp only at h
  split_ifs at h with ok
  · obtain ⟨vs4, e4, -⟩ := Signs.runs_reveal (f := fun _ => pure none) h
    exact ⟨he, hpsi, (List.cons.inj e4).1, ok⟩
  · cases (Signs.runs_pure h).1

theorem lam_back {lam : Vec 5 Fq} (h : Within lam (-288) 287) (i : Fin (5 * 256)) :
    (((nth (pack 640 2 1024 (lam + const 288)) (i / 2)).val / 1024 ^ (i % 2 : ℕ) % 1024 : ℕ) : Fq) - 288 = lam i := by
  choose m h0 h1 hm using h
  have e : ∀ i, (lam + const 288 : Vec 5 Fq) i = ((m i + 288).toNat : Fq) := fun i => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := h0 i; omega)]
    simp [const, hm]
  rw [Signs.pack_digit (a := fun i => (m i + 288).toNat) e (fun i => by have := h1 i; omega) (by norm_num)
    (by norm_num) (by norm_num), ← e]
  simp [const]

end Gyre.Async.Circuit.Accepted
