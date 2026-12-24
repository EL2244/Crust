import Model.LF.LinkA
import Model.LF.Layer
import Model.Lighter.StarDef
/-! The layer of the protocol: points and selection. -/
namespace E2E.LF
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PF2 Lighter
open Sig (sumTo sumTo_congr NP)
open Sig.Assemble (Rq coef ofInts toq matVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] draws unifNat sumTo List.range

theorem sorted_perm (A : Mat) (wt) : ((List.range (2 ^ 13)).mergeSort (Sig.Assemble.before (Sig.Assemble.score A wt))).Perm (List.range (2 ^ 13)) :=
  List.mergeSort_perm _ _
theorem best32_len (A : Mat) (wt) : (best32 A wt).length = 32 := by
  unfold best32; rw [List.length_take, (sorted_perm A wt).length_eq, List.length_range]; decide
theorem best32_lt {A : Mat} {wt ν} (h : ν ∈ best32 A wt) : ν < 2 ^ 13 := List.mem_range.1 ((sorted_perm A wt).subset (List.mem_of_mem_take h))
theorem best32_nodup (A : Mat) (wt) : (best32 A wt).Nodup := ((sorted_perm A wt).nodup_iff.2 List.nodup_range).sublist (List.take_sublist ..)
theorem KL_fit : KL.Fit := ⟨fun R hR => by rw [List.mem_singleton.1 hR]; rfl, fun A w =>
  ⟨Nat.le_of_eq (best32_len ..), fun ν h => Nat.lt_of_lt_of_le (best32_lt h) (by decide)⟩⟩
theorem KL_full : KL.Full := ⟨rfl, fun A w => ⟨best32_len .., best32_nodup ..⟩⟩
theorem KL_ok : KL.toLevel.Ok := lv_ok
theorem pk_congr {A A' : Mat} {wt wt' : Nat → Nat → Int} {i j : Nat} (h0 : A i 0 = A' i 0) (h1 : A i 1 = A' i 1) (h : wt i j = wt' i j) (ν : Nat) :
    Sig.Assemble.pk A wt ν i j = Sig.Assemble.pk A' wt' ν i j := by unfold Sig.Assemble.pk; rw [h0, h1, h]
theorem best32_cut (A : Mat) {wt wt' : Nat → Nat → Int} (h : ∀ i j, i < 4 → j < 256 → wt i j = wt' i j) : best32 (cutA A) wt = best32 A wt' := by
  have : Sig.Assemble.score (cutA A) wt = Sig.Assemble.score A wt' := funext fun ν =>
    sumTo_congr fun i hi => sumTo_congr fun j hj => by rw [pk_congr (cut_in A hi (by decide)) (cut_in A hi (by decide)) (h i j hi hj)]
  unfold best32; rw [this]
theorem cand_eq (A : Mat) (w : Vq) (ν : Nat) {n : Nat} (hn : n < 1024) :
    (KL.cand (cutA A) w ν n : Int) = Sig.Assemble.w1Of A (wtOfV w) ν (n / 256) (n % 256) := by
  have e := cand_raw (coef (w (n / 256)) (n % 256)) (coef (NP.X ^ (ν % 512) * A (n / 256) 0) (n % 256)) (coef (NP.X ^ (ν / 512) * A (n / 256) 1) (n % 256))
    (Sig.Assemble.coef_range ..).1 (Sig.Assemble.coef_range ..).1 (Sig.Assemble.coef_range ..).1
  refine Eq.trans ?_ e
  show ((Layer.cand KL (cutA A) w ν n : Nat) : Int) = _
  unfold Layer.cand
  rw [show KL.m = 44 from m65, show KL.off = level44.offs from rfl]
  unfold Level.offs
  rw [cut_in A (by omega) (by decide), cut_in A (by omega) (by decide), m65]
theorem points_eq (A : Mat) (μ : Y) (w : Vq) {wt : Nat → Nat → Int} (h : ∀ i j, i < 4 → j < 256 → wtOfV w i j = wt i j) :
    KL.points (cutA A) μ w = pickPts A μ wt := by
  unfold Layer.points pickPts
  rw [show KL.rank (cutA A) w = best32 (cutA A) (wtOfV w) from rfl, best32_cut A h]
  refine List.map_congr_left fun ν _ => congrArg _ (enc_eq _ (fun n hn => ?_) _ fun n hn => ?_)
  · have := cand_eq A w ν hn
    have r := Sig.Pack.high_range (Sig.Assemble.pk A (wtOfV w) ν (n / 256) (n % 256))
    unfold Sig.Assemble.w1Of at this
    omega
  · have := cand_eq A w ν hn
    unfold Sig.Assemble.w1Of at this ⊢
    rw [← pk_congr rfl rfl (h _ _ (by omega) (by omega)), ← this, Int.toNat_natCast]
/-- The points of a position. -/
theorem points_shift (A : Mat) (μ : Y) (W : Vq) (w : Nat → Fq) (h : ∀ i, i < 4 → W i = vq w i) (d : Y) :
    KL.points (cutA A) μ (fun i => W i + if i < KL.k then KL.mul (cutA A) (polysQ (dvec d)) i else 0) = pickPts A μ (wShift A w d) := by
  refine points_eq A μ _ fun i j hi hj => ?_
  unfold wtOfV wShift coef
  dsimp only
  rw [if_pos (show i < KL.k from hi), show KL.mul (cutA A) (polysQ (dvec d)) i = _ from mul_cut A _ hi, h i hi]
  unfold vq
  rw [if_pos hi, ← polyQ_coeff w i hj]
  rfl
theorem firstPair_eq (l seen : List (NP Int)) : KL.firstPair seen l = firstPair seen l := by
  induction l generalizing seen with
  | nil => rfl
  | cons c l ih =>
    rw [Layer.firstPair, firstPair]
    show (match seen.find? fun c' => decide (rowL.Pairs c' c) with | some c' => _ | none => _) = _
    split <;> simp only [*]
theorem select_eq (E : Env) (pts : List Bytes) (ys : List Y) : (if pts.Nodup then KL.select E.sib ys else none) = selOf E pts ys := by
  unfold selOf Layer.select
  rw [firstPair_eq]; rfl
end E2E.LF
