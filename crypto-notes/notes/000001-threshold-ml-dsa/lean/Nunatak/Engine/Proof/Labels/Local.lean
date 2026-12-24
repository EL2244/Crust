import Nunatak.Engine.Proof.Labels.Record
/-! # The record reads the start of each stream alone

If no sampler runs past the bytes that the solver reads, the record of the streams is the record of their starts. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit bit Slot)

/-- Two streams have the same first `L` bytes. -/
def Same (L : ℕ) (f f' : Flow) : Prop := ∀ i < L, f i = f' i
variable {L : ℕ} {f f' : Flow}

namespace Rule
/-- The rule reads the bytes of the candidate alone. -/
def Loc (R : Rule) : Prop := ∀ (L : ℕ) (f f' : Flow) (i : ℕ), Same L f f' → i + R.width ≤ L → (R.keeps f i ↔ R.keeps f' i)
variable {R : Rule} {i : ℕ}
theorem place_succ' (n : ℕ) : R.place f i (n + 1) = R.place f i n + R.width * (R.refused f (R.place f i n) + 1) :=
  iterate_succ_apply' _ _ _
theorem place_mono {k n : ℕ} (h : k ≤ n) : R.place f i k ≤ R.place f i n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [place_succ']; omega
theorem refused_same (hR : R.Loc) (s : Same L f f') (h : R.Finds f i) (b : i + R.width * (R.refused f i + 1) ≤ L) :
    R.refused f' i = R.refused f i := by
  have e : R.refused f i = Nat.find (p := fun t => R.keeps f (i + R.width * t)) h := dif_pos h
  have k : ∀ t ≤ R.refused f i, R.keeps f (i + R.width * t) ↔ R.keeps f' (i + R.width * t) := fun t ht =>
    hR L f f' _ s (by have := Nat.mul_le_mul_left R.width ht; rw [Nat.mul_succ] at b; omega)
  have k0 : R.keeps f' (i + R.width * R.refused f i) := (k _ le_rfl).1 (e ▸ Nat.find_spec (p := fun t => R.keeps f (i + R.width * t)) h)
  rw [refused, dif_pos ⟨_, k0⟩]
  exact (Nat.find_eq_iff _).2 ⟨k0, fun t ht c => Nat.find_min (p := fun t => R.keeps f (i + R.width * t)) h (e ▸ ht) ((k t ht.le).2 c)⟩
theorem Fits.same (hR : R.Loc) (s : Same L f f') {n : ℕ} (h : R.Fits f i n) (b : i + R.width * tries n ≤ L) :
    R.place f' i n = R.place f i n ∧ ∀ k < n, R.spot f' i k = R.spot f i k ∧ R.spot f i k + R.width ≤ L := by
  have up : ∀ k < n, R.place f i k + R.width * (R.refused f (R.place f i k) + 1) ≤ L := fun k hk => by
    rw [← place_succ']; exact (place_mono hk).trans (h.2.trans b)
  have pl : ∀ k ≤ n, R.place f' i k = R.place f i k := fun k hk => by
    induction k with
    | zero => rfl
    | succ k ih => rw [place_succ', place_succ', ih (by omega), refused_same hR s (h.1 k hk) (up k hk)]
  refine ⟨pl n le_rfl, fun k hk => ⟨by rw [spot, spot, pl k hk.le, refused_same hR s (h.1 k hk) (up k hk)], ?_⟩⟩
  have := up k hk
  rw [Nat.mul_succ] at this
  unfold spot; omega
end Rule

theorem Same.low23 (s : Same L f f') {i : ℕ} (h : i + 3 ≤ L) : low23 f i = low23 f' i := by
  unfold Labels.low23; rw [s i (by omega), s (i + 1) (by omega), s (i + 2) (by omega)]
theorem Same.masked (s : Same L f f') (m : ℕ) {i : ℕ} (h : i + 2 ≤ L) : masked m f i = masked m f' i := by
  unfold Labels.masked; rw [s i (by omega), s (i + 1) (by omega)]
theorem Same.bitsAt (s : Same L f f') {i n : ℕ} (m : ℕ) (hn : n ≤ 8 * m) (h : i + m ≤ L) : bitsAt f i n = bitsAt f' i n :=
  funext fun j => by unfold Labels.bitsAt; rw [s _ (by omega)]
theorem Same.elemAt (s : Same L f f') {E : Type} (e : B32 ≃ E) {i : ℕ} (h : i + 32 ≤ L) : elemAt e f i = elemAt e f' i :=
  congrArg e (s.bitsAt 32 le_rfl h)
theorem loc_belowQ : belowQ.Loc := fun _ _ _ _ s h => by unfold belowQ; dsimp only; rw [s.low23 h]
theorem loc_below (B m : ℕ) : (below B m).Loc := fun _ _ _ _ s h => by unfold below; dsimp only; rw [s.masked m h]
variable {F : Field₂} {M : EtaMac} (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
theorem loc_coin : (coin e).Loc := fun _ _ _ _ s h => by unfold coin; dsimp only; rw [s.elemAt e h]
theorem Same.residue {n : ℕ} (s : Same (3 * tries n) f f') (h : belowQ.Fits f 0 n) {k : ℕ} (hk : k < n) :
    residue f k = residue f' k := by
  obtain ⟨a, b⟩ := (h.same loc_belowQ s (by simp [belowQ])).2 k hk
  unfold Labels.residue; rw [a, s.low23 b]
theorem Same.nonceOf (s : Same (3 * tries 1280 + 1280) f f') (h : belowQ.Fits f 0 1280) : nonceOf f = nonceOf f' := by
  obtain ⟨a, b⟩ := h.same loc_belowQ s (by simp [belowQ])
  have c : belowQ.place f 0 1280 ≤ 3 * tries 1280 := by simpa [belowQ] using h.2
  funext j
  unfold Labels.nonceOf
  rw [a, (b j j.isLt).1, s.low23 (b j j.isLt).2, s _ (by have := j.isLt; omega)]
theorem Same.attemptOf (s : Same (2 * tries 1280 + 2 * tries 1536 + 1536) f f') (h : (below 342 511).Fits f 0 1280)
    (h' : (below 18 31).Fits f ((below 342 511).place f 0 1280) 1536) : attemptOf f = attemptOf f' := by
  have c : (below 342 511).place f 0 1280 ≤ 2 * tries 1280 := by simpa [below] using h.2
  have c' : (below 18 31).place f ((below 342 511).place f 0 1280) 1536 ≤ (below 342 511).place f 0 1280 + 2 * tries 1536 := h'.2
  obtain ⟨a, b⟩ := h.same (loc_below _ _) s (by show 0 + 2 * _ ≤ _; omega)
  obtain ⟨a', b'⟩ := h'.same (loc_below _ _) s (by show _ + 2 * _ ≤ _; omega)
  unfold Labels.attemptOf
  dsimp only
  rw [a, a']
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;> dsimp only
  · rw [(b j j.isLt).1, s.masked _ (b j j.isLt).2]
  · rw [(b' j j.isLt).1, s.masked _ (b' j j.isLt).2]
  · rw [s _ (by have := j.isLt; omega)]
theorem Same.coinsOf (s : Same (32 + 32 * tries 5) f f') (h : (coin e).Fits f 32 5) : coinsOf e f = coinsOf e f' := by
  obtain ⟨-, b⟩ := h.same (loc_coin e) s le_rfl
  unfold Labels.coinsOf
  rw [s.elemAt e (i := 0) (by omega)]
  refine congrArg _ (funext fun k => ?_)
  unfold pointAt
  rw [(b k k.isLt).1, s.elemAt e (b k k.isLt).2]
theorem Same.planesAt (s : Same L f f') (d : Side) {plane : Slot d.n → Option ℕ} {P : ℕ} (hP : Planes plane P) {start step : ℕ}
    (h : ∀ p < P, start + step * p + Side.bytes d ≤ L) : planesAt d plane f start step = planesAt d plane f' start step := by
  funext c l
  unfold Labels.planesAt
  rcases hp : plane l with _ | p
  · rfl
  · exact congrFun (s.bitsAt _ (side_facts d).2.2.le (h p (hP.1 l p hp))) c
theorem Same.dealtAt (s : Same L f f') (d : Side) {n a : ℕ} (h : a + Side.bytes d * n * (d.n + d.b) ≤ L) :
    dealtAt d n f a = dealtAt d n f' a := by
  funext k
  unfold Labels.dealtAt
  split_ifs with c
  · refine s.planesAt d (planes_D d) fun p hp => ?_
    have := cell_le (b := Side.bytes d) c hp
    rw [mul_add, ← mul_assoc] at this; omega
  · rfl
theorem Same.tailAt (s : Same L f f') {i : ℕ} (h : i + 12640 ≤ L) : tailAt e e' f i = tailAt e e' f' i :=
  (seg_tail e e' i h).loc f f' _ (fun j hj => s j (hj.2.trans_le h)) rfl
theorem Same.padTwoOf (s : Same 772224 f f') : padTwoOf e e' f = padTwoOf e e' f' := by
  funext n K
  have hn := n.isLt; have hK := K.isLt
  have off := offset_five (ns := 5600 * n.val + 6144 * K.val) (by omega)
  unfold Labels.padTwoOf
  dsimp only
  rw [s.dealtAt .nonce (by show 0 + 160 * n.val * 35 ≤ _; omega), s.dealtAt .commit (by show _ + 192 * K.val * 32 ≤ _; omega),
    s.tailAt e e' (by omega)]
  refine Prod.ext rfl (Prod.ext (funext fun i => funext fun v => ?_) rfl)
  dsimp only
  split_ifs with c
  · have := offset_le (5600 * n.val + 6144 * K.val) i.isLt
    exact s.elemAt e (by omega)
  · rfl
theorem adder_le (d : Side) {p : ℕ} (hp : p < d.n + d.b + (d.b - 3)) :
    0 + Side.bytes d * p + Side.bytes d ≤ (Label.adder d).len := by
  cases d
  · have : p < 48 := hp
    show 0 + 160 * p + 160 ≤ 7680; omega
  · have : p < 43 := hp
    show 0 + 192 * p + 192 ≤ 8256; omega
/-- **The record of the starts.** -/
theorem seedOf_same {str str' : Streams} (s : ∀ l n, n < l.items → Same l.len (str l n) (str' l n)) (h : Within e str) :
    seedOf e e' str = seedOf e e' str' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have b32 : ∀ l : Label, l.items = 1 → l.len = 32 → bitsAt (str l 0) 0 256 = bitsAt (str' l 0) 0 256 := fun l a b =>
    (s l 0 (by omega)).bitsAt 32 le_rfl (by omega)
  have st : ∀ l : Label, l.items = 1 → l.len = 32 * 512 → (fun j : Fin 512 => elemAt e (str l 0) (32 * j.val)) =
      fun j => elemAt e (str' l 0) (32 * j.val) := fun l a b => funext fun j => (s l 0 (by omega)).elemAt e (by omega)
  unfold seedOf
  congr 1
  · exact funext fun k => (s .nonce k k.isLt).nonceOf (h1 k k.isLt).1
  · exact funext fun k => (s .attempt k k.isLt).attemptOf (h1 k k.isLt).2.1 (h1 k k.isLt).2.2.1
  · exact funext fun k => funext fun j => by rw [s .eta k k.isLt j j.isLt]
  · exact funext fun d => funext fun k => (s (.adder d) k k.isLt).planesAt d (planes_A d) fun p hp => adder_le d hp
  · exact funext fun d => funext fun k => (s (.adder d) k k.isLt).planesAt d (planes_B d) fun p hp => adder_le d (by omega)
  · exact b32 .salt rfl rfl
  · exact st .proofDealer rfl rfl
  · exact funext fun i => (s (.coins i) 0 one_pos).coinsOf e (h4 i)
  · exact funext fun i => st (.proof i) rfl rfl
  · refine funext fun i => ?_
    have t : Same (32 * 6) _ _ := s (.coinKeys i) 0 one_pos
    exact Prod.ext (t.elemAt e (by omega)) (funext fun k => t.elemAt e (by omega))
  · have t : Same 772224 _ _ := s .dealer 0 one_pos
    exact (seg_padOne (L := 772224) e e' (by omega)).loc _ _ _ (fun j hj => t j (by have := hj.2; omega)) rfl
  · exact Same.padTwoOf e e' (s .dealer 0 one_pos)
  · exact b32 .linkMac rfl rfl
  · exact funext fun i => b32 (.request i) rfl rfl
  · exact b32 .exchangeMac rfl rfl
  · exact b32 .onlineMac rfl rfl
  · refine Prod.ext (funext fun r => Prod.ext (funext fun j => ?_) (funext fun j => ?_)) (funext fun k => funext fun r => ?_)
    · exact Same.residue (s .chi 0 one_pos) h2 (by omega)
    · exact Same.residue (s .chi 0 one_pos) h2 (by omega)
    · exact Same.residue (s .keyMasks 0 one_pos) h3 (by omega)
  · refine funext fun k => ?_
    have t : Same 64 _ _ := s .etaKey k k.isLt
    exact Prod.ext (funext fun r => Same.residue (s .tagMasks k k.isLt) (h1 k k.isLt).2.2.2 (by omega))
      (Prod.ext (funext fun r => Same.residue (s .tagMasks k k.isLt) (h1 k k.isLt).2.2.2 (by omega))
        (Prod.ext (t.elemAt e' (by omega)) (t.elemAt e' (by omega))))
end Nunatak.Engine.Labels
