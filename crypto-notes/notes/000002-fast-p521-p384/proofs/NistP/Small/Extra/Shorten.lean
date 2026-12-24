import NistP.Small.Extra.ShortenLoop
import NistP.Small.Extra.Asserted
import NistP.Small.Extra.ClaimUnits
import NistP.Edge.Sym.MemLemmas
/-! # shorten as a function on words -/
namespace NistP.Small.Extra
open Isa NistP.Edge NistP.Edge.Sym Shorten
set_option exponentiation.threshold 700

def nine (a : ℕ) : List W := (List.range 9).map fun j => .ofNat 64 (a / 2 ^ (64 * j))
def onWords (h : ℕ) (x : List W) : List W :=
  let y := shorten h ⟨number (x.take 9), number ((x.drop 9).take 9), number ((x.drop 18).take 9), number ((x.drop 27).take 9)⟩
  nine y.u₀ ++ nine y.u₁ ++ (nine y.v₀ ++ nine y.v₁)

def copied (f : String) : String := if f = "curve.c:shorten" then "shorten" else f
/-- P has shorten and the functions that it calls, with the text of the proofs. -/
def reads (P : Program) : Bool := (List.range P.data.length).any fun g => (P.funcs.lookup "curve.c:shorten").isSome && P.data[g]? == text.data[0]? && (asserting P).has text copied fun _ => g

variable {m : Mem} {p : Ptr} {a : ℕ}

theorem nine_number {l : List W} (h : l.length = 9) : nine (number l) = l ∧ number l < 2 ^ 576 := by
  refine ⟨List.ext_getElem (by simp [nine, h]) fun i _ hi => BitVec.eq_of_toNat_eq ?_, by simpa [h] using number_lt l⟩
  have := number_inside l i 1
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero] at this
  simpa [nine, number, -List.getElem_cons_drop] using this.symm
theorem number_nine' (a) : number (nine a) = a % 2 ^ 576 := by
  simp [nine, number, List.range, List.range.loop]; omega

theorem nine_iff : Words m p 8 (nine a) ↔ m.read p 72 = bytes (le 72 a) := by
  have byte (i t) (ht : t < 8) : UInt8.ofNat ((a / 2 ^ (64 * i) % 2 ^ 64) >>> (8 * t)) = UInt8.ofNat (a >>> (8 * (8 * i + t))) := by
    rw [← ofNat_mod, ← ofNat_mod (a >>> _), Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_add, ← Nat.mul_assoc, show 8 * 8 = 64 from rfl, pow_add, ← Nat.div_div_eq_div_mul]
    congr 1; generalize a / 2 ^ (64 * i) = b; interval_cases t <;> omega
  refine ⟨fun h => List.ext_getElem (by simp) fun j hj _ => ?_, fun h i w e => ?_⟩
  · have hj : j < 72 := by simpa using hj
    have := (h (j / 8) (.ofNat 64 (a / 2 ^ (64 * (j / 8)))) (by rw [nine, List.getElem?_map, List.getElem?_range (by omega)]; rfl)).2 (j % 8) (by omega)
    rw [BitVec.toNat_ofNat, byte _ _ (by omega), Nat.add_assoc, Nat.div_add_mod] at this
    simpa [Mem.read, bytes, le] using this
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    have hi' : i < 9 := by simpa [nine] using hi
    refine ⟨BitVec.isLt _, fun t ht => ?_⟩
    rw [Nat.add_assoc, ← getD_read (n := 72) (by omega), h, getD_le (by omega), ← byte i t ht]; simp [nine]

theorem words_append {l r : List W} (h : l.length = 9) : Words m p 8 (l ++ r) ↔ Words m p 8 l ∧ Words m { p with off := p.off + 72 } 8 r := by
  refine ⟨fun k => ⟨fun i w e => k i w (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]), fun i w e => ?_⟩, fun ⟨k, k'⟩ i w e => ?_⟩
  · simpa [Nat.mul_add, Nat.add_assoc] using k (9 + i) w (by rwa [List.getElem?_append_right (by omega), h, Nat.add_sub_cancel_left])
  · by_cases c : i < 9
    · exact k i w (by rwa [List.getElem?_append_left (by omega)] at e)
    · have := k' (i - 9) w (by rwa [List.getElem?_append_right (by omega), h] at e)
      rwa [show p.off + 72 + 8 * (i - 9) = p.off + 8 * i by omega] at this

theorem large {P : Program} {Y} (hx : m.ok p 72 8 = true) (rx : m.read p 72 = bytes (le 72 a)) (ha : a < 2 ^ 576) : Edge.Ran (asserting P) Y "large" [.ptr p] m (.int (a / 2 ^ 574)) m := by
  have w := word a (i := 8) (by decide)
  have l : unle (slice (le 72 a) 64 8) < 2 ^ 64 := w ▸ Nat.mod_lt _ (by decide)
  edge_enter (show (asserting P).funcs.lookup "large" = some ⟨1, 1, .ret (topBits (.get 0))⟩ from rfl)
  edge
  rw [w, Nat.shiftRight_eq_div_pow]; congr 1; omega

theorem total {P : Program} {Y u v h x} (ok : reads P = true) (hl : P.Loaded m) (hu : m.room u 144 8 = true) (hv : m.room v 144 8 = true)
    (uv : u.blk ≠ v.blk ∨ u.off + 144 ≤ v.off ∨ v.off + 144 ≤ u.off) (h1 : 63 ≤ h) (h2 : h ≤ 574) (s : x.u₀ < 2 ^ 576 ∧ x.u₁ < 2 ^ 576 ∧ x.v₀ < 2 ^ 576 ∧ x.v₁ < 2 ^ 576) :
    Edge.Ran (asserting P) Y "total" [.ptr u, .ptr v, .int h] (laid m u v x) .unset (laid m u v (shorten h x)) := by
  obtain ⟨g, -, ok⟩ := List.any_eq_true.1 ok
  have hP := Program.Has.of_check (Bool.and_eq_true_iff.1 ok).2
  have go := loop (X := Y) (x := x) hP hl hu hv uv h1 h2
  have w := word x.u₀ (i := 8) (by decide)
  have l : unle (slice (le 72 x.u₀) 64 8) < 2 ^ 64 := w ▸ Nat.mod_lt _ (by decide)
  obtain ⟨s0, s1, s2, s3⟩ := s
  unfold shorten laid at *
  edge_enter (show (asserting P).funcs.lookup "total" = some (unlessLarge .unset "shorten") from rfl)
  edge
  rw [w, Nat.shiftRight_eq_div_pow]
  edge_split c0
  · rw [ite_eq_right (by omega)]; edge
  edge calls [large]
  edge_split c1
  · rw [ite_eq_right (by omega)]; edge
  rw [ite_eq_left (by omega)]
  replace go : Edge.Ran _ _ "shorten" _ _ _ _ := go ⟨by omega, by omega, s2, s3⟩
  edge calls [go]

theorem laid_reads {u v x} (hu : m.room u 144 8 = true) (hv : m.room v 144 8 = true) (uv : u.blk ≠ v.blk ∨ u.off + 144 ≤ v.off ∨ v.off + 144 ≤ u.off) :
    Words (laid m u v x) u 8 (nine x.u₀ ++ nine x.u₁) ∧ Words (laid m u v x) v 8 (nine x.v₀ ++ nine x.v₁) := by
  simp only [words_append (show (nine _).length = 9 from rfl), nine_iff, laid]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> edge_side

/-- STATUS: on any two arrays `total` ends, writes these alone, and leaves in them what the model gives. -/
theorem shortens {P : Program} {Y F h id} (ok : reads P = true) (h1 : 63 ≤ h) (h2 : h ≤ 574) (e : F.fn id = onWords h) : (shortSum h id).Holds (asserting P) Y F := by
  rintro m args _ ld I pw -
  rcases args with _ | ⟨_, args⟩; · exact I.elim
  obtain ⟨_, u, l, _, e1, rfl, u1, u2, -, ll, wl, rfl, I⟩ := I
  rcases args with _ | ⟨_, args⟩; · exact I.elim
  obtain ⟨_, v, r, _, e2, rfl, v1, v2, -, lr, wr, rfl, I⟩ := I
  rcases args with _ | ⟨_, _ | _⟩; · exact I.elim
  swap; · exact I.2.elim
  obtain ⟨rfl, rfl⟩ := I
  obtain rfl := Option.some.inj e1; obtain rfl := Option.some.inj e2
  replace ll : l.length = 18 := ll
  replace lr : r.length = 18 := lr
  have hu := (Mem.room_iff ..).2 ⟨u1, u2 rfl⟩
  have hv := (Mem.room_iff ..).2 ⟨v1, v2 rfl⟩
  have uv := Ly.apart_iff.1 (((List.rel_of_pairwise_cons pw (.head _)) _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl).2 (by decide) (.inl rfl) (.inl rfl))
  rw [← l.take_append_drop 9, words_append (by simp [ll])] at wl
  rw [← r.take_append_drop 9, words_append (by simp [lr])] at wr
  have a0 := nine_number (l := l.take 9) (by simp [ll]); have a1 := nine_number (l := l.drop 9) (by simp [ll])
  have b0 := nine_number (l := r.take 9) (by simp [lr]); have b1 := nine_number (l := r.drop 9) (by simp [lr])
  let x : Pairs := ⟨number (l.take 9), number (l.drop 9), number (r.take 9), number (r.drop 9)⟩
  have same : laid m u v x = m := by
    simp only [laid, x, ← nine_iff.1 (a0.1.symm ▸ wl.1), ← nine_iff.1 (a1.1.symm ▸ wl.2), ← nine_iff.1 (b0.1.symm ▸ wr.1), ← nine_iff.1 (b1.1.symm ▸ wr.2), Mem.write_read]
  have run := total (Y := Y) (x := x) ok ld hu hv uv h1 h2 ⟨a0.2, a1.2, b0.2, b1.2⟩
  rw [same] at run
  have out : F.fn id (l ++ (r ++ [])) = nine (shorten h x).u₀ ++ nine (shorten h x).u₁ ++ (nine (shorten h x).v₀ ++ nine (shorten h x).v₁ ++ []) ++ [] := by
    have t (k) (hk : k ≤ 9) : (l.drop k ++ r).take 9 = (l.drop k).take 9 := List.take_append_of_le_length (by simp; omega)
    have d (k) : (l ++ r).drop (18 + k) = r.drop k := by rw [← ll, List.drop_length_add_append]
    simp only [e, onWords, List.append_nil, show (l ++ r).take 9 = l.take 9 from t 0 (by decide), List.drop_append_of_le_length (show 9 ≤ l.length by omega), t 9 le_rfl, d 0, d 9, List.drop_zero,
      List.take_of_length_le (show (l.drop 9).length ≤ 9 by simp [ll]), List.take_of_length_le (show (r.drop 9).length ≤ 9 by simp [lr]), x]
  generalize shorten h x = y at run out
  clear_value x
  obtain ⟨c, d⟩ := laid_reads (x := y) hu hv uv
  have ok' {p} (k : m.room p 144 8 = true) : (laid m u v y).ok p 144 8 = true ∧ (laid m u v y).opened p.blk = true := by simpa [laid, Mem.ok_iff, Mem.room_iff] using k
  have f : Frame m (laid m u v y) (Outside' (shortSum h id) [.ptr u, .ptr v, .int h]) := fun b _ => ⟨by simp only [laid, shape, Mem.shape_write], fun o n => by
    have nu : ¬ (b = u.blk ∧ u.off ≤ o ∧ o < u.off + 144) := fun k => n ⟨0, true, u, _, .head _, rfl, k⟩
    have nv : ¬ (b = v.blk ∧ v.off ≤ o ∧ o < v.off + 144) := fun k => n ⟨1, true, v, _, .tail _ (.head _), rfl, k⟩
    unfold laid
    rw [cell_out, cell_out, cell_out, cell_out] <;> simp only [length_bytes, length_le] <;> omega⟩
  exact ⟨_, _, run, by simp [laid], f, _, out, ⟨_, u, _, _, rfl, rfl, (ok' hu).1, fun _ => (ok' hu).2, fun _ => rfl, by simp [nine, Sym.width], c, rfl, _, v, _, _, rfl, rfl, (ok' hv).1, fun _ => (ok' hv).2, fun _ => rfl, by simp [nine, Sym.width], d, rfl, rfl⟩, rfl⟩

attribute [local irreducible] shorten in
theorem short_means [Routines] {C : Curve} {R} {X : Format C.p} (hn : C.n < 2 ^ 576) : Small.Means X (ideal C R) (onWords (3 * ((C.bits + 5) / 6))) 36 [shortLane C.n] := by
  intro x _ hL
  obtain rfl := List.mem_singleton.1 hL
  rintro fixed _ (_ | ⟨h1, ⟨⟩⟩)
  have h1 : _ = [number (words x (List.range' 9 9))] := h1
  have part (s k) : number ((x.drop s).take k) = number (words x (List.range' s k)) := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      by_cases c : s < x.length
      · rw [List.drop_eq_getElem_cons c, List.take_succ_cons, number, ih]; simp [words, number, List.range'_succ, c]
      · have := ih (s + 1)
        rw [List.drop_of_length_le (by omega), List.take_nil] at this ⊢
        simp [words, number, List.range'_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt c)] at this ⊢; exact this.symm
  have n0 : words x (List.range' 0 9) = nine C.n := List.map_congr_left fun i hi => fixed (i, _) (List.mem_append_left _ (List.mem_map_of_mem hi))
  have v (s) (hs : ∀ i ∈ List.range' s 9, i ∈ List.range' 18 18) : words x (List.range' s 9) = (List.range' s 9).map fun i => if i = 27 then 1 else 0 :=
    List.map_congr_left fun i hi => fixed (i, _) (List.mem_append_right _ (List.mem_map_of_mem (hs i hi)))
  rw [onWords, show x.take 9 = (x.drop 0).take 9 from rfl, part, part, part, part, n0, v 18 (by decide), v 27 (by decide), number_nine', Nat.mod_eq_of_lt hn,
      show number ((List.range' 18 9).map fun i => if i = 27 then 1 else 0) = 0 by decide, show number ((List.range' 27 9).map fun i => if i = 27 then 1 else 0) = 1 by decide]
  have g (k) : (ideal C R).fn "short" [[k]] = let y := shorten (3 * ((C.bits + 5) / 6)) ⟨C.n, k, 0, 1⟩; [[y.u₁ % 2 ^ 576], [y.v₁ % 2 ^ 576]] := rfl
  simp only [shortLane, String.reduceEq, ite_false, List.map_cons, List.map_nil, h1, g]
  generalize shorten _ _ = y
  rintro - _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact congrArg ([·]) (number_nine' _).symm

end NistP.Small.Extra
