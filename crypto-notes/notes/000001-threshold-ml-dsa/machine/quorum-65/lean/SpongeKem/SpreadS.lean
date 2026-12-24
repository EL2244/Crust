import SpongeKem.SpreadA
/-! The law of SampleNTT, and events that fix some coordinates. -/
namespace Threshold.Moulin.Perm.Sp
open Skel Skel.Dist E2E Classical Kem
open Orc (octets)
open Lang (rd)
open Sig.Encode (simpleBitUnpack bytesToBits bitsToInt intToBits)

/-- If the coordinates outside L fix the classes of those in L. -/
theorem fixed_le {I V C κ : Type} [DecidableEq I] {S : Dist V} (hS : S.mass = 1) (e₀ : I → V) {u : List I} {w : Rat} (hw : 0 ≤ w) (φ : V → C)
    (h1 : ∀ c, (S.E fun s => yes (φ s = c)) ≤ w) (pt : κ → I) (L : List κ) (hu : ∀ k ∈ L, pt k ∈ u) (hn : L.Pairwise (pt · ≠ pt ·))
    (Ev : (I → V) → Prop) (h : ∀ σ τ, Ev σ → Ev τ → (∀ i, (∀ k ∈ L, i ≠ pt k) → σ i = τ i) → ∀ k ∈ L, φ (σ (pt k)) = φ (τ (pt k))) :
    ((prodF (fun _ => S) e₀ u).E fun σ => yes (Ev σ)) ≤ w ^ L.length := by
  refine Rat.le_trans (E_mono _ fun σ => yes_mono fun e k _ => ⟨σ, e, fun _ _ => rfl, rfl⟩) (all_le hS e₀ hw pt
    (fun k σ v => ∃ τ, Ev τ ∧ (∀ i, (∀ k ∈ L, i ≠ pt k) → τ i = σ i) ∧ φ v = φ (τ (pt k))) L hu hn (fun k m σ => ?_) fun k _ l m σ s => ?_)
  · by_cases c : ∃ τ, Ev τ ∧ ∀ i, (∀ k ∈ L, i ≠ pt k) → τ i = σ i
    · obtain ⟨τ, a, b⟩ := c
      exact Rat.le_trans (E_mono _ fun s => yes_mono fun ⟨t, x, y, z⟩ => z.trans (h t τ x a (fun i n => (y i n).trans (b i n).symm) k m)) (h1 _)
    · exact E_le_const _ hw fun _ _ => yes_le (fun ⟨t, x, y, _⟩ => absurd ⟨t, x, y⟩ c) hw
  · exact funext fun v => propext (exists_congr fun τ => and_congr_right fun _ => and_congr_left fun _ =>
      forall_congr' fun i => forall_congr' fun n => by rw [setAt_ne _ _ (n l m)])
theorem pow_anti {w : Rat} (h : 0 ≤ w) (h' : w ≤ 1) {m n : Nat} (k : m ≤ n) : w ^ n ≤ w ^ m := by
  induction k with
  | refl => exact Rat.le_refl
  | step _ ih =>
    rw [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h' (Rat.pow_nonneg h)) (by rwa [Rat.mul_one])

/-- Two values of 12 bits from three bytes. -/
def twelve : Bytes → List Nat
  | a :: b :: c :: s => (a % 256 + 256 * (b % 16)) :: (b / 16 % 16 + 16 * (c % 256)) :: twelve s
  | _ => []
theorem bits_two (a b m n : Nat) : bitsToInt (intToBits a m ++ intToBits b n) = a % 2 ^ m + 2 ^ m * (b % 2 ^ n) := by
  rw [← Sig.Encode.bitsToInt_intToBits, ← Sig.Encode.bitsToInt_intToBits]
  induction m generalizing a with
  | zero => simp [intToBits, bitsToInt]
  | succ m ih => simp only [intToBits, List.cons_append, bitsToInt, ih]; grind
theorem twelve_eq : ∀ (n : Nat) (s : Bytes), s.length = 3 * n → (List.range (2 * n)).map (simpleBitUnpack 12 s) = twelve s
  | 0, [], _ => rfl
  | n + 1, a :: b :: c :: s, h => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ_eq_map, List.range_succ_eq_map, twelve,
      ← twelve_eq n s (by simp at h; omega)]
    simp only [List.map_cons, List.map_map, List.cons.injEq]
    refine ⟨?_, ?_, List.map_congr_left fun j _ => ?_⟩
    · exact bits_two a b 8 4
    · exact (bits_two (b / 2 / 2 / 2 / 2) c 4 8).trans (by omega)
    · show bitsToInt (List.take 12 (List.drop ((j + 1 + 1) * 12) _)) = _
      rw [show (j + 1 + 1) * 12 = 24 + j * 12 by omega, ← List.drop_drop]; rfl
theorem split_law (m n : Nat) (G : Nat → Rat) : (unifNat (n * m)).E G = (unifNat m).E fun b => (unifNat n).E fun a => G (a + n * b) :=
  (E_congr _ fun x => by rw [Nat.mod_add_div]).trans (PF.unifNat_mul m n fun a b => G (a + n * b))
theorem twelve_law (n : Nat) (G : List Nat → Rat) : ((octets (3 * n)).E fun s => G (twelve s)) = (iid (unifNat 4096) (2 * n)).E G := by
  induction n generalizing G with
  | zero => simp only [octets, iid, E_pure, twelve]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega]
    simp only [octets, iid, E_bind, E_map, twelve] at ih ⊢
    rw [split_law 16 256, E_comm (unifNat 16)]
    refine E_congr_supp fun a ha => ?_
    rw [split_law 16 16, E_comm (unifNat 16)]
    refine E_congr_supp fun b hb => ?_
    rw [split_law 256 16, E_comm (unifNat 256)]
    refine E_congr_supp fun c hc => E_congr_supp fun d hd => ?_
    have := PF.unifNat_supp ha; have := PF.unifNat_supp hb; have := PF.unifNat_supp hc; have := PF.unifNat_supp hd
    rw [← ih, show a % 256 + 256 * ((b + 16 * c) % 16) = a + 256 * b by omega, show (b + 16 * c) / 16 % 16 + 16 * (d % 256) = c + 16 * d by omega]
theorem draw (a b : Nat) (A : Nat → Rat) (B : Rat) :
    ((unifNat (a + b)).E fun x => if x < a then A x else B) = ((a + b : Nat) : Rat)⁻¹ * (a * (unifNat a).E A + b * B) := by
  rw [unifNat, E_unif, List.length_range, List.range_add, lsum_append, lsum_map, lsum_congr (g := A) fun x m => if_pos (List.mem_range.1 m),
    lsum_congr (g := fun _ => B) fun x _ => if_neg (by omega), lsum_const, lsum_eq_length_mul_unif, List.length_range, List.length_range, unifNat]
theorem draw_le {A : Nat → Rat} {B x y : Rat} (h : (unifNat 3329).E A ≤ x) (h' : B ≤ y) :
    ((unifNat 4096).E fun x => if x < q then A x else B) ≤ 3329 / 4096 * x + 767 / 4096 * y := by
  have e := draw 3329 767 A B
  simp only [Nat.reduceAdd, Rat.natCast_ofNat] at e
  unfold q; grind
/-- The values below q among n values of 12 bits. -/
def kept (n : Nat) : Dist (List Nat) := (iid (unifNat 4096) n).map (·.filter (· < q))
theorem kept_zero (G : List Nat → Rat) : (kept 0).E G = G [] := by simp [kept, iid]
theorem kept_succ (n : Nat) (G : List Nat → Rat) :
    (kept (n + 1)).E G = (unifNat 4096).E fun x => if x < q then (kept n).E fun v => G (x :: v) else (kept n).E G := by
  simp only [kept, iid, E_bind, E_map]
  exact E_congr _ fun x => by split <;> simp only [List.filter_cons, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, *]
/-- The first m of them, if there are as many, against uniform values. -/
theorem kept_le (n m : Nat) (G : List Nat → Rat) (h : ∀ v, 0 ≤ G v) :
    ((kept n).E fun l => if m ≤ l.length then G (l.take m) else 0) ≤ (iid (unifNat 3329) m).E G := by
  induction n generalizing m G with
  | zero =>
    rw [kept_zero]
    cases m
    · simp [iid]
    · exact E_nonneg _ h
  | succ n ih =>
    cases m with
    | zero => exact E_le_const _ (E_nonneg _ h) fun _ _ => by simp [iid]
    | succ m =>
      rw [kept_succ]
      refine Rat.le_trans (draw_le (x := (iid (unifNat 3329) (m + 1)).E G) ?_ (ih _ G h)) (by grind)
      simp only [iid, E_bind, E_map, List.length_cons, Nat.add_le_add_iff_right, List.take_succ_cons]
      exact E_mono _ fun x => ih m (fun l => G (x :: l)) fun _ => h _
/-- The chance that there are at most m. -/
theorem short_le (n m : Nat) : ((kept n).E fun l => yes (l.length ≤ m)) ≤ (4349 / 14336) ^ n * 7 ^ m := by
  have p : ∀ n m : Nat, (0 : Rat) ≤ (4349 / 14336) ^ n * 7 ^ m := fun _ _ =>
    Rat.mul_nonneg (Rat.pow_nonneg (by decide +kernel)) (Rat.pow_nonneg (by decide +kernel))
  induction n generalizing m with
  | zero =>
    refine E_le_const _ (p ..) fun _ _ => yes_le (fun _ => ?_) (p ..)
    rw [Rat.pow_zero, Rat.one_mul]
    exact_mod_cast Nat.one_le_pow m 7 (by decide)
  | succ n ih =>
    rw [kept_succ]
    cases m with
    | zero =>
      refine Rat.le_trans (draw_le (E_le_const _ Rat.le_refl fun _ _ => E_le_const _ Rat.le_refl fun _ _ => yes_le nofun Rat.le_refl) (ih 0)) ?_
      have := p n 0
      rw [Rat.pow_succ]; grind
    | succ m =>
      simp only [List.length_cons, Nat.add_le_add_iff_right]
      refine Rat.le_trans (draw_le (E_le_const _ (p n m) fun _ _ => ih m) (ih (m + 1))) ?_
      rw [Rat.pow_succ, Rat.pow_succ]; grind
/-- SampleNTT on the stream s; a polynomial that starts with the 218 values v; a bound on the chance of fewer values. -/
def samp (s : Bytes) : Poly := poly ((((List.range 560).map (simpleBitUnpack 12 s)).filter (· < q)).getD · 0)
def Starts (A : Poly) (v : List Nat) : Prop := v.length = 218 ∧ ∀ n < 218, rd A n = v.getD n 0 % 3329
def lack : Rat := (4349 / 14336) ^ 560 * 7 ^ 217
theorem samp_le (H : Poly → Rat) (G : List Nat → Rat) {c : Rat} (hc : 0 ≤ c) (h1 : ∀ A, H A ≤ 1) (h0 : ∀ v, 0 ≤ G v)
    (h : ∀ A v, Starts A v → H A ≤ G v + c) : ((octets 840).E fun s => H (samp s)) ≤ (iid (unifNat 3329) 218).E G + (lack + c) := by
  have a := kept_le 560 218 G h0; have b := short_le 560 217
  rw [kept, E_map, ← twelve_law 280] at a b
  refine Rat.le_trans (E_mono_supp fun s m => ?_) (Rat.le_trans (le_of_eq' (E_add ..)) (Rat.le_trans (Rat.add_le_add_right.2 a)
    (Rat.add_le_add_left.2 (Rat.le_trans (le_of_eq' (E_add ..)) (Rat.le_trans (Rat.add_le_add_right.2 b)
      (Rat.add_le_add_left.2 (E_le_const _ hc fun _ _ => Rat.le_refl)))))))
  clear a b
  rw [samp, twelve_eq 280 s (Orc.octets_supp m).1]
  generalize (twelve s).filter (· < q) = l
  split
  · have := h (poly (l.getD · 0)) (l.take 218) ⟨List.length_take_of_le ‹_›, fun n k => by
      rw [rd_poly _ (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt k]⟩
    have := yes_nonneg (l.length ≤ 217)
    grind
  · have := h1 (poly (l.getD · 0))
    rw [yes, if_pos (by omega)]; grind
end Threshold.Moulin.Perm.Sp
