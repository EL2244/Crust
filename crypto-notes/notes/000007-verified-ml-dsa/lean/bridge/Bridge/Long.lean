import Bridge.Sample
/-! A bounded stream runs out exactly where the unbounded loop reads past it. -/
namespace Bridge
open MlDsa PQ.Spec

theorem bytesAt_cut (x : Dsa.Xof) (n : Nat) : bytesAt (Twin.cut x n).byte 0 n = take x.byte n := by
  rw [bytesAt_zero]; exact List.map_congr_left fun i hi => if_pos (List.mem_range.1 hi)
theorem nat_cut (x : Dsa.Xof) (n i : Nat) : (Twin.cut x n).nat i = if i < n then x.nat i else 255 := by
  unfold Dsa.Xof.nat Twin.cut; dsimp only; split <;> rfl

theorem ntt_none (x : Dsa.Xof) (m : Nat) :
    Dsa.rejNTTLoop (Twin.cut x (3 * m)) 0 [] = none ↔ (triples (take x.byte (3 * m))).length < 256 := by
  refine ⟨fun h => Nat.lt_of_not_le fun c => ?_, fun h => Option.eq_none_iff_forall_ne_some.2 fun r e => ?_⟩
  · rw [rejNTTLoop_eq _ m 0 [] (by decide) (by rw [bytesAt_cut, length_fill]; simp; omega)] at h; cases h
  · have := Dsa.rejNTTLoop.partial_correctness (Twin.cut x (3 * m))
      (fun pos a _ => ∀ t, pos = 3 * t → 256 ≤ a.length + (triples (bytesAt x.byte pos (3 * (m - t)))).length) ?_ 0 [] r e 0 rfl
    · rw [bytesAt_zero] at this; simp at this; omega
    intro f ih pos a r e t ht
    split at e
    · have := ih _ _ _ e (t + 1) (by omega)
      rw [List.length_append, nat_cut, nat_cut, nat_cut] at this
      by_cases c : t < m
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)] at this
        rw [show 3 * (m - t) = 3 + 3 * (m - (t + 1)) by omega, bytesAt_add]
        exact Nat.le_trans this (Nat.le_of_eq ((Nat.add_assoc ..).trans (congrArg _ List.length_append.symm)))
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show m - (t + 1) = 0 by omega] at this
        rw [show m - t = 0 by omega]; exact this
    · omega

theorem bounded_none (η : Nat) (x : Dsa.Xof) (n : Nat) :
    Dsa.rejBoundedLoop η (Twin.cut x n) 0 [] = none ↔ (halves η (take x.byte n)).length < 256 := by
  refine ⟨fun h => Nat.lt_of_not_le fun c => ?_, fun h => Option.eq_none_iff_forall_ne_some.2 fun r e => ?_⟩
  · rw [rejBoundedLoop_eq _ _ n 0 [] (by decide) (by rw [bytesAt_cut, length_fill]; simp; omega)] at h; cases h
  · have := Dsa.rejBoundedLoop.partial_correctness η (Twin.cut x n)
      (fun pos a _ => 256 ≤ a.length + (halves η (bytesAt x.byte pos (n - pos))).length) ?_ 0 [] r e
    · rw [bytesAt_zero] at this; simp at this; omega
    intro f ih pos a r e
    split at e
    · have := ih _ _ _ e
      rw [nat_cut] at this
      by_cases c : pos < n
      · rw [if_pos c] at this
        rw [show n - pos = 1 + (n - (pos + 1)) by omega, bytesAt_add, halves_append, List.length_append,
          show halves η (bytesAt x.byte pos 1) = (Dsa.coeffFromHalfByte η (x.nat pos % 16)).toList ++
            (Dsa.coeffFromHalfByte η (x.nat pos / 16)).toList by simp [halves, bytesAt, Dsa.Xof.nat]]
        split at this <;> simp only [List.length_append] at * <;> omega
      · have z : Dsa.coeffFromHalfByte η 15 = none := by simp [Dsa.coeffFromHalfByte]
        rw [if_neg c, show n - (pos + 1) = 0 by omega] at this
        rw [show n - pos = 0 by omega]
        simpa [z, bytesAt] using this
    · omega

/-- The place after the byte that step i of Algorithm 29 takes. -/
abbrev after (x : Dsa.Xof) (pos i : Nat) : Option Nat := (· + 1) <$> Dsa.nextAtMost x i pos
theorem next_le (x : Dsa.Xof) (i pos p : Nat) : Dsa.nextAtMost x i pos = some p → pos ≤ p :=
  Dsa.nextAtMost.partial_correctness x i (fun pos p => pos ≤ p) (fun f ih pos p e => by
    split at e
    · exact Nat.le_of_succ_le (ih _ _ e)
    · cases e; exact Nat.le_refl _) pos p
theorem after_le (x : Dsa.Xof) : ∀ (l : List Nat) (pos p : Nat), l.foldlM (after x) pos = some p → pos + l.length ≤ p
  | [], _, _, e => by cases e; exact Nat.le_refl _
  | i :: l, pos, p, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨q, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨q', e3, rfl⟩ := Option.map_eq_some_iff.1 e1
    have := next_le x i pos q' e3
    have := after_le x l _ p e2
    rw [List.length_cons]; omega
theorem sib_short (x : Dsa.Xof) (sign : Nat → Bool) : ∀ (n pos k i : Nat) (c : Nat → Int), i + k = 256 →
    ((Sig.sibLoop sign (nat (bytesAt x.byte pos n)) i c).2 < 256 ↔ ∀ p ∈ (List.range' i k).foldlM (after x) pos, pos + n < p) := by
  intro n
  induction n with
  | zero =>
    intro pos k i c hk
    refine ⟨fun h p e => ?_, fun h => ?_⟩
    · have := after_le x _ _ _ e
      change i < 256 at h
      rw [List.length_range'] at this; omega
    · cases k with
      | zero => exact absurd (h pos rfl) (Nat.lt_irrefl _)
      | succ k => show i < 256; omega
  | succ n ih =>
    intro pos k i c hk
    rw [show nat (bytesAt x.byte pos (n + 1)) = x.nat pos :: nat (bytesAt x.byte (pos + 1) n) from rfl, Sig.sibLoop]
    cases k with
    | zero => rw [if_pos (by omega)]; exact ⟨fun h => by dsimp only at h; omega, fun h => by have := h pos rfl; omega⟩
    | succ k =>
      rw [if_neg (by omega), show pos + (n + 1) = pos + 1 + n by omega]
      by_cases hb : i < x.nat pos
      · rw [if_pos hb, ih _ _ _ _ hk, List.range'_succ, List.foldlM_cons, List.foldlM_cons, after, after, Dsa.nextAtMost.eq_def x i pos,
          if_pos hb]
      · rw [if_neg hb, ih _ k _ _ (by omega), List.range'_succ, List.foldlM_cons, after, Dsa.nextAtMost, if_neg hb]; rfl

theorem short_map {α : Type} (v : Nat → List α) (n : Nat) : (∃ a ∈ (List.range n).map v, a.length < 256) ↔ ∃ i < n, (v i).length < 256 :=
  ⟨fun ⟨_, m, h⟩ => have ⟨i, hi, e⟩ := List.mem_map.1 m; ⟨i, List.mem_range.1 hi, e ▸ h⟩,
    fun ⟨_, hi, h⟩ => ⟨_, List.mem_map_of_mem (List.mem_range.2 hi), h⟩⟩

attribute [local irreducible] MlDsa.hash take List.mapM

theorem long_A {ρ : List Byte} {A} (g : Gives keccakOracle (Fips.expandA (nat ρ)) A) : (∃ a ∈ A, a.length < 256) ↔ Twin.LongA P ρ := by
  let v (n : Nat) := (Fips.coeffs (nat (take (shake128 (byt (nat ρ ++ [n % P.l, n / P.l]))) 1008))).take 256
  have e : A = (List.range (P.k * P.l)).map v := (gives_mapM (fun n y => by
    simp only [Fips.rejNTTPoly_eq, gives_bind, hash128, gives_pure, exists_eq_left]; rfl) _ _).1 (Fips.expandA_eq _ ▸ g)
  have one (n : Nat) : (v n).length < 256 ↔ Dsa.rejNTTLoop (Twin.cut (.G (ρ ++ Dsa.integerToBytes (n % P.l) 1 ++
      Dsa.integerToBytes (n / P.l) 1)) (3 * 336)) 0 [] = none := by
    rw [ntt_none, ← coeffs_eq, List.length_map]
    simp only [v, byt_append, byt_nat, List.length_take]
    simp only [byt, Dsa.integerToBytes, byte_mod, List.append_assoc]
    exact ⟨fun h => by change min 256 ?a < 256 at h; change ?a < 256; omega, fun h => Nat.lt_of_le_of_lt (Nat.min_le_right ..) h⟩
  have l : 0 < P.l := by decide
  rw [e, short_map]; simp only [one]
  refine ⟨fun ⟨n, hn, h⟩ => ⟨_, Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hn), _, Nat.mod_lt _ l, h⟩, fun ⟨r, hr, s, hs, h⟩ => ⟨P.l * r + s, ?_, ?_⟩⟩
  · have := Nat.mul_le_mul_left P.l (Nat.succ_le_of_lt hr); rw [Nat.mul_succ, Nat.mul_comm _ P.k] at this; omega
  · rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div l, Nat.div_eq_of_lt hs]

theorem long_S {ρ : List Byte} {s} (g : Gives keccakOracle (Fips.expandS (nat ρ)) s) : (∃ a ∈ s, a.length < 256) ↔ Twin.LongS P ρ := by
  let v (n : Nat) := (Fips.halves (nat (Dsa.H (byt (nat ρ ++ [n, 0])) 512))).take 256
  have e : s = (List.range (P.l + P.k)).map v := (gives_mapM (fun n y => by
    simp only [gives_bind, hash256, gives_pure, exists_eq_left]; rfl) _ _).1 (Fips.expandS_eq _ ▸ g)
  rw [e, short_map]
  refine exists_congr fun n => and_congr_right fun hn => ?_
  have : P.l + P.k ≤ 256 := by decide
  rw [bounded_none, ← byt_two, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), ← half_eq]
  simp only [v, List.length_take]
  exact ⟨fun h => by change min 256 ?a < 256 at h; change ?a < 256; omega, fun h => Nat.lt_of_le_of_lt (Nat.min_le_right ..) h⟩

theorem ball_short (x : Dsa.Xof) (n : Nat) {c} {sign} (e : c = Sig.sibLoop sign ((nat (take x.byte (8 + n))).drop 8) (256 - P.τ) fun _ => 0) :
    c.2 < 256 ↔ ∀ p ∈ (List.range' (256 - P.τ) P.τ).foldlM (after x) 8, 8 + n < p := by
  rw [← bytesAt_zero, bytesAt_add, drop_nat, List.drop_left' (by simp [bytesAt])] at e
  exact e ▸ sib_short x _ n 8 _ _ _ (by decide)
theorem long_C {ct : List Byte} {c} (g : Gives keccakOracle (Fips.sampleInBall (nat ct)) c) : c.2 < 256 ↔ Twin.LongC P ct := by
  simp only [Fips.sampleInBall_eq, gives_bind, hash256, gives_pure, exists_eq_left, byt_nat] at g
  first | exact ball_short (.H ct) 248 g | exact ball_short (.H ct) 376 g

end Bridge
