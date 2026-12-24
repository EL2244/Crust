import Bridge.Sample
import Bridge.Hints
import Bridge.Ntt
/-! Algorithms 6 and 7. -/
namespace Bridge
open MlDsa PQ.Spec Sig
attribute [local irreducible] Fips.nttInv Dsa.ntt Dsa.nttInv Fips.poly Dsa.poly Sig.sumTo dot MlDsa.hash Dsa.H
  Fips.expandA Fips.expandS Fips.expandMask Fips.sampleInBall Dsa.expandA Dsa.expandS Dsa.expandMask Dsa.sampleInBall
  Encode.bitPack Dsa.bitPack Dsa.pkEncode matrix nat

theorem as_tab {α : Type} [Inhabited α] {s : List α} {m n : Nat} (h : s.length = m + n) :
    s.take m = (List.range m).map (s[·]!) ∧ s.drop m = (List.range n).map (s[m + ·]!) :=
  ⟨List.ext_getElem (by simp; omega) fun i h1 h2 => by simp at h1 h2; simp [show i < s.length by omega],
    List.ext_getElem (by simp; omega) fun i h1 h2 => by simp at h1 h2; simp [show m + i < s.length by omega]⟩

theorem packs (n c a b : Nat) (b' : Int) (hc : c = Dsa.bitlen (a + b)) (hb : b' = b) {f : Nat → Nat → Int} {w : Nat → Dsa.Poly}
    (h : ∀ i < n, ∀ j < 256, f i j = (w i).at j) :
    nat (((List.range n).map w).flatMap (Dsa.bitPack · a b)) = (List.range n).flatMap fun i => Encode.bitPack c b' (f i) := by
  rw [nat_flatMap, List.flatMap_map, List.flatMap_def, List.flatMap_def]
  exact congrArg _ (tab_congr fun i hi => (bitPack_eq hc hb (h i hi)).symm)

theorem keyGen (ξ keys) (g : Gives keccakOracle (Fips.keyGen (nat ξ)) (some keys)) :
    (Dsa.keyGenInternal P ξ).map (Prod.map nat nat) = some keys := by
  simp only [Fips.keyGen_eq, Fips.bitPack_eq, Fips.bitUnpack_eq, Fips.centred_eq, gives_bind, hash256, exists_eq_left, take_nat, drop_nat, byt_append, byt_nat] at g
  obtain ⟨A, gA, s, gs, g⟩ := g
  split at g
  · cases g
  rename_i full
  obtain ⟨len, hs⟩ := expandS_eq gs fun h => full (.inr h)
  have hA := expandA_eq gA fun h => full (.inl h)
  obtain ⟨s1, s2⟩ := as_tab len
  have hw := times_eq A (a := fun i => Fips.poly (s[i]![·]!)) (u := fun i => Dsa.poly (s[i]![·]!))
    fun i _ => near_poly fun j hj => by rw [at_poly _ hj]
  have es (f : List Int → Bytes) : s.flatMap f = (List.range P.l).flatMap (f s[·]!) ++ (List.range P.k).flatMap (f s[P.l + ·]!) := by
    rw [← List.flatMap_map (s[·]!), ← List.flatMap_map (s[P.l + ·]!), ← s1, ← s2, ← List.flatMap_append, List.take_append_drop]
  erw [s1, List.map_map, hw, es] at g
  simp only [Dsa.keyGenInternal, List.append_assoc]
  erw [hA, hs]
  simp only [Option.bind_eq_bind, Option.bind_some, List.map_map, Function.comp_def, matrix_eq, each2_range, each_range, Option.pure_def,
    Option.map_some, Prod.map, Dsa.skEncode, nat_append, List.append_assoc]
  generalize (fun i : Nat => Dsa.ntt (Dsa.poly fun j => s[i]![j]!)) = u at g ⊢
  have ht (i) (hi : i < P.k) (j) (hj : j < 256) : ((List.range P.k).map fun r => (Dsa.nttInv (dot A u r)).toArray)[i]![j]! + s[P.l + i]![j]! =
      (Dsa.Poly.map2 (· + ·) (Dsa.nttInv (dot A u i)) (Dsa.poly (s[P.l + i]![·]!))).at j := by
    rw [get_tab _ hi, get_arr, at_map2 _ _ _ hj, at_poly _ hj]
  erw [pkEncode_eq (by simp [Dsa.H, shake256Take, take]) fun i hi j hj => by erw [ht i hi j hj, ← power2Round_eq, ← at_map (Dsa.power2Round · |>.1) _ hj]] at g
  simp only [gives_bind, hash256, exists_eq_left, byt_nat, gives_pure, Option.some.injEq] at g
  rw [g, packs (f := (s[·]![·]!)) _ _ _ _ _ rfl rfl fun _ _ _ hj => by rw [at_poly _ hj],
    packs (f := (s[P.l + ·]![·]!)) _ _ _ _ _ rfl rfl fun _ _ _ hj => by rw [at_poly _ hj],
    packs _ _ _ _ _ rfl rfl fun i hi j hj => by erw [at_map _ _ hj, power2Round_eq, ← ht i hi j hj]]
  simp only [List.append_assoc]
  rfl

theorem times_range (c : Dsa.Poly) (v : Nat → Dsa.Poly) (n : Nat) :
    (Dsa.scalarVectorNTT (Dsa.ntt c) (((List.range n).map v).map Dsa.ntt)).map Dsa.nttInv = (List.range n).map fun i => product c (v i) := by
  simp only [Dsa.scalarVectorNTT, List.map_map]; rfl

theorem some_congr {n : Nat} {p q : Nat → Nat → Prop} (h : ∀ i < n, ∀ j < 256, p i j ↔ q i j) :
    (∃ i < n, ∃ j < 256, p i j) ↔ ∃ i < n, ∃ j < 256, q i j :=
  exists_congr fun i => and_congr_right fun hi => exists_congr fun j => and_congr_right (h i hi j)

/-- Lines 20 to 33 of Algorithm 7 -/
theorem checks (ct : List Byte) (lc : ct.length = P.lam / 4) (u w a b e : Nat → Dsa.Poly) {z r : Nat → Nat → Int} {h : Nat → Nat → Bool} {σ}
    (hz : z = fun i j => ((List.range P.l).map fun i => Fips.poly (u i).at)[i]![j]! + ((List.range P.l).map fun i => (a i).toArray)[i]![j]!)
    (hr : r = fun i j => ((List.range P.k).map fun i => (w i).toArray)[i]![j]! - ((List.range P.k).map fun i => (b i).toArray)[i]![j]!)
    (hh : h = fun i j => Rounding.makeHint P.γ2 (-((List.range P.k).map fun i => (e i).toArray)[i]![j]!)
      (r i j + ((List.range P.k).map fun i => (e i).toArray)[i]![j]!))
    {C : Prop} [Decidable C] (hC : C ↔ (∃ i < P.l, ∃ j < 256, P.γ1 - P.β ≤ Rounding.norm (z i j)) ∨
        (∃ i < P.k, ∃ j < 256, P.γ2 - P.β ≤ (Rounding.lowBits P.γ2 (r i j)).natAbs) ∨
        (∃ i < P.k, ∃ j < 256, P.γ2 ≤ Rounding.norm ((List.range P.k).map fun i => (e i).toArray)[i]![j]!) ∨ P.ω < Encode.weight h)
    (g : Gives keccakOracle (if C then pure (some none) else pure (some (some (Encode.sigEncode (nat ct) (fun i j => Rounding.modpm (z i j) 8380417) h))) : Orc _) (some σ)) :
    let Z := (List.range P.l).map fun i => Dsa.Poly.map2 (· + ·) (u i) (a i)
    let R i := Dsa.Poly.map2 (· - ·) (w i) (b i)
    let H := (List.range P.k).map fun i => Dsa.Poly.map2 (Dsa.makeHint P.γ2) ((e i).map (- ·)) (.map2 (· + ·) (R i) (e i))
    Option.map (·.map nat) (if Dsa.normGe Z (P.γ1 - P.β) || Dsa.normGe ((List.range P.k).map fun i => (R i).map (Dsa.lowBits P.γ2)) (P.γ2 - P.β)
      then pure none else if Dsa.normGe ((List.range P.k).map e) P.γ2 || Dsa.ones H > P.ω then pure none
      else pure (some (Dsa.sigEncode P ct (Dsa.each (Dsa.modPM · Dsa.q) Z) H))) = some σ := by
  intro Z R H
  have ez (i) (hi : i < P.l) (j) (hj : j < 256) : Rounding.modpm (z i j) 8380417 = Rounding.modpm ((Dsa.Poly.map2 (· + ·) (u i) (a i)).at j) 8380417 := by
    have := near_poly (w := u i) (fun _ _ => rfl) j
    have : z i j % 8380417 = (Dsa.Poly.map2 (· + ·) (u i) (a i)).at j % 8380417 := by
      simp only [hz, get_tab _ hi, get_arr, at_map2 _ _ _ hj]; omega
    simp only [Rounding.modpm, this]
  have er (i) (hi : i < P.k) (j) (hj : j < 256) : r i j = (R i).at j := by simp only [hr, get_tab _ hi, get_arr, at_map2 _ _ _ hj, R]
  have eh : H = hints h := tab_congr fun i hi => poly_ext fun j hj => by
    simp only [hh, get_tab _ hi, get_arr, at_map2 _ _ _ hj, at_map _ _ hj, at_poly _ hj, makeHint_eq, er i hi j hj]
  rw [some_congr fun i hi j hj => by rw [Rounding.norm_eq, ez i hi j hj, ← Rounding.norm_eq], ← normGe_range,
    some_congr fun i hi j hj => by rw [er i hi j hj, ← norm_low, ← lowBits_eq, ← at_map (Dsa.lowBits P.γ2) _ hj], ← normGe_range,
    some_congr fun i hi j hj => by rw [get_tab _ hi, get_arr], ← normGe_range] at hC
  simp only [eh, ← weight_eq, Bool.or_eq_true, decide_eq_true_eq, Z, each_range]
  split at g
  · cases g; split; rfl; rw [if_pos (by simp_all)]; rfl
  · cases g
    rw [if_neg (by simp_all), if_neg (by simp_all), sigEncode_eq lc (fun i hi j hj => by rw [ez i hi j hj, ← q_eq, ← modPM_eq, ← at_map (Dsa.modPM · Dsa.q) _ hj]) (by simp_all)]
    rfl

attribute [local irreducible] product Encode.weight Rounding.modpm Dsa.w1Encode

set_option maxRecDepth 20000 in
theorem pass {A μ ρ κ r ρ₀ K tr} {s1 s2 t0 : Nat → Dsa.Poly}
    (g : Gives keccakOracle (Fips.pass A ((List.range P.l).map fun i => (Dsa.ntt (s1 i)).toArray)
      ((List.range P.k).map fun i => (Dsa.ntt (s2 i)).toArray) ((List.range P.k).map fun i => (Dsa.ntt (t0 i)).toArray) (nat μ) (nat ρ) κ) (some r)) :
    (Dsa.attempt P ⟨ρ₀, K, tr, (List.range P.l).map s1, (List.range P.k).map s2, (List.range P.k).map t0⟩ (matrix A) μ ρ κ).map
      (·.map nat) = some r := by
  simp only [Fips.pass, Fips.bitPack_eq, Fips.bitUnpack_eq, Fips.centred_eq, gives_bind, hash256, exists_eq_left] at g
  obtain ⟨y, gy, c, gc, g⟩ := g
  obtain ⟨u, hu, rfl⟩ := expandMask_eq gy
  split at g
  · cases g
  rename_i full
  rw [times_eq A fun i _ => near_poly (w := u i) fun _ _ => rfl] at gc g
  rw [ntt_eq (near_poly (w := Dsa.poly c.1) fun j hj => by rw [at_poly _ hj]), scale_eq, scale_eq, scale_eq] at g
  simp only [Dsa.attempt, hu, times_range]
  simp only [List.map_map, Function.comp_def, matrix_eq, each_range (Dsa.highBits _), each_range (Dsa.lowBits _), each_range (- ·), each2_range]
  erw [w1Encode_eq (fun i hi j hj => by erw [get_tab _ hi, get_arr, ← highBits_eq, ← at_map (Dsa.highBits P.γ2) _ hj]) (by exact fun _ _ => high_lt _)] at gc g
  simp only [byt_append, byt_nat] at gc g
  erw [sampleInBall_eq gc full]
  exact checks _ (by simp [Dsa.H, shake256Take, take]) _ _ _ _ _ rfl rfl rfl Iff.rfl g

theorem passes {f : Nat → Orc (Option (Option Bytes))} {s A μ ρ σ}
    (h : ∀ κ r, Gives keccakOracle (f κ) (some r) → (Dsa.attempt P s A μ ρ κ).map (·.map nat) = some r) :
    ∀ n κ, Gives keccakOracle (Fips.passes f n κ) (some σ) → (Dsa.signLoop P s A μ ρ κ).map nat = some σ
  | 0, _, g => nomatch g
  | n + 1, κ, g => by
    obtain ⟨r, gr, g⟩ := gives_bind.1 g
    rw [Dsa.signLoop]
    match r, gr, g with
    | none, _, g => cases g
    | some r, gr, g =>
      obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 (h κ r gr)
      rw [e]
      cases t with
      | none => exact passes h n _ g
      | some t => exact g.symm

theorem signMu (sk μ rnd σ) (g : Gives keccakOracle (Fips.signMu (nat sk) (nat μ) (nat rnd)) (some σ)) :
    (Dsa.signMu P sk μ rnd).map nat = some σ := by
  have part (c a b o n : Nat) (b' : Int) (hc : c = Dsa.bitlen (a + b)) (hb : b' = b) :
      ((List.range n).map fun i => Fips.ntt (Fips.poly (Encode.bitUnpack c b' (nat ((sk.drop (o + 32 * c * i)).take (32 * c)))))) =
      (List.range n).map fun i => (Dsa.ntt (Dsa.bitUnpack (part sk (o + 32 * c * i) (32 * c)) a b)).toArray :=
    tab_congr fun i _ => ntt_eq (near_poly fun j hj => by rw [bitUnpack_eq hc hb _ hj]; rfl)
  simp only [Fips.signMu, Fips.secrets_eq, Fips.bitPack_eq, Fips.bitUnpack_eq, Fips.centred_eq, gives_bind, take_nat, drop_nat] at g
  obtain ⟨A, gA, g⟩ := g
  split at g
  · cases g
  rename_i full
  simp only [gives_bind, hash256, exists_eq_left, byt_append, byt_nat] at g
  rw [part 13 4095 4096 _ _ 4096 rfl rfl, part _ P.η P.η _ _ _ (by rfl) (by rfl), part _ P.η P.η _ _ _ (by rfl) (by rfl)] at g
  simp only [Dsa.signMu, skDecode_eq P sk rfl]
  erw [expandA_eq gA full]
  exact passes (fun κ r => pass) _ _ g

theorem sign (sk M rnd σ) (g : Gives keccakOracle (Fips.sign (nat sk) (nat M) (nat rnd)) (some σ)) :
    (Dsa.signInternal P sk M rnd).map nat = some σ := by
  unfold Fips.sign at g
  try (split at g; · cases g)
  simp only [gives_bind, hash256, exists_eq_left, take_nat, drop_nat, byt_append, byt_nat] at g
  exact signMu _ _ _ _ g

theorem refinesTwin : Twin.Refines P := ⟨keyGen, sign, signMu⟩

end Bridge
