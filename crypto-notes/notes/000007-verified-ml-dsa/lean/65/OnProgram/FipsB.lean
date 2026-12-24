import OnProgram.FipsA
/-! The loop of Sign_internal. -/
namespace MlDsa.PPf
open Lean.Grind Sig Sig.NP Sig.Polys Sig.Encode MlDsa.Pm MlDsa.Orc MlDsa.Lang MlDsa.Pf Classical
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk pkOf skOf events)
open Sig.Codec (brv8 ζ ζ_pow_256 pkEncode pkT1)
open Problems (Mat tab polysQ polys)
open Rounding (power2Round highBits lowBits useHint makeHint modpm)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Fips.poly Fips.nttInv simpleBitUnpack simpleBitPack Sig.sumTo stream MlDsa.hash Fips.coeffs
  Sig.sibLoop Fips.expandA Fips.sampleInBall rowsA ballO Fips.halves
variable (O : Oracle)

theorem or_tab (n : Nat) (p : Nat → Prop) [DecidablePred p] : (tab n fun k => decide (p k)).or = true ↔ ∃ k, k < n ∧ p k := by
  simp [tab, List.or]
theorem ex_rows (k : Nat) (p : Nat → Prop) : (∃ n, n < 256 * k ∧ p n) ↔ ∃ i, i < k ∧ ∃ j, j < 256 ∧ p (256 * i + j) :=
  ⟨fun ⟨n, hn, h⟩ => ⟨n / 256, by omega, n % 256, by omega, by rwa [Nat.div_add_mod]⟩,
    fun ⟨i, hi, j, hj, h⟩ => ⟨256 * i + j, by omega, h⟩⟩
theorem cmod_mod (x : Int) : Sig.cmod (x % 8380417) 8380417 = modpm x 8380417 := by
  unfold Sig.cmod modpm; rw [Int.emod_emod]
theorem hint_congr {a a' r r' : Int} (ha : a % 8380417 = a' % 8380417) (hr : r % 8380417 = r' % 8380417) :
    makeHint 261888 (-a) (r + a) = makeHint 261888 (-a') (r' + a') := by
  simp only [Rounding.makeHint_eq]
  rw [Rounding.highBits_congr 261888 (r := r + a) (s := r' + a') (by omega),
    Rounding.highBits_congr 261888 (r := r + a + -a) (s := r' + a' + -a') (by omega)]
theorem unpacked_at (c : Nat) (b : Int) (x : Bytes) (o i : Nat) {j : Nat} (hj : j < 256) :
    unpacked c b x o (256 * i + j) = bitUnpack c b ((x.drop (o + 32 * c * i)).take (32 * c)) j := by
  rw [unpacked, Fips.bitUnpack_eq, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
theorem polysQ_unpacked (c : Nat) (b : Int) (x : Bytes) (o i : Nat) :
    ofInts (bitUnpack c b ((x.drop (o + 32 * c * i)).take (32 * c))) = polysQ (unpacked c b x o) i :=
  ofInts_congr fun j hj => by rw [unpacked_at _ _ _ _ _ hj]
/-- Row r of the mask. -/
def rowY (ρ : Bytes) (κ r : Nat) : Nat → Int := bitUnpack 20 524288 (stream O .shake256 (ρ ++ [(κ + r) % 256, (κ + r) / 256]) 640)
theorem gives_expandMask (ρ : Bytes) (κ : Nat) : Gives O (Fips.expandMask ρ κ) ((List.range 5).map fun r => Fips.poly (rowY O ρ κ r)) := by
  unfold Fips.expandMask
  rw [Fips.mask_eq]
  exact Orc.gives_mapM _ fun _ _ => gives_bind O (hash_gives O ..) (gives_pure O _)
theorem rowY_eq (ρ : Bytes) (κ : Nat) {r : Nat} (hr : r < 5) : ofInts (rowY O ρ κ r) = polysQ (maskO O ρ κ) r := by
  have := block_of_flatMap (List.range 5) (fun r => stream O .shake256 (ρ ++ [(κ + r) % 256, (κ + r) / 256]) 640) 640
    (fun _ => length_stream ..) [] r (by simpa using hr)
  rw [List.append_nil, List.getElem_range, List.flatMap_def] at this
  rw [maskO, ← polysQ_unpacked, tab, Nat.zero_add, show 32 * 20 * r = r * 640 by omega, show 32 * 20 = 640 from rfl, this, rowY]

/-- The result of an attempt as the standard has it. -/
def resOf (p : Pass) : Option (Option Bytes) := if p.full then some (if p.accepts then some p.sig else none) else none
/-- Lines 18 to 30 of Algorithm 7. -/
def restF (y w s₁ s₂ t₀ : List (Array Int)) (ct : Bytes) (c : Array Int) : Option Bytes :=
  let z (i j : Nat) := (y[i]!)[j]! + ((Fips.scale c s₁)[i]!)[j]!
  let r (i j : Nat) := (w[i]!)[j]! - ((Fips.scale c s₂)[i]!)[j]!
  let h (i j : Nat) := makeHint 261888 (-((Fips.scale c t₀)[i]!)[j]!) (r i j + ((Fips.scale c t₀)[i]!)[j]!)
  if (∃ i < 5, ∃ j < 256, 524288 - 196 ≤ Rounding.norm (z i j)) ∨ (∃ i < 6, ∃ j < 256, 261888 - 196 ≤ (lowBits 261888 (r i j)).natAbs) ∨
    (∃ i < 6, ∃ j < 256, 261888 ≤ Rounding.norm ((Fips.scale c t₀)[i]!)[j]!) ∨ 55 < weight h then none
  else some (sigEncode ct (fun i j => modpm (z i j) 8380417) h)
attribute [local irreducible] Fips.expandMask weight modpm in
theorem pass_eq (A : List (List Nat)) (s₁ s₂ t₀ : List (Array Int)) (μ ρ : Bytes) (κ : Nat) : Fips.pass A s₁ s₂ t₀ μ ρ κ =
    (Fips.expandMask ρ κ).bind fun y =>
      (hash .shake256 (μ ++ w1Encode fun i j => highBits 261888 ((Fips.times A y)[i]!)[j]!) 48).bind fun ct =>
      (Fips.sampleInBall ct).bind fun c => if c.2 < 256 then .ret none else
        .ret (some (restF y (Fips.times A y) s₁ s₂ t₀ ct (Fips.ntt (Fips.poly c.1)))) := by
  unfold Fips.pass restF
  simp only [Fips.centred_eq]
  refine congrArg _ (funext fun y => congrArg _ (funext fun ct => congrArg _ (funext fun c => ?_)))
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  exact (apply_ite (fun x => (Skel.Prog.ret (some x) : Orc (Option (Option Bytes)))) _ _ _).symm

section
variable {y w s₁ s₂ t₀ : List (Array Int)} {c : Array Int} {Y W S₁ S₂ T : Nat → Rq}
theorem restF_eq (ct : Bytes) (hy : ∀ i j, i < 5 → j < 256 → (y[i]!)[j]! = coef (Y i) j)
    (hw : ∀ i j, i < 6 → j < 256 → (w[i]!)[j]! = coef (W i) j)
    (h1 : ∀ i j, i < 5 → j < 256 → ((Fips.scale c s₁)[i]!)[j]! = coef (S₁ i) j)
    (h2 : ∀ i j, i < 6 → j < 256 → ((Fips.scale c s₂)[i]!)[j]! = coef (S₂ i) j)
    (h0 : ∀ i j, i < 6 → j < 256 → ((Fips.scale c t₀)[i]!)[j]! = coef (T i) j) :
    restF y w s₁ s₂ t₀ ct c =
      if (!(failZ 0 (cent fun l => Y l + S₁ l)).or && !(failR fun i => W i - S₂ i).or && decide (hintOk T fun i => W i - S₂ i)) = true
      then some (sigEncode ct (rows (cent fun l => Y l + S₁ l)) (hint T fun i => W i - S₂ i)) else none := by
  have ez : ∀ i j, i < 5 → j < 256 → modpm ((y[i]!)[j]! + ((Fips.scale c s₁)[i]!)[j]!) 8380417 =
      rows (cent fun l => Y l + S₁ l) i j := fun i j hi hj => by
    rw [rows, cent, flat_at _ _ hj, coef_add, hy i j hi hj, h1 i j hi hj]; exact (cmod_mod _).symm
  have er : ∀ i j, i < 6 → j < 256 → ((w[i]!)[j]! - ((Fips.scale c s₂)[i]!)[j]!) % 8380417 = coef (W i - S₂ i) j % 8380417 :=
    fun i j hi hj => by rw [coef_sub, hw i j hi hj, h2 i j hi hj]; exact (Int.emod_emod ..).symm
  have eh : ∀ i j, i < 6 → j < 256 → makeHint 261888 (-((Fips.scale c t₀)[i]!)[j]!)
      ((w[i]!)[j]! - ((Fips.scale c s₂)[i]!)[j]! + ((Fips.scale c t₀)[i]!)[j]!) = hint T (fun i => W i - S₂ i) i j :=
    fun i j hi hj => hint_congr (by rw [h0 i j hi hj]) (er i j hi hj)
  have a1 : (∃ i < 5, ∃ j < 256, 524288 - 196 ≤ Rounding.norm ((y[i]!)[j]! + ((Fips.scale c s₁)[i]!)[j]!)) ↔
      (failZ 0 (cent fun l => Y l + S₁ l)).or = true := by
    rw [failZ, or_tab, ex_rows 5]
    exact exists_congr fun i => and_congr_right fun hi => exists_congr fun j => and_congr_right fun hj => by
      rw [Rounding.norm_eq, ez i j hi hj]; rfl
  have a2 : (∃ i < 6, ∃ j < 256, 261888 - 196 ≤ (lowBits 261888 ((w[i]!)[j]! - ((Fips.scale c s₂)[i]!)[j]!)).natAbs) ↔
      (failR fun i => W i - S₂ i).or = true := by
    rw [failR, or_tab, ex_rows 6]
    exact exists_congr fun i => and_congr_right fun hi => exists_congr fun j => and_congr_right fun hj => by
      rw [Rounding.lowBits_congr 261888 (er i j hi hj), flat_at _ _ hj]
  have a3 : (∃ i < 6, ∃ j < 256, 261888 ≤ Rounding.norm ((Fips.scale c t₀)[i]!)[j]!) ↔ ∃ n, n < 256 * 6 ∧ 261888 ≤ (cent T n).natAbs := by
    rw [ex_rows 6]
    exact exists_congr fun i => and_congr_right fun hi => exists_congr fun j => and_congr_right fun hj => by
      rw [h0 i j hi hj, cent, flat_at _ _ hj, Rounding.norm_eq]; rfl
  have a4 := weightTo_congr 6 eh
  unfold restF
  dsimp only
  by_cases g : (!(failZ 0 (cent fun l => Y l + S₁ l)).or && !(failR fun i => W i - S₂ i).or &&
      decide (hintOk T fun i => W i - S₂ i)) = true
  · rw [if_pos g]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at g
    rw [if_neg, sigEncode_congr ct ez eh]
    rintro (h | h | h | h)
    · rw [a1.1 h] at g; exact absurd g.1.1 (by decide)
    · rw [a2.1 h] at g; exact absurd g.1.2 (by decide)
    · obtain ⟨n, hn, h⟩ := a3.1 h
      have := g.2.1 n hn; omega
    · have := g.2.2
      simp only [Sig.Encode.weight_to] at this h; omega
  · rw [if_neg g, if_pos]
    refine Classical.byContradiction fun n => g ?_
    simp only [_root_.not_or] at n
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨⟨Bool.eq_false_iff.2 (mt a1.2 n.1), Bool.eq_false_iff.2 (mt a2.2 n.2.1)⟩, fun k hk => ?_, ?_⟩
    · exact Nat.lt_of_not_le fun h => n.2.2.1 (a3.2 ⟨k, hk, h⟩)
    · have := n.2.2.2
      simp only [Sig.Encode.weight_to] at this ⊢; omega
end

theorem res_out (ct : Bytes) (a b c : Bool) (z h) : Gives O (Skel.Prog.ret none) (resOf ⟨ct, false, a, b, c, z, h⟩) := rfl
theorem res_full (ct : Bytes) (a b c : Bool) (z h) :
    Gives O (Skel.Prog.ret (some (if (a && b && c) = true then some (sigEncode ct (rows z) h) else none)))
      (resOf ⟨ct, true, a, b, c, z, h⟩) := by
  cases a <;> cases b <;> cases c <;> rfl
attribute [local irreducible] restF polysQ matVec toq cent failZ failR hint hintOk resOf sib in
theorem after_ct (f₁ f₂ f₀ : Nat → Nat → Int) (s t : Nat → Int) (h₁ : ∀ i, ofInts (f₁ i) = polysQ s i)
    (h₂ : ∀ i, ofInts (f₂ i) = polysQ s (5 + i)) (h₀ : ∀ i, ofInts (f₀ i) = polysQ t i) (ct : Bytes) {y w : List (Array Int)}
    {Y W : Nat → Rq} (hy : ∀ i j, i < 5 → j < 256 → (y[i]!)[j]! = coef (Y i) j) (hw : ∀ i j, i < 6 → j < 256 → (w[i]!)[j]! = coef (W i) j) :
    Gives O (if (ballO O ct).2 < 256 then Skel.Prog.ret none else .ret (some (restF y w
      ((List.range 5).map fun i => Fips.ntt (Fips.poly (f₁ i))) ((List.range 6).map fun i => Fips.ntt (Fips.poly (f₂ i)))
      ((List.range 6).map fun i => Fips.ntt (Fips.poly (f₀ i))) ct (Fips.ntt (Fips.poly (ballO O ct).1)))))
      (resOf ⟨ct, decide (256 ≤ (ballO O ct).2), !(failZ 0 (cent fun l => Y l + toq (sib O ct) * polysQ s l)).or,
        !(failR fun i => W i - toq (sib O ct) * polysQ s (5 + i)).or,
        decide (hintOk (fun i => toq (sib O ct) * polysQ t i) fun i => W i - toq (sib O ct) * polysQ s (5 + i)),
        cent fun l => Y l + toq (sib O ct) * polysQ s l,
        hint (fun i => toq (sib O ct) * polysQ t i) fun i => W i - toq (sib O ct) * polysQ s (5 + i)⟩) := by
  by_cases g : (ballO O ct).2 < 256
  · rw [if_pos g, decide_eq_false (show ¬ 256 ≤ (ballO O ct).2 by omega)]; exact res_out ..
  rw [if_neg g, decide_eq_true (show 256 ≤ (ballO O ct).2 by omega),
    restF_eq (S₁ := fun i => toq (sib O ct) * polysQ s i) (S₂ := fun i => toq (sib O ct) * polysQ s (5 + i))
      (T := fun i => toq (sib O ct) * polysQ t i) ct hy hw
      (fun i j hi hj => by rw [scale_coef _ _ hi hj, h₁, sib_eq]) (fun i j hi hj => by rw [scale_coef _ _ hi hj, h₂, sib_eq])
      (fun i j hi hj => by rw [scale_coef _ _ hi hj, h₀, sib_eq])]
  exact res_full ..
attribute [local irreducible] restF maskO rowY polysQ matVec toq cent failZ failR hint hintOk resOf sib
   high in
theorem gives_fpass (ρA : Bytes) (f₁ f₂ f₀ : Nat → Nat → Int) (s t : Nat → Int) (h₁ : ∀ i, ofInts (f₁ i) = polysQ s i)
    (h₂ : ∀ i, ofInts (f₂ i) = polysQ s (5 + i)) (h₀ : ∀ i, ofInts (f₀ i) = polysQ t i) (μ ρ : Bytes) (κ : Nat) :
    Gives O (Fips.pass (rowsA O ρA) ((List.range 5).map fun i => Fips.ntt (Fips.poly (f₁ i)))
      ((List.range 6).map fun i => Fips.ntt (Fips.poly (f₂ i))) ((List.range 6).map fun i => Fips.ntt (Fips.poly (f₀ i))) μ ρ κ)
      (resOf (passO O (matA O ρA) s t μ ρ κ)) := by
  have hw : ∀ i j, i < 6 → j < 256 → ((Fips.times (rowsA O ρA) ((List.range 5).map fun r => Fips.poly (rowY O ρ κ r)))[i]!)[j]! =
      coef (matVec (matA O ρA) (polysQ (maskO O ρ κ)) i) j := fun i j hi hj => by
    rw [times_coef _ _ hi hj, matA_eq, matVec_congr _ fun l hl => rowY_eq O ρ κ hl]
  have e : (w1Encode fun i j => highBits 261888 ((Fips.times (rowsA O ρA) ((List.range 5).map fun r => Fips.poly (rowY O ρ κ r)))[i]!)[j]!) =
      high (matVec (matA O ρA) (polysQ (maskO O ρ κ))) := by
    unfold high; exact w1Encode_congr fun i j hi hj => congrArg (highBits 261888) (hw i j hi hj)
  rw [pass_eq]
  refine Gives.bind (gives_expandMask O ρ κ) ?_
  rw [e]
  refine Gives.bind (hash_gives O ..) (Gives.bind (gives_ball O _) ?_)
  unfold passO
  exact after_ct O f₁ f₂ f₀ s t h₁ h₂ h₀ _
    (fun i j hi hj => by rw [range_get _ hi, poly_get _ hj, ← rowY_eq O ρ κ hi, coef_ofInts _ hj]) hw

theorem gives_passes {f : Nat → Orc (Option (Option Bytes))} {g : Nat → Pass} (h : ∀ κ, Gives O (f κ) (resOf (g κ))) (n κ : Nat) :
    ∃ r, Gives O (Fips.passes f n κ) r ∧ r.getD [] = (upToO Pass.stops g n κ).getLast?.elim [] (·.sig) ∧
      ∀ σ, r = some σ → ∃ k, (g k).accepts = true ∧ σ = (g k).sig := by
  induction n generalizing κ with
  | zero => exact ⟨none, rfl, rfl, fun _ e => nomatch e⟩
  | succ n ih =>
    have e := h κ
    unfold Fips.passes upToO
    unfold resOf at e
    cases hf : (g κ).full
    · have a : (g κ).accepts = false := by simp [Pass.accepts, hf]
      rw [hf, if_neg (by decide)] at e
      refine ⟨none, gives_bind O e rfl, ?_, fun _ e => nomatch e⟩
      rw [if_pos (by simp [Pass.stops, hf])]
      simp [Pass.sig, a]
    · rw [hf, if_pos rfl] at e
      cases a : (g κ).accepts
      · rw [a, if_neg (by decide)] at e
        obtain ⟨r, h1, h2, h3⟩ := ih (κ + 5)
        refine ⟨r, gives_bind O e h1, ?_, h3⟩
        rw [if_neg (by simp [Pass.stops, hf, a]), h2, List.getLast?_cons]
        cases (upToO Pass.stops g n (κ + 5)).getLast?
        · simp [Pass.sig, a]
        · rfl
      · rw [a, if_pos rfl] at e
        refine ⟨some (g κ).sig, gives_bind O e rfl, ?_, fun σ e => ⟨κ, a, (Option.some.inj e).symm⟩⟩
        rw [if_pos (by simp [Pass.stops, a])]
        rfl
theorem shows_reveals (p : Pass) (q : Bool) : ∀ e ∈ p.shows q, ∃ x, e = .reveal x := by
  intro e he
  cases q <;> simp only [Pass.shows, Pass.rest, Pass.bit] at he
  all_goals
    repeat' split at he
    all_goals
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, _root_.or_assoc] at he
      rcases he with h | h | h | h | h | h <;> first | exact ⟨_, rfl⟩ | exact ⟨_, h⟩
attribute [local irreducible] Fips.pass Fips.passes passO upToO unpacked bitUnpack in
theorem gives_signMuF (sk μ rnd : Bytes) : ∃ r, Gives O (Fips.signMu sk μ rnd) r ∧
    (Short (rowsA O (sk.take 32)) → r = none) ∧ (¬ Short (rowsA O (sk.take 32)) →
      r.getD [] = (passesO O sk μ rnd).getLast?.elim [] (·.sig) ∧ ∀ σ, r = some σ → ∃ ρ k,
        let p := passO O (matA O (sk.take 32)) (unpacked 4 4 sk 128) (unpacked 13 4096 sk 1536) μ ρ k
        p.accepts = true ∧ σ = p.sig) := by
  unfold Fips.signMu
  rw [Fips.secrets_eq]
  by_cases c : Short (rowsA O (sk.take 32))
  · exact ⟨none, gives_bind O (gives_expandA O _) ((if_pos c).symm ▸ rfl), fun _ => rfl, fun h => absurd c h⟩
  obtain ⟨r, h1, h2, h3⟩ := gives_passes O (gives_fpass O (sk.take 32) _ _ _ _ _ (polysQ_unpacked 4 4 sk 128)
    (fun i => (congrArg (fun o => ofInts (bitUnpack 4 4 ((sk.drop o).take (32 * 4))))
      (show 768 + 32 * 4 * i = 128 + 32 * 4 * (5 + i) by omega)).trans (polysQ_unpacked 4 4 sk 128 (5 + i)))
    (polysQ_unpacked 13 4096 sk 1536) μ (stream O .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64)) 1024 0
  refine ⟨r, gives_bind O (gives_expandA O _) ((if_neg c).symm ▸ gives_bind O (hash_gives O ..) h1), fun h => absurd h c,
    fun _ => ⟨h2, fun σ e => ?_⟩⟩
  obtain ⟨k, hk⟩ := h3 σ e
  exact ⟨_, k, hk⟩
end MlDsa.PPf
