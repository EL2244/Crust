import Complete.Hashes
import Orc.RunOut
/-! The loop of signing on a fresh point: each attempt has a fresh mask and a fresh challenge. -/
namespace MlDsa.Complete.Calls
open Skel Skel.Prog Skel.Dist Classical Signer Signer.Spec
open Orc hiding pass
open Problems (Y Mat polysQ)
open Problems.PF (E_one)
open Sig.Polys (matVec toq)
open Signer.Sd (cut)

/-- The input of ExpandMask for the counter j. -/
def place (ρ : Bytes) (j : Nat) : Bytes := ρ ++ [j % 256, j / 256]
theorem place_inj {ρ : Bytes} {i j : Nat} (h : place ρ i = place ρ j) : i = j := by
  have := List.append_cancel_left h
  simp only [List.cons.injEq] at this; omega
theorem length_high (w) : (high w).length = 1024 := Sig.Encode.length_w1Encode _
theorem octets_mul (m n : Nat) (G : Bytes → Rat) : (octets (m * n)).E G = (iid (octets m) n).E fun l => G l.flatten := iid_mul ..
theorem mask_mass : maskLaw.mass = 1 :=
  Problems.PF.draws_mass ((Problems.PF.mass_map ..).trans (Problems.PF.unifNat_mass (by decide))) _ _
theorem polysQ_cut (y : Nat → Int) {l : Nat} (h : l < 7) : polysQ (cut y) l = polysQ y l :=
  Sig.Polys.ofInts_congr fun j hj => by rw [cut, if_pos (by omega)]
theorem matVec_cut (A : Mat) (y : Nat → Int) : matVec A (polysQ (cut y)) = matVec A (polysQ y) :=
  funext fun _ => Sig.sumTo_congr fun l hl => by rw [polysQ_cut y hl]
theorem ok_cut (A s t₀ c y) : ok A s t₀ c (cut y) = ok A s t₀ c y := by
  have e : failZ 0 (cent fun l => polysQ (cut y) l + toq c * polysQ s l) = failZ 0 (cent fun l => polysQ y l + toq c * polysQ s l) :=
    tab_congr fun n hn => by rw [cent, cent, flat, flat, polysQ_cut y (by omega)]
  unfold ok
  rw [matVec_cut, e]

variable {A : Mat} {s t₀ : Nat → Int} {μ ρ : Bytes}
/-- The attempt with mask y, on c~ and the stream b. -/
noncomputable def outcome (A : Mat) (s t₀ y : Nat → Int) (ct b : Bytes) : Pass :=
  let c := toq (chal b)
  let z := cent fun l => polysQ y l + c * polysQ s l
  let r := fun i => matVec A (polysQ y) i - c * polysQ s (7 + i)
  let ct₀ := fun i => c * polysQ t₀ i
  ⟨ct, decide (256 ≤ (ball b).2), !(failZ 0 z).or, !(failR r).or, decide (hintOk ct₀ r), z, hint ct₀ r⟩
theorem pass_eq (κ : Nat) (k : Pass → Orc Bool) : (pass A s t₀ μ ρ κ).bind k =
    ((((List.range 7).map fun r => place ρ (κ + r)).mapM fun x => hash .shake256 x 640).bind fun v =>
      (hash .shake256 (μ ++ high (matVec A (polysQ (unpacked 20 524288 v.flatten 0)))) 64).bind fun ct =>
      (hash .shake256 ct 384).bind fun b => k (outcome A s t₀ (unpacked 20 524288 v.flatten 0) ct b)) := by
  rw [List.mapM_map]
  simp only [pass, mask, Fips.sampleInBall, bind_eq, pure_eq, bind_bind, ret_bind]
  rfl
theorem accepts_eq (y ct b) : (outcome A s t₀ y ct b).accepts = (decide (256 ≤ (ball b).2) && ok A s t₀ (chal b) y) := by
  simp only [outcome, Pass.accepts, ok, Bool.and_assoc]
theorem full_eq (y ct b) : (outcome A s t₀ y ct b).full = decide (256 ≤ (ball b).2) := rfl

/-- The inputs of ExpandMask from the counter κ on are not in the table. -/
def Unused (ρ : Bytes) (κ : Nat) (τ : Tab) : Prop := ∀ j, κ ≤ j → place ρ j ∉ inputs τ

theorem add2 {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
theorem ind_mem_add {x : Bytes} {l : List Bytes} {a b : Rat} (h1 : a ≤ 1) (h0 : 0 ≤ b) (h : x ∉ l → a ≤ b) :
    a ≤ ind (decide (x ∈ l)) + b := by
  by_cases c : x ∈ l
  · rw [decide_eq_true c, ind_true]; grind
  · rw [decide_eq_false c, ind_false, Rat.zero_add]; exact h c

attribute [local irreducible] outcome ok ball chal high matVec polysQ unpacked octets maskLaw odds cut MlDsa.hash
theorem attempt_le {δ B : Rat} (hA : Spread δ A) (hμ : μ.length = 64) (hρ : ρ.length = 64) (hB : 0 ≤ B) (κ : Nat) (τ : Tab)
    (hτ : Unused ρ κ τ) (k : Pass → Orc Bool)
    (hk : ∀ p τ', τ'.length ≤ τ.length + 80 → Unused ρ (κ + 7) τ' → odds (k p) τ' ≤ ind (!p.full) + B * (1 - ind p.accepts)) :
    odds ((pass A s t₀ μ ρ κ).bind k) τ ≤
      τ.length * ((1 + δ) / 2 ^ 6143) + (τ.length * (1 / 256) ^ 64 + (1 / 2 ^ 528 + B * (1 - chance A s t₀))) := by
  let G₃ (y : Nat → Int) : Rat := (octets 384).E fun b =>
    ind (decide ((ball b).2 < 256)) + B * (1 - ind (decide (256 ≤ (ball b).2) && ok A s t₀ (chal b) y))
  let G₂ (y : Nat → Int) : Rat := (octets 64).E fun ct => ind (decide (ct ∈ inputs τ)) + G₃ y
  let G₁ (y : Nat → Int) : Rat := ind (decide (μ ++ high (matVec A (polysQ y)) ∈ inputs τ)) + G₂ y
  have n₃ : ∀ y, 0 ≤ G₃ y := fun y => E_nonneg _ fun b => Rat.add_nonneg (ind_nonneg _) (Rat.mul_nonneg hB (by
    have := ind_le_one (decide (256 ≤ (ball b).2) && ok A s t₀ (chal b) y); grind))
  have n₂ : ∀ y, 0 ≤ G₂ y := fun y => E_nonneg _ fun _ => Rat.add_nonneg (ind_nonneg _) (n₃ y)
  have lp : ∀ j, (place ρ j).length = 66 := fun j => by rw [place, List.length_append, hρ]; rfl
  have c₁ : ∀ y, G₁ (cut y) = G₁ y := fun y => by simp only [G₁, G₂, G₃, matVec_cut, ok_cut]
  have a : odds ((pass A s t₀ μ ρ κ).bind k) τ ≤ maskLaw.E G₁ := by
    rw [pass_eq, ← Sd.law_mask, show 4480 = 640 * 7 from rfl, octets_mul]
    refine Rat.le_trans (hashes_le _ _ _ (FinSum.nodup_map_of_injOn _ List.nodup_range fun a _ b _ e => by
      have := place_inj e; omega) _ _ (fun v => G₁ (cut (unpacked 20 524288 v.flatten 0))) (fun x hx => ?_) fun v τ₁ g₁ => ?_)
      (le_of_eq' (by rw [List.length_map, List.length_range]))
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      exact hτ _ (Nat.le_add_right ..)
    rw [c₁]
    generalize unpacked 20 524288 v.flatten 0 = y
    have l₁ : (μ ++ high (matVec A (polysQ y))).length = 1088 := by rw [List.length_append, hμ, length_high]
    have u₁ : ∀ x ∈ inputs τ₁, x ∈ inputs τ ∨ ∃ j, j < κ + 7 ∧ x = place ρ j := fun x hx => (g₁.2 x hx).imp id fun h => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      exact ⟨_, by have := List.mem_range.1 hr; omega, rfl⟩
    refine ind_mem_add (odds_le_one ..) (n₂ y) fun f₁ => hash_le _ _ _ _ _ _ (fun i _ => look_free (fun m => ?_) _ i) fun ct τ₂ l₂ g₂ => ?_
    · rcases u₁ _ m with m | ⟨j, -, m⟩
      · exact f₁ m
      · rw [m, lp] at l₁; omega
    refine ind_mem_add (odds_le_one ..) (n₃ y) fun f₂ => hash_le _ _ _ _ _ _ (fun i _ => look_free (fun m => ?_) _ i) fun b τ₃ _ g₃ => ?_
    · rcases g₂.2 _ m with m | m
      · rcases u₁ _ m with m | ⟨j, -, m⟩
        · exact f₂ m
        · rw [m, lp] at l₂; omega
      · rw [← List.mem_singleton.1 m, l₂] at l₁; omega
    refine Rat.le_trans (hk _ τ₃ ?_ fun j hj m => ?_) (le_of_eq' ?_)
    · have := g₁.1; have := g₂.1; have := g₃.1
      simp only [List.length_map, List.length_range] at *; omega
    · rcases g₃.2 _ m with m | m
      · rcases g₂.2 _ m with m | m
        · rcases u₁ _ m with m | ⟨i, hi, m⟩
          · exact hτ j (by omega) m
          · have := place_inj m; omega
        · rw [← List.mem_singleton.1 m, lp] at l₁; omega
      · rw [← List.mem_singleton.1 m, lp] at l₂; omega
    · rw [accepts_eq, full_eq]
      congr 2
      by_cases c : 256 ≤ (ball b).2
      · rw [decide_eq_true c, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false c, decide_eq_true (by omega)]; rfl
  refine Rat.le_trans a ?_
  have li : (inputs τ).length = τ.length := List.length_map ..
  have h₁ := hit_le maskLaw (fun y => μ ++ high (matVec A (polysQ y))) (p := (1 + δ) / 2 ^ 6143) (fun x => by
    refine Rat.le_trans (E_mono _ fun y => ?_) (hA.entropy ⟨[], [], 0⟩ (x.drop 64))
    have z : commitment A ⟨[], [], 0⟩ y = matVec A (polysQ y) := funext fun i => by
      have : polys [] i = 0 := Sig.NP.ext_coeff fun j hj => by
        rw [polys, Problems.polyQ, Sig.NP.coeff_ofCoeffs _ hj]; exact (Sig.NP.zero_f _).symm
      rw [commitment, this]; grind
    simp only [z]
    by_cases c : μ ++ high (matVec A (polysQ y)) = x
    · rw [decide_eq_true c, decide_eq_true (by rw [← c, List.drop_left' hμ])]
    · rw [decide_eq_false c]; exact ind_nonneg _) (inputs τ)
  have h₂ := octets_hit 64 (inputs τ)
  have h₃ : (octets 384).E (fun b => ind (decide ((ball b).2 < 256))) ≤ 1 / 2 ^ 528 := by unfold ball; exact ball_short_le
  have h₄ : maskLaw.E (fun y => (octets 384).E fun b => ind (decide (256 ≤ (ball b).2) && ok A s t₀ (chal b) y)) = chance A s t₀ :=
    E_comm ..
  rw [li] at h₁ h₂
  simp only [G₁, G₂, G₃, E_add, E_mul_left, E_sub, E_one mask_mass, E_one (octets_mass _)]
  rw [h₄]
  exact add2 h₁ (add2 h₂ (add2 h₃ Rat.le_refl))

/-- The loop ends without a signature. -/
noncomputable def loop (A : Mat) (s t₀ : Nat → Int) (μ ρ : Bytes) (n κ : Nat) : Orc Bool :=
  (upTo Pass.stops (pass A s t₀ μ ρ) n κ).map fun l => !l.getLast?.any (·.accepts)
theorem last_cons {p : Pass} (h : p.accepts = false) (l : List Pass) :
    (p :: l).getLast?.any (·.accepts) = l.getLast?.any (·.accepts) := by
  cases l with
  | nil => exact h
  | cons q l => rw [List.getLast?_cons_cons]
theorem step_le {x y z ε w m p c : Rat} (a : x + (y + z) ≤ ε) (w0 : 0 ≤ w) (w1 : 0 ≤ m * ε) (p0 : 0 ≤ p) (hp : p ≤ c) :
    x + (y + (z + (w + m * ε) * (1 - c))) ≤ w * (1 - p) + (m + (1 : Nat)) * ε := by
  have b := Rat.mul_le_mul_of_nonneg_left (a := 1 - c) (b := 1 - p) (by grind) (Rat.add_nonneg w0 w1)
  have d := Rat.mul_nonneg w1 p0
  grind
theorem three_le {x y z l w : Rat} (a : x ≤ l * w) (b : y ≤ l * w) (c : 1 * z ≤ l * w) (d : 0 ≤ l * w) :
    x + (y + z) ≤ l * (4 * w) := by grind
theorem fails_eq (x : Bytes) : fails A s t₀ x = (hash .shake256 x 64).bind fun ρ => loop A s t₀ (x.drop (x.length - 64)) ρ 1024 0 := rfl
attribute [local irreducible] pass chance
theorem loop_le {δ p ε : Rat} (hA : Spread δ A) (hμ : μ.length = 64) (hρ : ρ.length = 64) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (hp : p ≤ chance A s t₀) (L : Nat) (ε0 : 0 ≤ ε)
    (hε : ∀ m : Nat, m ≤ L → m * ((1 + δ) / 2 ^ 6143) + (m * (1 / 256) ^ 64 + 1 / 2 ^ 528) ≤ ε)
    (n κ : Nat) (τ : Tab) (hτ : Unused ρ κ τ) (hl : τ.length + 80 * n ≤ L) : odds (loop A s t₀ μ ρ n κ) τ ≤ (1 - p) ^ n + n * ε := by
  induction n generalizing κ τ with
  | zero => have := odds_le_one (loop A s t₀ μ ρ 0 κ) τ; simpa [Rat.pow_zero] using this
  | succ n ih =>
    have w0 : 0 ≤ (1 - p) ^ n := Rat.pow_nonneg (by grind)
    have w1 : 0 ≤ (n : Rat) * ε := Rat.mul_nonneg Rat.natCast_nonneg ε0
    have hB : 0 ≤ (1 - p) ^ n + n * ε := Rat.add_nonneg w0 w1
    rw [loop, upTo, bind_map']
    refine Rat.le_trans (attempt_le hA hμ hρ hB κ τ hτ _ fun q τ' a b => ?_) ?_
    · split
      · next c =>
        rw [show ∀ f : List Pass → Bool, (Prog.ret [q]).map f = (.ret (f [q]) : Orc Bool) from fun _ => rfl, odds_ret]
        show ind (!q.accepts) ≤ _
        unfold Pass.stops at c
        cases e : q.accepts
        · rw [e, Bool.or_false] at c
          rw [c]; simp only [Bool.not_false, ind_true, ind_false]; grind
        · simp only [Bool.not_true, ind_true, ind_false]; have := ind_nonneg (!q.full); grind
      · next c =>
        have e : q.accepts = false := by unfold Pass.stops at c; cases h : q.accepts <;> simp [h] at c ⊢
        rw [map_map']
        simp only [last_cons e]
        have := ih (κ + 7) τ' b (by omega)
        have := ind_nonneg (!q.full)
        rw [e, ind_false]; unfold loop at *; grind
    · have a := hε τ.length (by omega)
      rw [Rat.pow_succ (1 - p), Rat.natCast_add]
      exact step_le a w0 w1 p0 hp

attribute [local irreducible] loop least callBits
theorem _root_.MlDsa.Complete.call (h : Margin) : Call := fun A s t₀ x τ hA hp hx hτ => by
  obtain ⟨-, p0, p1, pn, -⟩ := h
  obtain ⟨L, hL⟩ : ∃ L, L = τ.length + 131072 := ⟨_, rfl⟩
  have n0 : (0 : Rat) ≤ L := Rat.natCast_nonneg
  have ε0 : (0 : Rat) ≤ L * (1 / 2 ^ 254) := Rat.mul_nonneg n0 (by decide +kernel)
  have w0 : (0 : Rat) ≤ (1 - least) ^ 1024 + (1024 : Nat) * (L * (1 / 2 ^ 254)) :=
    Rat.add_nonneg (Rat.pow_nonneg ((Rat.le_iff_sub_nonneg ..).1 p1)) (Rat.mul_nonneg Rat.natCast_nonneg ε0)
  rw [fails_eq]
  refine Rat.le_trans (hash_le _ _ 64 (fun ρ => loop A s t₀ (x.drop (x.length - 64)) ρ 1024 0) τ
    (fun ρ => ind (decide (ρ ∈ (x :: inputs τ).map (·.take 64))) + ((1 - least) ^ 1024 + (1024 : Nat) * (L * (1 / 2 ^ 254))))
    (fun i hi => by rw [show i = 0 by omega]; exact hτ) fun ρ τ' hρ g => ?_) ?_
  · refine ind_mem_add (odds_le_one ..) w0 fun f => loop_le (Lat.spread A hA) (by rw [List.length_drop]; omega) hρ p0 p1 hp L ε0
      (fun m hm => ?_) 1024 0 τ' (fun j _ m => f (List.mem_map.2 ⟨place ρ j, ?_, List.take_left' hρ⟩)) (by have := g.1; omega)
    · have a : (m : Rat) ≤ L := Rat.natCast_le_natCast.2 hm
      have b : (1 : Rat) ≤ L := Rat.natCast_le_natCast.2 (show 1 ≤ L by omega)
      have m0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
      have c := mul_le_mul' a (show (1 + 1 / 2 ^ 300 : Rat) / 2 ^ 6143 ≤ 1 / 2 ^ 256 by decide +kernel) m0 (by decide +kernel)
      have d := mul_le_mul' a (show (1 / 256 : Rat) ^ 64 ≤ 1 / 2 ^ 256 by decide +kernel) m0 (by decide +kernel)
      have e := mul_le_mul' b (show (1 / 2 ^ 528 : Rat) ≤ 1 / 2 ^ 256 by decide +kernel) (by decide) (by decide +kernel)
      have z := Rat.mul_nonneg n0 (show (0 : Rat) ≤ 1 / 2 ^ 256 by decide +kernel)
      rw [show (1 / 2 ^ 254 : Rat) = 4 * (1 / 2 ^ 256) by decide +kernel]
      exact three_le c d e z
    · exact (g.2 _ m).elim (List.mem_cons_of_mem _) fun c => by rw [List.mem_singleton.1 c]; exact List.mem_cons_self
  · have a := octets_hit 64 ((x :: inputs τ).map (·.take 64))
    rw [List.length_map, List.length_cons, inputs, List.length_map] at a
    rw [E_add, E_one (octets_mass _)]
    have b := mul_le_mul' (Rat.natCast_le_natCast.2 (show τ.length + 1 ≤ τ.length + 2 ^ 16 by omega))
      (show (1 / 256 : Rat) ^ 64 ≤ 1 / 2 ^ 243 by decide +kernel) Rat.natCast_nonneg (by decide +kernel)
    have c := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (show L ≤ 2 * (τ.length + 2 ^ 16) by omega))
      (show (0 : Rat) ≤ 1 / 2 ^ 243 by decide +kernel)
    have z := Rat.mul_nonneg (Rat.natCast_nonneg (a := τ.length + 2 ^ 16)) (show (0 : Rat) ≤ 1 / 2 ^ 243 by decide +kernel)
    rw [Rat.natCast_mul] at c
    rw [Rat.div_def _ (2 ^ 240), show ((2 : Rat) ^ 240)⁻¹ = 8 * (1 / 2 ^ 243) by decide +kernel,
      show (1 / 2 ^ 254 : Rat) = (1 / 2048) * (1 / 2 ^ 243) by decide +kernel]
    unfold inputs
    generalize (1 / 2 ^ 243 : Rat) = w at *
    generalize (1 / 256 : Rat) ^ 64 = y at *
    generalize (1 - least) ^ 1024 = v at *
    generalize (1 / 2 ^ callBits : Rat) = v' at *
    grind
end MlDsa.Complete.Calls
