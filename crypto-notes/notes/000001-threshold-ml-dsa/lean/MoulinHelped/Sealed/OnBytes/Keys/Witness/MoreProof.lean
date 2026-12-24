import MoulinHelped.Sealed.OnBytes.Keys.Witness.MoreStatement
import MoulinHelped.Sealed.OnBytes.Keys.Witness.FullProof
import MoulinHelped.Sealed.OnBytes.Keys.Witness.WonProof
/-! # The late pad, the last step and the named share -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Further
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Sessions (pairOf)
open Moulin.Engine (nth)
set_option exponentiation.threshold 2100
variable {G : Setup}
theorem late_pads_agree (i j : Party G) (s s' : Party G → Dig) (h h' rid : Dig) (e : s j = s' i) :
    Wish.real i s h (.flow j none rid true) = Wish.real j s' h' (.flow i none rid false) := by
  have p : pairOf j i = pairOf i j := by simp [pairOf, min_comm, max_comm]
  simp only [Wish.real, Keys.keyOf, e]; rw [p]; rfl
theorem other_direction (i j a b : Party G) (l : i < j) : (j, i) ≠ pairOf a b := by
  intro e; have h1 : j = min a b := congrArg Prod.fst e; have h2 : i = max a b := congrArg Prod.snd e
  have : j ≤ i := h1 ▸ h2 ▸ min_le_max; exact absurd l (not_lt.2 this)
theorem clash_classical (e : G.n = 128) : (Gains.counted (2 ^ 128 + 4 * 2 ^ 59)).collide 1 (Keys.own G (2 ^ 59 + 128)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 256 := by
  simp only [Gains.counted, Keys.own, e]; norm_num
theorem clash_quantum (e : G.n = 128) : ((Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 128)).under (· + 1) (4 * 2 ^ 59)).collide 1 (Keys.own G (2 ^ 59 + 128)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 119 := by
  simp only [Gains.under, Gains.quantum, Keys.own, e]
  have s : √(2 * ((max (2 * ((1 + 1 : ℕ) : ℝ) - 1) 0) * ((2 ^ 32 : ℕ) : ℝ) + ((1 + 1 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ)) *
      ((max (2 * ((1 + 1 : ℕ) : ℝ) - 1) 0) * ((2 ^ 128 : ℕ) : ℝ) + ((1 + 1 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ))) ≤ 9 / 2 * 2 ^ 128 := by
    apply Real.sqrt_le_iff.2; constructor <;> norm_num
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add_left (mul_le_mul_of_nonneg_left s (by norm_num)) _) 2) (by positivity)) ?_
  norm_num
theorem same_point (i j : Party G) (lt : i < j) (spare : Party G → Dig) (hedge rid : Dig) (o : (z : Oracle G ⊕ Kem G) → Two (Oracle.Ans G) Kem.Ans z) :
    (fun s : PairStreams => s .online) <$> fixed o (Wish.real i spare hedge (.flow j none rid true)) =
      PMF.pure (o (.inl (.inl (.inr (.keyed (spare j) (.pad rid (pairOf i j))))))) := by
  have p : pairOf i j = (i, j) := by simp [pairOf, lt, lt.le]
  rw [p]
  show (fun s : PairStreams => s .online) <$> PMF.pure _ = _
  refine (PMF.pure_map _ _).trans ?_
  congr 1
theorem deposit_point (i j : Party G) (lt : i < j) (keys : Party G → Dig) (hedge r v : Dig) (o : (z : OnBytes.Oracle G) → OnBytes.Oracle.Ans G z) :
    fixed o (Want.real i keys hedge (.deposit r v {i, j})) = PMF.pure (nth (o (.inr (.keyed (keys j) (.pad v (pairOf i j)))))) := by
  have e : others ({i, j} : Finset (Party G)) i = [j] := by
    have : ({i, j} : Finset (Party G)).erase i = {j} := Finset.erase_insert (by simpa using lt.ne)
    simp [others, this]
  show fixed o (padOf i {i, j} _) = _
  unfold padOf; rw [e]
  show PMF.pure _ = _
  simp [lt]
theorem second (w : String) (y : List Bytes) : (encode (label w :: y)).take 2 = (encode [label w]).take 2 := by
  have : 2 ≤ (encode [label w]).length := by
    simp only [encode_form, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_reverse, le, List.length_ofFn, List.length_map, List.length_range]; omega
  have e : encode (label w :: y) = encode [label w] ++ encode y := by simp [encode_form]
  rw [e, List.take_append_of_le_length this]
theorem rid_apart (y z : List Bytes) : hashIn "rid" y ≠ hashIn "mask" z ∧ hashIn "rid" y ≠ hashIn "sign" z := by
  constructor
  · intro h; injection h with h; have := congrArg (List.take 2) h; rw [second "rid" y, second "mask" z] at this; revert this; decide +kernel
  · intro h; injection h with h; have := congrArg (List.take 2) h; rw [second "rid" y, second "sign" z] at this; revert this; decide +kernel
theorem inputs_apart (N : Setting G Unit) (parts row f) (h : N.input (.hash (.rid parts row)) = some f) :
    (∀ r y, N.input (.hash (.deposit r y)) ≠ some f) ∧ (∀ th fast ts msg, N.input (.hash (.opening th fast ts msg)) ≠ some f) ∧ ∀ v z, N.input (.hash (.context v z)) ≠ some f := by
  simp only [Setting.input] at h
  split_ifs at h
  cases h
  refine ⟨fun r y u => ?_, fun th fast ts msg u => ?_, fun v z u => ?_⟩ <;> simp only [Setting.input] at u
  · split_ifs at u; exact (rid_apart _ _).1 (Option.some.inj u).symm
  · by_cases c : N.Names [] [msg] ∧ ts.length < 256 ∧ ∀ τ ∈ ts, τ < 256
    · rw [if_pos c] at u; exact (rid_apart _ _).2 (Option.some.inj u).symm
    · rw [if_neg c] at u; cases u
  · split_ifs at u; exact (rid_apart _ _).1 (Option.some.inj u).symm
theorem latePad : LatePad := fun _ i j s s' h h' rid r => ⟨late_pads_agree i j s s' h h' rid, fun _ _ => rfl,
  fun l => ⟨same_point i j l s h rid, deposit_point i j l s h r rid, fun a b => other_direction i j a b l⟩, inputs_apart, fun e => ⟨clash_classical e, clash_quantum e⟩⟩
def big : Setup := { Sizes.full with maxRuns := 2 ^ 66 }
theorem atLastStep : AtLastStep := ⟨⟨big, rfl, by rw [show big.members 0 = univ from Sizes.full_all]; exact card_fin 128, rfl, rfl, by decide +kernel, rfl,
  ⟨⟨Sizes.full_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [Keys.moves, big, Sizes.full]⟩, by norm_num [Keys.own, big, Sizes.full]⟩,
  by simp only [checkError, big]; norm_num⟩, fun G n h f => by have a := f.1.2.2.2; have b := f.2.1.2.2.1; omega⟩
open Seen MoulinHelped.ByteMove.Two in
theorem secretWon : SecretWon := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T S.T S.key
  obtain ⟨l, ln, -, h⟩ := stands_len ok (o := tableAt S.g f e) (fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩) 32 le_rfl
  obtain ⟨_, a, -, -, mem, -⟩ := tb 0
  obtain ⟨bu, ca, st, tw, rc⟩ := (h 0).ends
  let j₀ : Sit := ⟨0, by decide⟩
  obtain ⟨r, hr, er⟩ := rc j₀
  refine ⟨Tri, site, Seen.kem, S.g, f, e, l, j₀, S.key, fun c => (r.2.1 c).2, trio_ok, kem_sized, MoulinHelped.ByteMove.Wit.plain_fail, tri_fits, ln, _, mem _, tw, ?_⟩
  refine congrArg PMF.pure (eq_true ⟨⟨fun u => ?_, r, hr, er, fun _ => rfl⟩, bu, ca⟩)
  obtain ⟨x, u, w⟩ := List.mem_map.1 u
  obtain ⟨x', u', rfl⟩ := List.mem_map.1 u
  cases x' with
  | step => cases w
  | corrupt => cases w; exact (h 0).clear.clean _ u'
end MoulinHelped.Sealed.OnBytes.Keys.Making.Further
