import MoulinHelped.Adaptive.OnBytes.Quantum.Witness.Quiet
import MoulinHelped.Adaptive.OnBytes.Quantum.Witness.Sizes
import MoulinHelped.Adaptive.OnBytes.Witness.Kem
import MoulinHelped.Adaptive.OnBytes.Witness.Premises
/-! # The premises are met, and a KEM with one ciphertext is not spread -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Witness
open Classical Common Finset Shared.Games Moulin.Proof
open Quantum (Tree Regs every mass)
open Quantum.Textbook (pr)
open MoulinHelped.ByteMove.Wit (plainKem plain_fail)
open MoulinHelped.Adaptive.OnBytes.Witness (twice twiceKit twice_ok twice_fit)
set_option exponentiation.threshold 600
variable {G : Setup} {α β Q : Type} {R : Q → Type}

theorem point_rare {γ : Type} (f : MoulinMajority.Coins → γ) (P : γ → Prop) (h : ∀ a b, P (f a) → P (f b) → a = b) :
    pr ((unif MoulinMajority.Coins).map f) P ≤ 1 / 2 ^ 256 := by
  unfold pr
  rw [PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  by_cases u : ∃ a, P (f a)
  · obtain ⟨a, ha⟩ := u
    refine (MeasureTheory.measure_mono (t := {a}) fun b hb => h b a hb ha).trans_eq ?_
    rw [PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div,
      ENNReal.ofReal_inv_of_pos (by positivity), show (2 : ℝ) ^ 256 = ((256 ^ 32 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
  · rw [show f ⁻¹' {a | P a} = ∅ from Set.eq_empty_of_forall_notMem fun a m => u ⟨a, m⟩]; simp
theorem plain_spread : Spread plainKem (1 / 2 ^ 256) (1 / 2 ^ 256) := fun _ =>
  ⟨fun _ => point_rare _ _ fun _ _ a b => List.ofFn_injective (List.append_cancel_right (a.trans b.symm)), fun _ => point_rare _ _ fun _ _ a b => a.trans b.symm⟩
theorem oneCiphertext : OneCiphertext := fun K y c s h spread => by
  refine le_trans (le_of_eq ?_) ((spread 0).1 y)
  unfold pr
  rw [PMF.toOuterMeasure_map_apply, show K.enc (K.gen 0).1 ⁻¹' {a | a.1 = y} = Set.univ from Set.eq_univ_of_forall (h _),
    (PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _), ENNReal.toReal_one]
theorem mass_both : mass both = 1 := by
  have (z : slot.Basis) : ‖both z‖ ^ 2 = if z.2.1 0 = 0 then 1 / 2 else 0 := by
    unfold both; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two, one_div]
    · simp
  simp only [mass, this]
  rw [← sum_filter, sum_const, show #{z : slot.Basis | z.2.1 0 = 0} = 2 by decide]; norm_num
theorem falls_calm (o : α) : ∀ l : List (Party G), TreeOnly Calm (fallsThen o l) | [] => trivial | _ :: l => ⟨trivial, fun _ => falls_calm o l⟩
theorem falls_caps (o : α) (ok q d h) : ∀ l : List (Party G), (fallsThen o l).Caps ByteMove.isOra ok q d h
  | [] => trivial | _ :: l => ⟨Nat.zero_le _, fun _ => falls_caps o ok q d h l⟩
theorem falls_sends (o : α) (ψ) : ∀ (l : List (Party G)) n, l.length ≤ n → Law.Calls (!ByteMove.isOra ·) ((fallsThen o l).shadow ψ) n
  | [], _, _ => trivial
  | _ :: l, n, h => ⟨show 1 ≤ n by simp at h; omega, fun _ => falls_sends o ψ l (n - 1) (by simp at h; omega)⟩
theorem only_each {ok : Q → Prop} : ∀ (n : ℕ) (f : Fin n → Prog Q R β), (∀ i, Only ok (f i)) → Only ok (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => (h 0).bind fun _ => (only_each n _ fun i => h i.succ).bind fun _ => trivial
theorem sends_after {o : Q → Bool} {p : Prog Q R β} {f : β → Prog Q R α} {n : ℕ} (h : Only (o · = true) p) (h' : ∀ b, Law.Calls (!o ·) (f b) n) :
    Law.Calls (!o ·) (p.bind f) n := by
  induction p with
  | ret a => exact h' a
  | draw q c ih => exact fun b _ => ih b (h b)
  | ask x c ih => exact ⟨by simp [h.1], fun r => by simpa [h.1] using ih r (h.2 r)⟩
theorem querier_caps (o : α) (l : List (Party G)) {q d h M : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : l.length ≤ M) : Caps (querier o l) q d h M :=
  ⟨⟨mass_both, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, ((card_le_univ _).trans (Fintype.card_fin 1).le).trans hq, hd, falls_caps o _ _ _ _ l⟩⟩,
    fun _ => sends_after (Only.map _ (only_each _ _ fun _ => ⟨rfl, fun _ => trivial⟩)) fun _ => falls_sends o _ l M hM⟩
theorem lone_places : places lone = 1 := by simp [places, lone]
theorem lone_ok : lone.Ok := ⟨twice_ok.1, twice_ok.2.1, twice_ok.2.2.1, twice_ok.2.2.2⟩
theorem lone_sized : Sized twice (moves lone (2 ^ 64)) := by
  have a : (univ.sup fun h => #(lone.places h)) ≤ 256 := Finset.sup_le fun h _ => (card_le_univ _).trans (Fintype.card_fin _).le
  exact ⟨twice_fit, le_rfl, le_rfl, le_rfl, (Nat.mul_le_mul_right _ (Nat.add_le_add_left a _)).trans (by norm_num)⟩
theorem met_of {last : α → Stand twice → Box.X Bool} (o : α) {l : List (Party twice)} {q d h M : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : l.length ≤ M)
    (small : (8 * d * q + (h + calls M : ℕ) : ℝ) * (2 / 2 ^ 256) < 1) : Met (seven 0 0) lone last (querier o l) (1 / 2 ^ 256) (1 / 2 ^ 256) q d h M :=
  ⟨lone_ok, querier_caps o l hq hd hM, plain_spread, (walks twice lone α _ _ _ _ 7 _ (div_pos (Real.log_pos (by norm_num)) (by norm_num))).2 lone_places.le
    fun _ => ⟨fun _ => ⟨nofun, fun _ => trivial⟩, falls_calm o l⟩, small⟩
theorem metHere : MetHere := ⟨plain_spread, fun all o l hl => by
  intro c n
  have s := (sizes twice lone 0 0 c c le_rfl zero_le_one (by positivity) (by norm_num [c]) (by norm_num [c])
    (plain_fail.trans_le (by positivity))).1 (lone_places.trans_le (by norm_num))
  have κ : equalKeys lone = 0 := by rw [equalKeys, lone_places]; simp
  refine ⟨met_of o Nat.one_le_two_pow Nat.one_le_two_pow hl ?_, lone_sized, s.1.trans ?_, s.2.1.trans_eq (zero_add _)⟩
  · unfold calls; norm_num
  · rw [κ]; norm_num⟩
end MoulinHelped.Adaptive.OnBytes.Superposed.Witness
