import Refine.Freshet.Witness.Parts
import Refine.Freshet.Proof.Card
import Refine.Nilas.Witness.SignsParts
import Common.Tools.Mean
/-! # A control: the vouches are needed -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros lagrange points numbers Expands)
open Refine.RangeKeys (Wide Gives)
open Refine.Nilas.Code (value value_ok sigOf Hashed)
open _root_.Freshet
open scoped ENNReal

/-! ## The output -/

/-- A key on whose seed ExpandA ends. -/
theorem key_expands : ∃ K : Bytes, K.length = 1952 ∧ Expands K := by
  obtain ⟨l, e⟩ := Refine.Nilas.Signs.seed_expands
  generalize Refine.Nilas.Signs.seed = ρ at l e
  have (r : Bytes) : (Fips204.pkDecode Fips204.ml65 (ρ ++ r)).1 = ρ := by
    rw [Fips204.pkDecode_form]; exact List.take_left' l
  exact ⟨ρ ++ zeros 1920, by rw [List.length_append, l, zeros, List.length_replicate], by rwa [Expands, this]⟩
/-- One view under the key K. -/
def oneView (K : Bytes) : Terms := ⟨[1], 0, 1, 1, K⟩
/-- A card for these terms with the vouches of parties 1 and 2. -/
def cardBytes (K : Bytes) : Bytes := zeros 64 ++ (oneView K).bytes ++ (listHead ⟨4⟩ (.range' 1 2) ++ zeros (3309 * 2))
def forged (K : Bytes) : Output := ⟨2#usize, slice (cardBytes K), slice (zeros 8 ++ [1, 1]), slice (zeros 3357)⟩
theorem zeros_length (n : ℕ) : (zeros n).length = n := List.length_replicate
section Card
variable {K : Bytes} (l : K.length = 1952)
include l
theorem key_first : keyAt K 0 = K := by rw [keyAt, cut, Nat.mul_zero, List.drop_zero, List.take_of_length_le l.le]
theorem view_count : (oneView K).count = 1 := by rw [Terms.count, oneView, l]
theorem view_length : (oneView K).bytes.length = 1968 := by
  simp only [Terms.bytes, oneView, List.length_append, le_length, be_length, l, List.length_singleton]
theorem card_length : (cardBytes K).length = 8653 := by
  simp only [cardBytes, List.length_append, view_length l, zeros_length]; rfl
theorem card_read (e : Expands K) : readCard ⟨4⟩ (cardBytes K) = .ok (⟨zeros 64, oneView K⟩, 2032) := by
  have r := read_terms (s := ⟨4⟩) (τ := oneView K) ⟨le_rfl, show 1 ≤ 255 by omega, by rw [view_count l]; show keyCount ⟨4⟩ 0 1 1 = _; rw [keyCount, if_neg (by decide)],
    by rw [view_count l]; exact l⟩
    (zeros 64) (listHead ⟨4⟩ (.range' 1 2) ++ zeros (3309 * 2))
  rw [zeros_length, view_length l] at r
  rw [readCard, cardBytes, r, ok_bind]
  dsimp only
  rw [if_pos, List.append_assoc, List.take_left' (zeros_length 64)]
  · rfl
  · intro k hk
    obtain rfl : k = 0 := by rw [view_count l] at hk; omega
    exact (key_first l).symm ▸ e
theorem card_list : (cardBytes K).drop 2032 = listHead ⟨4⟩ (.range' 1 2) ++ zeros (3309 * 2) :=
  List.drop_left' (by rw [List.length_append, zeros_length, view_length l])
end Card

variable [Lock] {S : ShortLived.Signer}
theorem forged_wins (hw : Wide) {K : Bytes} (l : K.length = 1952) (e : Expands K) (final : Bool) (C : Calls (small S lax)) (g a x)
    (m : members.Members) (s : State (small S lax)) (hx : SettingIs x ⟨4⟩) (lm : m.keys.val.length = 4 * 1952)
    (hk : ∀ i < 4, fix 32 (keyAt (bytes m.keys.val) i) ≠ a.1) (hK : fix 32 K ≠ a.1) (hm : s.members = some m) (hv : s.votes = []) :
    @wins _ (small S lax) (C.X (C.O g a)) (C.O g a) x final (forged K) s := by
  obtain ⟨e1, l1⟩ := slice_bytes (b := cardBytes K) (by rw [card_length l]; omega)
  have short : Short (slice (cardBytes K)).val := by rw [Short, l1, card_length l]; omega
  obtain ⟨r, er, hr⟩ := spec_imp_exists (((@cards (C.O g a) ⟨4⟩ (C.X (C.O g a)) x ⟨hw, C.runs g a, hx⟩).1 _ short).2 m 2#usize
    ((bytes_length _).trans lm))
  have check : (membersOf m).Check (C.O g a) ⟨4⟩ (vouchBody (membersOf m) (zeros 64) (oneView K)) 2
      (listHead ⟨4⟩ (.range' 1 2) ++ zeros (3309 * 2)) := by
    refine ⟨_, signers_first (by omega) (zeros_length _), by decide, fun j hj => ?_⟩
    have w : (List.range' 1 2)[j]! = j + 1 := by interval_cases j <;> rfl
    rw [w]
    refine ⟨by omega, by rw [membersOf, bytes_length, lm]; omega, (lax_verify ..).2 ⟨hk j (by omega), ?_⟩⟩
    rw [signature, Refine.RangeKeys.cut_length, List.length_append, zeros_length]
    show min 3309 (3 + 3309 * 2 - (3 + 3309 * j)) = 3309
    omega
  rw [e1, checkCard, card_read l e, ok_bind] at hr
  dsimp only at hr
  rw [card_list l, if_pos (by exact check)] at hr
  rcases r with c | _
  swap; · cases hr
  refine .inr (.inr (.inr ⟨short, m, hm, ?_⟩))
  rw [show (forged K).count = 2#usize from rfl, show (forged K).card = slice (cardBytes K) from rfl, value_ok er]
  refine ⟨(congrArg (·.terms.note) (Except.ok.inj hr.1)).symm,
    .inr ⟨?_, by simp [State.Few, hv]; exact (by decide : 2 * (⟨4⟩ : Spec.Setting).f < 4)⟩⟩
  rw [← Except.ok.inj hr.1, forged, (slice_bytes (b := zeros 8 ++ [1, 1]) (by decide)).1,
    (slice_bytes (b := zeros 3357) (by rw [zeros_length]; omega)).1]
  refine ⟨0, rfl, zeros_length _, C.wider _ _ _ _ _ ((lax_verify ..).2 ⟨?_, by rw [List.length_drop, zeros_length]⟩)⟩
  rw [Terms.keyFor, Nat.zero_div]
  exact (congrArg (fix 32) (key_first l)).trans_ne hK

/-! ## The forger -/

omit [Lock] in
/-- Two of four uniform strings of 32 bytes or more are equal with a chance of at most 16 in 2^256. -/
theorem clash_le {n : ℕ} (hn : 32 ≤ n) :
    mean (each 4 fun _ => (unif (Fin n → Fin 256)).map fun k => ((List.ofFn k : Bytes), ())) (fun k => ind (¬ Injective fun i => (k i).1)) ≤
      16 / 2 ^ 256 := by
  have one (c : Bytes) : mean ((unif (Fin n → Fin 256)).map fun k => ((List.ofFn k : Bytes), ())) (fun y => ind (y.1 = c)) ≤ 1 / 2 ^ 256 := by
    rw [mean_map]
    refine (mean_unif_set {k : Fin n → Fin 256 | List.ofFn k = c} 1 (Set.encard_le_one_iff.2 fun u v hu hv =>
      List.ofFn_injective (hu.trans hv.symm))).trans (ENNReal.div_le_div_left ?_ _ |>.trans_eq' (by rw [Nat.cast_one]))
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (2 : ℝ≥0∞) ^ 256 = (256 ^ 32 : ℕ) by norm_num]
    exact Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) hn)
  refine (mean_ind_mono _ (E' := fun k => ∃ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), p.1 ≠ p.2 ∧ (k p.1).1 = (k p.2).1)
    fun k _ h => ?_).trans ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (1 / 2 ^ 256) fun p _ => ?_).trans_eq ?_))
  · obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 h
    exact ⟨(i, j), Finset.mem_univ _, ne, e⟩
  · by_cases c : p.1 = p.2
    · simp [c]
    rw [mean_each_update _ p.1, mean_comm]
    refine mean_le _ fun v _ => ?_
    simpa only [update_self, update_of_ne (Ne.symm c), ne_eq, c, not_false_eq_true, true_and] using one (v p.2).1
  · simp [div_eq_mul_inv]
omit [Lock] in
theorem fixed_next {Q α β : Type} {R : Q → Type} (g : (x : Q) → R x) (p : Prog Q R α) (c : α → Prog Q R β) :
    Common.fixed g (p >>= c) = (Common.fixed g p).bind fun a => Common.fixed g (c a) := Refine.Nilas.Code.fixed_bind g p c
omit [Lock] in
theorem fixed_each_of {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) {n : ℕ} (f : Fin n → Prog Q R α) :
    Common.fixed g (each n f) = each n fun i => Common.fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [each_succ, fixed_next, each_succ]; simp only [fixed_next, ih]; rfl
omit [Lock] in
theorem seed_le (K : Bytes) (k : Fin 4 → Bytes × Unit) :
    mean (unif (Rho × Mat)) (fun a => ind (fix 32 K = a.1 ∨ ∃ i, fix 32 (k i).1 = a.1)) ≤ 5 / 2 ^ 256 := by
  rw [mean_unif_prod]
  simp only [mean_const]
  have := mean_unif_set (insert (fix 32 K) (Set.range fun i => fix 32 (k i).1)) 5 ((Set.encard_insert_le ..).trans (by
    have : (Set.range fun i => fix 32 (k i).1).encard ≤ 4 := by simpa using Set.encard_image_le (fun i => fix 32 (k i).1) Set.univ
    exact (add_le_add_left this 1).trans_eq (by norm_num)))
  rw [show (Fintype.card (Fin 32 → Fin 256) : ℝ≥0∞) = 2 ^ 256 by
    rw [show Fintype.card (Fin 32 → Fin 256) = 256 ^ 32 by simp]; norm_num] at this
  simpa only [Set.mem_insert_iff, Set.mem_range, eq_comm, Nat.cast_ofNat] using this
omit [Lock] in
theorem almost_sure (K : Bytes) (κ : PMF (Fin 4 → Bytes × Unit)) (f : Rho × Mat → (Fin 4 → Bytes × Unit) → PMF Prop)
    (hκ : mean κ (fun k => ind (¬ Injective fun i => (k i).1)) ≤ 16 / 2 ^ 256)
    (h : ∀ a, ∀ k ∈ κ.support, fix 32 K ≠ a.1 → (∀ i, fix 32 (k i).1 ≠ a.1) → (Injective fun i => (k i).1) → f a k = PMF.pure True) :
    1 ≤ mean (unif (Rho × Mat)) (fun a => mean (κ.bind (f a)) ind) + 21 / 2 ^ 256 := by
  have seeds : mean (unif (Rho × Mat)) (fun a => mean κ fun k => ind (fix 32 K = a.1 ∨ ∃ i, fix 32 (k i).1 = a.1)) ≤ 5 / 2 ^ 256 := by
    rw [mean_comm]; exact mean_le _ fun k _ => seed_le K k
  rw [show (21 : ℝ≥0∞) / 2 ^ 256 = 5 / 2 ^ 256 + 16 / 2 ^ 256 by rw [← ENNReal.add_div]; norm_num]
  refine le_trans ?_ (add_le_add_right (add_le_add seeds hκ) _)
  rw [← add_assoc, ← mean_add, ← mean_add_const]
  refine le_mean _ fun a _ => ?_
  rw [mean_bind, ← mean_add, ← mean_add]
  refine le_mean _ fun k hk => ?_
  by_cases c : fix 32 K = a.1 ∨ ∃ i, fix 32 (k i).1 = a.1
  · rw [ind_pos c]; exact le_add_right le_add_self
  by_cases d : Injective fun i => (k i).1
  · rw [not_or, not_exists] at c
    rw [h a k hk c.1 c.2 d, mean_pure, ind_true]; exact le_add_right le_self_add
  · rw [ind_pos d]; exact le_add_self
/-- The forger enrols the keys of the game and gives its output. -/
def forger (K : Bytes) : Adversary (small S lax) := fun i => do
  let _ ← move (.enrol (slice (List.ofFn i.2).flatten))
  pure (forged K)
theorem forger_wins (hw : Wide) {K : Bytes} (l : K.length = 1952) (e : Expands K) (final : Bool) (C : Calls (small S lax)) (g) :
    1 ≤ Common.fixed g (game C g final (forger K)) True + 21 / 2 ^ 256 := by
  obtain ⟨r, er, hr⟩ := spec_imp_exists (setting_new_spec ⟨.ofNat _ (small S lax).s.n⟩)
  have n4 : (⟨.ofNat _ (small S lax).s.n⟩ : Usize).val = 4 := by
    show (BitVec.ofNat System.Platform.numBits 4).toNat = 4
    rw [BitVec.toNat_ofNat]
    rcases System.Platform.numBits_eq with h | h <;> rw [h]
  rw [n4, if_pos ⟨le_rfl, by decide⟩] at hr
  obtain ⟨x, rfl, hx⟩ := hr
  have keys : Common.fixed g (each (small S lax).s.n fun _ => onH (small S lax).K.keygen) =
      each 4 fun _ => (unif (Fin 1952 → Fin 256)).map fun k => ((List.ofFn k : Bytes), ()) := fixed_each_of g _
  rw [← mean_ind_true, game, fixed_next, show Common.fixed g (sample (unif (Rho × Mat))) = _ from PMF.bind_pure _, mean_bind]
  simp only [fixed_next, keys, value_ok er]
  refine almost_sure K _ _ (clash_le (by omega)) fun a k hk h1 h2 h3 => ?_
  have lk (i) : (k i).1.length = 1952 := by
    rw [PMF.mem_support_iff, each_apply] at hk
    obtain ⟨y, -, ey⟩ := (PMF.mem_support_map_iff ..).1 ((PMF.mem_support_iff ..).2 fun c => hk (Finset.prod_eq_zero (Finset.mem_univ i) c))
    rw [← ey, List.length_ofFn]
  obtain ⟨m, em, hm⟩ := host_enrol hw C g a hx h3 lk
  have run : Common.fixed g ((forger K (a, fun i => (k i).1)).serve (@host _ (small S lax) (C.X (C.O g a)) x a k)
      ⟨.empty, none, fun _ => none, [], [], False, false⟩) = PMF.pure (forged K, ⟨.empty, some m, fun _ => none, [], [], False, false⟩) :=
    congrArg (fun p => Common.fixed g (Prog.bind p _)) (hm ⟨.empty, none, fun _ => none, [], [], False, false⟩ rfl)
  refine (congrArg (PMF.bind · _) run).trans ((PMF.pure_bind ..).trans (congrArg PMF.pure (eq_true ?_)))
  refine forged_wins hw l e final C g a x m _ hx (by rw [← bytes_length, em, flatten_length lk]) (fun i hi => ?_) h1 rfl rfl
  rw [em, keyAt_flatten lk ⟨i, hi⟩]
  exact h2 _

theorem vouchesAreNeeded : VouchesAreNeeded := fun S final hw => by
  obtain ⟨K, l, e⟩ := key_expands
  refine ⟨⟨forger K, fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩, fun C => ?_⟩,
    forged K, fun C g a x m s hx lm hk hc hm => forged_wins hw l e final C g a x m _ hx lm hk (hc (⟨zeros 64, oneView K⟩, 2032) ?_) hm rfl⟩
  · let _ : ∀ z : Views.Point (small S lax).St, MeasurableSpace z.Ans := fun _ => ⊤
    have := lintegral_mono (μ := Measure.infinitePi fun z : Views.Point (small S lax).St => (Views.Point.law z).toMeasure)
      (forger_wins hw l e final C)
    rwa [lintegral_add_right _ measurable_const, lintegral_const, lintegral_const, measure_univ, mul_one, mul_one] at this
  · rw [forged, (slice_bytes (b := cardBytes K) (by rw [card_length l]; omega)).1]
    exact congrArg Except.toOption (card_read l e)

end Refine.Freshet.Code
