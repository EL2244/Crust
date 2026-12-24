import MoulinMajority.Sealed.Adaptive.Moves.Witness.Steps
import MoulinMajority.Adaptive.Main
import MoulinMajority.Adaptive.Witness.Falls
import MoulinMajority.Witness.OnBytes.Kit
import MoulinMajority.Witness.Runs.LiarsChance
import MoulinMajority.Threshold.Proof.Top
import Common.Threshold.Refused.Proof.Counts
import MoulinMajority.Witness.NonzeroKey.Facts
/-! # The premises at 256 machines, the pace of the network, and chances above 0 -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Common.Hop (calls_add calls_each calls_ite calls_le fixed_bind fixed_map)
open MoulinMajority.ByteMove.Wit (plainKem plain_dec plain_fail plain_clash)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}
set_option exponentiation.threshold 2000

/-! ## The premises at 256 machines -/
theorem twin_card (ρ) (u : ρ < 2) : 128 ≤ #(twin.members ρ) := by
  rw [← card_fin 128]
  refine card_le_card_of_injOn (fun k : Fin 128 => (⟨128 * ρ + k, show _ < 256 by omega⟩ : Party twin)) (fun k _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)) fun a _ b _ e => ?_
  · show (128 * ρ + k) / 128 = ρ; omega
  · have := congrArg Fin.val e; exact Fin.ext (by dsimp only at this; omega)
theorem twin_fit : twin.Fit := by
  refine ⟨fun j => ⟨Nat.succ_pos _, show j.val % 128 + 1 ≤ 128 by omega⟩, fun ρ => ⟨fun a ma b mb u => ?_, by rw [Adaptive.Witness.corrupt_at]; simp, ?_⟩⟩
  · have x : a.val / 128 = ρ := (mem_filter.1 (mem_coe.1 ma)).2
    have y : b.val / 128 = ρ := (mem_filter.1 (mem_coe.1 mb)).2
    have : a.val < b.val := u
    show a.val % 128 + 1 < b.val % 128 + 1
    omega
  · by_cases u : ρ < 2
    · exact .inr ⟨show 3 ≤ 128 by norm_num, twin_card ρ u, rfl⟩
    · refine .inl (eq_empty_of_forall_notMem fun j m => u ?_)
      have : j.val / 128 = ρ := (mem_filter.1 m).2
      have : j.val < 256 := j.2
      omega
theorem twin_ready : Ready twin :=
  ⟨twin_fit, card_pos.1 ((twin_card 0 (by decide)).trans_lt' (by decide)), card_pos.1 ((twin_card 1 (by decide)).trans_lt' (by decide)), by decide, by decide⟩
theorem plain_length (y m) : (plainKem.enc y m).1.length = 1568 := by
  show (List.ofFn m ++ List.replicate 1536 0).length = _
  rw [List.length_append, List.length_ofFn, List.length_replicate]
theorem plain_decaps (y pk m) : decaps (gear plainKem G) y (encaps (gear plainKem G) pk m).1 = m := by
  have e (b : Bytes) (u : b.length = 1568) : List.ofFn (asCt b) = b :=
    List.ext_getElem (by rw [List.length_ofFn, u]) fun n _ v => by rw [List.getElem_ofFn, asCt, List.getD_eq_getElem _ _ v]
  exact (congrArg (plainKem.dec _) (e _ (plain_length pk m))).trans (plain_dec _ pk m)
theorem plain_even : Site.Even ⟨fun _ => List.replicate 96 0⟩ plainKem :=
  ⟨fun _ => List.length_replicate, fun x => show (List.ofFn x ++ List.replicate 1504 0).length = _ by rw [List.length_append, List.length_ofFn, List.length_replicate]⟩
theorem plain_gen {x y : Dig} (e : (plainKem.gen x).1 = (plainKem.gen y).1) : x = y := List.ofFn_injective (List.append_cancel_right e)
theorem plain_same : sameKey plainKem = 1 / 2 ^ 512 := by
  have hs : {x : Dig × Dig | (plainKem.gen x.1).1 = (plainKem.gen x.2).1} = {x | x.1 = x.2} := Set.ext fun x => ⟨plain_gen, fun e => congrArg (fun y => (plainKem.gen y).1) e⟩
  have hc : Fintype.card {x : Dig × Dig | x.1 = x.2} = Fintype.card Dig :=
    Fintype.card_congr ⟨fun x => x.1.1, fun y => ⟨(y, y), rfl⟩, fun ⟨⟨a, b⟩, h⟩ => by obtain rfl : a = b := h; rfl, fun _ => rfl⟩
  have hk : (Fintype.card Dig : ℝ) = 2 ^ 512 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  rw [sameKey, hs, unif, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [show (Fintype.card ↑{x : Dig × Dig | x.1 = x.2} : ℝ) = Fintype.card Dig from congrArg Nat.cast (Eq.trans (by congr) hc)]
  simp only [Fintype.card_prod, Nat.cast_mul, hk]
  field_simp
theorem plain_keys : Injective (keysOf (G := twin) plainKem fun j _ => .ofNat 256 j) := fun i j e => by
  have := congrArg Fin.val (congrFun (plain_gen e) 0)
  have a : i.val < 256 := i.2; have b : j.val < 256 := j.2
  simp only [Fin.val_ofNat] at this
  exact Fin.ext (by omega)
theorem plain_fits (n) (hn : n ≤ 2 ^ 200) (m) (hm : m ≤ 2 ^ 59) : Fits (gear plainKem twin) n m := by
  refine ⟨⟨twin_fit, ?_, ?_, ?_⟩, ⟨twin_fit, le_rfl, le_rfl, le_rfl, ?_⟩, ?_, plain_length⟩
  · show 256 * m ≤ 2 ^ 67; omega
  · show m ≤ 2 ^ 64; omega
  · show 32 * m ≤ 2 ^ 64; omega
  · unfold moves; omega
  · unfold own; dsimp only [twin]; omega
theorem fits_twin : ∃ (T : Site) (K : MoulinMajority.Kem) (x : Party twin → Dig), T.Even K ∧ (∀ n ≤ 2 ^ 200, ∀ m ≤ 2 ^ 59, Fits (gear K twin) n m) ∧ Injective (keysOf K x) ∧
    ∀ y pk m, decaps (gear K twin) y (encaps (gear K twin) pk m).1 = (encaps (gear K twin) pk m).2 :=
  ⟨_, plainKem, _, plain_even, plain_fits, plain_keys, plain_decaps⟩
theorem calls_less {Q : Type} {R : Q → Type} {c c' : Q → Bool} (u : ∀ x, c' x → c x) {p : Prog Q R α} {n} (h : Law.Calls c p n) : Law.Calls c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    have : (c' x).toNat ≤ (c x).toNat := by have := u x; revert this; cases c' x <;> cases c x <;> simp
    exact ⟨this.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
theorem met : Met := by
  have root {x : ℝ} {y : ℝ} (p : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨p, h⟩
  have wide : √(2 * (3 * (2 : ℝ) ^ 32 + 2 * 2 ^ 128) * (3 * 2 ^ 128 + 2 * 2 ^ 128)) ≤ 9 * 2 ^ 127 := root (by positivity) (by norm_num)
  have e (n : ℕ) : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 128)).collide 2 n (1 / 2 ^ 512) ≤ (2 * (9 * 2 ^ 127) + n) ^ 2 * ((3 * 2 ^ 128 + 2 * 2 ^ 128 + n) * (1 / 2 ^ 512)) := by
    simp only [Gains.quantum, Nat.cast_pow, Nat.cast_ofNat, show max ((2 : ℝ) * 2 - 1) 0 = 3 by norm_num]
    gcongr
  have ps : #(pairs twin) = 256 * 255 := by rw [pairs, offDiag_card, card_univ, show Fintype.card (Party twin) = 256 from Fintype.card_fin 256]
  refine ⟨⟨twin_ready, rfl, rfl, ps, _, MoulinMajority.Witness.Keyed.key_facts.1, MoulinMajority.Witness.Keyed.key_facts.2.2.1⟩, ⟨_, plainKem, plain_even, plain_fits _ (by norm_num [twin]) _ (by norm_num [twin]), plain_fits _ (by norm_num [twin]) _ (by norm_num [twin]), plain_fail, plain_clash, ?_,
    ⟨_, plain_keys⟩, fun _ _ _ => rfl, fun x pk m => ⟨plain_decaps .., rfl⟩⟩, fun G T K α A M h => ⟨h, fun y i => calls_less (fun x u => ?_) (h y)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun K r a b e => ⟨?_, ?_⟩⟩
  · rw [byteTerm, plain_same]; dsimp only [twin]; norm_num
  · cases x <;> first | rfl | cases u
  · exact (figure twin twin_fit).2.trans (by norm_num [twin])
  · unfold fixedPoint collision own moves
    dsimp only [twin]
    norm_num
  · unfold addedTerm own secrets
    dsimp only [Gains.counted, twin]
    norm_num
  · unfold rootTerm own secrets
    dsimp only [Gains.quantum, Gains.under, twin]
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (y := 1 / 2 ^ 120) ?_ ?_) zero_le_two) (by norm_num)) (root (y := 3 / 2 ^ 99) ?_ ?_))
      (mul_le_mul_of_nonneg_left (root (y := 1 / 2 ^ 111) ?_ ?_) zero_le_two)) ?_ <;> norm_num
  · unfold addedTerm
    refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (e _) (by norm_num))) le_rfl) ?_
    unfold own secrets
    dsimp only [Gains.quantum, Gains.under, twin]
    norm_num
  · unfold own moves
    dsimp only [Gains.quantum, Gains.under, twin]
    refine le_trans (pow_le_pow_left₀ (by positivity) (add_le_add (root (y := 1 / 2 ^ 191) ?_ ?_) (mul_le_mul_of_nonneg_left (root (y := 3 / 2 ^ 177) ?_ ?_) zero_le_two)) 2) ?_ <;> norm_num
  · refine le_trans (e _) ?_
    unfold own moves
    dsimp only [twin]
    norm_num
  · rw [sum_const, ps, nsmul_eq_mul]
    unfold own
    dsimp only [twin]
    norm_num
  · refine le_trans (b := (twin.n : ℝ) ^ 2 * (1 / 2 ^ 256 + 1 / 2 ^ 512) + 1 / 2 ^ 1900) (add_le_add (mul_le_mul_of_nonneg_left (add_le_add e le_rfl) (sq_nonneg _)) le_rfl) ?_
    dsimp only [twin]; norm_num
  · have a₀ : 0 ≤ K.fail := ENNReal.toReal_nonneg
    have b₀ : 0 ≤ K.clash := ENNReal.toReal_nonneg
    have up (k : ℕ) (c : r ≤ 2 ^ k) : Adaptive.OnBytes.placeTerms (kit (gear K twin) (pairs twin) r) + #(pairs twin) * r ^ 2 * K.clash ≤
        ((256 * 255 : ℕ) * 2 ^ k : ℝ) * (1 / 2 ^ 174) + ((256 * 255 : ℕ) * 2 ^ k : ℝ) ^ 2 * (1 / 2 ^ 255) + (256 * 255 : ℕ) * (2 ^ k) ^ 2 * (1 / 2 ^ 255) := by
      have c : (r : ℝ) ≤ 2 ^ k := by exact_mod_cast c
      show (#(pairs twin) * r : ℝ) * K.fail + (#(pairs twin) * r : ℝ) ^ 2 * K.clash + _ ≤ _
      rw [ps]
      gcongr
    exact ⟨fun c => (up 23 c).trans (by norm_num), fun c => (up 59 c).trans (by norm_num)⟩

/-! ## The moves of the network -/
section
variable {c : Threshold.Move (onBytes T K G) → Bool} {a b n : ℕ} (q : ∀ y, c (.oracle y) = false)
theorem calls_sum {Q : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ} {f : Fin n → Prog Q R α} {k : Fin n → ℕ} (u : ∀ i, Law.Calls c (f i) (k i)) : Law.Calls c (each n f) (∑ i, k i) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ, Fin.sum_univ_succ]; exact calls_add (u 0) fun _ => calls_add (m := 0) (ih fun i => u i.succ) fun _ => trivial
theorem calls_toEach {s : Finset (Party G)} {y : Party G → Bid} {k : Party G → ℕ} (u : ∀ i, (c (.step i 0 (.inr (y i)))).toNat ≤ k i) :
    Law.Calls c (toEach T K s y) (∑ i, k i) := calls_sum fun i => calls_ite ⟨u i, fun _ => trivial⟩ trivial
include q
theorem calls_look (p : Octets G α) : Law.Calls c (look T K p) 0 := by
  induction p with
  | ret a => trivial
  | draw r k ih => exact fun b _ => ih b
  | ask y k ih => exact ⟨by rw [q]; rfl, fun r => by rw [Nat.zero_sub]; exact ih r⟩
theorem calls_acting {p : Net T K G α} (u : Law.Calls c p n) (d) : Law.Calls c (p.serve (acting T K) d) n := by
  refine one_mul n ▸ Common.Threshold.Refused.Proof.calls_serve (fun y d => ?_) u d
  rw [one_mul]
  cases y with
  | corrupt i => exact Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  | step i run y =>
    rw [acting]; cases d i
    · exact ⟨le_rfl, fun _ => trivial⟩
    exact Law.calls_map.2 (Law.calls_mono (calls_look q _) (Nat.zero_le _))
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
variable (g : ∀ i p y, (c (.step i 0 (.inr (.feed p y)))).toNat ≤ a) (f : ∀ i, (c (.corrupt i)).toNat ≤ a) (r : ∀ j, (c (.ideal none j)).toNat ≤ a)
  (s : ∀ s p y (u : Party G → Option KeyInfo), Law.Calls c (toEach T K s fun i => .open p y 0 0 (u i)) b)
include g in
theorem calls_replying (p t s th common own) : Law.Calls c (replying T K p t s th common own) (a * G.n) := by
  have rows (l : List (Party G)) : Law.Calls c (l.mapM fun i => (·.read 0 64) <$> look T K (fn (xofIn "private" [own i]))) 0 := by
    induction l with
    | nil => trivial
    | cons i l ih => rw [List.mapM_cons]; exact calls_add (m := 0) (Law.calls_map.2 (calls_look q _)) fun _ => calls_add (m := 0) ih fun _ => trivial
  refine calls_le (Law.calls_map.2 (rows _)) (fun row => calls_add (calls_look q _) fun _ => calls_add (m := 0) (calls_toEach (k := fun _ => a) fun i => g ..) fun _ => trivial) ?_
  simp [mul_comm]
include g in
theorem calls_later (p t y n x) : Law.Calls c (turn T K p t y (n + 1) x) (a * G.n) := by
  cases n with
  | zero => exact calls_le (calls_look q _) (fun _ => calls_replying q g ..) (by omega)
  | succ n => exact calls_le (calls_look q _) (fun _ => calls_replying q g ..) (by omega)
omit q in
include f in
theorem calls_falls (F n) : Law.Calls c (falls T K F n) (a * G.n) :=
  Law.calls_map.2 (mul_comm a G.n ▸ calls_each fun i => calls_ite (Law.calls_map.2 ⟨f i, fun _ => trivial⟩) trivial)
include r in
theorem calls_cohort (ρ) : Law.Calls c (cohortOf T K ρ : Net T K G _) (a * G.n) :=
  calls_le (calls_each (n := a) fun j => ⟨r j, fun _ => trivial⟩) (fun _ => Law.calls_map.2 (calls_look q _)) (by rw [mul_comm]; omega)
include g f s in
theorem calls_turns (p t y F n₀) : ∀ n, Law.Calls c (turns T K p t y F n₀ (n + 1)) (b + a * G.n * (2 * n + 1))
  | 0 => calls_le (n := 0) trivial (fun _ => calls_add (calls_falls f ..) fun _ => Law.calls_map.2 (s ..)) (by omega)
  | n + 1 => calls_le (calls_turns p t y F n₀ n) (fun _ => calls_add (calls_falls f ..) fun _ => calls_later q g ..) (le_of_eq (by ring))
include g f r s in
attribute [local irreducible] turns turn in
theorem calls_all (F) : Law.Calls c (making T K F >>= moving T K F) (2 * b + 75 * (a * G.n)) := by
  refine calls_le (n := b + 58 * (a * G.n)) (m := b + 17 * (a * G.n)) (calls_acting q ?_ _) (fun x => Law.calls_map.2 (calls_acting q ?_ _)) (by omega)
  · exact calls_le (calls_cohort q r 0) (fun _ => calls_add (calls_turns q g f s _ _ _ _ _ 27) fun _ => calls_add (calls_falls f ..) fun _ =>
      calls_add (m := 0) (calls_later q g _ _ _ 27 _) fun _ => trivial) (by omega)
  · exact calls_le (calls_cohort q r 0) (fun _ => calls_add (calls_cohort q r 1) fun _ => calls_add (calls_look q _) fun _ => calls_turns q g f s _ _ _ _ _ 7) (by omega)
end
attribute [local irreducible] making moving in
theorem paced (F : Party G → Option ℕ) : Paced (G := G) (fun _ => making T K F >>= moving T K F) (77 * G.n) 2 := by
  refine ⟨fun _ => Law.calls_mono (calls_all (c := (!·.isOracle)) (a := 1) (b := G.n) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ => ?_) F) (by omega),
    fun _ i => Law.calls_mono (calls_all (a := 0) (b := 1) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ => ?_) F) (by omega)⟩
  · simpa using calls_toEach (c := (!·.isOracle)) (k := fun _ => 1) fun _ => le_rfl
  · simpa using calls_toEach (c := keyStart i) (k := fun j => if j = i then 1 else 0) fun j => by by_cases u : j = i <;> simp [keyStart, u, Bool.toNat_le]

/-! ## Chances above 0 -/
theorem full_support (o : Tables G) (z) : o z ∈ (Octet.law G z).support := by
  rcases z with z | f | x | x
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · cases f <;> exact PMF.mem_support_uniformOfFintype _
  · rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact PMF.mem_support_uniformOfFintype _
  · cases x <;> exact PMF.mem_support_uniformOfFintype _
theorem adv_pos {win : α → Board T K G → Octets G Prop} {A : Threshold.Adversary (onBytes T K G) α} {o : Tables G} {S h x a z}
    (m : (a, z) ∈ outcomes o (A (([], ()), fun _ => none)) (opening T K S h x)) (u : fixed o (win a z) = .pure True) : 0 < (modelOnBytes T K G).adv (.random (Octet.law G)) ∅ win A := by
  rw [Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full_support o)
    (MoulinMajority.Witness.walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, z), play_opening.2 ⟨S, h, x, m⟩, ?_⟩, by simp⟩
  dsimp only
  rw [u]; exact (PMF.mem_support_pure_iff ..).2 rfl
/-- A path on which the goal is reached gives a chance above 0. -/
theorem outright_pos {win : Goal (layered (gear K G)) α} {P} {A : Threshold.Adversary (onBytes T K G) α} {o : Tables G} {S h x a z}
    (m : (a, z) ∈ outcomes o (A (([], ()), fun _ => none)) (opening T K S h x)) (u : fixed o (judge T K win a z) = .pure True) (v : P z) : 0 < outright T K win P A ∧ 0 < reach T K win A :=
  ⟨adv_pos m (by rw [fixed_map, u, PMF.pure_map]; exact congrArg _ (eq_true ⟨trivial, v⟩)),
    adv_pos m (by rw [fixed_map, show fixed o ((win a (asRead z)).via _) = _ from u, PMF.pure_map]; exact congrArg _ (eq_true (.inl trivial)))⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
