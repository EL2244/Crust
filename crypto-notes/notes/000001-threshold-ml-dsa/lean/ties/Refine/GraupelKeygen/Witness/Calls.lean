import Refine.GraupelKeygen.Proof.Tests
import Refine.GraupelKeygen.Proof.RowsPure
import Refine.Graupel.Proof.HashTables
import Refine.Graupel.Statement.Hash
/-! # Calls that answer with zeros, but for the matrix and the weights of the claims -/
noncomputable section
namespace Refine.GraupelKeygen.Witness
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ count digit)
open Refine.GraupelFhe (Limbs)

abbrev noughts (n : ℕ) : Bytes := List.replicate n 0
/-- All answers are zero, but for the rows π of the matrix and the weights κ. No capsule is made or opened. -/
def quiet (π : ℕ → Stream) (κ : (c p : ℕ) → ℕ → ZMod p) : Outside where
  pub s := s ++ noughts 1504
  valid k := k.length = 1568
  enc _ _ := none
  dec _ _ := none
  committee _ _ _ := noughts 64
  pairHalf _ _ _ _ _ _ := noughts 32
  matrix _ := 0
  half _ _ _ _ := 0
  point _ _ _ _ _ _ := 0
  projection _ _ := π
  claim _ _ := κ
  forms _ _ := 0
  keyId _ := noughts 64
  storedKey _ _ _ _ := noughts 32
  record _ _ := noughts 64
  coinKey _ _ _ := noughts 32
  lockRow s _ _ _ _ := List.replicate (s.primes.length * s.count) 0
  mainRow _ _ _ _ _ s _ _ := List.replicate (s.primes.length * s.count) 0
  pull _ _ _ _ := ⟨0, 0, 0⟩
  load _ := .ok (noughts 64, noughts 784)

def empty (N : Usize) : Array U8 N := Array.repeat N 0#u8
@[simp] theorem bytes_empty (N : Usize) : bytes (empty N).val = noughts N.val := by simp [empty, bytes]; exact .inr rfl
def zeros (ty : UScalarTy) (n : ℕ) : Result (alloc.vec.Vec (UScalar ty)) := words ty (List.replicate n 0)
theorem small_fits {n : ℕ} (h : n < 2 ^ 32) : n ≤ Usize.max := by have := Usize.cMax_bound_concrete; scalar_tac
theorem zeros_spec (ty) {n : ℕ} (h : n < 2 ^ 32) : zeros ty n ⦃ v => nats v.val = List.replicate n 0 ⦄ :=
  words_spec ty _ (by simpa using small_fits h) fun x hx => by rw [List.eq_of_mem_replicate hx]; positivity
/-- Some value under P, if there is one. -/
def pick {α : Type} (P : α → Prop) : Result α := if h : ∃ a, P a then ok h.choose else fail .panic
theorem pick_spec {α : Type} {P : α → Prop} (h : ∃ a, P a) : pick P ⦃ a => P a ⦄ := by
  rw [pick, dif_pos h]; exact (spec_ok _).2 h.choose_spec
def hide {α : Type} (x : Result α) : Result (zeroize.Zeroizing α) := do let a ← x; ok ⟨a⟩
theorem hide_spec {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ a => P a ⦄) : hide x ⦃ z => P z.val ⦄ :=
  spec_bind h fun _ ha => (spec_ok _).2 ha

@[reducible] def still : moulin_unaided.Ext where
  hash _ := 0
  g _ _ := 0
  prf _ _ _ := 0
  shake256 _ := 0
  shake128 _ := 0
  ext_kem_public _ := fail .panic
  ext_encapsulate _ _ := fail .panic
  ext_decapsulate _ _ := fail .panic
@[reducible] def stillReshare : graupel_reshare.Ext where
  toExt := { Refine.Graupel.Hash.own with
    hash_matrix := fun _ => pick fun m => Refine.Graupel.IsMat m 0
    hash_key_id := fun _ => ok (empty _) }
  ext_public_key s := vec (bytes s.val ++ noughts 1504)
  ext_valid_key _ := fail .panic
  ext_encapsulate _ _ := fail .panic
  ext_decapsulate _ _ := fail .panic
  hash_committee _ _ _ := ok (empty _)
  hash_reshare_task _ := fail .panic
  hash_reshare_id _ _ _ := fail .panic
  hash_reshare_view _ _ := fail .panic
  hash_reshare_handle _ _ := fail .panic
  hash_reshare_weights _ _ _ := fail .panic
  hash_stored_pair_key _ _ _ _ := ok (empty _)
  hash_record _ _ := ok (empty _)
  hash_reshare_coin_key _ _ _ := ok ⟨empty _⟩
  hash_reshare_draw _ _ _ _ _ _ _ := fail .panic
  hash_pair_key_part _ _ _ _ _ _ := fail .panic
  hash_echo _ _ _ _ _ _ _ := fail .panic
  hash_reshare_point _ _ _ _ _ _ _ _ := fail .panic
@[reducible] def calm (π : ℕ → Stream) (κ : (c p : ℕ) → ℕ → ZMod p) : graupel_keygen.Ext where
  toGraupelReshare := stillReshare
  toMoulinUnaided := still
  ext_rows_in_order := pick fun v => List.Forall₂ RowIs v.val shapes
  hash_half _ _ _ _ n := hide (zeros _ n.val)
  ext_label k := vec (Wire.ascii (label k))
  ext_adjoint := ok ()
  hash_claim_weights _ _ c n p := hide (words _ (upTo n.val fun i => (κ c.val p.val i).val))
  ext_pull_back _ _ _ _ _ _ _ := do
    let a ← zeros _ 61440; let b ← zeros _ 61440; let c ← zeros _ 15360; let d ← zeros _ 4800; let e ← zeros _ 76800
    let f ← zeros _ 2816; let g ← zeros _ 128; ok ⟨a, b, c, d, e, f, g, 0#u64⟩
  graupel_keygen_ext_valid_key k := ok (decide (k.val.length = 1568))
  hash_pair_key_half _ _ _ _ _ _ := ok ⟨empty _⟩
  graupel_keygen_ext_decapsulate _ _ := ok none
  graupel_keygen_ext_encapsulate _ _ := ok none
  ext_dealer a b c d e := ok (a, b, c, d, e)
  ext_main_row _ r _ _ := zeros _ (r.primes.val.length * r.count.val)
  ext_lock_row r _ _ _ _ := zeros _ (r.primes.val.length * r.count.val)
  ext_trial _ := do let v ← vec (noughts 784); ok (.Ok (empty _, v))
  ext_table_hash _ := fail .panic
  hash_projection_row _ _ k _ := vec ((π k.val).first 15360)
  hash_form_weights _ _ n := hide (zeros _ n.val)
  hash_point _ _ _ _ _ _ _ := hide (zeros _ (6 * 15420))

variable (π : ℕ → Stream) (κ : (c p : ℕ) → ℕ → ZMod p)
theorem upTo_const {α : Type} (n) (a : α) : upTo n (fun _ => a) = List.replicate n a := by simp [upTo]
theorem exists_rows : ∀ l : List Shape, (∀ s ∈ l, s.number < 2 ^ 32 ∧ s.count < 2 ^ 32 ∧ s.primes.length < 2 ^ 32 ∧ ∀ p ∈ s.primes, p < 2 ^ 64) →
    ∃ v, List.Forall₂ RowIs v l
  | [], _ => ⟨[], .nil⟩
  | s :: l, h => by
    obtain ⟨v, hv⟩ := exists_rows l fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨a, b, c, d⟩ := h s List.mem_cons_self
    obtain ⟨p, -, hp⟩ := spec_imp_exists (words_spec .U64 s.primes (small_fits c) d)
    exact ⟨⟨s.kind, .ofNatCore s.number (by have := small_fits a; scalar_tac), p, .ofNatCore s.count (by have := small_fits b; scalar_tac)⟩ :: v,
      .cons ⟨rfl, by simp, hp, by simp⟩ hv⟩
theorem shape_of {s : Shape} (h : s ∈ shapes) : ∃ r < 72, s = shape r := by
  rw [shapes_eq] at h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
  exact ⟨r, List.mem_range.1 hr, rfl⟩
theorem zero_row {row s} (h : RowIs row s) (hs : s ∈ shapes) : zeros .U32 (row.primes.val.length * row.count.val) ⦃ v =>
    nats v.val = List.replicate (s.primes.length * s.count) 0 ∧ Formed s (nats v.val) ⦄ := by
  obtain ⟨r, hr, rfl⟩ := shape_of hs
  obtain ⟨-, a, -, b, c, -⟩ := shape_fine r hr
  have e : row.primes.val.length = (shape r).primes.length := by rw [← h.2.2.1, nats_length]
  have d : (shape r).count ≤ 61440 := by rw [c]; split <;> omega
  rw [e, h.2.2.2]
  refine spec_mono (zeros_spec _ (by nlinarith)) fun v hv => ⟨hv, by rw [hv, List.length_replicate], fun i hi k _ => ?_⟩
  have : (nats v.val).getD ((shape r).count * i + k) 0 = 0 := by rw [hv]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  rw [this, List.getD_eq_getElem _ _ hi]
  exact (chain_fine _ (List.mem_cons_of_mem _ (b _ (List.getElem_mem hi)))).1.pos
theorem below_zero {ty m n} {l : List (UScalar ty)} (h : nats l = List.replicate n 0) : Below m l (0 : Fin n → ZMod m) := by
  rw [Below, h]; simp [List.ofFn_const]

theorem pub_spec (s : Array U8 64#usize) : vec (bytes s.val ++ noughts 1504) ⦃ v => bytes v.val = bytes s.val ++ noughts 1504 ⦄ :=
  vec_spec _ (small_fits (by rw [List.length_append, bytes_length, List.length_replicate]; scalar_tac))
theorem first_spec (f : Stream) {n : ℕ} (h : n < 2 ^ 32) : vec (f.first n) ⦃ v => bytes v.val = f.first n ⦄ :=
  vec_spec _ (small_fits (by rwa [Stream.first, List.length_ofFn]))
theorem limbs_zero {v : List U32} {n} (hv : nats v = List.replicate (6 * n) 0) : Limbs n v 0 := by
  have hl : v.length = 6 * n := by simpa using congrArg List.length hv
  refine ⟨hl, fun i hi k hk => ?_⟩
  have hi' : n * i + k < v.length := by nlinarith
  have : v[n * i + k].val ∈ nats v := List.mem_map_of_mem (List.getElem_mem hi')
  rw [hv] at this
  rw [getElem!_pos v _ hi', List.eq_of_mem_replicate this, Pi.zero_apply, ZMod.val_zero, Nat.zero_mod]
theorem point_zero : hide (zeros .U32 (6 * 15420)) ⦃ v => Limbs 15420 v.val.val 0 ⦄ :=
  hide_spec (P := fun v => Limbs 15420 v.val 0) (spec_mono (zeros_spec _ (by norm_num)) fun _ hv => limbs_zero hv)
theorem lawful (w : Wide) : @Lawful (calm π κ) (quiet π κ) := by
  letI := calm π κ
  refine ⟨w, ⟨pub_spec, fun k => (spec_ok _).2 (by simp [quiet]), fun _ _ => (spec_ok _).2 rfl,
    fun _ _ => (spec_ok _).2 (by simp only [quiet, Option.map_none]), fun _ h => h, fun _ _ _ h => nomatch h⟩, ⟨fun _ _ _ _ _ => (spec_ok _).2 (bytes_empty _),
    fun _ _ _ _ _ _ _ _ _ _ _ => (spec_ok _).2 (bytes_empty _), fun _ => pick_spec ⟨_, Refine.Graupel.Hash.isMat 0⟩,
    fun _ _ _ _ n _ _ _ _ hn => hide_spec (spec_mono (zeros_spec _ (by omega)) fun v hv => hv.trans (by simp [quiet, upTo_const])),
    fun _ _ _ k _ _ _ _ _ => by
      simp only [hash.projection_row, quiet]; exact first_spec (π k.val) (by norm_num),
    fun _ _ _ c n p _ _ _ hn hp => hide_spec (words_spec _ _ (small_fits (by simp; omega)) fun x hx => ?_),
    fun _ _ _ n _ _ hn => hide_spec (spec_mono (zeros_spec _ (by omega)) fun v hv => hv.trans (by simp [quiet, upTo, Pi.zero_def])),
    fun _ _ => (spec_ok _).2 (bytes_empty _), fun _ _ _ _ _ _ _ => (spec_ok _).2 (bytes_empty _),
    fun _ _ _ _ => (spec_ok _).2 (bytes_empty _), fun _ _ _ _ => (spec_ok _).2 (bytes_empty _)⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp only [hash.point, quiet]; exact point_zero,
    ⟨pick_spec ?_, fun k => vec_spec _ (small_fits (by cases k <;> decide)), fun row s _ _ _ _ h hs _ _ _ _ _ => zero_row h hs,
      fun _ _ _ _ _ _ _ _ _ _ => (spec_ok _).2 fun row r _ _ h hr _ _ => zero_row h (List.mem_of_mem_drop hr),
      (spec_ok _).2 fun l _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_, fun y _ => ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, -, h2⟩ := chain_fine _ hp
    have : NeZero p.val := ⟨h1.pos.ne'⟩
    exact (ZMod.val_lt _).trans (h2.trans (by decide))
  · obtain ⟨v, hv⟩ := exists_rows shapes fun s hs => by
      obtain ⟨r, hr, rfl⟩ := shape_of hs
      obtain ⟨-, a, b, c, d, -⟩ := shape_fine r hr
      exact ⟨by omega, by rw [d]; split <;> omega, by omega,
        fun p hp => (chain_fine _ (List.mem_cons_of_mem _ (c p hp))).2.2.trans (by norm_num)⟩
    exact ⟨.from v (small_fits (by rw [hv.length_eq, shapes_length]; norm_num)), by simpa using hv⟩
  · refine spec_bind (zeros_spec _ (by norm_num)) fun a ha => spec_bind (zeros_spec _ (by norm_num)) fun b hb =>
      spec_bind (zeros_spec _ (by norm_num)) fun c hc => spec_bind (zeros_spec _ (by norm_num)) fun d hd =>
      spec_bind (zeros_spec _ (by norm_num)) fun e he => spec_bind (zeros_spec _ (by norm_num)) fun f hf =>
      spec_bind (zeros_spec _ (by norm_num)) fun g hg => (spec_ok _).2 ⟨?_, below_zero ?_, below_zero hg, by simp [quiet]⟩
    · simp only [List.map_cons, List.map_nil, ← nats_length (ty := .U64), ha, hb, hc, hd, he, hf, List.length_replicate]
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, nats_append, ha, hb, hc, hd, he, hf, List.append_nil,
        List.replicate_append_replicate]
  · exact spec_bind (vec_spec _ (small_fits (by simp))) fun v hv => (spec_ok _).2 ⟨bytes_empty _, hv⟩
theorem weighs (v : Public) : Weighs (quiet π κ) v ⟨0, 0⟩ := fun _ _ _ => by simp [quiet]

/-! ## Answers to any coins -/
def swap : Fin 4 → Fin 4 := ![0, 2, 1, 3]
def rowsOf (c : Coins') (k i : ℕ) : Fin 256 :=
  let d (j : ℕ) := (swap (c.1 (.ofNat 512 k) (.ofNat 61440 (4 * i + j)))).val
  .ofNat 256 (d 0 + 4 * d 1 + 16 * d 2 + 64 * d 3)
def rank (l : Fin 34) (b : Fin 55) : ℕ := #{i | i < b ∧ l ∈ holds i}
def weightsOf (c : Coins') (n p i : ℕ) : ZMod p := ((match target n with
  | .rows l => if h : n - onRows l 0 < count l then let w := c.2.1 l ⟨_, h⟩
      if h' : ∃ b, l ∈ holds b ∧ rank l b = i then (w.1 h'.choose).val else (w.2 (.ofNat 512 (i - #{i | l ∈ holds i}))).val else 0
  | .key => (c.2.2.1 (.ofNat 6 (n - 182)) (.ofNat 1536 i)).val
  | .shares l => (c.2.2.2 l (.ofNat 10 (n - 188 - 10 * l)) (.ofNat 15360 i)).val : ℕ) : ZMod p)
theorem rank_lt {l : Fin 34} {a b : Fin 55} (h : a < b) (ha : l ∈ holds a) : rank l a < rank l b :=
  card_lt_card ⟨fun i hi => by simp only [mem_filter, mem_univ, true_and] at *; exact ⟨hi.1.trans h, hi.2⟩,
    fun hs => by simpa using hs (show a ∈ _ by simp only [mem_filter, mem_univ, true_and]; exact ⟨h, ha⟩)⟩
theorem rank_all {l : Fin 34} {a : Fin 55} (ha : l ∈ holds a) : rank l a < #{i | l ∈ holds i} :=
  card_lt_card ⟨fun i hi => by simp only [mem_filter, mem_univ, true_and] at *; exact hi.2,
    fun hs => by simpa using hs (show a ∈ _ by simp only [mem_filter, mem_univ, true_and]; exact ha)⟩
theorem ofNat_val {n} [NeZero n] (i : Fin n) : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.2)
theorem digit4 : ∀ a b c d : Fin 4, ∀ j < 4, ![0, 2, 1, 3] (Fin.ofNat 4 (((swap a).val + 4 * (swap b).val + 16 * (swap c).val + 64 * (swap d).val) % 256 / 4 ^ j)) =
    ([a, b, c, d].getD j 0 : Fin 4) := by decide +kernel
theorem answers (c : Coins') (v : Public) : Answers (quiet (rowsOf c) (weightsOf c)) v c := by
  refine ⟨?_, fun l k => ?_, fun k r => ?_, fun l k j => ?_⟩
  · funext k i
    have hi := i.2
    refine (digit4 _ _ _ _ (i.val % 4) (Nat.mod_lt _ (by norm_num))).trans ?_
    have e (j) (h : i.val % 4 = j) : Fin.ofNat 61440 (4 * (i.val / 4) + j) = i := Fin.ext (by simp only [Fin.val_ofNat]; omega)
    obtain h | h | h | h : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    all_goals simp only [h, e _ h, ofNat_val, List.getD_cons_zero, List.getD_cons_succ]
  · have e := (Join.target_rows l k k.2).1
    have s : onRows l k - onRows l 0 = k := by unfold onRows; omega
    have h : onRows l k - onRows l 0 < count l := by rw [s]; exact k.2
    have k' : (⟨_, h⟩ : Fin (count l)) = k := Fin.ext s
    refine ⟨fun b hb => ?_, funext fun r => ?_⟩
    · have h' : ∃ a, l ∈ holds a ∧ rank l a = rank l b := ⟨b, hb, rfl⟩
      have : h'.choose = b := by
        obtain ⟨h1, h2⟩ := h'.choose_spec
        by_contra ne
        rcases lt_or_gt_of_ne ne with x | x
        · exact (rank_lt x h1).ne h2
        · exact (rank_lt x hb).ne' h2
      rw [Public.alpha, if_pos hb]
      show weightsOf c _ _ (rank l b) = _
      simp only [weightsOf, e, dif_pos h, dif_pos h', this, k', ZMod.natCast_zmod_val]
    · have h' : ¬ ∃ a, l ∈ holds a ∧ rank l a = #{i | l ∈ holds i} + r := fun ⟨a, h1, h2⟩ => by have := rank_all h1; omega
      show weightsOf c _ _ _ = _
      simp only [weightsOf, e, dif_pos h, dif_neg h', k', Nat.add_sub_cancel_left, ofNat_val, ZMod.natCast_zmod_val]
  · show weightsOf c _ _ _ = _
    simp only [weightsOf, Join.target_key k k.2, Nat.add_sub_cancel_left, ofNat_val, ZMod.natCast_zmod_val]
  · show weightsOf c _ _ _ = _
    simp only [weightsOf, Join.target_shares l k k.2, show 188 + 10 * l.val + k.val - 188 - 10 * l.val = k by omega, ofNat_val,
      ZMod.natCast_zmod_val]

/-! ## The tests on zeros -/
abbrev hush : Outside := quiet 0 0
theorem bits_hush (v : Public) : v.bits hush = 0 := by funext k i; simp [Public.bits, quiet]
theorem entry_hush (v : Public) (k i) : v.entry hush k i = 0 := by simp [Public.entry, bits_hush, Projection.ternary]
theorem drawn_hush (v : Public) (c p) : v.drawn hush c p = 0 := rfl
theorem total_hush (v : Public) (c k) : (v.weigh hush c k).2 = 0 := by
  cases k <;> simp only [Public.weigh, Public.beta, drawn_hush, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, zero_sub, neg_eq_zero]
  rfl
/-- All values from place a on are 0. -/
def Blank (a : ℕ) (x : List Fp) : Prop := ∀ i, a ≤ i → x.getD i 0 = 0
theorem getD_replicate {α : Type} (n i) (a : α) : (List.replicate n a).getD i a = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem Blank.drop {a n x} (h : Blank a x) (hn : a ≤ n) : Blank 0 (x.drop n) := fun i _ => by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, h _ (by omega)]
theorem Blank.mem {x} (h : Blank 0 x) : ∀ y ∈ x, y = 0 := fun y hy => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  rw [← List.getD_eq_getElem _ 0 hi, h i (Nat.zero_le _)]
theorem joinedAt_blank {J} (h : Blank 0 J) (c) : Public.joinedAt J c = 0 := by
  simp only [Public.joinedAt, Graupel.Keygen.Checks.joined, h _ (Nat.zero_le _), ZMod.valMinAbs_zero, mul_zero, sum_const_zero]
theorem short_blank {x} (h : Blank 2 x) (T : ℕ) {a} (ha : 2 ≤ a) (b) : Public.Short T x a b := by
  simp only [Public.Short, Graupel.Keygen.Checks.lenSq, h _ (Nat.le_add_right_of_le ha), ZMod.valMinAbs_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero]
  positivity
theorem k1_zero {v : Public} (h : v.shown = 0) (T : ℕ) : v.K1 T := fun b => by
  simp only [h, Graupel.Keygen.Checks.lenSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero]
  positivity
theorem k4_blank (v : Public) {J} (h : Blank 0 J) (T : ℕ) : v.K4 hush T J :=
  ⟨fun y hy => by rw [h.mem y hy, ZMod.valMinAbs_zero]; positivity, fun c _ => by rw [joinedAt_blank h, total_hush, Int.cast_zero]⟩
theorem k5_blank (v : Public) {J} (h : Blank 0 J) (T N : ℕ) {y} (hy : ∀ i l k, y i l k = 0) : v.K5 hush T N J y := fun l k _ =>
  ⟨0, by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _, by simp [joinedAt_blank h, drawn_hush], fun i _ => by simp [hy]⟩
theorem listed_hush (v : Public) (l k) : v.listed hush 0 l k = 0 := by simp [Public.listed, drawn_hush]
end Refine.GraupelKeygen.Witness
