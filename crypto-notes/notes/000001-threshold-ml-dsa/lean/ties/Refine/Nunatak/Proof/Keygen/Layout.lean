import Refine.Nunatak.Proof.Keygen.Bodies
import Refine.Nunatak.Proof.Check.Parts
import Refine.Nunatak.Statement.Import
import Rust.Std.Spec
/-! # Lengths and places of key generation's messages -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
  Nunatak.Engine.Keygen
open nunatak (Abort)

/-! ## Constants -/

theorem eq_ok {x : Result Usize} {n : Usize} (h : x ⦃ y => y.val = n.val ⦄) : x = ok n := by
  obtain ⟨y, e, v⟩ := spec_imp_exists h
  rw [e, UScalar.eq_of_val_eq v]
theorem s1_len : nunatak.keygen.S1_LEN = ok 1280#usize := eq_ok (by
  unfold nunatak.keygen.S1_LEN nunatak.params.L; step*)
theorem s2_len : nunatak.keygen.S2_LEN = ok 1536#usize := eq_ok (by
  unfold nunatak.keygen.S2_LEN nunatak.params.K; step*)
theorem coeffs_len : nunatak.keygen.COEFFS = ok 2816#usize := eq_ok (by
  unfold nunatak.keygen.COEFFS; rw [s1_len, s2_len]; step*)
theorem digits_len : nunatak.keygen.DIGITS = ok 5632#usize := eq_ok (by
  unfold nunatak.keygen.DIGITS; rw [coeffs_len]; step*)
theorem dealt_len : nunatak.keygen.DEALT = ok 11264#usize := eq_ok (by
  unfold nunatak.keygen.DEALT; rw [digits_len]; step*)
theorem chain_len : nunatak.keygen.CHAIN = ok 384#usize := eq_ok (by
  unfold nunatak.keygen.CHAIN nunatak.params.LEVELS nunatak.keygen.DIGEST; step*)
theorem fq_len : nunatak.field.Fq11.Insts.NunatakFieldFieldU32.BYTES = ok 33#usize := eq_ok (by
  unfold nunatak.field.Fq11.Insts.NunatakFieldFieldU32.BYTES nunatak.field.DEGREE; step*)
theorem coins_len : nunatak.keygen.COINS = ok 581#usize := eq_ok (by
  unfold nunatak.keygen.COINS nunatak.params.LEVELS; rw [chain_len, fq_len]; step*)
theorem final_len : nunatak.keygen.FINAL = ok 99#usize := eq_ok (by
  unfold nunatak.keygen.FINAL; rw [fq_len]; step*)
theorem tag_len : nunatak.keygen.TAG = 32#usize := by unfold nunatak.keygen.TAG; rfl
theorem held_len : nunatak.keygen.HELD = 64#usize := by unfold nunatak.keygen.HELD; rfl
theorem echo_len : nunatak.keygen.ECHO = 64#usize := by unfold nunatak.keygen.ECHO; rfl
theorem seal_len : nunatak.keygen.SEAL = 64#usize := by unfold nunatak.keygen.SEAL; rfl
theorem nonce_size : nunatak.keygen.NONCE = 32#usize := by unfold nunatak.keygen.NONCE; rfl
theorem digest_len : nunatak.keygen.DIGEST = 64#usize := by unfold nunatak.keygen.DIGEST; rfl
theorem levels_num : nunatak.params.LEVELS = 5#usize := by unfold nunatak.params.LEVELS; rfl
theorem lanes_num : nunatak.params.LANES = 16#usize := by unfold nunatak.params.LANES; rfl

theorem packed_val (n : Usize) (h : n.val ≤ 2 ^ 20) : nunatak.keygen.packed n ⦃ m => m.val = n.val / 256 * 736 ⦄ := by
  unfold nunatak.keygen.packed nunatak.keygen.PACKED
  step*
theorem packed_t : nunatak.keygen.packed 1536#usize = ok 4416#usize := eq_ok (packed_val _ (by simp))
theorem packed_pair : nunatak.keygen.packed 2816#usize = ok 8096#usize := eq_ok (packed_val _ (by simp))
theorem packed_dealt : nunatak.keygen.packed 11264#usize = ok 32384#usize := eq_ok (packed_val _ (by simp))

/-! ## The shapes of the proofs -/

theorem slots_spec (p : Usize) (P : Fin 3) (h : p.val = P) : nunatak.keygen.slots p ⦃ n => n.val = (shape P).sum ⦄ := by
  unfold nunatak.keygen.slots
  rw [shape_sum, dealt_len, coeffs_len, lanes_num]
  have : p = 0#usize ↔ P = 0 := ⟨fun e => Fin.ext (by rw [← h, e]; rfl), fun e => UScalar.eq_of_val_eq (by rw [h, e]; rfl)⟩
  by_cases e : P = 0
  · rw [if_pos (this.2 e), if_pos e]; step*
  · rw [if_neg (mt this.1 e), if_neg e]; step*
theorem level_sizes_spec (p : Usize) (P : Fin 3) (h : p.val = P) :
    nunatak.keygen.level_sizes p ⦃ a => ∀ k < 5, (a.val[k]!).val = 33 * levelCount P k ⦄ := by
  unfold nunatak.keygen.level_sizes
  step with slots_spec p P h as ⟨n, hn⟩
  have cap : n.val ≤ 2 ^ 24 := by rw [hn, shape_sum]; split <;> norm_num
  step with Check.sent_spec n cap as ⟨v, hv⟩
  rw [hn] at hv
  have len : v.val.length = 5 := by simpa using congrArg List.length hv
  unfold nunatak.keygen.level_sizes_loop
  rw [levels_num]
  refine spec_mono (fill_loop _ (fun k (y : Usize) => y.val = 33 * levelCount P k) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (by simp) hk
  · intro i it it' x _ hi e _ _
    have hi : i.val < 5 := hi
    have c := levelCount_le P hi
    have g : (v.val[i.val]'(by omega)).val = levelCount P i.val := by
      have := congrArg (·[i.val]?) hv
      simpa [nats, len, hi, levelCount] using this
    simp only [nunatak.keygen.level_sizes_loop.body, e, bind_tc_ok, fq_len]
    step*
  · intro it it' x e
    simp [nunatak.keygen.level_sizes_loop.body, e]
theorem levels_len_spec (p : Usize) (P : Fin 3) (h : p.val = P) :
    nunatak.keygen.levels_len p ⦃ n => n.val = levelsLength P ⦄ := by
  unfold nunatak.keygen.levels_len
  step with level_sizes_spec p P h as ⟨a, ha⟩
  unfold nunatak.keygen.levels_len_loop
  rw [levels_num]
  refine index_loop _ (fun k (s : Usize) => s.val = levelPlace P k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < 5 := hi
    have := levelPlace_mono P (show i.val + 1 ≤ 5 by omega)
    have l := levelsLength_eq P
    have b := ha i.val hi
    have top : levelPlace P 5 ≤ 2145 := by rw [← levelsLength, l]; split <;> omega
    rw [levelPlace_succ] at this ⊢
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi), Option.getD_some] at b
    simp only [nunatak.keygen.levels_len_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    have : y.val = 33 * levelCount P i.val := hy ▸ b
    step as ⟨z, hz⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' s e hs
    simpa [nunatak.keygen.levels_len_loop.body, e, levelsLength] using hs
theorem levels_len_dealer : nunatak.keygen.levels_len 0#usize = ok 2145#usize :=
  eq_ok (spec_mono (levels_len_spec _ 0 rfl) fun _ e => e.trans levelsLength_zero)
theorem levels_len_first : nunatak.keygen.levels_len 1#usize = ok 1683#usize :=
  eq_ok (spec_mono (levels_len_spec _ 1 rfl) fun _ e => e.trans levelsLength_one)
theorem levels_len_second : nunatak.keygen.levels_len 2#usize = ok 1683#usize :=
  eq_ok (spec_mono (levels_len_spec _ 2 rfl) fun _ e => e.trans levelsLength_two)
theorem shape_loop_spec (n : Usize) (each : U32) : nunatak.keygen.shape_loop ⟨0#usize, n⟩ (alloc.vec.Vec.new U32) each
    ⦃ v => v.val = List.replicate n.val each ⦄ := by
  unfold nunatak.keygen.shape_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val = List.replicate k each) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    simp only [nunatak.keygen.shape_loop.body, e, bind_tc_ok]
    have : v.val.length < Usize.max := by rw [hv, List.length_replicate]; scalar_tac
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, hv, List.replicate_succ']⟩
  · intro it it' v e hv
    simpa [nunatak.keygen.shape_loop.body, e] using hv
theorem shape_spec (p : Usize) (P : Fin 3) (h : p.val = P) : nunatak.keygen.shape p ⦃ s => Check.products s = shape P ⦄ := by
  unfold nunatak.keygen.shape
  have a : (11264#usize / 16#usize : Result Usize) = ok 704#usize := eq_ok (by step*)
  have b : (2816#usize / 16#usize : Result Usize) = ok 176#usize := eq_ok (by step*)
  rw [dealt_len, coeffs_len, lanes_num]
  simp only [bind_tc_ok, a, b]
  by_cases e : p = 0#usize
  · obtain rfl : P = 0 := Fin.ext (by rw [← h, e]; rfl)
    rw [if_pos e]
    simp only [bind_tc_ok]
    step with shape_loop_spec as ⟨v, hv⟩
    rw [Check.products, hv, nats, List.map_replicate]; rfl
  · rw [if_neg e]
    simp only [bind_tc_ok]
    step with shape_loop_spec as ⟨v, hv⟩
    have : shape P = List.replicate 176 4 := by
      fin_cases P
      exacts [absurd (UScalar.eq_of_val_eq h) e, rfl, rfl]
    rw [Check.products, hv, nats, List.map_replicate, this]; rfl

/-! ## Parties -/

theorem usize_iff {a b : Usize} {i j : Party} (ha : a.val = i) (hb : b.val = j) : a = b ↔ i = j :=
  ⟨fun e => Fin.ext (by rw [← ha, ← hb, e]), fun e => UScalar.eq_of_val_eq (by rw [ha, hb, e])⟩
variable {roles : nunatak.Roles} {ρ : Roles} {i j : Party} {a b : Usize}
/-- The prover of proof P, its first verifier and its second. -/
theorem parties_spec (hρ : IsRoles roles ρ) (p : Usize) (P : Fin 3) (h : p.val = P) :
    nunatak.keygen.parties roles p ⦃ x y z => x.val = ρ P ∧ y.val = ρ (if P = 0 then 1 else 0) ∧
      z.val = ρ (if P = 2 then 1 else 2) ⦄ := by
  obtain ⟨d, f, s⟩ := hρ
  unfold nunatak.keygen.parties
  rw [h]
  fin_cases P <;> simp [d, f, s]
theorem last_step_eq : nunatak.keygen.last_step (.Generate roles) = ok 9#usize := rfl
theorem signer_eq (hρ : IsRoles roles ρ) (ha : a.val = i) :
    nunatak.keygen.signer (.Generate roles) a = ok (decide (i ≠ ρ 0)) := by
  simp only [nunatak.keygen.signer, ne_eq, ← usize_iff ha hρ.1]
  by_cases e : a = roles.dealer <;> simp [e]
theorem carries_held_eq (hρ : IsRoles roles ρ) (ha : a.val = i) (hb : b.val = j) (r : Usize) :
    nunatak.keygen.carries_held (.Generate roles) r a b =
      ok (decide (r.val = 2 ∧ i = ρ 1 ∧ j = ρ 2 ∨ r.val = 3 ∧ i = ρ 2 ∧ j = ρ 1)) := by
  have two : r = 2#usize ↔ r.val = 2 := ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  have three : r = 3#usize ↔ r.val = 3 := ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  simp only [nunatak.keygen.carries_held, two, three, usize_iff ha hρ.2.1, usize_iff ha hρ.2.2, usize_iff hb hρ.2.1,
    usize_iff hb hρ.2.2]
  split_ifs <;> simp_all
theorem between_eq (a b x y : Usize) :
    nunatak.keygen.between a b x y = ok (decide (a = x ∧ b = y ∨ a = y ∧ b = x)) := by
  unfold nunatak.keygen.between
  split_ifs <;> simp_all
theorem final_of_spec (hρ : IsRoles roles ρ) (ha : a.val = i) (hb : b.val = j) (h : i ≠ j) (r : Usize) :
    nunatak.keygen.final_of (.Generate roles) r a b ⦃ o =>
      o.map (·.val) = (finalOf r.val (ρ.symm i) (ρ.symm j)).map (·.val) ⦄ := by
  have three : r = 3#usize ↔ r.val = 3 := ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  have four : r = 4#usize ↔ r.val = 4 := ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  simp only [nunatak.keygen.final_of, between_eq, three, four, usize_iff ha hρ.1, usize_iff ha hρ.2.1, usize_iff ha hρ.2.2,
    usize_iff hb hρ.1, usize_iff hb hρ.2.1, usize_iff hb hρ.2.2, bind_tc_ok, decide_eq_true_eq, finalOf,
    ← Equiv.symm_apply_eq]
  have n : ρ.symm i ≠ ρ.symm j := ρ.symm.injective.ne h
  generalize ρ.symm i = x at *
  generalize ρ.symm j = y at *
  by_cases e₃ : r.val = 3
  · fin_cases x <;> fin_cases y <;> simp_all
  · by_cases e₄ : r.val = 4 <;> fin_cases x <;> fin_cases y <;> simp_all
theorem this_round_spec (r : Usize) (x : Slice U8) : nunatak.keygen.this_round r x ⦃ y =>
    y = true ↔ if r.val = 0 then bytes x.val = [] else (bytes x.val).head?.map Fin.val = some r.val ⦄ := by
  have zero : r = 0#usize ↔ r.val = 0 := ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  have em : core.slice.Slice.is_empty x = ok (decide (x.val = [])) := by simp [core.slice.Slice.is_empty]
  unfold nunatak.keygen.this_round
  simp only [zero, em, bind_tc_ok]
  cases o : x.val with
  | nil => split <;> simp
  | cons y l =>
    split
    · simp
    · rw [if_neg (by simp)]
      have l0 : 0 < x.val.length := by simp [o]
      step as ⟨z, hz⟩
      step as ⟨w, hw⟩
      simp only [o, List.getElem_cons_zero] at hz
      simp only [decide_eq_true_eq, bytes_cons, List.head?_cons, Option.map_some, byte_val, Option.some.injEq]
      rw [← hz]
      have : w.val = z.val := by rw [hw]; simp
      exact ⟨fun e => by rw [← e, this], fun e => UScalar.eq_of_val_eq (this.trans e)⟩

/-! ## Lengths -/

theorem party_succ (j : Party) : (j + 1).val = (j.val + 1) % 3 := Fin.val_add j 1
theorem opened_t_spec (ha : a.val = i) (hb : b.val = j) : nunatak.keygen.opened_t a b ⦃ n => n.val = openedT i j ⦄ := by
  unfold nunatak.keygen.opened_t openedT
  have := j.2
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  have e : a = d ↔ i = j + 1 := usize_iff ha (by rw [hd, hc, hb, party_succ])
  simp only [e, s2_len, bind_tc_ok, packed_t, tag_len]
  split <;> simp
theorem generated_spec (hρ : IsRoles roles ρ) (ha : a.val = i) (hb : b.val = j) (h : i ≠ j) (r : Usize) (two : 2 ≤ r.val) :
    nunatak.keygen.generated roles r a b ⦃ n => n.val = bodyLength ρ r.val i j ⦄ := by
  have x : ∀ u v : Usize, (u != v) = true ↔ ¬ u = v := fun u v => by simp
  have n₁ := ρ.injective.ne (by decide : (0 : Role) ≠ 1)
  have n₂ := ρ.injective.ne (by decide : (0 : Role) ≠ 2)
  have n₃ := ρ.injective.ne (by decide : (1 : Role) ≠ 2)
  have all : i = ρ 0 ∨ i = ρ 1 ∨ i = ρ 2 := by
    obtain ⟨k, rfl⟩ := ρ.surjective i
    fin_cases k <;> simp
  have o := opened_t_spec ha hb
  have o' : openedT i j ≤ 4416 := by unfold openedT; split <;> omega
  have a₁ : (32384#usize + 2145#usize : Result Usize) = ok 34529#usize := eq_ok (by step*)
  have a₂ : (64#usize + 8096#usize : Result Usize) = ok 8160#usize := eq_ok (by step*)
  have a₃ : (8160#usize + 1683#usize : Result Usize) = ok 9843#usize := eq_ok (by step*)
  have a₄ : (384#usize + 99#usize : Result Usize) = ok 483#usize := eq_ok (by step*)
  have a₅ : (9843#usize + 99#usize : Result Usize) = ok 9942#usize := eq_ok (by step*)
  have a₆ : (64#usize + 64#usize : Result Usize) = ok 128#usize := eq_ok (by step*)
  unfold nunatak.keygen.generated bodyLength
  simp only [x, usize_iff ha hρ.1, usize_iff ha hρ.2.1, usize_iff ha hρ.2.2, usize_iff hb hρ.1, usize_iff hb hρ.2.2,
    dealt_len, coeffs_len, chain_len, final_len, tag_len, held_len, echo_len, seal_len, bind_tc_ok, packed_dealt, packed_pair,
    levels_len_dealer, levels_len_first, levels_len_second, if_neg h, levelsLength_zero, levelsLength_one]
  simp only [a₁, a₂, a₃, a₄, a₅, a₆, bind_tc_ok]
  generalize r.val = k at *
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨m, rfl⟩ :
      k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ ∃ m, k = m + 9 := by
    by_cases 9 ≤ k
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨k - 9, by omega⟩))))))
    · omega
  · rcases all with rfl | rfl | rfl <;> by_cases e : j = ρ 2 <;> simp [n₁, n₂, n₃, n₁.symm, n₂.symm, n₃.symm, e]
  · by_cases e : i = ρ 2 <;> by_cases e' : j = ρ 0 <;> by_cases e'' : j = ρ 2 <;> simp [e, e', e'', n₂, n₂.symm]
  · by_cases e : i = ρ 2 <;> by_cases e' : j = ρ 2 <;> simp [e, e']
  · by_cases e : i = ρ 0 <;> simp [e]
  · show (if i = ρ 0 then nunatak.keygen.opened_t a b >>= fun n => 32#usize + n else ok 0#usize) ⦃ n =>
      n.val = if i = ρ 0 then 32 + openedT i j else 0 ⦄
    split
    · step with o as ⟨n, hn⟩
      step*
    · simp
  · show (if ¬ i = ρ 0 then nunatak.keygen.opened_t a b else ok 0#usize) ⦃ n => n.val = if i ≠ ρ 0 then openedT i j else 0 ⦄
    split
    exacts [o, by simp]
  · simp
  · exact (spec_ok _).2 rfl
/-- What the proofs on lengths need of a job. -/
structure Lengths [nunatak.Ext] (job : nunatak.keygen.Job) (length : ℕ → Party → Party → ℕ) (last : ℕ) : Prop where
  spec : ∀ r i j : Usize, nunatak.keygen.length job r i j ⦃ n => n.val = between length r.val i.val j.val ⦄
  small : ∀ r i j, length r i j ≤ 2 ^ 16
  broadcast : ∀ r < 2, ∀ i j, length r i j ≤ length r i (i + 1)
  last : ∃ n, nunatak.keygen.last_step job = ok n ∧ n.val = last ∧ last ≤ 9
theorem between_party (length : ℕ → Party → Party → ℕ) (r : ℕ) (i j : Party) : between length r i.val j.val = length r i j :=
  dif_pos ⟨i.2, j.2⟩
theorem bodyLength_le (ρ : Roles) (r : ℕ) (i j : Party) : bodyLength ρ r i j ≤ 40000 := by
  have := i.2
  unfold bodyLength openedT
  simp only [levelsLength_zero, levelsLength_one]
  split
  · omega
  · split <;> (try split_ifs) <;> omega
variable [nunatak.Ext]
/-- The lengths of ML-KEM's keys and ciphertexts. -/
abbrev Sizes : Prop := nunatak.ext.EK_LEN = ok 1568#usize ∧ nunatak.ext.CT_LEN = ok 1568#usize
/-- The bodies of an import. -/
def importBody (r : ℕ) (i j : Party) : ℕ :=
  if i = j then 0 else match r with
  | 0 => 32 + (2 - i.val) * 1568
  | 1 => i.val * 1568
  | 2 => openedT i j
  | 3 => 128
  | _ => 0
theorem body_spec (S : Sizes) {job : nunatak.keygen.Job} {f : ℕ → Party → Party → ℕ}
    (hj : job = .Import ∧ f = importBody ∨ ∃ roles ρ, job = .Generate roles ∧ IsRoles roles ρ ∧ f = bodyLength ρ) (r a b : Usize) :
    nunatak.keygen.body job r a b ⦃ n => n.val = between f r.val a.val b.val ⦄ := by
  unfold nunatak.keygen.body
  by_cases ha : a > 2#usize
  · rw [if_pos ha, between, dif_neg (by scalar_tac)]; simp
  by_cases hb : b > 2#usize
  · rw [if_neg ha, if_pos hb, between, dif_neg (by scalar_tac)]; simp
  obtain ⟨i, hi⟩ : ∃ i : Party, a.val = i := ⟨⟨a.val, by scalar_tac⟩, rfl⟩
  obtain ⟨j, hj'⟩ : ∃ j : Party, b.val = j := ⟨⟨b.val, by scalar_tac⟩, rfl⟩
  rw [if_neg ha, if_neg hb, hi, hj', between_party]
  have := i.2
  simp only [usize_iff hi hj', S.1, S.2, nonce_size, echo_len, seal_len, bind_tc_ok]
  by_cases e : i = j
  · rw [if_pos e]
    rcases hj with ⟨-, rfl⟩ | ⟨_, _, -, -, rfl⟩ <;> simp [importBody, bodyLength, e]
  rw [if_neg e]
  rcases hj with ⟨rfl, rfl⟩ | ⟨roles, ρ, rfl, hρ, rfl⟩
  · unfold importBody
    rw [if_neg e]
    split
    · rename_i c; simp only [c]; step*
    · rename_i c; simp only [c]; step*
    · rename_i c; simp only [c]; exact opened_t_spec hi hj'
    · rename_i c; simp only [c]; step*
    · exact (spec_ok _).2 (by split <;> first | rfl | contradiction)
  · split
    · rename_i c; simp only [c, bodyLength, if_neg e]; step*
    · rename_i c; simp only [c, bodyLength, if_neg e]; step*
    · rename_i c; rw [c]; exact generated_spec hρ hi hj' e 2#usize (by simp)
    · rename_i c; rw [c]; exact generated_spec hρ hi hj' e 3#usize (by simp)
    · rename_i c₀ c₁ _ _; exact generated_spec hρ hi hj' e r (by have := mt c₀ id; have := mt c₁ id; omega)
theorem length_of_body {job : nunatak.keygen.Job} {f g : ℕ → Party → Party → ℕ}
    (body : ∀ r a b : Usize, nunatak.keygen.body job r a b ⦃ n => n.val = between f r.val a.val b.val ⦄)
    (le : ∀ r i j, f r i j ≤ 40000) (e : ∀ r i j, g r i j = if 2 ≤ r ∧ 0 < f r i j then f r i j + 32 else f r i j)
    (r a b : Usize) : nunatak.keygen.length job r a b ⦃ n => n.val = between g r.val a.val b.val ⦄ := by
  unfold nunatak.keygen.length
  step with body as ⟨n, hn⟩
  have v : between g r.val a.val b.val = if 2 ≤ r.val ∧ 0 < n.val then n.val + 32 else n.val := by
    rw [hn]; unfold between; split
    exacts [e .., by simp]
  have : n.val ≤ 40000 := by rw [hn]; unfold between; split; exacts [le .., by omega]
  rw [v, tag_len]
  split_ifs <;> first | (step*; done) | (exfalso; scalar_tac)
theorem lengths_generate (S : Sizes) (hρ : IsRoles roles ρ) : Lengths (.Generate roles) (messageLength ρ) 9 where
  spec := length_of_body (body_spec S (.inr ⟨roles, ρ, rfl, hρ, rfl⟩)) (bodyLength_le ρ) fun _ _ _ => rfl
  small r i j := by have := bodyLength_le ρ r i j; unfold messageLength; split <;> omega
  broadcast r h i j := by
    have : i ≠ i + 1 := by revert i; decide
    interval_cases r <;> simp only [messageLength, bodyLength, if_neg this] <;> split_ifs <;> omega
  last := ⟨_, rfl, rfl, le_rfl⟩
theorem importBody_le (r : ℕ) (i j : Party) : importBody r i j ≤ 40000 := by
  have := i.2
  unfold importBody openedT
  split
  · omega
  · split <;> (try split_ifs) <;> omega
theorem importLength_eq (r : ℕ) (i j : Party) :
    importLength r i j = if 2 ≤ r ∧ 0 < importBody r i j then importBody r i j + 32 else importBody r i j := by
  unfold importLength importBody openedT
  split
  · simp
  · split <;> (try split_ifs) <;> first | omega | simp_all
theorem lengths_import (S : Sizes) : Lengths .Import importLength 4 where
  spec := length_of_body (body_spec S (.inl ⟨rfl, rfl⟩)) importBody_le importLength_eq
  small r i j := by have := importBody_le r i j; rw [importLength_eq]; split <;> omega
  broadcast r h i j := by
    have : i ≠ i + 1 := by revert i; decide
    interval_cases r <;> simp only [importLength, if_neg this] <;> split_ifs <;> omega
  last := ⟨_, rfl, rfl, by omega⟩

end Refine.Nunatak.Keygen
