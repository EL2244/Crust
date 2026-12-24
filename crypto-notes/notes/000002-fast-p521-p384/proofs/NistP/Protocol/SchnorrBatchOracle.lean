import NistP.Protocol.SchnorrSeeds
import NistP.Protocol.SchnorrBatch

/-!
# The batch verifier against a forger that may ask the hash function

The weights come from a random oracle on a string that begins with 32 uniform bytes. The forger asks the oracle, and names a list
before these bytes are drawn; `verifyBatch_known` gives the bound for a forger that knows them. The hash function in the other roles is any
fixed function.
-/
namespace NistP.Curve.Schnorr
open Exec.Schnorr Finset ByteGame Vartime
open scoped BigOperators
variable (C : Curve) (S : Suite) (M : ℕ)

/-- The strings that are hashed for the weights of at most `M` signatures are among these. -/
abbrev WeightDom := Short (S.label.length + 35 + (8 + M * (4 * C.bytes + 2)))

variable {C S M}

/-- Numbers of 16 bytes, one after another. -/
def pack {m : ℕ} (z : Fin m → Fin (2 ^ 128)) : Bytes := (List.ofFn fun i => beBytes 16 (z i)).flatten

/-- The suite that reads role 3 from the table `O`, shorter values being prefixes, and is `S` in the other roles. -/
def weightSuite (O : WeightDom C S M → Fin M → Fin (2 ^ 128)) : Suite :=
  { S with xof := fun x len =>
      if x[S.label.length + 1]? = some 3 then (if h : x.length ≤ _ then (pack (O ⟨x, h⟩)).take len else []) else S.xof x len }

variable (C M) in
/-- The forger wins with a context and at most `M` signatures, one of them not valid, that the batch verifier accepts with `rnd`. -/
def batchWorld (T : Suite) (rnd : Bytes) : World Unit (Bytes × List Item) where
  hash x := T.xof x (16 * M)
  pk _ := []
  sign _ _ := []
  accepts _ b _ := b.2.length ≤ M ∧ (∃ i ∈ b.2, ¬ Valid C T i.pk b.1 i.m i.sig) ∧ verifyBatch C.toParams T rnd b.1 b.2 = true

private def dataOf (c : Params) (items : List Item) (ts : List Statement) : Bytes :=
  beBytes 8 items.length ++ (items.zip ts).flatMap fun x => x.1.pk ++ x.1.sig ++ beBytes c.bytes x.2.c

private theorem length_data {ctx : Bytes} {items : List Item} {ts : List Statement}
    (h : parseAll C.toParams S ctx items = some ts) (hM : items.length ≤ M) :
    (dataOf C.toParams items ts).length ≤ 8 + M * (4 * C.bytes + 2) := by
  have : ((items.zip ts).flatMap fun x => x.1.pk ++ x.1.sig ++ beBytes C.bytes x.2.c).length =
      items.length * (4 * C.bytes + 2) := by
    clear hM
    replace h := parseAll_iff.1 h
    induction h with
    | nil => simp
    | cons h _ ih =>
      obtain ⟨A, R, s, hp, -⟩ := parsed_of_parse h
      rw [List.zip_cons_cons, List.flatMap_cons, List.length_append, ih, hp.pk_eq, hp.sig_eq]
      simp [length_encodeC hp.A_ne, length_encodeSig hp.R_ne]; ring
  rw [dataOf, List.length_append, this, length_beBytes]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hM) _

private def point (s : Fin (256 ^ 32)) (i : Short (8 + M * (4 * C.bytes + 2))) : WeightDom C S M :=
  ⟨hashInput S 3 [] (beBytes 32 s ++ i.1), by have := i.2; simp [hashInput]; omega⟩

private theorem point_inj {s t : Fin (256 ^ 32)} {i j} (h : (point s i : WeightDom C S M).1 = (point t j : WeightDom C S M).1) :
    s = t ∧ i = j := by
  have := (hashInput_inj (by decide) (by decide) h).2.2
  obtain ⟨h1, h2⟩ := List.append_inj this (by simp)
  exact ⟨Fin.ext (beBytes_inj s.2 t.2 h1), Subtype.ext h2⟩

private theorem take_pack {m : ℕ} (h : m ≤ M) (z : Fin M → Fin (2 ^ 128)) :
    (pack z).take (16 * m) = pack (z ∘ Fin.castLE h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pack, List.ofFn_add, List.flatten_append]
  exact List.take_left' (by simp [List.length_flatten, Function.comp_def, mul_comm])

private theorem parse_weightSuite (O : WeightDom C S M → Fin M → Fin (2 ^ 128)) (pk ctx m sig : Bytes) :
    parse C.toParams (weightSuite O) pk ctx m sig = parse C.toParams S pk ctx m sig := by
  simp [parse, challenge, Exec.Schnorr.hash, weightSuite, hashInput]

private theorem parseAll_weightSuite (O : WeightDom C S M → Fin M → Fin (2 ^ 128)) (ctx : Bytes) (items : List Item) :
    parseAll C.toParams (weightSuite O) ctx items = parseAll C.toParams S ctx items := by
  induction items with
  | nil => rfl
  | cons i is ih => rw [parseAll, parseAll, ih, parse_weightSuite]

private def ideal (O : WeightDom C S M → Fin M → Fin (2 ^ 128))
    (N : Short (8 + M * (4 * C.bytes + 2)) → Fin M → Fin (2 ^ 128)) : World Unit (Bytes × List Item) where
  hash x := (weightSuite O).xof x (16 * M)
  pk _ := []
  sign _ _ := []
  accepts _ b _ := ∃ (h : b.2.length ≤ M) (ts : List Statement) (e : parseAll C.toParams S b.1 b.2 = some ts),
    (∃ i ∈ b.2, ¬ Valid C S i.pk b.1 i.m i.sig) ∧
    verifyBatch C.toParams (withWeightHash S (pack (N ⟨_, length_data e h⟩ ∘ Fin.castLE h))) [] b.1 b.2 = true

private theorem real_eq (O : WeightDom C S M → Fin M → Fin (2 ^ 128)) (s : Fin (256 ^ 32)) :
    batchWorld C M (weightSuite O) (beBytes 32 s) = ideal O (O ∘ point s) := by
  refine World.ext rfl rfl rfl (funext fun _ => funext fun ⟨ctx, items⟩ => funext fun _ => propext ?_)
  have v (i : Item) : Valid C (weightSuite O) i.pk ctx i.m i.sig ↔ Valid C S i.pk ctx i.m i.sig := by
    simp only [valid_iff_defect, parse_weightSuite]
  have key (h : items.length ≤ M) (ts) (e : parseAll C.toParams S ctx items = some ts) :
      verifyBatch C.toParams (weightSuite O) (beBytes 32 s) ctx items =
        verifyBatch C.toParams (withWeightHash S (pack ((O ∘ point s) ⟨_, length_data e h⟩ ∘ Fin.castLE h))) [] ctx items := by
    simp only [verifyBatch, parseAll_weightSuite, parseAll_withWeightHash, e]
    rw [weights_eq (z := (O ∘ point s) ⟨_, length_data e h⟩ ∘ Fin.castLE h),
      weights_eq (z := (O ∘ point s) ⟨_, length_data e h⟩ ∘ Fin.castLE h) (by rw [hash_withWeightHash, ite_eq_left rfl]; rfl)]
    · rfl
    · have hl := (point s ⟨_, length_data e h⟩ : WeightDom C S M).2
      have e3 : hashInput (weightSuite O) 3 [] (beBytes 32 s ++ beBytes 8 items.length ++ (items.zip ts).flatMap fun x =>
          x.1.pk ++ x.1.sig ++ beBytes C.bytes x.2.c) = (point s ⟨_, length_data e h⟩ : WeightDom C S M).1 := by
        simp only [point, dataOf, List.append_assoc]; rfl
      rw [Exec.Schnorr.hash, e3]
      simp only [weightSuite]
      rw [if_pos (by simp [point, hashInput]), dif_pos hl, take_pack h]
      rfl
  simp only [batchWorld, ideal, v]
  constructor
  · rintro ⟨h, hb, hv⟩
    rcases Option.eq_none_or_eq_some (parseAll C.toParams S ctx items) with e | ⟨ts, e⟩
    · simp [verifyBatch, parseAll_weightSuite, e] at hv
    · exact ⟨h, ts, e, hb, key h ts e ▸ hv⟩
  · rintro ⟨h, ts, e, hb, hv⟩
    exact ⟨h, hb, key h ts e ▸ hv⟩

private theorem ideal_le (O : WeightDom C S M → Fin M → Fin (2 ^ 128)) (f : ℕ) (p : Forger Unit (Bytes × List Item)) :
    𝔼 N, ind (Wins (ideal O N) 0 f p []) ≤ 1 / 2 ^ 127 := by
  have zero : 𝔼 _N : Short (8 + M * (4 * C.bytes + 2)) → Fin M → Fin (2 ^ 128), ind False ≤ 1 / 2 ^ 127 := by simp [ind]
  induction f generalizing p with
  | zero => exact zero
  | succ f ih =>
    cases p with
    | hash x next => exact ih (next ((weightSuite O).xof x (16 * M)))
    | sign j m next => simpa [Wins] using zero
    | forge j b sig =>
      obtain ⟨ctx, items⟩ := b
      by_cases h : items.length ≤ M ∧ (∃ ts, parseAll C.toParams S ctx items = some ts) ∧
          ∃ i ∈ items, ¬ Valid C S i.pk ctx i.m i.sig
      · obtain ⟨h, ⟨ts, e⟩, hb⟩ := h
        let g : (Fin items.length → Fin (2 ^ 128)) → ℝ := fun z =>
          ind (verifyBatch C.toParams (withWeightHash S (pack z)) [] ctx items = true)
        calc _ ≤ 𝔼 N : Short (8 + M * (4 * C.bytes + 2)) → Fin M → Fin (2 ^ 128),
              g (N ⟨_, length_data e h⟩ ∘ Fin.castLE h) := by
              refine expect_le_expect fun N _ => ind_mono ?_
              rintro ⟨⟨_, ts', e', -, hv⟩, -⟩
              obtain rfl : ts' = ts := Option.some.inj (e'.symm.trans e)
              exact hv
          _ = 𝔼 z : Fin M → Fin (2 ^ 128), g (z ∘ Fin.castLE h) := by
              classical exact expect_apply_coord _ fun z : Fin M → Fin (2 ^ 128) => g (z ∘ Fin.castLE h)
          _ = 𝔼 z, g z := by
              rw [expect_extend (Fin.castLE_injective h) fun _ z => g z, Fintype.expect_const]
          _ ≤ _ := by
              classical
              have := verifyBatch_sound hb []
              rw [share] at this
              have e := pr_eq_card fun z : Fin items.length → Fin (2 ^ 128) =>
                verifyBatch C.toParams (withWeightHash S (pack z)) [] ctx items = true
              rw [pr] at e
              rw [e]
              have h2 := (Rat.cast_le (K := ℝ)).2 this
              push_cast at h2
              convert h2
              rfl
      · refine le_trans (expect_le_expect fun N _ => ind_mono ?_) zero
        rintro ⟨⟨h1, ts, e, hb, -⟩, -⟩
        exact h ⟨h1, ⟨ts, e⟩, hb⟩

/-- STATUS: Soundness of the batch verifier in the random-oracle model for the weights: a forger that, within `q` steps (hash questions and
its answer), names a list of at most `M` signatures of which one is not valid has it accepted under 32 uniform bytes `rnd`, which it does
not see, with probability at most `2^-127 + q / 2^256`, whatever the hash function is in the other roles. -/
theorem verifyBatch_oracle (q : ℕ) (forger : Forger Unit (Bytes × List Item)) :
    pr (fun x : Fin (256 ^ 32) × (WeightDom C S M → Fin M → Fin (2 ^ 128)) =>
      Wins (batchWorld C M (weightSuite x.2) (beBytes 32 x.1)) 0 q forger []) ≤ 1 / 2 ^ 127 + q / 2 ^ 256 := by
  classical
  have := hidden_points (κ := 0) (γ := 1 / 2 ^ 256) (·.1)
    (fun (O : WeightDom C S M → Fin M → Fin (2 ^ 128)) x => (weightSuite O).xof x (16 * M))
    (fun O O' x h => by
      simp only [weightSuite]
      split
      · split
        · rw [h ⟨x, ‹_›⟩ rfl]
        · rfl
      · rfl)
    point ideal (fun _ _ => rfl) (fun _ _ _ => rfl)
    (by
      have : ∀ s, (point (C := C) (S := S) (M := M) s).Injective := fun s i j e => (point_inj (congrArg (·.1) e)).2
      simp [pr, ind, this])
    (fun x => by
      rw [pr_eq_card, Fintype.card_fin]
      have : #{s : Fin (256 ^ 32) | ∃ i, (point s i : WeightDom C S M).1 = x} ≤ 1 :=
        card_le_one.2 fun s hs t ht => by
          obtain ⟨i, hi⟩ := (mem_filter.1 hs).2
          obtain ⟨j, hj⟩ := (mem_filter.1 ht).2
          exact (point_inj (hi.trans hj.symm)).1
      have e : ((256 ^ 32 : ℕ) : ℝ) = 2 ^ 256 := by norm_num
      rw [e]
      gcongr
      exact_mod_cast this) 0 q fun _ => forger
  rw [pr, expect_prod]
  simp only [real_eq]
  refine this.trans ?_
  rw [add_zero, mul_one_div]
  exact add_le_add_left (expect_le univ_nonempty fun O _ => ideal_le O q forger) _

/-! ## Known bytes `rnd` -/

/-- If each answer to a question, and each verdict, reads a uniform function at one point, and a win needs a value that is bad for its point,
then `f` steps win with at most `f` times the chance of a bad value. `P` holds the values that are fixed already. -/
private theorem fresh_points {D R U N : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] (w : (D → R) → World U N)
    (bad : D → R → Prop) {γ : ℝ} (h0 : 0 ≤ γ) (hγ : ∀ d, pr (bad d) ≤ γ)
    (hh : ∀ x, (∃ a, ∀ O, (w O).hash x = a) ∨ ∃ (d : D) (g : R → Bytes), ∀ O, (w O).hash x = g (O d))
    (ha : ∀ j m sig, (∀ O, ¬ (w O).accepts j m sig) ∨ ∃ d, ∀ O, (w O).accepts j m sig → bad d (O d))
    (f : ℕ) (p : Forger U N) (P : D → Option R) (hP : ∀ d r, P d = some r → ¬ bad d r) :
    𝔼 O : D → R, ind (Wins (w fun d => (P d).getD (O d)) 0 f p []) ≤ f * γ := by
  have zero {p : (D → R) → Prop} (h : ∀ O, ¬ p O) (f : ℕ) : 𝔼 O, ind (p O) ≤ f * γ :=
    expect_le univ_nonempty fun O _ => by rw [ind_of_not (h O)]; positivity
  induction f generalizing p P with
  | zero => exact zero (fun _ => id) 0
  | succ f ih =>
    have up : (f : ℝ) * γ ≤ (f + 1 : ℕ) * γ := by push_cast; linarith
    cases p with
    | sign j m next => exact zero (fun _ h => absurd h.1 (by simp)) _
    | hash x next =>
      rcases hh x with ⟨a, h⟩ | ⟨d, g, h⟩
      · simp only [Wins, h]; exact (ih _ P hP).trans up
      simp only [Wins, h]
      cases e : P d with
      | some r => exact (ih (next (g r)) P hP).trans up
      | none =>
        rw [expect_update d]
        refine (expect_le_expect (g := fun r => ind (bad d r) + f * γ) fun r _ => ?_).trans ?_
        · by_cases hb : bad d r
          · rw [ind_of hb]
            exact expect_le univ_nonempty fun O _ => (ind_le_one _).trans (le_add_of_nonneg_right (by positivity))
          · rw [ind_of_not hb, zero_add]
            refine le_trans (le_of_eq (expect_congr rfl fun O _ => ?_)) (ih (next (g r)) (Function.update P d (some r)) fun d' r' h' => ?_)
            · have : (fun d' => (P d').getD (Function.update O d r d')) = fun d' => (Function.update P d (some r) d').getD (O d') := by
                funext d'
                by_cases hd : d' = d
                · simp [hd, e]
                · simp [Function.update_of_ne hd]
              rw [this]; simp
            · by_cases hd : d' = d
              · subst hd
                obtain rfl : r = r' := by simpa using h'
                exact hb
              · exact hP d' r' (by simpa [Function.update_of_ne hd] using h')
        · rw [expect_add_distrib, Fintype.expect_const]
          push_cast
          linarith [show 𝔼 r, ind (bad d r) ≤ γ from hγ d]
    | forge j m sig =>
      rcases ha j m sig with h | ⟨d, h⟩
      · exact zero (fun _ hw => h _ hw.1) _
      cases e : P d with
      | some r => exact zero (fun O hw => hP d r e (by simpa [e] using h _ hw.1)) _
      | none =>
        refine (expect_le_expect (g := fun O => ind (bad d (O d))) fun O _ => ind_mono fun hw => by simpa [e] using h _ hw.1).trans ?_
        refine ((expect_apply_coord d fun r => ind (bad d r)).le.trans (hγ d)).trans ?_
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) f) h0]

/-- The hashed data determine the statements. -/
private theorem data_inj {ctx ctx' : Bytes} {items items' : List Item} {ts ts' : List Statement}
    (h : parseAll C.toParams S ctx items = some ts) (h' : parseAll C.toParams S ctx' items' = some ts')
    (e : dataOf C.toParams items ts = dataOf C.toParams items' ts') : ts = ts' := by
  replace e := (List.append_inj e (by simp)).2
  replace h := parseAll_iff.1 h
  replace h' := parseAll_iff.1 h'
  induction h generalizing items' ts' with
  | nil =>
    cases h' with
    | nil => rfl
    | cons h' _ =>
      obtain ⟨A, R, s, hp, -⟩ := parsed_of_parse h'
      have := congrArg List.length e
      simp [hp.pk_eq, length_encodeC hp.A_ne] at this
      omega
  | cons h _ ih =>
    obtain ⟨A, R, s, hp, ht⟩ := parsed_of_parse h
    cases h' with
    | nil =>
      have := congrArg List.length e
      simp [hp.pk_eq, length_encodeC hp.A_ne] at this
    | cons h' t' =>
      obtain ⟨A', R', s', hp', ht'⟩ := parsed_of_parse h'
      simp only [List.zip_cons_cons, List.flatMap_cons, List.append_assoc] at e
      obtain ⟨e1, e⟩ := List.append_inj e (by rw [hp.pk_eq, hp'.pk_eq, length_encodeC hp.A_ne, length_encodeC hp'.A_ne])
      obtain ⟨e2, e⟩ := List.append_inj e (by rw [hp.sig_eq, hp'.sig_eq, length_encodeSig hp.R_ne, length_encodeSig hp'.R_ne])
      obtain ⟨e3, e⟩ := List.append_inj e (by simp)
      rw [← e1, ← e2] at hp'
      obtain ⟨rfl, rfl, rfl⟩ := hp.unique hp'
      have e4 := beBytes_inj (ht.c_eq ▸ (ZMod.val_lt _).trans C.n_lt_bytes) (ht'.c_eq ▸ (ZMod.val_lt _).trans C.n_lt_bytes) e3
      rw [ih (by simpa only [List.append_assoc] using e) t']
      have ext : ∀ {t u : Statement}, t.s = u.s → t.c = u.c → t.A = u.A → t.R = u.R → t = u := by
        rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩; rfl
      rw [ext (ht.s_eq.trans ht'.s_eq.symm) e4 (Option.some.inj (ht.A_eq.symm.trans ht'.A_eq))
        (Option.some.inj (ht.R_eq.symm.trans ht'.R_eq))]

private theorem verdict {ctx : Bytes} {items : List Item} {ts : List Statement} (e : parseAll C.toParams S ctx items = some ts)
    (z : Fin items.length → Fin (2 ^ 128)) : verifyBatch C.toParams (withWeightHash S (pack z)) [] ctx items =
      batchEquation C.toParams (List.ofFn fun i => weight S i (z i)) ts := by
  simp only [verifyBatch, parseAll_withWeightHash, e]
  rw [weights_eq (z := z) (by rw [hash_withWeightHash, ite_eq_left rfl]; rfl)]
  rfl

/-- STATUS: The same game for bytes `rnd` that the forger knows: since the list is hashed into the weights, a forger of `q` steps has a list with
a signature that is not valid accepted with probability at most `q / 2^127`, for any 32 bytes `rnd`. -/
theorem verifyBatch_known (q : ℕ) (rnd : Fin (256 ^ 32)) (forger : Forger Unit (Bytes × List Item)) :
    pr (fun O : WeightDom C S M → Fin M → Fin (2 ^ 128) =>
      Wins (batchWorld C M (weightSuite O) (beBytes 32 rnd)) 0 q forger []) ≤ q / 2 ^ 127 := by
  classical
  let bad (d : WeightDom C S M) (z : Fin M → Fin (2 ^ 128)) : Prop :=
    ∃ (b : Bytes × List Item) (h : b.2.length ≤ M) (ts : List Statement) (e : parseAll C.toParams S b.1 b.2 = some ts),
      d = point rnd ⟨_, length_data e h⟩ ∧ (∃ i ∈ b.2, ¬ Valid C S i.pk b.1 i.m i.sig) ∧
      verifyBatch C.toParams (withWeightHash S (pack (z ∘ Fin.castLE h))) [] b.1 b.2 = true
  simp only [real_eq]
  rw [← mul_one_div]
  refine fresh_points (fun O => ideal O (O ∘ point rnd)) bad (by positivity) (fun d => ?_) (fun x => ?_) (fun _ b _ => ?_) q forger
    (fun _ => none) nofun
  · by_cases hb : ∃ z, bad d z
    swap
    · simp only [not_exists] at hb
      simp [pr, ind, hb]
    obtain ⟨-, b, h, ts, e, rfl, hb, -⟩ := hb
    refine le_trans ?_ (ideal_le (C := C) (S := S) (M := M) (fun _ _ => 0) 1 (.forge () b []))
    rw [pr, ← expect_apply_coord (⟨_, length_data e h⟩ : Short (8 + M * (4 * C.bytes + 2)))]
    refine expect_le_expect fun N _ => ind_mono ?_
    rintro ⟨b', h', ts', e', hd, -, hv⟩
    obtain rfl := data_inj e e' (congrArg Subtype.val (point_inj (congrArg Subtype.val hd)).2)
    refine ⟨⟨h, ts, e, hb, ?_⟩, nofun⟩
    rw [verdict e'] at hv
    rw [verdict e, ← hv]
    have same {m m' : ℕ} (h : m ≤ M) (h' : m' ≤ M) (z : Fin M → Fin (2 ^ 128)) (k : m = m') :
        (List.ofFn fun i => weight S i ((z ∘ Fin.castLE h) i)) = List.ofFn fun i => weight S i ((z ∘ Fin.castLE h') i) := by
      subst k; rfl
    rw [same h h' _ ((parseAll_iff.1 e).length_eq.trans (parseAll_iff.1 e').length_eq.symm)]
  · simp only [ideal, weightSuite]
    split
    · split
      · exact .inr ⟨⟨x, ‹_›⟩, fun z => (pack z).take (16 * M), fun _ => rfl⟩
      · exact .inl ⟨_, fun _ => rfl⟩
    · exact .inl ⟨_, fun _ => rfl⟩
  · by_cases k : ∃ ts, parseAll C.toParams S b.1 b.2 = some ts ∧ b.2.length ≤ M
    · obtain ⟨ts, e, h⟩ := k
      refine .inr ⟨point rnd ⟨_, length_data e h⟩, ?_⟩
      rintro O ⟨_, ts', e', hb, hv⟩
      obtain rfl : ts' = ts := Option.some.inj (e'.symm.trans e)
      exact ⟨b, h, _, e, rfl, hb, hv⟩
    · exact .inl fun O ⟨h, ts, e, _⟩ => k ⟨ts, e, h⟩

/-- STATUS: (Negative) Weights that do not depend on the list do not bind: for any fixed value of the hash for the weights, the batch verifier accepts
some list of two signatures that are not valid. -/
theorem known_weights_pass (z : Fin 2 → Fin (2 ^ 128)) (rnd ctx : Bytes) : ∃ items : List Item, items.length = 2 ∧
    (∀ i ∈ items, ¬ Valid C S i.pk ctx i.m i.sig) ∧ verifyBatch C.toParams (withWeightHash S (pack z)) rnd ctx items = true := by
  let w (i : Fin 2) : C.S := (weight S i (z i) : ℕ)
  have hw (i) : w i ≠ 0 := fun h => (batch_shifted_or_one C (D := fun _ : Unit => C.G) (j := ()) C.G_ne_zero fun _ => 0).2 (z i) (S.shift i)
    (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).1 h)
  let c := chal C S C.G C.G ctx []
  let item (d : C.S) : Item := ⟨C.encodeC C.G, [], encodeSig C C.G (1 + c + d)⟩
  have p (d) : Parsed C (item d).pk (item d).sig C.G C.G (1 + c + d) := ⟨C.G_ne_zero, C.G_ne_zero, rfl, rfl⟩
  have q (d) : ∃ t, parse C.toParams S (item d).pk ctx (item d).m (item d).sig = some t ∧ defect (C := C) t = d • C.G := by
    obtain ⟨t, h, s⟩ := parse_of_parsed (S := S) (p d) ctx []
    exact ⟨t, h, by rw [s.defect_eq]; module⟩
  have bad {d} (hd : d ≠ 0) : ¬ Valid C S (item d).pk ctx (item d).m (item d).sig := fun h => by
    obtain ⟨t, h1, h2⟩ := valid_iff_defect.1 h
    obtain ⟨t', h3, h4⟩ := q d
    obtain rfl := Option.some.inj (h1.symm.trans h3)
    exact smul_ne_zero hd C.G_ne_zero (h4.symm.trans h2)
  obtain ⟨t₀, a₀, b₀⟩ := q (w 1)
  obtain ⟨t₁, a₁, b₁⟩ := q (-w 0)
  have e : parseAll C.toParams S ctx [item (w 1), item (-w 0)] = some [t₀, t₁] := parseAll_iff.2 (.cons a₀ (.cons a₁ .nil))
  refine ⟨[item (w 1), item (-w 0)], rfl, by simpa using ⟨bad (hw 1), bad (neg_ne_zero.2 (hw 0))⟩, ?_⟩
  simp only [verifyBatch, parseAll_withWeightHash, e]
  rw [weights_eq (items := [item (w 1), item (-w 0)]) (z := z) (by rw [hash_withWeightHash, ite_eq_left rfl]; rfl), batchEquation_iff e]
  simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, b₀, b₁]
  change w 0 • w 1 • C.G + (w 1 • -w 0 • C.G + 0) = 0
  module

/-- STATUS: The rules of this game: a forger that asks a question is answered by the hash function, and one that names a list wins exactly if it
has a step left and the list has at most `M` signatures, one of them not valid, and is accepted. -/
theorem batch_rules (T : Suite) (rnd : Bytes) (q : ℕ) :
    (∀ x next, Wins (batchWorld C M T rnd) 0 (q + 1) (.hash x next) [] ↔ Wins (batchWorld C M T rnd) 0 q (next (T.xof x (16 * M))) []) ∧
    ∀ ctx items sig, Wins (batchWorld C M T rnd) 0 q (.forge () (ctx, items) sig) [] ↔ 1 ≤ q ∧ items.length ≤ M ∧
      (∃ i ∈ items, ¬ Valid C T i.pk ctx i.m i.sig) ∧ verifyBatch C.toParams T rnd ctx items = true :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ => by cases q <;> simp [Wins, batchWorld]⟩

end NistP.Curve.Schnorr
