import MoulinMajority.Sealed.OnBytes.Moves.Tables.Par
import MoulinMajority.Sealed.OnBytes.Tables.Swaps
import Common.Ladder.Proof.Each
/-! # The hashes of the committees are drawn first -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
set_option exponentiation.threshold 2100

/-! ## Two coordinates of a uniform table -/
theorem unif_two {ι D : Type} [Fintype ι] [Fintype D] [Nonempty D] [Fintype (ι → D)] [Fintype (D × D)] {i j : ι} (n : i ≠ j) :
    (unif (ι → D)).map (fun x => (x i, x j)) = unif (D × D) := by
  let e : (ι → D) ≃ (D × D) × ({k // k ≠ i ∧ k ≠ j} → D) :=
    { toFun x := ((x i, x j), fun k => x k)
      invFun y k := if a : k = i then y.1.1 else if b : k = j then y.1.2 else y.2 ⟨k, a, b⟩
      left_inv x := funext fun k => by dsimp only; split_ifs with a b; exacts [a ▸ rfl, b ▸ rfl, rfl]
      right_inv y := Prod.ext (Prod.ext (dif_pos rfl) ((dif_neg n.symm).trans (dif_pos rfl))) (funext fun k => (dif_neg k.2.1).trans (dif_neg k.2.2)) }
  rw [← Ladder.unif_fst (α := D × D) (β := {k // k ≠ i ∧ k ≠ j} → D), ← Ladder.unif_map_equiv e, PMF.map_comp]; rfl
theorem avg_ind (p : PMF β) (S : Set β) : avg p (fun b => if b ∈ S then 1 else 0) = p.toOuterMeasure S := by
  rw [PMF.toOuterMeasure_apply]; exact tsum_congr fun b => by by_cases c : b ∈ S <;> simp [c]
theorem avg_clash {ι D E : Type} [Fintype ι] [Fintype D] [Nonempty D] [Fintype (ι → D)] [Fintype (D × D)] (φ : D → E) :
    avg (unif (ι → D)) (fun x => if Injective (fun i => φ (x i)) then 0 else 1) ≤
      (Fintype.card ι ^ 2 : ℕ) * (unif (D × D)).toOuterMeasure {x | φ x.1 = φ x.2} := by
  let S : Set (D × D) := {x | φ x.1 = φ x.2}
  refine le_trans (avg_le_avg (F' := fun x => ∑ c ∈ (univ : Finset ι).offDiag, if (x c.1, x c.2) ∈ S then 1 else 0) fun x _ => ?_) ?_
  · split_ifs with c
    · exact zero_le
    · obtain ⟨a, b, e, n⟩ : ∃ a b, φ (x a) = φ (x b) ∧ a ≠ b := by simpa only [Injective, not_forall, exists_prop] using c
      exact le_trans (if_pos (show (x a, x b) ∈ S from e)).ge (single_le_sum (f := fun c : ι × ι => if (x c.1, x c.2) ∈ S then (1 : ℝ≥0∞) else 0)
        (fun _ _ => zero_le) (show (a, b) ∈ _ from mem_offDiag.2 ⟨mem_univ _, mem_univ _, n⟩))
  rw [Key.avg_sum]
  refine (sum_le_card_nsmul _ _ ((unif (D × D)).toOuterMeasure S) fun c m => le_of_eq ?_).trans ?_
  · rw [← unif_two (mem_offDiag.1 m).2.2, PMF.toOuterMeasure_map_apply, ← avg_ind]; rfl
  · rw [nsmul_eq_mul, offDiag_card, card_univ, sq]
    exact mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le ..)) _
theorem same_dig : (unif (Dig × Dig)).toOuterMeasure {x | id x.1 = id x.2} = .ofReal (1 / 2 ^ 512) := by
  rw [Ladder.unif_prod, PMF.toOuterMeasure_bind_apply]
  have (a : Dig) : ((unif Dig).map (a, ·)).toOuterMeasure {x | id x.1 = id x.2} = .ofReal (1 / 2 ^ 512) := by
    rw [PMF.toOuterMeasure_map_apply, show (a, ·) ⁻¹' {x : Dig × Dig | id x.1 = id x.2} = {a} from Set.ext fun _ => eq_comm,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, show Fintype.card Dig = 2 ^ 512 by rw [show Fintype.card Dig = 256 ^ 64 by simp, show 256 = 2 ^ 8 from rfl, ← pow_mul], one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  simp only [this, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ## Committees with different keys have different inputs -/
theorem enc_one {b b' : Bytes} (e : encode [b] = encode [b']) : b = b' := by
  have mono {m n : ℕ} (h : m ≤ n) : lenBytes m ≤ lenBytes n := by
    unfold lenBytes; have := Nat.div_le_div_right (c := 8) (show (8 * m).log2 ≤ (8 * n).log2 by rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (Nat.mul_le_mul_left 8 h)); omega
  rw [encode_cons, encode_cons, encode_nil, List.append_nil, List.append_nil] at e
  have l := congrArg List.length e
  simp only [List.length_append, List.length_cons, List.length_reverse, le_length] at l
  have : b.length = b'.length := by
    rcases le_total b.length b'.length with h | h <;> have := mono h <;> omega
  exact (List.append_inj' e this).2
variable {T : Site} {K : MoulinMajority.Kem} {pk : Party G → Bytes}
theorem manned_some (ρ : Manned G) : (G.members ρ).Nonempty := by
  obtain ⟨j, -, e⟩ := mem_image.1 ρ.2
  exact ⟨j, by simp [Setup.members, e]⟩
theorem cohort_inj (len : ∀ j, (pk j).length = 1568) (inj : Injective pk) : Injective fun ρ : Manned G => T.cohortIn pk ρ := fun ρ ρ' e => by
  have e : encode [T.bytes pk ρ] = encode [T.bytes pk ρ'] := by
    have := Fun.hash.inj e
    rw [encode_cons, encode_cons (label "cohort")] at this
    exact List.append_cancel_left this
  have one (ρ : Manned G) : ∃ j ∈ G.members ρ, ((T.bytes pk ρ).drop 3).take 1568 = pk j := by
    obtain ⟨j, l, u⟩ := List.exists_cons_of_ne_nil (l := (G.members ρ).sort (· ≤ ·)) fun u => (manned_some ρ).ne_empty (by simpa using congrArg List.toFinset u)
    refine ⟨j, (mem_sort (· ≤ ·)).1 (u ▸ List.mem_cons_self), ?_⟩
    rw [Site.bytes, u, List.append_assoc, List.drop_left' (by rfl), List.flatMap_cons, List.append_assoc, List.take_left' (len j)]
  obtain ⟨j, m, u⟩ := one ρ; obtain ⟨j', m', u'⟩ := one ρ'
  cases inj (u.symm.trans (enc_one e ▸ u'))
  simp only [Setup.members, mem_filter, mem_univ, true_and] at m m'
  exact Subtype.ext (m.symm.trans m')
theorem task_free {parts : List Bytes} (h : Brief parts) (ρ : ℕ) : T.cohortIn pk ρ ≠ hashIn "task" parts := fun e => by
  have := encode_inj (label "task" :: parts) _ (encode_short (by have := h.1; simp only [List.length_cons]; omega) fun p m =>
    (List.mem_cons.1 m).elim (fun u => u ▸ by decide +kernel) (h.2 p)) (Fun.hash.inj e).symm
  exact absurd (List.cons.inj this).1 (by decide +kernel)

/-! ## The pinned run -/
variable {w : Pinned G} (inj : Injective fun ρ : Manned G => T.cohortIn w.1 ρ)
include inj in
theorem pin_cohort (ρ : Manned G) : pinLeft T w (.inr (.inl (T.cohortIn w.1 ρ))) = pure (w.2 ρ) := by
  have h : ∃ ρ' : Manned G, T.cohortIn w.1 ρ' = T.cohortIn w.1 ρ := ⟨ρ, rfl⟩
  rw [pinLeft, dif_pos h, inj h.choose_spec]
  exact congrArg pure (funext fun k => dif_pos k.2)
include inj in
theorem pin_eq : pinAll (V := Octet.Ans G) (fun ρ : Manned G => .inr (.inl (T.cohortIn w.1 ρ))) (fun _ (y : Dig) => y) w.2 = pinLeft T w := funext fun z => by
  have he : Injective fun ρ : Manned G => (.inr (.inl (T.cohortIn w.1 ρ)) : Octet G) := fun _ _ e => inj (Sum.inl.inj (Sum.inr.inj e))
  by_cases h : ∃ ρ : Manned G, (.inr (.inl (T.cohortIn w.1 ρ)) : Octet G) = z
  · obtain ⟨ρ, rfl⟩ := h
    exact (pinAll_in (V := Octet.Ans G) he _ ρ).trans (pin_cohort inj ρ).symm
  rw [pinAll_out _ h]
  rcases z with z | f | x
  · rfl
  · rw [pinLeft, dif_neg fun u => h (u.elim fun ρ e => ⟨ρ, congrArg (fun f => Sum.inr (Sum.inl f)) e⟩)]; rfl
  · rfl
include inj in
theorem pin_cohorts : (T.cohorts w.1).via (pinLeft T w) = pure w.cx := by
  have (j : Party G) : (fn (hashIn "cohort" [T.bytes w.1 (G.committee j)])).via (pinLeft T w) = pure (w.2 ⟨_, mem_image_of_mem _ (mem_univ j)⟩) :=
    congrArg (Prog.bind · Prog.ret) (pin_cohort inj ⟨_, mem_image_of_mem _ (mem_univ j)⟩)
  refine (Hop.via_map ..).trans ((congrArg (Functor.map _) ((Common.via_each ..).trans ((congrArg (each G.n) (funext this)).trans (Common.each_pure _)))).trans
    (congrArg Prog.ret (funext fun ρ => ?_)))
  dsimp only
  rw [Pinned.cx]
  cases e : (G.members ρ).min with
  | top =>
    rw [dif_neg fun h => (manned_some ⟨ρ, h⟩).ne_empty (Finset.min_eq_top.1 e)]; rfl
  | coe j =>
    have m := Finset.mem_of_min e
    simp only [Setup.members, mem_filter, mem_univ, true_and] at m
    subst m
    rw [dif_pos (mem_image_of_mem _ (mem_univ j))]; rfl
theorem pin_serve (z : Oracle G) (l : Tops) : (T.serve w.1 w.cx z l).via (pinLeft T w) = (keeping w z l).via (asBytes T w) := by
  have plain (z) : ((·, l) <$> T.oracle w.1 w.cx (fun m => (l.lookup m).getD []) z).via (pinLeft T w) =
      Prog.via (asBytes T w) (.ask (.inr (.inl (z, fun m => (l.lookup m).getD []))) fun y => .ret (y, l)) := Hop.via_map ..
  rcases z with z | x
  · exact plain _
  cases x with
  | context parts ρ ρ' =>
    rw [Site.serve, keeping]
    split_ifs with c
    · have b : Brief parts := by
        rw [further] at c
        split_ifs at c with u
        · obtain ⟨_, _, -, n⟩ := u; exact n.1
        · cases c
      show (pinLeft T w (.inr (.inl (hashIn "task" parts)))).bind _ = _
      rw [pinLeft, dif_neg fun u => u.elim fun ρ e => task_free b _ e]; rfl
    · exact Hop.via_map ..
  | _ => exact plain _
abbrev byteModel (T : Site) (K : MoulinMajority.Kem) (G : Setup) : Model (onBytes T K G) := Model.static fun c => c.T - 1
include inj in
theorem pin_answer (g : (z : Octet G) → Octet.Ans G z) (x) (c : Config (onBytes T K G)) (h : ∀ i, (c.state i).1.2.pk = w.1) :
    fixed g (((byteModel T K G).answer x c).via (pinLeft T w)) = fixed g (answering T K w (pinLeft T w) (fun z l => (keeping w z l).via (asBytes T w)) x c) := by
  cases x with
  | oracle z => exact congrArg (fixed g) ((Hop.via_map ..).trans (congrArg _ (bind_pure (pinLeft T w z))))
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; rfl
  | ideal b j => rw [Model.answer, answering]; split_ifs <;> rfl
  | step i run x =>
    rw [Model.answer, answering]
    by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap; · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]; rfl
    rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
    refine (PMF.pure_bind ..).trans (congrArg (fixed g) ?_)
    show Prog.via _ (Prog.serve _ (onOracles _) _ >>= _) = _
    rw [serve_link, bind_map_left, Hop.via_bind, h i, Hop.via_bind, pin_cohorts inj, pure_bind, Hop.via_bind, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun o => ?_)
    rw [Hop.via_map, Hop.via_serve, bind_map_left]
    simp only [pin_serve]
    rfl
theorem leaves_answering {Z : Type} {V : Z → Type} (left right) (x) (c : Config (onBytes T K G)) (h : ∀ i, (c.state i).1.2.pk = w.1) :
    Leaves (fun y => ∀ i, (y.2.state i).1.2.pk = w.1) (answering (R := V) T K w left right x c) := by
  cases x with
  | oracle z => exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => h
  | corrupt i => exact h
  | ideal b j => exact h
  | step i run x =>
    rw [answering]; split_ifs
    swap; · exact h
    refine Rule.leaves_bind (Rule.leaves_true _) fun o _ => Rule.leaves_bind (leaves_first _ (acting_keeps i (c.state i).1 o) _) fun y v j => ?_
    by_cases q : j = i
    · subst q; simp only [stepped, update_self]; exact v.1.trans (h j)
    · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact h j
variable (T K) (win : Goal (layered (wire G)) α)
/-- The verdict, and the run on bytes after the set-up y. -/
def verdict (a : α) (g : Config (onBytes T K G)) : Octets G Prop :=
  (· ∨ RealKem.Twice K (wire G) (asRead g) ∨ Split g) <$> (win a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])
def plainRun (A : Threshold.Adversary (onBytes T K G) α) (y : Dealt T K G) : Octets G Prop :=
  (A (begun (onBytes T K G) G.corrupt y).1).serve (byteModel T K G).answer (begun (onBytes T K G) G.corrupt y).2 >>= fun r => verdict T K win r.1 r.2
theorem countable_octet : ∀ z, Countable (Octet.Ans G z) := fun z => by
  rcases z with z | f | x | x
  · cases z <;> infer_instance
  · cases f <;> infer_instance
  · cases x with
    | keyed _ u => cases u <;> infer_instance
    | _ => infer_instance
  · cases x <;> infer_instance
theorem pin_run (good : w.Good) (A) (y : Dealt T K G) (h : ∀ i, (y.2.1 i).1.2.pk = w.1) :
    lazy (Octet.law G) ((plainRun T K win A y).via (pinLeft T w)) (fun _ => none) True ≤
      lazy (Octet.law G) (parRun T K win w (pinLeft T w) (fun z l => (keeping w z l).via (asBytes T w)) A y) (fun _ => none) True := by
  have := countable_octet (G := G)
  refine Common.Threshold.Witness.lazy_le_lazy _ _ _ _ fun g => le_of_eq (congrArg (fun p : PMF Prop => p True) ?_)
  rw [plainRun, parRun, Hop.via_bind, Hop.via_serve, fixed_bind, fixed_bind, serve_same (fun c => ∀ i, (c.state i).1.2.pk = w.1)
    (pin_answer (cohort_inj good.1 good.2.1) g) (leaves_answering _ _) _ _ h]
  refine congrArg _ (funext fun r => congrArg (fixed g) ?_)
  rw [verdict, ending, Hop.via_map]
  simp only [good, true_and]
theorem bind_le' {p : PMF β} {f f' : β → PMF Prop} {ε : ℝ≥0∞} (h : ∀ b, f b True ≤ f' b True + ε) : p.bind f True ≤ p.bind f' True + ε :=
  (bind_le h).trans_eq (by rw [avg_const])
theorem keys_clash : avg (unif (Party G → Dig)) (fun x => if Injective (RealKem.publicKeys K x) then 0 else 1) ≤
    (G.n ^ 2 : ℕ) * (unif (Dig × Dig)).toOuterMeasure {x | (K.gen x.1).1 = (K.gen x.2).1} := by
  have := avg_clash (ι := Party G) (D := Dig) fun d => (K.gen d).1
  rw [Fintype.card_fin] at this
  refine le_trans (avg_le_avg fun x _ => le_of_eq ?_) this
  congr
theorem hashes_clash : avg (unif (Manned G → Dig)) (fun c => if Injective c then 0 else 1) ≤ (G.n ^ 2 : ℕ) * .ofReal (1 / 2 ^ 512) := by
  have := avg_clash (ι := Manned G) (D := Dig) id
  rw [same_dig] at this
  refine (le_trans (avg_le_avg fun x _ => le_of_eq ?_) this).trans (mul_le_mul_left (Nat.cast_le.2 (Nat.pow_le_pow_left ?_ 2)) _)
  · congr
  rw [Fintype.card_coe]
  exact card_image_le.trans_eq (by simp)
theorem pin_first (len : ∀ j, (pk j).length = 1568) (i : Injective pk) (p : Octets G Prop) : lazy (Octet.law G) p (fun _ => none) =
    (unif (Manned G → Dig)).bind fun c => lazy (Octet.law G) (p.via (pinLeft T (pk, c))) fun _ => none := by
  have inj := cohort_inj (T := T) len i
  refine (pin_class (V := Octet.Ans G) (e := fun ρ : Manned G => .inr (.inl (T.cohortIn pk ρ))) (m := fun _ (y : Dig) => y) _
    (fun _ _ e => inj (Sum.inl.inj (Sum.inr.inj e))) (fun _ => PMF.map_id _) p).trans ?_
  refine congrArg₂ PMF.bind (unif_eq ..) (funext fun c => ?_)
  rw [pin_eq (w := (pk, c)) inj]
theorem keys_run (len : ∀ j, (pk j).length = 1568) (A) (y : Dealt T K G) (h : ∀ i, (y.2.1 i).1.2.pk = pk) :
    lazy (Octet.law G) (plainRun T K win A y) (fun _ => none) True ≤ ((unif (Manned G → Dig)).bind fun c => lazy (Octet.law G)
      (parRun T K win (pk, c) (pinLeft T (pk, c)) (fun z l => (keeping (pk, c) z l).via (asBytes T (pk, c))) A y) fun _ => none) True +
      ((if Injective pk then 0 else 1) + (G.n ^ 2 : ℕ) * .ofReal (1 / 2 ^ 512)) := by
  split_ifs with i
  swap; · exact (PMF.coe_le_one _ _).trans (le_add_left le_self_add)
  rw [zero_add, pin_first T len i]
  refine (bind_le (ε := fun c => if Injective c then 0 else 1) fun c => ?_).trans (add_le_add le_rfl hashes_clash)
  split_ifs with j
  swap; · exact (PMF.coe_le_one _ _).trans le_add_self
  exact (pin_run T K win (w := (pk, c)) ⟨len, i, j⟩ A _ h).trans le_self_add
theorem draws : Draws := fun G T K α win A even => by
  let start (u : Party G × Party G → Dig) (hedge x : Party G → Dig) : Dealt T K G :=
    (([], ()), fun i => ((((fun j => u (pairOf i j), hedge i), {}), { seed := x i, pk := RealKem.publicKeys K x }), []), RealKem.publicKeys K x)
  have l : reach T K win A = (lazy (Octet.law G) (.draw (unif (Party G × Party G → Dig)) fun u => .draw (unif (Party G → Dig)) fun hedge =>
      .draw (unif (Party G → Dig)) fun x => plainRun T K win A (start u hedge x)) (fun _ => none) True).toReal := by
    rw [reach, Model.adv, Env.Pr, Env.law_random, game_play]; rfl
  have fa : (unif (Dig × Dig)).toOuterMeasure {x | (K.gen x.1).1 = (K.gen x.2).1} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)))
  have k := keys_clash (G := G) K
  rw [l, keptGame, chance_run, sameKey]
  generalize (unif (Dig × Dig)).toOuterMeasure {x | (K.gen x.1).1 = (K.gen x.2).1} = s at fa k
  let a : ℝ≥0∞ := (G.n ^ 2 : ℕ) * s
  let b : ℝ≥0∞ := (G.n ^ 2 : ℕ) * .ofReal (1 / 2 ^ 512)
  have sum : (G.n : ℝ) ^ 2 * (s.toReal + 1 / 2 ^ 512) = (a + b).toReal := by
    rw [← mul_add, ENNReal.toReal_mul, ENNReal.toReal_add fa ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast, Nat.cast_pow]
  have fin : a + b ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fa, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  rw [sum, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) fin]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, fin⟩) (bind_le' fun u => bind_le' fun hedge => ?_)
  refine (bind_le (ε := fun x => (if Injective (RealKem.publicKeys K x) then 0 else 1) + b) fun x =>
    keys_run T K win (fun _ => even _) A (start u hedge x) fun _ => rfl).trans (add_le_add le_rfl ?_)
  rw [Linking.Guess.avg_plus]
  exact add_le_add k le_rfl
end MoulinMajority.Sealed.OnBytes.Moves.Making
