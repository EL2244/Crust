import Meta.Num
import Sylvanite.Witness.Clash
import Sylvanite.Witness.PrfSylvanite
/-! Outputs at different inputs differ, and the honest client meets the guessing bound. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Witness.Guess
open Final Final.Model Final.Scheme Privacy Witness.Live Clash
open Sylvanite.Comp hiding pure

section generic
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {H : ∀ q, R q}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- KeyGen succeeds and Evaluate returns one output at two places of `xs`. -/
noncomputable def clash (t : Bytes) (xs : List Bytes) : Comp Q R Bool :=
  keyed S fun sk _ => (fun vs => !decide (vs.filterMap id).Nodup) <$> values S sk t xs

open Classical in
/-- The reference experiment of `guesser_wins`. -/
noncomputable def found (t : Bytes) (l : List (List Bytes)) (sk : S.SK) (pk : Bytes) : Comp Q R Bool :=
  (fun o => decide (o.1.map Prod.fst = l.flatten ∧ o.1.map (some ·.2) = o.2 ∧ o.2.Nodup)) <$> do
    let ps ← sessions S sk pk t l
    (ps, ·) <$> values S sk t l.flatten

variable {S} (h : Laws S H)
include h

theorem eval_values (sk t xs) : (values S sk t xs).eval H = PMF.pure (xs.map (h.val sk t)) :=
  mem_values S (fun x => (h.evaluate sk t x).choose) (fun x => (h.evaluate sk t x).choose_spec) xs

theorem sessions_le (sk pk t l) : Pr ((sessions S sk pk t l).eval H) (fun ps =>
      ¬ (ps.map Prod.fst = l.flatten ∧ ps.map (some ·.2) = l.flatten.map (h.val sk t)))
    ≤ (l.map fun xs => Pr ((S.checked sk pk t xs).eval H) (· = false)).sum := by
  induction l with
  | nil => exact (pr_eq_zero (by simp [sessions])).le
  | cons xs l ih =>
    rw [List.map_cons, List.sum_cons, h.checked, Pr_map, sessions, eval_bind]
    refine Pr_bind_le_add _ _ _ _ le_rfl fun r hr => le_trans ?_ ih
    rw [eval_map, Pr_map]
    refine Pr_mono _ fun ps _ c ⟨e1, e2⟩ => c ?_
    rcases e : r.2.2.2 with _ | ys
    · simp [e] at hr
    have e3 : xs.map (h.val sk t) = ys.map some := by simpa [e] using hr
    have hl : xs.length = ys.length := by simpa using congrArg List.length e3
    have e4 : (xs.zip ys).map (some ·.2) = ys.map some := by
      conv_rhs => rw [← List.map_snd_zip hl.ge]
      rw [List.map_map]; rfl
    simp only [Option.getD_some, List.map_append, List.flatten_cons, e1, e2, e3, e4,
      List.map_fst_zip hl.le, and_self]

theorem found_le (t) {l} (hl : l ≠ []) : Pr ((keyed S (found S t l)).eval H) (· = false) ≤
    (l.map fun xs => Pr ((once S t xs).eval H) (· = false)).sum
      + Pr ((clash S t l.flatten).eval H) (· = true) := by
  simp only [once_keyed, clash, keyed, eval_bind, eval_coin, pr_bind_ex, ← ex_list_sum, ← ex_add]
  refine ex_mono _ fun s _ => ex_mono _ ?_
  rintro ⟨a, _ | ⟨sk, pk⟩⟩ -
  · obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    exact le_add_right le_self_add
  simp only [found, eval_map, eval_bind, eval_values h, PMF.pure_map, Pr_map]
  by_cases e : ((l.flatten.map (h.val sk t)).filterMap id).Nodup
  swap; · exact le_add_left ((Pr_le_one ..).trans (by rw [decide_eq_false e]; simp))
  refine le_add_right (le_trans ?_ (sessions_le h sk pk t l))
  erw [Pr_map]
  refine Pr_mono _ fun ps _ c ⟨e1, e2⟩ => ?_
  refine of_decide_eq_false c ⟨e1, e2, ?_⟩
  rw [← e2] at e ⊢
  rw [List.filterMap_map] at e
  have : (ps.map Prod.snd).Nodup := by simpa [Function.comp_def] using e
  simpa [List.map_map, Function.comp_def] using this.map (Option.some_injective _)

omit h

theorem onKey_keyed (f : S.SK → Bytes → Comp Q R Bool) :
    onKey S f = out (unif R) (keyed S f) [] true := by
  simp only [onKey, keyed, bind_assoc]
  congr 3; funext s; congr 1; funext ⟨_, o⟩; cases o <;> rfl

theorem found_ge (hS : ∀ H, Laws S H) {t l} {ε δ : ℝ≥0∞} (hl : l ≠ [])
    (he : ∀ xs ∈ l, Pr (out (unif R) (once S t xs) []) (· = false) ≤ ε)
    (hd : Pr (out (unif R) (clash S t l.flatten) []) (· = true) ≤ δ) :
    1 - (l.length * ε + δ) ≤ onKey S (found S t l) := by
  rw [onKey_keyed, ← rom_hon]
  refine true_ge ((Pointwise.rom.pr_le_sum (Finset.univ : Finset (Option (Fin l.length)))
    (a := fun _ => 1) (ε := 0) (B := fun _ => Bool)
    (d := fun i => hon (i.elim (clash S t l.flatten) fun i => once S t l[i.val]))
    (F := fun i b => b = i.isNone) fun H _ τ e u => ?_).trans ?_)
  · simp only [at_run_hon, one_mul, add_zero, Fintype.sum_option]
    exact (found_le (hS H) t hl).trans_eq
      ((add_comm ..).trans (congrArg _ (Fin.sum_univ_fun_getElem ..).symm))
  · simp only [rom_hon, one_mul, add_zero, Fintype.sum_option]
    rw [add_comm]
    exact add_le_add ((Finset.sum_le_card_nsmul _ _ ε fun i _ => he _ (by simp)).trans (by simp)) hd
end generic

/-! ### A uniform password -/

theorem pr_uniform {d : Finset Bytes} (hd : d.Nonempty) (s : Finset Bytes) :
    Pr (PMF.uniformOfFinset d hd) (· ∈ s) = ((d ∩ s).card : ℝ≥0∞) / d.card := by
  classical
  rw [Pr, PMF.toOuterMeasure_uniformOfFinset_apply]
  congr 3; ext; simp

theorem guessable_uniform {d : Finset Bytes} (hd : d.Nonempty) {len} (h : ∀ x ∈ d, x.length = len) (m : ℕ) :
    Guessable (PMF.uniformOfFinset d hd) m (m / d.card) :=
  ⟨⟨len, by simpa using h⟩, fun s hs => by
    rw [pr_uniform]
    gcongr
    exact (Finset.card_le_card Finset.inter_subset_right).trans hs⟩

theorem pr_candidates {d : Finset Bytes} (hd : d.Nonempty) {l : List Bytes} (hn : l.Nodup)
    (h : ∀ x ∈ l, x ∈ d) : Pr (PMF.uniformOfFinset d hd) (· ∈ l) = (l.length : ℝ≥0∞) / d.card := by
  have := pr_uniform hd l.toFinset
  rw [Finset.inter_eq_right.2 fun x hx => h x (by simpa using hx), List.toFinset_card_of_nodup hn] at this
  simpa using this

/-! ### Sylvanite -/
open Suite Seeding Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

noncomputable abbrev sch := scheme T.W (attempts T.W) T.Good T.β

/-- The answers of H2. -/
def h2Val : (Σ q, (C.seeding N).R q) → Option Digest
  | ⟨.inl (.inl (.h2 ..)), r⟩ => some r
  | _ => none

/-- The call of H2 that Evaluate makes, if it makes one. -/
noncomputable def lastQ (sk : (C.suite N).ServerKey) (t x : Bytes) :
    (C.seeding N).M (Option (C.seeding N).Q) :=
  match partialInv T.W.tag t, partialInv T.W.input x with
  | some t, some x => (C.seeding N).lift do
    let some h := (C.suite N).H.toH (← hash (.ht sk.kid t)) | pure none
    let v : P.F := (C.suite N).H.toX (← hash (.h1 sk.kid t x))
    pure (some (.inl (.inl (.h2 sk.kid t x (P.chi (P.tagKey sk.coins.k h + v))))))
  | _, _ => pure none

noncomputable def lastQs (sk : (C.suite N).ServerKey) (t : Bytes) :
    List Bytes → (C.seeding N).M (List (C.seeding N).Q)
  | [] => pure []
  | x :: xs => do let q ← lastQ T sk t x; (q.toList ++ ·) <$> lastQs sk t xs

noncomputable def gen (s : Digest) :
    (C.seeding N).M (ℕ × Option (((C.suite N).ServerKey × Bytes) × Bytes)) := do
  let (l, k) ← (attempts T.W).keyGen s
  let some (a, k) := k | pure (l, none)
  let d ← extra (Z := C.seeding N) (.kid2 k.π)
  pure (l, some ((k, C.encSk s a d k.kid), T.W.pk (k.pk, k.π)))

noncomputable def named (t : Bytes) (xs : List Bytes) : (C.seeding N).M (List (C.seeding N).Q) := do
  let k ← gen T (← coin (PMF.uniformOfFintype Digest))
  k.2.elim (pure []) fun k => lastQs T k.1.1 t xs

theorem keyGen_eq (s) : T.sch.keyGen (encD s) = liftR (gen T s) := by
  simp only [Setting.sch, Final.typed, partialInv_left encD_injective]; rfl

theorem lastQ_val (H sk t x) : ∃ o, (lastQ T sk t x).val H = some o ∧
    ∀ y, ((C.seeding N).wPrf T.W sk.kid sk.coins.k t x).val H = some (some y) →
      ∃ t' x' F, T.W.input x' = x ∧ o = some (.inl (.inl (.h2 sk.kid t' x' F))) ∧
        y = H (.inl (.inl (.h2 sk.kid t' x' F))) := by
  unfold lastQ wPrf
  rcases ht : partialInv T.W.tag t with _ | t' <;> rcases hx : partialInv T.W.input x with _ | x'
  iterate 3 exact ⟨none, rfl, nofun⟩
  simp only [val_lift, prf, val_bind, val_hash, Option.bind_some]
  rcases (C.suite N).H.toH _ with _ | h
  · exact ⟨none, rfl, nofun⟩
  refine ⟨_, rfl, fun y hy => ⟨t', x', _, (T.W_ok.input.isPartialInv _ _).1 hx, rfl, ?_⟩⟩
  simp only [val_bind, val_hash, Option.bind_some] at hy
  split_ifs at hy
  · cases hy
  · cases hy; rfl

theorem clash_twice (O t) {xs : List Bytes} (hn : xs.Nodup) :
    Pr ((clash (sch T) t xs).eval O) (· = true) ≤
      Pr ((named T t xs).eval (T.β.typedFn O)) (Twice h2Val (T.β.typedFn O)) := by
  set H := T.β.typedFn O
  have low : ∀ {α} (c : (C.seeding N).M α), ((liftR c).subst T.β.lower).eval O = c.eval H :=
    fun c => (T.eval_subst_lower O _).trans (eval_liftR' _ c)
  simp only [clash, keyed, named, eval_bind, eval_coin, pr_bind_ex]
  rw [show (sch T).seed = uniformDigest from rfl, ex_map]
  refine ex_mono _ fun s _ => ?_
  rw [show (sch T).keyGen (encD s) = (T.sch.keyGen (encD s)).subst T.β.lower from rfl, keyGen_eq]
  erw [low]
  refine ex_mono _ ?_
  rintro ⟨_, _ | ⟨⟨sk, enc⟩, pk⟩⟩ -
  · simp
  choose q hq hy using lastQ_val T H sk t
  choose w hw using fun x => ((T.det_wPrf sk.kid sk.coins.k t x).eval_pure H).imp fun _ =>
    (T.det_wPrf ..).val_of_eval
  have e1 : (lastQs T sk t xs).eval H = PMF.pure (xs.flatMap fun x => (q x).toList) := by
    clear hn; induction xs with
    | nil => rfl
    | cons x xs ih => simp [lastQs, eval_of_val (hq x), ih, PMF.pure_map]
  have e2 := mem_values (sch T) (H := O) (sk := (sk, enc)) (t := t) (fun x => (0, (w x).map encD))
    (fun x => by
      simp only [sch, scheme, Scheme.lower, Final.typed, attempts, subst_map, eval_map]
      erw [low, eval_map, eval_of_val (hw x), PMF.pure_map, PMF.pure_map]; rfl) xs
  simp only [Option.elim, eval_map, e1]
  erw [e2]
  rw [PMF.pure_map]
  by_cases c : Twice h2Val H (xs.flatMap fun x => (q x).toList)
  · exact (Pr_le_one ..).trans (by simp [c])
  refine (pr_eq_zero ?_).le.trans zero_le
  simp only [PMF.mem_support_pure_iff, forall_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
    List.filterMap_map]
  refine List.pairwise_filterMap.2 (hn.imp_of_mem fun {x x'} hx hx' ne b hb b' hb' e => c ?_)
  obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨y', h2, rfl⟩ := Option.map_eq_some_iff.1 hb'
  obtain rfl := encD_injective e
  obtain ⟨t₁, x₁, F₁, rfl, a1, b1⟩ := hy x y ((hw _).trans (congrArg some h1))
  obtain ⟨t₂, x₂, F₂, rfl, a2, b2⟩ := hy x' y ((hw _).trans (congrArg some h2))
  refine ⟨_, List.mem_flatMap.2 ⟨_, hx, Option.mem_toList.2 a1⟩, _, List.mem_flatMap.2 ⟨_, hx', Option.mem_toList.2 a2⟩,
    fun e => ne ?_, y, congrArg some b1.symm, congrArg some b2.symm⟩
  cases e; rfl

theorem named_cost (t xs) : (named T t xs >>= seen).QBound (T.cKey + 3 * xs.length) := by
  have one : ∀ {α} {c : (C.seeding N).M α} {n}, c.Cost (Weigh.wz _ 1 1) n → c.QBound n :=
    fun h => h.mono_weight fun q => under_one q
  have q2 : ∀ sk x, (lastQ T sk t x).QBound 2 := fun sk x => by
    unfold lastQ; split
    swap; · exact .pure _ _
    refine one (Weigh.lift_cost (.bind' (m := 1) (Weigh.hc _) (fun r => ?_) le_rfl))
    split
    swap; · exact .pure _ _
    exact .bind' (Weigh.hc _) (fun _ => .pure _ 0) le_rfl
  have qs : ∀ sk xs, (lastQs T sk t xs).QBound (2 * xs.length) ∧
      Omu.All (·.length ≤ xs.length) (lastQs T sk t xs) := fun sk xs => by
    induction xs with
    | nil => exact ⟨.pure _ _, le_rfl⟩
    | cons x xs ih =>
      exact ⟨(q2 sk x).bind' (fun _ => ih.1.map _) (by simp; omega),
        .bind _ fun o => ih.2.map fun l h => by cases o <;> simp <;> omega⟩
  rw [named, bind_assoc]
  refine .bind' (.coin _ 0) (fun s => ?_) (zero_add _).le
  rw [bind_assoc]
  refine .bind (one (.bind' (m := 1) ((Weigh.keyGen_cost T.faithful T.costPk _).map _) (fun o => ?_)
    (by rw [Setting.cKey, one_mul]; rfl))) fun ⟨_, k⟩ => ?_
  · rcases o with ⟨l, _ | ⟨i, k⟩⟩
    exacts [.pure _ _, .bind' (Weigh.extra_cost _) (fun _ => .pure _ 0) le_rfl]
  · cases k
    · exact .pure _ _
    · exact (then_seen_cost (qs ..).1 (qs ..).2).mono (by omega)

theorem h2Val_rare (q a) :
    Pr (unif (C.seeding N).R q) (fun r => h2Val ⟨q, r⟩ = some a) ≤ (2 ^ num(digestBits))⁻¹ := by
  rcases q with ((_ | _ | _ | _ | _ | _) | _) | _
  case inl.inl.h2 =>
    refine (Hidden.pr_unif_unique fun a b ha hb => Option.some.inj (ha.trans hb.symm)).trans_eq ?_
    rw [← Nizk.KeyCfg.card_digest]; rfl
  all_goals exact (pr_eq_zero fun _ _ => nofun).le.trans zero_le

/-- **Outputs at different inputs differ** under an honest key, up to the birthday bound. -/
theorem clash_le (t) {xs : List Bytes} (hn : xs.Nodup) {n : ℕ} (h : T.cKey + 3 * xs.length ≤ n) :
    Pr (out (unif _) (clash (sch T) t xs) []) (· = true) ≤ n * (n * (2 ^ num(digestBits))⁻¹) := by
  refine le_trans ?_ (Clash.clash_le h2Val h2Val_rare ((named_cost T t xs).mono h))
  rw [← out_read T.β]
  refine ro_le_of_eval _ fun O _ => (clash_twice T O t hn).trans_eq ?_
  rw [eval_subst_of (T.β.typedFn O) O _ (T.β.eval_read O), eval_clash]

/-- **The guessing bound is met.** The password is uniform in `d`. With the answers to `l.length`
requests the honest client finds it with probability at least `(1 - 2^-54) g / |d|`, `g` the number
of outputs; the game's bound is `(g + 1) / |d|`. -/
theorem guesser_ge (hL : T.Lens) (hK : T.cKey ≤ 2 ^ 41) {t} {l : List (List Bytes)} {ε}
    (hε : ε ≤ 1 / 2 ^ 75) (he : ∀ xs ∈ l, Pr (out (unif _) (once (sch T) t xs) []) (· = false) ≤ ε)
    {d : Finset Bytes} (hd : d.Nonempty) {len} (hlen : ∀ x ∈ d, x.length = len)
    (hn : l.flatten.Nodup) (hm : ∀ x ∈ l.flatten, x ∈ d) {g} (hg : l.length * P.nMain = g)
    (hg' : l.flatten.length = g) (hs : l.length ≤ 2 ^ 20 ∧ g ≤ 2 ^ 25) :
    (g : ℝ≥0∞) / d.card * (1 - 1 / 2 ^ 54) ≤ (sch T).pwAdv (M := rom _ _) g ((g + 1 : ℕ) / d.card)
      (guesser (sch T) (PMF.uniformOfFinset d hd) t l) := by
  by_cases hl : l = []
  · subst hl; subst hg'; simp
  have := syl_guesser T.W T.Good T.β (t := t) (l := l) (guessable_uniform hd hlen (l.length * P.nMain + 1))
  rw [pr_candidates hd hn hm, hg, hg'] at this
  refine le_trans ?_ this
  gcongr
  refine le_trans ?_ (found_ge (laws T hL) hl he (clash_le T t hn (n := 2 ^ 42) (by omega)))
  gcongr
  have h1 : (l.length : ℝ≥0∞) ≤ 2 ^ 20 := by exact_mod_cast hs.1
  refine (add_le_add (mul_le_mul' h1 hε) le_rfl).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.toReal_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ℝ) ^ num(digestBits) = (2 ^ 64) ^ num(digestWords) by rw [← pow_mul]]
  norm_num

end Sylvanite.Witness.Guess
