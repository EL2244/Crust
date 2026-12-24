import Flurry.Model.BridgeList
import Flurry.Model.Proof.Bridge.Top
import Flurry.Proof.Figures
import Flurry.Proof.StrongTop
import Common.Hops.Main
/-! # The bound under a list hash that the attacker names

At fixed tables the first hash calls give the same answers on both sides and change no state, so CarriesAt applies at the
named hash. Two lives meet rarely under every hash at once, since no twelve openings of one party share a digest under any
hash, but with a chance of 2^-512. -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Function MeasureTheory
open scoped ENNReal
variable {W : Scene} {w : ℕ}

/-! ## The bound carries over -/
theorem gameAt_early (a : Rho × Mat) (p : Seat W → Seat W → Tag) (x : Move W)
    (K : x.Reply → Prog (Call W.G) Call.Reply (Strong.Many W.G w)) :
    gameAt a p (fun _ _ => earlyCall x >>= K) = early x >>= fun r => gameAt a p fun _ _ => K r := by
  cases x <;> rfl

theorem naming_split (hc : CarriesAt W) (g : GameTables W) (a : Rho × Mat) (p : Seat W → Seat W → Tag) (q : Course W w) :
    fixed g (naming (fun won _ => won) a p q) True ≤ fixed g (gameAt a p fun _ _ => lifting a.1 a.2 q) True +
      fixed g (naming (fun _ T => T.Clash) a p q) True := by
  induction q with
  | ret c => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simp)) bot_le
  | draw μ k ih => exact bind_true_le μ _ _ _ ih
  | ask x k ih =>
    rcases x with x | lh
    · simp only [naming, lifting, gameAt_early, fixed_bindM]
      exact bind_true_le _ _ _ _ ih
    · simp only [naming, lifting]
      rw [lower_fixed, lower_fixed]
      refine (played_split lh _ a p (rest (k ())) (E' := fun won T => won ∧ ¬ T.Clash) (E'' := fun _ T => T.Clash)
        fun won T h => ?_).trans (add_le_add (hc lh (fOf lh g) g (agree_fOf lh g) a p w (rest (k ()))) le_rfl)
      by_cases c : T.Clash
      exacts [.inr c, .inl ⟨h, c⟩]

/-- The chance of two equal lives under the named hash. -/
def clashNamed (ℬ : Namer W w) : ℝ := Common.Pr (aside GIn.law do
  let A ← sample (unif Mat); let p ← sample (unif _); let rho ← sample (unif Rho)
  naming (fun _ T => T.Clash) (rho, A) p (ℬ rho A))

theorem carriesNamed (hc : CarriesAt W) (ℬ : Namer W w) :
    chanceNamed ℬ ≤ Strong.odds (liftNamed ℬ) Strong.Beyond + clashNamed ℬ := by
  unfold chanceNamed clashNamed Strong.odds
  refine pr_aside_le GIn.law _ _ _ fun g => ?_
  simp only [fixed_sample_bind]
  refine bind_true_le _ _ _ _ fun A => ?_
  refine bind_true_le _ _ _ _ fun p => ?_
  simp only [play, fixed_sample_bind]
  exact bind_true_le _ _ _ _ fun rho => naming_split hc g (rho, A) p (ℬ rho A)

/-! ## The counts -/
/-- The reduction as a host: its state holds the named hash and the wrapper's notes. -/
def hostNamed : (x : Move W ⊕ Dig) → Option Dig × Notes → Prog (Call W.G) Call.Reply (Named W x × Option Dig × Notes)
  | .inl x, (none, N) => (fun r => (r, none, N)) <$> earlyCall x
  | .inl x, (some lh, N) => (fun r => (r.1, some lh, r.2)) <$> ((sim lh x).run N).via upCall
  | .inr lh, (o, N) => pure ((), some (o.getD lh), N)

theorem serve_rest (lh : Dig) (rho : Rho) (A : Mat) (q : Course W w) (N : Notes) :
    Prod.fst <$> q.serve hostNamed (some lh, N) =
      Prod.fst <$> (rest q rho A).serve (fun x s => ((sim lh x).run s).via upCall) N := by
  induction q generalizing N with
  | ret c => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b N)
  | ask x k ih =>
    rcases x with x | lh'
    · show Prod.fst <$> (((fun r => (r.1, some lh, r.2)) <$> ((sim lh x).run N).via upCall) >>= fun r =>
          (k r.1).serve hostNamed r.2) = Prod.fst <$> (((sim lh x).run N).via upCall >>= fun r =>
          (rest (k r.1) rho A).serve (fun x s => ((sim lh x).run s).via upCall) r.2)
      rw [_root_.bind_map_left, _root_.map_bind, _root_.map_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2)
    · exact ih () N

/-- What the reduction hands in. -/
def handIn (c : Claimed w) : Strong.Many W.G w := ⟨toVouch W c.head, c.pk, c.msg, c.m, c.few, c.sig⟩

theorem lifting_eq (rho : Rho) (A : Mat) (q : Course W w) :
    lifting rho A q = handIn <$> Prod.fst <$> q.serve hostNamed (none, ⟨0, fun _ => none⟩) := by
  induction q with
  | ret c => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih =>
    rcases x with x | lh
    · show earlyCall x >>= (fun r => lifting rho A (k r)) = handIn <$> Prod.fst <$>
        (((fun r => (r, none, (⟨0, fun _ => none⟩ : Notes))) <$> earlyCall x) >>= fun r => (k r.1).serve hostNamed r.2)
      rw [_root_.bind_map_left, _root_.map_bind, _root_.map_bind]
      exact congrArg _ (funext ih)
    · show lift lh (rest (k ())) rho A = handIn <$> Prod.fst <$> (k ()).serve hostNamed (some lh, ⟨0, fun _ => none⟩)
      rw [serve_rest lh rho A, lift_eq, liftRun, via_serve, Functor.map_map]; rfl

theorem up_calls (M : Marks) (x : Call W.G ⊕ ℕ) : (upCall x).Calls M.fn (1 * (upMark M.fn x).toNat) := by
  rcases x with x | κ
  · exact (Prog.Calls.call x).mono (Nat.one_mul _).ge
  · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map

theorem hostNamed_calls (M : Marks) (x : Move W) (s : Option Dig × Notes) : (hostNamed (.inl x) s).Calls M.fn (cost M x) := by
  obtain ⟨_ | lh, N⟩ := s
  · cases x <;> first | exact (Prog.Calls.call _).map | trivial
  · exact ((Prog.Calls.via (up_calls M) (sim_calls lh M x N)).mono (Nat.one_mul _).le).map

theorem calls_lifting (rho : Rho) (A : Mat) (M : Marks) {o : Move W → Bool} {k m : ℕ} (hk : ∀ x, cost M x ≤ k * (o x).toNat)
    {q : Course W w} (h : q.Calls (onMoves o) m) : (lifting rho A q).Calls M.fn (k * m) := by
  rw [lifting_eq]
  refine (Prog.Calls.serve (fun x s => ?_) h _).map.map
  rcases x with x | lh
  · exact (hostNamed_calls M x s).mono (hk x)
  · trivial

theorem sends_named (ok : W.Ok) (ℬ : Namer W w) {qS qD v : ℕ}
    (hA : Requests ℬ qS qD v) : Sends (liftNamed ℬ) ((W.L.n + 1) * qS) qD v := by
  have two : 2 ≤ W.L.n := ok.1.1.trans ok.1.2.1
  refine fun rho A => ⟨?_, ?_, ?_⟩
  · rw [other_fn]
    refine calls_lifting rho A .other (fun x => ?_) (hA rho A).1
    cases x <;> simp [cost, Marks.other, Move.isHash] <;> omega
  · rw [draw_fn, ← Nat.one_mul qD]
    refine calls_lifting rho A .draw (fun x => ?_) (hA rho A).2.1
    cases x <;> simp [cost, Marks.draw, Move.isDraw]
  · rw [shown_fn, ← Nat.one_mul v]
    refine calls_lifting rho A .shown (fun x => ?_) (hA rho A).2.2
    cases x <;> simp [cost, Marks.shown, Move.isReveal]

theorem obeys_named (ℬ : Namer W w) {r : Rules} (hF : r.Bounds (onMoves Move.isHash) fun i : Rho × Mat => ℬ i.1 i.2) :
    Obeys (r.under id 0) (liftNamed ℬ) := by
  have : Nonempty (Option Dig × Notes) := ⟨none, ⟨0, fun _ => none⟩⟩
  have := bounds_free (first := fun i : Rho × Mat => pure (i, ((none, ⟨0, fun _ => none⟩) : Option Dig × Notes)))
    (host := hostNamed) (last := fun (c : Claimed w) _ => pure (handIn c : Strong.Many W.G w))
    (o' := Call.isHash) (fun x s hx => ?_) (fun _ => trivial) (fun x s hx => ?_) (fun _ _ => trivial) hF
  · refine (congrArg ((r.under id 0).Bounds Call.isHash) (funext fun i => ?_)).mp this
    rw [liftNamed, lifting_eq, Functor.map_map, ← bind_pure_comp]; rfl
  · obtain ⟨_ | lh, N⟩ := s <;> rcases x with x | lh' <;> first | exact absurd hx Bool.false_ne_true | cases x with
      | g x => exact ⟨.g x, id, rfl, rfl⟩
      | h y => exact ⟨.h y, id, rfl, rfl⟩
      | _ => exact absurd hx Bool.false_ne_true
  · rcases x with x | lh
    · rw [hash_fn]
      refine ((hostNamed_calls .hash x s).mono ?_).law
      cases x <;> first | exact absurd rfl hx | simp [cost, Marks.hash]
    · trivial

/-! ## Equal lives are rare under every hash -/
/-- Party i's commitments under lh on each opening of the list have the digest d. -/
def allProg (lh : Dig) (i : Seat W) (d : Dig) : List Seed → Below W Prop
  | [] => pure True
  | op :: l => .ask (.inr (.commit (.piece (.ofFn lh) i) op)) fun v => if v.1 = d then allProg lh i d l else pure False

theorem fixed_all (lh : Dig) (i : Seat W) (d : Dig) (g : GameTables W) (l : List Seed)
    (h : ∀ op ∈ l, cmAt (fOf lh g) lh (num i) op = d) : fixed g (allProg lh i d l) True = 1 := by
  induction l with
  | nil => exact PMF.pure_apply_self _
  | cons op l ih =>
    have e := h op (by simp)
    rw [cmAt_fOf] at e
    show fixed g (if _ = d then allProg lh i d l else pure False) True = 1
    rw [if_pos e]; exact ih fun o ho => h o (by simp [ho])

theorem lazy_all (lh : Dig) (i : Seat W) (d : Dig) (l : List Seed) (hl : l.Nodup) (T)
    (hT : ∀ op ∈ l, T (.inr (.commit (.piece (.ofFn lh) i) op)) = none) :
    lazy (lawsH (GIn.law (G := W.G))) (allProg lh i d l) T True ≤ oneDig ^ l.length := by
  induction l generalizing T with
  | nil => exact (PMF.coe_le_one _ _).trans_eq (pow_zero _).symm
  | cons op l ih =>
    simp only [allProg, lazy, hT op (by simp)]
    rw [bind_true]
    refine le_trans (mean_mono _ (g' := fun v : Dig × Cover => ind (v.1 = d) * oneDig ^ l.length) fun v _ => ?_) (le_of_eq ?_)
    · by_cases e : v.1 = d
      · rw [if_pos e, ind_pos e, one_mul]
        refine ih (List.nodup_cons.1 hl).2 _ fun o ho => ?_
        have ne : o ≠ op := fun c => (List.nodup_cons.1 hl).1 (c ▸ ho)
        simpa [Function.update, ne] using hT o (by simp [ho])
      · rw [if_neg e]
        exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simp)) bot_le
    · show mean (unif (Dig × Cover)) (fun v => ind (v.1 = d) * oneDig ^ l.length) = _
      simp only [mul_comm _ (oneDig ^ l.length)]
      rw [mean_mul, mean_unif_prod]; simp only [mean_const]
      rw [mean_is_dig, List.length_cons, pow_succ]

/-- A sum over a whole type, kept folded since the types here are vast. -/
@[irreducible] def total {ι : Type} [Fintype ι] (F : ι → ℝ≥0∞) : ℝ≥0∞ := ∑ c, F c
theorem le_total {ι : Type} [Fintype ι] (F : ι → ℝ≥0∞) (c : ι) : F c ≤ total F := by
  unfold total; exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ c)
theorem measurable_total {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {F : ι → Ω → ℝ≥0∞} (h : ∀ c, Measurable (F c)) :
    Measurable fun g => total fun c => F c g := by
  unfold total; exact Finset.measurable_sum _ fun c _ => h c
theorem lintegral_total {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (ν : Measure Ω) {F : ι → Ω → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ c, Measurable (F c)) (hb : ∀ c, ∫⁻ g, F c g ∂ν ≤ b) : ∫⁻ g, total (fun c => F c g) ∂ν ≤ Fintype.card ι * b := by
  unfold total
  rw [lintegral_finsetSum _ fun c _ => h c, ← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ b fun c _ => hb c
theorem few_or_twelve {α : Type} (S : Set α) : S.encard ≤ (11 : ℕ) ∨ ∃ e : Fin 12 ↪ α, ∀ k, e k ∈ S := by
  refine (le_or_gt _ _).imp id fun big => ?_
  obtain ⟨t, ht, e⟩ := Set.exists_subset_encard_eq (k := (12 : ℕ)) (Order.add_one_le_of_lt big)
  have fin : t.Finite := Set.finite_of_encard_eq_coe e
  have : Fintype t := fin.fintype
  have c : Fintype.card t = 12 := by
    rw [Set.encard, ENat.card_eq_coe_fintype_card] at e; exact_mod_cast e
  let f := (Fintype.equivFinOfCardEq c).symm
  exact ⟨f.toEmbedding.trans (.subtype _), fun k => ht (f k).2⟩
theorem card_twelve {α β : Type} [Fintype α] [Fintype β] [Fintype (β × β × (Fin 12 ↪ α))] {x : ℝ≥0∞} (x0 : x ≠ 0) (xt : x ≠ ⊤)
    (ha : (Fintype.card α : ℝ≥0∞) = x ^ 3) (hb : (Fintype.card β : ℝ≥0∞) = x ^ 4) :
    (Fintype.card (β × β × (Fin 12 ↪ α)) : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞)⁻¹ ^ 12 ≤ (Fintype.card β : ℝ≥0∞)⁻¹ := by
  have e : Fintype.card (β × β × (Fin 12 ↪ α)) ≤ Fintype.card β * (Fintype.card β * Fintype.card α ^ 12) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, Fintype.card_fin]
    gcongr; exact Nat.descFactorial_le_pow _ _
  have e' : (Fintype.card (β × β × (Fin 12 ↪ α)) : ℝ≥0∞) ≤ x ^ 4 * (x ^ 4 * (x ^ 3) ^ 12) := by
    rw [← ha, ← hb]; exact_mod_cast e
  rw [hb]
  refine (mul_le_mul' e' le_rfl).trans_eq ?_
  calc _ = (x * x⁻¹) ^ 44 * x⁻¹ ^ 4 := by rw [ENNReal.inv_pow]; ring
    _ = _ := by rw [ENNReal.mul_inv_cancel x0 xt, one_pow, one_mul, ENNReal.inv_pow]

/-- At least 1 if, under some hash, twelve different openings give party i one digest. -/
def crowded (i : Seat W) (g : GameTables W) : ℝ≥0∞ :=
  total fun c : Dig × Dig × (Fin 12 ↪ Seed) => fixed g (allProg c.1 i c.2.1 (.ofFn c.2.2)) True

theorem twin_le (lh : Dig) (i : Seat W) (g : GameTables W) : twin (fOf lh g) lh (num i) ≤ 11 * oneSeed + crowded i g := by
  refine mean_le _ fun op _ => ?_
  rcases few_or_twelve {o | cmAt (fOf lh g) lh (num i) o = cmAt (fOf lh g) lh (num i) op} with few | ⟨e, he⟩
  · refine le_add_right (le_trans (mean_mono _ fun o _ => ind_mono And.right) ((mean_unif_set _ 11 few).trans_eq ?_))
    rw [div_eq_mul_inv, oneSeed, Nat.cast_ofNat]
  · refine le_add_left ((mean_ind_le_one _ _).trans ?_)
    rw [← fixed_all lh i _ g (.ofFn e) fun o ho => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ho; exact he k]
    exact le_total (fun c : Dig × Dig × (Fin 12 ↪ Seed) => fixed g (allProg c.1 i c.2.1 (.ofFn c.2.2)) True) (lh, _, e)

theorem measurable_crowded (i : Seat W) : Measurable (crowded i) := measurable_total fun _ => measurable_fixed_true _

theorem crowded_whole (i : Seat W) : ∫⁻ g, crowded i g ∂whole (lawsH (GIn.law (G := W.G))) ≤ oneDig := by
  refine (lintegral_total _ (b := oneDig ^ 12) (fun _ => measurable_fixed_true _) fun c => ?_).trans
    (card_twelve (x := 2 ^ 128) (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (by rw [card_Seed, ← pow_mul]) (by rw [card_Dig, ← pow_mul]))
  rw [← law_aside_true, law_aside]
  exact (lazy_all c.1 i c.2.1 _ (List.nodup_ofFn.2 c.2.2.injective) _ fun _ _ => rfl).trans_eq (by rw [List.length_ofFn])

/-- A bound on the mean weight of a new life under every hash. -/
def anyWeight (g : GameTables W) : ℝ≥0∞ := oneSeed + oneDig + ∑ i : Seat W, (11 * oneSeed + crowded i g)

theorem any_whole (ok : W.Ok) : ∫⁻ g, anyWeight g ∂whole (lawsH (GIn.law (G := W.G))) ≤ 2 * (2 ^ 10 * oneSeed) := by
  have n : (W.L.n : ℝ≥0∞) ≤ 128 := by exact_mod_cast ok.1.2.2.1
  unfold anyWeight
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun i _ => (measurable_crowded i).const_add _]
  calc _ ≤ oneSeed + oneSeed + ∑ _i : Seat W, (11 * oneSeed + oneSeed) := by
        gcongr with i
        · exact oneDig_le
        · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
          exact add_le_add le_rfl ((crowded_whole i).trans oneDig_le)
    _ = (2 + W.L.n * 12) * oneSeed := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (2 + 128 * 12) * oneSeed := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr; norm_num

theorem clash_naming (g : GameTables W) (a : Rho × Mat) (p : Seat W → Seat W → Tag) (q : Course W w) {n : ℕ}
    (h : q.Calls (onMoves Move.isDraw) n) :
    fixed g (naming (fun _ T => T.Clash) a p q) True ≤ (n.choose 2 : ℕ) * anyWeight g := by
  induction q with
  | ret c => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simp)) bot_le
  | draw μ k ih => exact (bind_true μ _).trans_le (mean_le _ fun b _ => ih b (h b))
  | ask x k ih =>
    rcases x with x | lh
    · simp only [naming, fixed_bindM, bind_true]
      exact mean_le _ fun r _ => ih r ((h.2 r).mono (Nat.sub_le _ _))
    · simp only [naming]
      rw [lower_fixed]
      refine (clash_fixed lh _ g a p (rest (k ())) (qD := n) ?_).trans (mul_le_mul' le_rfl ?_)
      · rw [← Nat.one_mul n]
        refine Prog.Calls.via (fun x => ?_) ((h.2 ()).mono (Nat.sub_le _ _))
        rcases x with x | lh'
        · exact (Prog.Calls.call x).mono (Nat.one_mul _).ge
        · trivial
      · exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => twin_le lh i g)

theorem rareNamed (ok : W.Ok) (ℬ : Namer W w) {qD : ℕ} (hA : ∀ rho A, (ℬ rho A).Calls (onMoves Move.isDraw) qD) :
    clashNamed ℬ ≤ qD ^ 2 / 2 ^ 374 := by
  have pairs : ((qD.choose 2 : ℕ) : ℝ≥0∞) * 2 ≤ (qD : ℝ≥0∞) ^ 2 := by
    have : qD.choose 2 * 2 ≤ qD ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact_mod_cast this
  have top : (2 : ℝ≥0∞) ^ 10 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  unfold clashNamed Common.Pr
  rw [law_aside_true]
  refine le_trans (ENNReal.toReal_mono (b := (qD : ℝ≥0∞) ^ 2 / 2 ^ 374)
    (ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (pow_ne_zero _ two_ne_zero)) ?_) (le_of_eq ?_)
  · calc _ ≤ ∫⁻ g, (qD.choose 2 : ℕ) * anyWeight g ∂whole (lawsH (GIn.law (G := W.G))) := by
          refine lintegral_mono fun g => ?_
          simp only [fixed_sample_bind, bind_true]
          exact mean_le _ fun A _ => mean_le _ fun p _ => mean_le _ fun rho _ => clash_naming g (rho, A) p _ (hA rho A)
      _ ≤ (qD.choose 2 : ℕ) * (2 * (2 ^ 10 * oneSeed)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
          exact mul_le_mul' le_rfl (any_whole ok)
      _ ≤ _ := by
          rw [← mul_assoc, oneSeed, card_Seed, div_eq_mul_inv, show 384 = 10 + 374 from rfl, pow_add,
            ENNReal.mul_inv (.inl (pow_ne_zero _ two_ne_zero)) (.inl top), ← mul_assoc (2 ^ 10),
            ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) top, one_mul]
          exact mul_le_mul' pairs le_rfl
  · rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]

theorem secureList_of (ok : W.Ok) (b : Strong.IdealBound) (hc : CarriesAt W) (hm : Met W) : SecureList W :=
  fun w ℬ _ qD v _ hA hF => (carriesNamed hc ℬ).trans (add_le_add
    (b W.G _ _ _ hm.1 hm.2.1 w (liftNamed ℬ) _ qD v _ (sends_named ok ℬ hA) (obeys_named ℬ hF))
    (rareNamed ok ℬ fun rho A => (hA rho A).2.1))

set_option exponentiation.threshold 400 in
theorem figuresList_of (ok : W.Ok) (hs : SecureList W) (hm : Met W) : FiguresList W := by
  intro w ℬ q qS qD v hA hq hn hS hD hU 𝒜
  have n : W.L.n ≤ 128 := ok.1.2.2.1
  have S72 : (W.L.n + 1) * qS ≤ 2 ^ 72 := (Nat.mul_le_mul (Nat.succ_le_succ n) hS).trans (by norm_num)
  have D64 : (qD : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hD
  have few : (qD : ℝ) ^ 2 / 2 ^ 374 ≤ 1 / 2 ^ 200 :=
    calc _ ≤ ((2 : ℝ) ^ 64) ^ 2 / 2 ^ 374 := by gcongr
      _ ≤ _ := by norm_num
  refine (hs w ℬ qS qD v _ hA ((Hop.rulesMeet _ _ _ _ _).1 _ q hq)).trans
    ((add_le_add (Setup.terms_le 𝒜 hm.2.2 n hn S72 hD hU) few).trans ?_)
  rw [add_assoc, add_assoc, add_assoc (ite _ _ _)]
  exact add_le_add le_rfl (add_le_add le_rfl (by norm_num))

theorem rest_via (q : Prog (Move W) Move.Reply (Claimed w)) (rho : Rho) (A : Mat) :
    rest (q.via fun x => call (Sum.inl x)) rho A = q := by
  induction q with
  | ret c => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem under_id (r : Rules) : r.under id 0 = r := by
  cases r with | mk g s => cases g; simp [Rules.under, Gains.under]
theorem calls_atOnce (lh : Dig) (ℬ : Attacker W w) (rho A) {o : Move W → Bool} {n : ℕ} (h : (ℬ rho A).Calls o n) :
    (atOnce lh ℬ rho A).Calls (onMoves o) n :=
  ⟨Nat.zero_le _, fun _ => (Prog.Calls.via (k := 1) (o' := onMoves o)
    (fun x => (Prog.Calls.call (R := Named W) (Sum.inl x)).mono (Nat.one_mul _).ge) h).mono (Nat.one_mul _).le⟩
theorem includes : Includes W := fun lh w ℬ => by
  refine ⟨by simp only [chanceNamed, chance, overall, atOnce, naming, played, rest_via], funext₂ fun rho A => ?_,
    fun _ _ _ h rho A => ⟨calls_atOnce lh ℬ rho A (h rho A).1, calls_atOnce lh ℬ rho A (h rho A).2.1,
      calls_atOnce lh ℬ rho A (h rho A).2.2⟩, fun r hF => ?_⟩
  · simp only [liftNamed, atOnce, lifting, lift, rest_via]
  · have := bounds_free (first := fun i : Rho × Mat => (.ask (.inr lh) fun _ => pure (i, ()) : Prog _ (Named W) _))
      (host := fun x s => (·, s) <$> call (R := Named W) (Sum.inl x)) (last := fun (c : Claimed w) _ => pure c) (o' := onMoves Move.isHash)
      (fun x s hx => ⟨.inl x, id, hx, rfl⟩) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun x s hx => ⟨by simpa [onMoves] using hx, fun _ => trivial⟩) (fun _ _ => trivial) hF
    rw [under_id] at this
    refine (congrArg (r.Bounds _) (funext fun i => ?_)).mp this
    show Prog.ask _ _ = Prog.ask _ _
    refine congrArg _ (funext fun _ => ?_)
    show (ℬ i.1 i.2).serve _ () >>= _ = _
    rw [serve_still, _root_.bind_map_left, bind_pure]

theorem countsList_of (ok : W.Ok) (hH : Hosts) (hC : Setup.Calls) : CountsList W := by
  intro w ℬ qS qD v hA 𝒜
  have hS := sends_named ok ℬ hA
  refine ⟨hS, fun r hF => obeys_named ℬ hF, fun q hq => ?_⟩
  have h : ∀ rho A, (𝒜 rho A).Calls Call.isHash q := fun rho A => by
    rw [hash_fn, ← Nat.one_mul q]
    refine calls_lifting rho A .hash (fun x => ?_) (hq rho A)
    cases x <;> simp [cost, Marks.hash, Move.isHash]
  refine ⟨h, fun τ a t => ?_⟩
  have hw : ∀ rho A, (Strong.wrap 𝒜 rho A).Calls Call.isHash (q + 7 * 1 * w) := fun rho A =>
    (h rho A).bind fun f => Strong.after_calls (fun _ => le_rfl) rho A f
  have k := ((hH W.G).2 _ _ _ _ _ hw (Strong.sends_wrap hS) Strong.Past τ a t).2.1 25 6
  have s := (hC W.G w q _ qD v).1 𝒜 h hS τ a t
  exact ⟨Law.calls_mono k (by omega), Law.calls_mono s.1 (by omega), Law.calls_mono s.2 (by omega)⟩

/-! ## The named form of Derived gives the fixed one -/
theorem aside_via {Z Z' Y α : Type} {V : Z → Type} {V' : Z' → Type} {U : Y → Type} (ν : (z : Z') → PMF (V' z))
    (g : (z : Z) → Prog Y U (V z)) (p : Prog (Z ⊕ Z') (Two V V') α) : (aside ν p).via g =
      aside ν (p.via (R' := Two U V') fun | .inl x => (g x).via fun z => call (Sum.inl z) | .inr y => call (Sum.inr y)) := by
  rw [aside, aside, via_map, via_serve, serve_via]
  refine congrArg (fun h => Prod.fst <$> p.serve h _) (funext fun x => funext fun T => ?_)
  rcases x with x | y
  · simp only [Common.keeps, via_map, via_call, serve_via, serve_call]
    rw [serve_still, via_self]
  · simp only [serve_call, Common.keeps]
    split
    · rfl
    · simp
theorem derived_of (h : DerivedList) : Derived := fun W ok lh w ℬ q hq => by
  let ℬ' : SeedNamer W w := fun rho A => .ask (.inr lh) fun _ => (ℬ rho A).via fun x => call (Sum.inl x)
  have := h W ok w ℬ' q fun rho A => ⟨Nat.zero_le _, fun _ => (Prog.Calls.via (k := 1)
    (o' := Sum.elim (Sum.elim (fun x : Move W × Bytes => x.1.isHash) fun _ : Source => true) fun _ : Dig => false)
    (fun x => (Prog.Calls.call (R := Two (Seeded W) fun _ : Dig => Unit) (Sum.inl x)).mono (Nat.one_mul _).ge)
      (hq rho A)).mono (Nat.one_mul _).le⟩
  have e1 : derivedNamed ℬ' = overall lh fun a p => derived lh a p ℬ := by
    have same (a p) : seeded lh a p (fun _ _ => ℬ a.1 a.2) = seeded lh a p ℬ := by simp only [seeded]
    simp only [derivedNamed, overall, derived, aside_via, ℬ', seedNaming, via_via, via_call, via_self]
    refine congrArg (fun q => Common.Pr (aside GIn.law q)) (bind_congr fun A => bind_congr fun p => bind_congr fun rho => ?_)
    rw [← same (rho, A) p]
    exact congrArg (fun g => aside _ (Prog.via g _)) (funext fun x => by cases x <;> rfl)
  have e2 : unseededNamed ℬ' = atOnce lh (unseeded ℬ) := by
    funext rho A
    simp only [atOnce, unseeded, aside_via, via_via]
    refine congrArg (Prog.ask _) (funext fun _ => ?_)
    show aside _ (((ℬ rho A).via _).via _) = _
    rw [via_via]
    exact congrArg (fun g => aside _ ((ℬ rho A).via g)) (funext fun x => by cases x <;> rfl)
  rwa [e1, e2, (includes lh w _).1] at this

end Flurry.Model.Bridge
