import Graupel.Adaptive.Keygen.Witness.Spec
import Graupel.Adaptive.Whole.Witness.Controls
import Graupel.Keygen.Whole.Witness.RelayRates
import Graupel.Keygen.Whole.Witness.SizesRate
import Graupel.Witness.Reuse.Count
/-! # Key generation under adaptive corruption: the game of the controls, the tapes and the counts -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Small
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Made Draw View Reply Stream)
open Graupel.Release (Entry)
open scoped ENNReal
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {α β τ : Type} {c : Count}

/-! ## The same game -/
theorem answer_eq : answer T N D F (own T N) (model F T N) = (host T N (fun _ => True) D F c).answer := by
  funext x ⟨ω, s, g, l⟩
  cases x with
  | fall i =>
    refine if_congr Iff.rfl rfl (Eq.symm ?_)
    exact Functor.map_map _ _ (onQuery ((model F T N).answer (.corrupt i) g))
  | _ => rfl
variable (T N D F c) in
/-- The answers of the game of the claims. -/
def late : (x : Call T N F ⊕ Names) → Bool × Stand T N D F → Code (Tamper.Named (Call.Ans T N D F) Names x × Bool × Stand T N D F) :=
  engine T N (fun _ => True) D F c
theorem late_left (x) (s : Bool × Stand T N D F) :
    late T N D F c (.inl x) s = (fun r => (r.1, s.1, r.2)) <$> answer T N D F (own T N) (model F T N) x s.2 := by
  rw [answer_eq (c := c)]; rfl
theorem serve_named (d u) (p : Player T N D F α) (s : Stand T N D F) :
    p.serve (late T N D F c) (true, s) = p.serve (answers T N D F (own T N) (model F T N) d u) (true, s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, ih]
  | hc x k ih =>
    rcases x with x | σ
    · simp only [serve_seq, serve_call, late_left, answers, bind_map_left, ih]
    · exact ih () s
theorem serve_early (g : (z : Ask) → τ → PMF (z.Ans × τ)) (φ : (α × Bool × Stand T N D F) × τ → ℝ≥0∞) (p : Player T N D F α)
    (s : Stand T N D F) (t : τ) : mean (lawWith g (p.serve (late T N D F c) (false, s)) t) φ =
      mean Keygen.Whole.Drawn.law fun d => mean (unif (Party → Held)) fun u =>
        mean (lawWith g (p.serve (answers T N D F (own T N) (model F T N) d u) (false, s)) t) φ := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact ((mean_congr _ fun _ _ => mean_const _ _).trans (mean_const _ _)).symm
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih]
    exact (mean_comm ..).trans (congrArg _ (funext fun _ => mean_comm ..))
  | hc x k ih =>
    rcases x with x | σ
    · simp only [serve_seq, serve_call, late_left, answers, bind_map_left, mean_lawWith_seq, ih]
      exact (mean_comm ..).trans (congrArg _ (funext fun _ => mean_comm ..))
    · obtain ⟨ω, s, g', l⟩ := s
      refine (mean_lawWith_sample_seq g φ Keygen.Whole.Drawn.law _ t).trans (congrArg _ (funext fun d => ?_))
      refine (mean_lawWith_sample_seq g φ (unif (Party → Held)) _ t).trans (congrArg _ (funext fun u => ?_))
      exact congrArg (fun q => mean (lawWith g q t) φ) (serve_named d u (k ()) _)
theorem trial_eq {tests M} (p : Player T N D F α) (test) : .ofReal (trial T N D F tests M p test) =
    mean Keygen.Whole.Drawn.law fun d => mean (unif (Party → Held)) fun u =>
      mean (lawWith (ro (laws Query.law Stream.dist)) (host T N (fun _ => True) D F .opened).init fun _ => none) fun y =>
        mean (lawWith (ro (laws Query.law Stream.dist)) (p.serve (answers T N D F tests M d u) (false, y.1.2)) y.2) fun r =>
          mean (lawWith (ro (laws Query.law Stream.dist)) (test d.made r.1.1 r.1.2.2) r.2) fun a => ind a.1 := by
  rw [trial, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun d => ?_)))
  refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun u => ?_))
  exact (mean_lawWith_seq ..).trans (congrArg _ (funext fun y => mean_lawWith_seq ..))
theorem trial_nonneg {tests M} (p : Player T N D F α) (test) : 0 ≤ trial T N D F tests M p test := Env.pr_nonneg ..
theorem _root_.Graupel.Adaptive.Keygen.Control.forge_eq (A : Adversary T N (fun _ => True) D F c) : forge T N (fun _ => True) D F c A =
    trial T N D F (own T N) (model F T N) (A ()) fun _ => (host T N (fun _ => True) D F c).last := by
  refine (ENNReal.ofReal_eq_ofReal_iff (Env.pr_nonneg ..) (trial_nonneg ..)).1 ?_
  refine Eq.trans ?_ (trial_eq ..).symm
  refine (Env.ofReal_pr ..).trans ((Env.law_true ..).trans ((mean_pure ..).trans ((mean_lawWith_seq ..).trans ?_)))
  refine Eq.trans (congrArg _ (funext fun y => (mean_lawWith_seq ..).trans (serve_early (c := c) _ _ (A ()) _ _))) ?_
  exact (mean_comm ..).trans (congrArg _ (funext fun _ => mean_comm ..))
theorem _root_.Graupel.Adaptive.Keygen.Control.same : Same := fun _ _ _ _ _ _ => ⟨answer_eq, forge_eq⟩

/-! ## The thieves' goal -/
theorem unasked_le {f : Forgery types} {w : Log (scheme F T N)} {v : Prop} (h : (v ∧ (model F T N).Protects w (strictAt 0) f.origin) ∧
    (model F T N).New w w.Approved false 0 f) : (v ∧ (model F T N).Protects w (strictAt 4) f.origin) ∧ Unsigned F T N .opened w f := by
  let M := model F T N
  obtain ⟨⟨ok, born, fit⟩, new⟩ := h
  have some {k} {P : Party → Prop} (l : M.Reach w false f.origin k) (h : M.Enough w k P) : ∃ c ∈ k.com.parties, P c := by
    by_contra n
    exact (h.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right fun u =>
      u.resolve_left fun p => n ⟨c, (mem_filter.1 m).1, p⟩))).not_gt (fit k l)
  have reach {k} (l : M.Reach w true f.origin k) : M.Reach w false f.origin k := by
    induction l with
    | first => exact .first
    | next _ s ih => exact .next ih (s.imp fun _ => some ih)
  have line {k} (l : M.Line w true f.origin k) : M.Line w false f.origin k ∧ M.Reach w false f.origin k := by
    induction l with
    | first => exact ⟨.first, .first⟩
    | next _ s m u ih => exact ⟨.next ih.1 (s.imp fun _ => some ih.2) m u, .next ih.2 (s.imp fun _ => some ih.2)⟩
  refine ⟨⟨ok, born, fun k l => fit k (reach l)⟩, fun y k l ⟨r, a, enough, _⟩ => new k (line l).1 ⟨r, a, ?_⟩⟩
  obtain ⟨c, m, i, u, run, s, -⟩ := some (line l).2 enough
  exact ⟨c, m, i, u, run, s⟩
theorem forged_eq (M : Model (scheme F T N)) (level Q f) (g : Config (scheme F T N)) (b : Prop) :
    (b ∧ ·) <$> onQuery (M.forged level Q f g) = (fun v => b ∧ (v ∧ M.Protects g.log (strictAt level) f.origin) ∧ Q g.log f) <$>
      onQuery ((scheme F T N).verify g.log.pub f.origin.key f.msg f.sig) := by
  simp only [Model.forged, Model.valid, onQuery, bind_pure_comp, via_map, Functor.map_map]
theorem _root_.Graupel.Adaptive.Keygen.Control.weaker : Weaker := fun T N D E F A => by
  rw [forge_eq]
  refine (ENNReal.ofReal_le_ofReal_iff (trial_nonneg ..)).1 ?_
  refine (trial_eq ..).trans_le (le_of_le_of_eq ?_ (trial_eq ..).symm)
  refine mean_mono _ fun d _ => mean_mono _ fun u _ => mean_mono _ fun y _ => mean_mono _ fun r _ => ?_
  refine (congrArg (fun p => mean (lawWith _ p r.2) _) (forged_eq ..)).trans_le
    (le_of_le_of_eq ?_ (congrArg (fun p => mean (lawWith _ p r.2) _) (forged_eq ..)).symm)
  rw [mean_lawWith_map, mean_lawWith_map]
  exact mean_mono _ fun a _ => ind_mono fun h => ⟨h.1, unasked_le h.2⟩

/-! ## Tapes -/
theorem _root_.Graupel.Adaptive.Keygen.Control.tapes : Tapes := by
  refine ⟨⟨⟨Draw, Draw.law, id, PMF.map_id _⟩, injective_id⟩, ⟨Draw × Bool, Draw.law.bind fun f => (unif Bool).map (f, ·), Prod.fst, ?_⟩, ?_⟩
  · rw [PMF.map_bind]
    refine Eq.trans (congrArg Draw.law.bind (funext fun f => ?_)) (PMF.bind_pure _)
    rw [PMF.map_comp]; exact PMF.map_const _ f
  · obtain ⟨f, m⟩ := Draw.law.support_nonempty
    have mem (b : Bool) : (f, b) ∈ (Draw.law.bind fun f => (unif Bool).map (f, ·)).support :=
      (PMF.mem_support_bind_iff ..).2 ⟨f, m, (PMF.mem_support_map_iff ..).2 ⟨b, PMF.mem_support_uniformOfFintype b, rfl⟩⟩
    exact ⟨_, mem true, _, mem false, by simp, rfl⟩

/-! ## One of the games with one party -/
theorem _root_.Graupel.Adaptive.Keygen.Control.wonAlone_of (split : Splits) (won : Won) : WonAlone := fun T N D E F when one room most few c msg => by
  have a := (Keygen.Whole.Rate.often T N ∅ room most one).1
  have b := (won T N D E F when one room most few c msg).2
  have s := split T N (fun _ => True) D E F c (signer T N D F when (searched D) msg) room most one
  by_contra! low
  have card : #{h : Party | h.val < T} = T := by rw [Fin.card_filter_val_lt]; omega
  have pos : (0 : ℝ) < T := by exact_mod_cast one
  have := sum_lt_sum_of_nonempty (s := {h : Party | h.val < T}) (card_pos.1 (by omega)) fun h m => low h (mem_filter.1 m).2
  rw [sum_const, card, nsmul_eq_mul, show (T : ℝ) * (1 / (11 * T)) = 1 / 11 by field_simp] at this
  linarith

/-! ## Counts -/
section
variable {o : Call T N F ⊕ Names → Bool} {a b n : ℕ} {when : Party → ℕ}
theorem asks_calls (ora : ∀ z, (o (.inl (.move (.oracle z)))).toNat ≤ b) (stream : ∀ z, (o (.inl (.stream z))).toNat ≤ b)
    {p : Keygen.Whole.Code α} (h : p.Calls (fun _ => true) n) : (asks T N D F p).Calls o (b * n) := by
  refine Prog.Calls.via ?_ h
  rintro (z | z)
  exacts [(Prog.Calls.call _).mono ((ora _).trans (mul_one b).ge), (Prog.Calls.call _).mono ((stream z).trans (mul_one b).ge)]
theorem fall_calls (falls : ∀ i, (o (.inl (.fall i))).toNat ≤ a) (ι) (y : Board D E) : (fall T N D F when ι y).Calls o (128 * a) :=
  .map (.each fun i => .ite ⟨falls i, fun _ => trivial⟩ (.pure ..))
theorem signer_calls (name : ∀ σ, (o (.inr σ)).toNat ≤ a) (falls : ∀ i, (o (.inl (.fall i))).toNat ≤ a)
    (step : ∀ i r O y, (o (.inl (.reply i r O y))).toNat ≤ a) (ora : ∀ z, (o (.inl (.move (.oracle z)))).toNat ≤ b)
    (stream : ∀ z, (o (.inl (.stream z))).toNat ≤ b) (key msg) : (signer T N D F when key msg ()).Calls o (2817 * a + 10 * b) := by
  have one (own ι y r) : (turn T N D F when own ι y r).Calls o (128 * a + (128 * a + b * Keygen.Whole.Relay.Rates.cost ι)) := by
    unfold turn
    refine (fall_calls falls ..).bind fun _ => Prog.Calls.bind (Prog.Calls.each fun i => ⟨step .., fun _ => trivial⟩) fun _ => ?_
    exact Prog.Calls.bind (b := 0) (asks_calls ora stream (Keygen.Whole.Relay.Rates.take_calls ..)) fun _ => Prog.Calls.pure ..
  have last (y : Board D E) : (Keygen.Whole.onOracle ((key y).elim (pure Reuse.void) (Reuse.signZero y.view.table.pk msg))).Calls
      (fun _ => true) 4 := by
    cases key y with
    | none => trivial
    | some s => exact ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  unfold signer honestRun relay
  refine (((fall_calls falls ..).bind fun _ => ((Prog.Calls.call _).mono (name _)).bind fun _ => (one _ 22 ..).bind fun _ =>
    (one _ 23 ..).bind fun _ => (one _ 24 ..).bind fun _ => (one _ 25 ..).bind fun _ => (one _ 26 ..).bind fun _ => (one _ 27 ..).bind fun _ =>
    (one _ 28 ..).bind fun _ => (one _ 29 ..).bind fun _ => (one _ 30 ..).bind fun _ => (one _ 31 ..).bind fun _ =>
    fall_calls falls ..).bind fun y => (asks_calls ora stream (last y)).map).mono ?_
  simp [Keygen.Whole.Relay.Rates.cost]; omega
end
theorem _root_.Graupel.Adaptive.Keygen.Control.counted_signer (when : Party → ℕ) (c : Count) (key msg) :
    Counted T N (fun _ => True) D F c (signer T N D F when key msg) 10 2817 :=
  ⟨(signer_calls (a := 0) (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) ..).law,
    (signer_calls (a := 1) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) ..).law⟩
end Graupel.Adaptive.Keygen.Control.Small
