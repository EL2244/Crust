import Refine.RimeStamped.Proof.GameSession
/-! # A win against the code is a win in the model's game -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm someShown
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding Common.Hop
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type}

theorem keeps [X : rime.Ext] {O : Oracles φ κ} {D L vk s f m} (hρ : ρ ∈ served) (M : Meets O D L) (A : Acknowledges O) (h : Sim O L vk s f m) (τ y) :
    Keeps O L vk τ y s f m := by
  cases y
  exacts [keeps_name τ h _, keeps_start τ M h _, keeps_deliver τ M h _ _, keeps_recover τ M h _ _, keeps_ack τ A h _ _,
    keeps_offer τ M h _, keeps_commit τ M h _ _, keeps_bind τ M h _ _, keeps_sign τ M h hρ ..]
section
variable {O : Oracles φ κ} {L vk s f m} (h : Sim O L vk s f m) {k least pair z}
include h
theorem counts_same : (s.runs.map fun x => (x.1, (none : Option (Run (G φ κ))))).length = m.runs.length ∧
    ∀ j, (s.runs.map fun x => (x.1, (none : Option (Run (G φ κ))))).countP (·.1 = j) = m.runs.countP (·.1 = j) := by
  have l : s.runs.map (·.1) = m.runs.map (·.1) := List.ext_getElem? fun n => by
    obtain ⟨e1, e2, -⟩ | ⟨x, y, _, e1, e2, -, a, -⟩ := h.runs.cases n <;> simp [*]
  refine ⟨by rw [List.length_map, h.runs.1], fun j => ?_⟩
  have := congrArg (List.countP (· = j)) l
  simpa [List.countP_map, comp_def] using this
theorem final_same (e : Stays φ ρ) : Model.final k least pair z s.judged = Model.final k least pair z m := by
  have w : Model.Within k least s.judged = Model.Within k least m := by
    simp only [Model.Within, State.judged, h.log.2 e, (counts_same h).1, (counts_same h).2]
  have e1 : s.judged.description = m.description := h.desc
  have e2 : s.judged.log = m.log := (h.log.2 e).symm
  simp only [Model.final, w, e1, e2]
theorem final_second : Model.final k least pair z s.unended = Model.final k least pair z m := by
  have w : Model.Within k least s.unended = Model.Within k least m := by
    simp only [Model.Within, State.unended, State.judged, h.second, (counts_same h).1, (counts_same h).2]
  have e1 : s.unended.description = m.description := h.desc
  have e2 : s.unended.log = m.log := h.second
  simp only [Model.final, w, e1, e2]
/-- A win on the code's log is a win on the model's, which holds fewer notes. -/
theorem final_le (c : value (oracle O) () (Model.final k least pair z s.judged) = true) :
    value (oracle O) () (Model.final k least pair z m) = true := by
  have u (gid) : (Mldsa87.under (G := G φ κ) m.log gid).Sublist (Mldsa87.under s.log gid) := (h.log.1.filter _).map _
  have w (a : Model.Within k least s.judged) : Model.Within k least m := by
    simp only [Model.Within, State.judged, (counts_same h).1, (counts_same h).2] at a ⊢
    refine ⟨a.1, a.2.1, h.log.1.countP_le.trans a.2.2.1, fun gid => ⟨(u gid).countP_le.trans (a.2.2.2 gid).1,
      (Finset.card_le_card fun x hx => ?_).trans (a.2.2.2 gid).2⟩⟩
    exact List.mem_toFinset.2 (((u gid).filterMap _).subset (List.mem_toFinset.1 hx))
  have e1 : s.judged.description = m.description := h.desc
  simp only [Model.final, e1] at c ⊢
  generalize m.description = d at c ⊢
  cases d with
  | none => exact c
  | some p =>
    simp only [Option.elim_some, value_bind] at c ⊢
    generalize value (oracle O) () (check p z.recoveryData).run = o at c ⊢
    cases o with
    | none => exact c
    | some g =>
      simp only [Option.elim_some, value_bind, value_pure, decide_eq_true_eq] at c ⊢
      obtain ⟨c1, ⟨y, c2, c3⟩, c4⟩ := c
      refine ⟨c1, ⟨y, c2, ?_⟩, w c4⟩
      split at c3
      · rw [if_pos ‹_›]; exact ⟨c3.1, fun ⟨i, S, ct, st, a⟩ => c3.2 ⟨i, S, ct, st, (u _).subset a⟩⟩
      · rw [if_neg ‹_›]
        exact fun ⟨S, ct, n, ⟨j, a⟩, b⟩ => c3 ⟨S, ct, n, ⟨j, (u _).subset a⟩, fun i hi hh => (b i hi hh).imp fun _ x => ⟨(u _).subset x.1, x.2⟩⟩
end
/-- If each call has one draw under which both hosts give the same reply and keep Rel, the chances of the verdicts relate as
the verdicts do. -/
theorem lawWith_both {Q σ σ' : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')}
    (Rel : σ → σ' → Prop) (v : α × σ → Bool) (v' : α × σ' → Bool) (r : ENNReal → ENNReal → Prop) (_ : ∀ x, r x x)
    (sum : ∀ (ι : Type) (p : PMF ι) (a b : ι → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (hv : ∀ a s s', Rel s s' → r (PMF.pure (v (a, s)) true) (PMF.pure (v' (a, s')) true))
    (step : ∀ x s s', Rel s s' → ∃ (τ : Type) (μ : PMF τ) (F : τ → R x × σ) (F' : τ → R x × σ'), h x s = μ.map F ∧
      h' x s' = μ.map F' ∧ ∀ t, (F t).1 = (F' t).1 ∧ Rel (F t).2 (F' t).2) :
    ∀ (p : Prog Q R α) s s', Rel s s' → r (((lawWith h p s).map v) true) (((lawWith h' p s').bind fun x => .pure (v' x)) true)
  | .ret a, s, s', e => by simp only [lawWith, PMF.pure_map, PMF.pure_bind]; exact hv a s s' e
  | .draw p k, s, s', e => by
    simp only [lawWith, PMF.map_bind, PMF.bind_bind]; rw [PMF.bind_apply, PMF.bind_apply]
    exact sum _ _ _ _ fun b => lawWith_both Rel v v' r ‹_› sum hv step (k b) s s' e
  | .ask x k, s, s', e => by
    obtain ⟨τ, μ, F, F', e1, e2, hF⟩ := step x s s' e
    simp only [lawWith, PMF.map_bind, PMF.bind_bind, e1, e2, PMF.bind_map]; rw [PMF.bind_apply, PMF.bind_apply]
    refine sum _ _ _ _ fun t => ?_
    simp only [Function.comp]; rw [← (hF t).1]; exact lawWith_both Rel v v' r ‹_› sum hv step (k _) _ _ (hF t).2
theorem description_room (hρ : ρ ∈ served) {p : Description (G φ κ)} (h : Names p) : (paramsBytes (wire φ κ) p).length ≤ Usize.max := by
  have n : ρ.n ≤ 5 := (sizes ρ hρ).2.2.1
  have l := h.1
  have : ((parties (G φ κ)).flatMap fun j => B.bytes (n := 2592) (p.keys j)).length = 2592 * ρ.n := by
    simp [List.length_flatMap, parties, Nat.mul_comm]
  simp only [paramsBytes, Wire.attemptBytes, Option.elim_none, List.length_append, List.length_cons, List.length_nil]
  erw [this]; scalar_tac

theorem meets [X : rime.Ext] (R : Refines) (hρ : ρ ∈ served) {O : Oracles φ κ} (hc : Computes φ O) : ∃ D L, Meets O D L := by
  obtain ⟨-, -, -, -, all⟩ := @R X φ ρ hρ κ O hc
  have : ∀ p : Description (G φ κ), ∃ (d : Slice U8) (L : Links φ κ), Names p → slice (paramsBytes (wire φ κ) p) = ok d ∧
      Keys O p d L ∧ ∀ x g' a, L.signer x g' a → Signs O L x g' a := fun p => by
    by_cases h : Names p
    · obtain ⟨d, e1, e2⟩ := slice_ok _ (description_room hρ h)
      obtain ⟨-, -, L, a1, -, a2, -⟩ := all p d h e2
      exact ⟨d, L, fun _ => ⟨e1, a1, a2⟩⟩
    · exact ⟨(alloc.vec.Vec.new U8).deref, ⟨fun _ _ _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ => True, fun _ _ => True,
        fun _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ _ => True,
        fun _ _ _ _ _ _ => True, fun _ _ _ _ _ => True⟩, fun a => absurd a h⟩
  choose D L M using this
  exact ⟨D, L, M⟩
/-- On each table the chance on the code and that of the model's game behind the front relate as the verdicts do. -/
theorem wins_rel (R : Refines) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least pair) (A : Player φ κ (Model.Output ρ (φ.world87 κ))) (g : Tables φ κ) (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (sum' : ∀ (ι : Type) (p : PMF ι) (a b : ι → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (read void) (lost : (∀ x, φ.made x) ∨ ∀ p : PMF Bool, r (PMF.pure void true) (p true))
    (ends : ∀ L vk z s f m, Sim g.oracles L vk s f m → r (PMF.pure (value (oracle g.oracles) () (Model.final k least pair z (read s))) true)
      (PMF.pure (value (oracle g.oracles) () (Model.final k least pair z m)) true)) : r (winsBy code k least pair A read void g)
      (Common.fixed g (play (Model.setup.via (face φ κ).text) (Model.host tests (face φ κ))
        (fun z m => (Model.final k least pair z m).via (face φ κ).text) (toModel A)) true) := by
  let X := code g
  obtain ⟨id, ack, -⟩ := @R X φ ρ hρ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hρ (hc g)
  let vk (seed : Fin ρ.n → Key) : Model.Keys ρ (φ.world87 κ) := fun j => if j ∉ κ.C then some (φ.pub (hk g.oracles (.identity (seed j)))) else none
  have first : Common.fixed g (Model.setup.via (face φ κ).text) = (unif (Fin ρ.n → Key)).map fun seed =>
      (vk seed, ⟨seed, vk seed, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩) := by
    have once : Once (Fin ρ.n → Key) (Model.setup (ρ := ρ) (W := φ.world87 κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => still_ite (calm_H _).still trivial) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    have : (fun j => (value (oracle g.oracles) seed (if j ∉ κ.C then (H (T := T φ κ) (.identity (seed j))).run else pure none)).map
        fun y => φ.pub y) = vk seed := funext fun j => by simp only [vk, value_ite]; split <;> rfl
    simp only [Model.setup, value_bind, value_sample, value_each, value_pure]
    erw [value_sample, this]
  rw [play, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map, winsBy, PMF.bind_apply, PMF.bind_apply]
  refine sum' _ _ _ _ fun seed => ?_
  have ids : identities (κ := κ) seed = ok fun j => if j ∈ κ.C then none else
      if φ.made (hk g.oracles (.identity (seed j))) then some (φ.pub (hk g.oracles (.identity (seed j)))) else none :=
    each_ok _ _ fun j => by
      split
      · rfl
      · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
        rw [key_arr] at hr; dsimp only at hr
        rw [e, bind_tc_ok]; split at hr
        · obtain ⟨y, rfl, a⟩ := hr; simp only [*, if_true, fixed, fix_B]
        · obtain ⟨y, rfl, -⟩ := hr; simp only [*, if_false, Bool.false_eq_true]
  rw [ids, returned_ok, Option.elim_some]
  split
  · rename_i bad
    obtain all | low := lost
    · obtain ⟨j, hj, e⟩ := bad; simp [hj, all] at e
    · exact low _
  rename_i good
  have made (j) (hj : j ∉ κ.C) : φ.made (hk g.oracles (.identity (seed j))) = true := by
    by_contra a; exact good ⟨j, hj, by simp [hj, a]⟩
  rw [show (fun j => if j ∈ κ.C then none else if φ.made (hk g.oracles (.identity (seed j))) then
    some (φ.pub (hk g.oracles (.identity (seed j)))) else none) = vk seed from funext fun j => by
      by_cases hj : j ∈ κ.C <;> simp [vk, hj, made]]
  simp only [comp_def, toModel]
  rw [show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', show ∀ q : Below φ κ (_ × Front φ κ), Prod.fst <$> q = q.bind fun a => .ret a.1 from fun _ => rfl,
    serve_bind', fixed_bind', nested]
  simp only [law_still g (still_final ..), Prog.serve, Common.fixed, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  refine lawWith_both (fun s u => Sim g.oracles L (vk seed) s u.1 u.2) _ _ r refl sum' (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · simp only [h.alive, Bool.false_or]
    exact ends _ _ _ _ _ _ h
  · cases x with
    | inl o =>
      refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    | inr y =>
      refine ⟨_, unif (Key × Seed), fun τ => (returned (serve g.oracles τ.1 τ.2 y s)).getD (none, { s with crashed := true }), fun τ => ((under g.oracles τ (front (vk seed) (.inr y) u.1) u.2).1.1,
        (under g.oracles τ (front (vk seed) (.inr y) u.1) u.2).1.2, (under g.oracles τ (front (vk seed) (.inr y) u.1) u.2).2),
        PMF.monad_map_eq_map _ _, ?_, fun τ => ?_⟩
      · exact (congrArg (PMF.map _) (front_law u.2 g (vk seed) y u.1)).trans (PMF.map_comp ..)
      · obtain ⟨s', e, h'⟩ := keeps hρ M ack h τ y
        simp only [e, returned_ok, Option.getD_some]; exact ⟨trivial, h'⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun j hj => ⟨made j hj, if_pos hj⟩, rfl, rfl, fun _ a => by simp at a, .refl _, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      fun _ => ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩, rfl⟩
/-- On each table the code loses no more often than the model's game behind the front. -/
theorem wins_le (R : Refines) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least pair) (A : Player φ κ (Model.Output ρ (φ.world87 κ))) (g : Tables φ κ) (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (sum' : ∀ (ι : Type) (p : PMF ι) (a b : ι → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (lost : (∀ x, φ.made x) ∨ ∀ x, r 0 x) (ends : Stays φ ρ ∨ ∀ a b, a ≤ b → r a b) : r (wins code k least pair A g)
      (Common.fixed g (play (Model.setup.via (face φ κ).text) (Model.host tests (face φ κ))
        (fun z m => (Model.final k least pair z m).via (face φ κ).text) (toModel A)) true) := by
  refine wins_rel R hρ code hc k least pair A g r refl sum' _ _ (lost.imp id fun low p => by simpa using low _) fun L vk z s f m h => ?_
  obtain e | e := ends
  · rw [final_same h e]; exact refl _
  · refine e _ _ ?_
    cases c : value (oracle g.oracles) () (Model.final k least pair z s.judged)
    · simp
    · rw [final_le h c]

/-! ## Means and counts -/
theorem chance_le (R : Refines) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least pair) (A : Player φ κ (Model.Output ρ (φ.world87 κ))) :
    chance code k least pair A ≤ (Model.game tests (face φ κ) k least pair).chance (toModel A) ∧
      ((∀ x, φ.made x) → Stays φ ρ → chance code k least pair A = (Model.game tests (face φ κ) k least pair).chance (toModel A)) ∧
      chanceUnended code k least pair A false ≤ (Model.game tests (face φ κ) k least pair).chance (toModel A) ∧
      (Model.game tests (face φ κ) k least pair).chance (toModel A) ≤ chanceUnended code k least pair A true := by
  have : ∀ z, DiscreteMeasurableSpace ((face φ κ).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face φ κ).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg, tsum_fintype]
  rw [Model.game, chance_on]
  have le := fun g => wins_le R hρ code hc k least pair A g (· ≤ ·) le_refl
    (fun _ _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) (.inr fun _ => zero_le) (.inr fun _ _ h => h)
  have eq := fun all st g => wins_le R hρ code hc k least pair A g (· = ·) (fun _ => rfl) (fun _ _ _ _ h => by simp only [h]) (.inl all) (.inl st)
  have below := fun g => wins_rel R hρ code hc k least pair A g (· ≤ ·) le_refl
    (fun _ _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) State.unended false (.inr fun _ => by simp)
    fun _ _ _ _ _ _ h => by rw [final_second h]
  have above := fun g => wins_rel R hρ code hc k least pair A g (· ≥ ·) le_refl
    (fun _ _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) State.unended true (.inr fun q => by simpa using q.coe_le_one true)
    fun _ _ _ _ _ _ h => by rw [final_second h]
  generalize play _ _ _ (toModel A) = p at le eq below above ⊢
  have mean : lazy (face φ κ).ν p (fun _ => none) true = ∫⁻ g, Common.fixed g p true ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure := by
    simp only [← one]; exact drawn _ _ _ _ p _
  have ms : Measurable fun g : Tables φ κ => Common.fixed g p true := by simp only [← one]; exact measurable_fixed p _
  have up {w : Tables φ κ → ENNReal} (le : ∀ g, w g ≤ Common.fixed g p true) : (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : w ≤ u),
      ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure) ≤ lazy (face φ κ).ν p (fun _ => none) true :=
    (iInf_le _ fun g => Common.fixed g p true).trans ((iInf_le _ ms).trans ((iInf_le _ le).trans mean.ge))
  have down {w : Tables φ κ → ENNReal} (ge : ∀ g, Common.fixed g p true ≤ w g) : lazy (face φ κ).ν p (fun _ => none) true ≤
      ⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : w ≤ u), ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure :=
    le_iInf fun u => le_iInf fun _ => le_iInf fun h => mean.le.trans (lintegral_mono fun g => (ge g).trans (h g))
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) (up le), fun all st => congrArg ENNReal.toReal (le_antisymm (up le) (down fun g => (eq all st g).ge)),
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) (up below), ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) (down above)⟩
  exact (iInf_le _ fun _ => 1).trans ((iInf_le _ measurable_const).trans ((iInf_le _ fun g => PMF.coe_le_one _ _).trans (by simp)))
/-- The front sends moves alone, one at most. -/
theorem front_moves (vk) (y : Call φ κ) (f : Front φ κ) : Law.Calls Sum.isLeft (front vk (.inr y) f) 0 ∧
    Law.Calls (!Sum.isLeft ·) (front vk (.inr y) f) 1 := by
  cases y <;> simp only [front, Option.elim, drop] <;> repeat' split
  all_goals first
    | exact ⟨trivial, trivial⟩
    | exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩
theorem calls_front (vk) (c : (face φ κ).O ⊕ Call φ κ → Bool) (c' : (face φ κ).O ⊕ Model.Move ρ (φ.world87 κ) → Bool) (w : ℕ)
    (h : ∀ x f, Law.Calls c' (front vk x f) (w * (c x).toNat)) : ∀ (p : Prog _ (Replies φ κ) α) f n, Law.Calls c p n →
    Law.Calls c' (p.serve (front vk) f) (w * n)
  | .ret _, _, _, _ => trivial
  | .draw _ k, f, n, a => fun b hb => calls_front vk c c' w h (k b) f n (a b hb)
  | .ask x k, f, n, a => calls_le (h x f) (fun r => calls_front vk c c' w h (k r.1) r.2 _ (a.2 _))
      (by rw [← Nat.mul_add, Nat.add_sub_cancel' a.1])

theorem carries_of (R : Refines) : Carries := fun φ ρ hρ κ code hc k least pair A =>
  ⟨(chance_le R hρ code hc k least pair A).1, (chance_le R hρ code hc k least pair A).2.2,
    fun q h vk => calls_le (calls_front vk _ _ 1 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).1) _ _ q (h vk)) (fun _ => calls_pure _) (m := 0) (by omega),
    fun N h vk => calls_le (calls_front vk _ _ 1 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).2) _ _ N (h vk)) (fun _ => calls_pure _) (m := 0) (by omega)⟩
end Rime.Mldsa87.StampedTie
