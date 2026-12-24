import Refine.RimeOpen.Proof.GameReveal
import Refine.Rime.Proof.GameTop
/-! # A win against the code of the open form is a win in the model's game -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
attribute [local instance] plainForm
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding Common.Hop
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α β : Type}

theorem keeps [X : rime.Ext] {O : Oracles φ κ} {D L vk s f m} (M : Meets O D L) (A : Acknowledges O) (h : Sim O L vk s f m) (τ y) :
    Keeps O L vk τ y s f m := by
  cases y
  exacts [keeps_name τ h _, keeps_start τ M h _, keeps_deliver τ M h _ _, keeps_recover τ M h _ _, keeps_ack τ A h _ _,
    keeps_offer τ M h _, keeps_commit τ M h _ _, keeps_reveal τ M h .., keeps_sign τ M h _ _, keeps_pair τ M h ..]
theorem final_same {O : Oracles φ κ} {L vk s f m} (h : Sim O L vk s f m) (k least win z) :
    Outer.final k least win z s.judged = Outer.final k least win z m := by
  have l : s.runs.map (·.1) = m.runs.map (·.1) := List.ext_getElem? fun n => by
    obtain ⟨e1, e2, -⟩ | ⟨x, y, _, e1, e2, -, a, b, -⟩ := h.runs.cases n <;> simp [*]
  have c (j) : (s.runs.map fun x => (x.1, (none : Option (Run (G φ κ))))).countP (·.1 = j) = m.runs.countP (·.1 = j) := by
    have := congrArg (List.countP (· = j)) l
    simpa [List.countP_map, comp_def] using this
  have w : Outer.Within k least s.judged = Outer.Within k least m := by
    simp only [Outer.Within, State.judged, h.log, List.length_map, h.runs.1, c]
  have e1 : s.judged.description = m.description := h.desc
  have e2 : s.judged.log = m.log := h.log
  simp only [Outer.final, w, e1, e2]
theorem description_room (hℓ : ℓ ∈ lines) {p : Description (G φ κ)} (h : Names p) : (paramsBytes (wire φ κ) p).length ≤ Usize.max := by
  have n : ℓ.n ≤ 5 := (by decide : ∀ ℓ ∈ lines, ℓ.n ≤ 5) ℓ hℓ
  have l := h.1
  have : ((parties (G φ κ)).flatMap fun j => B.bytes (n := 2592) (p.keys j)).length = 2592 * ℓ.n := by
    simp [List.length_flatMap, parties, Nat.mul_comm]
  simp only [paramsBytes, Wire.attemptBytes, Option.elim_none, List.length_append, List.length_cons, List.length_nil]
  erw [this]; scalar_tac
theorem meets [X : rime.Ext] (R : Refines) (hℓ : ℓ ∈ lines) {O : Oracles φ κ} (hc : Computes φ O) : ∃ D L, Meets O D L := by
  obtain ⟨-, all⟩ := @R X φ ℓ hℓ κ O hc
  have : ∀ p : Description (G φ κ), ∃ (d : Slice U8) (L : KeyLinks φ κ × Links φ κ), Names p → slice (paramsBytes (wire φ κ) p) = ok d ∧
      Keys O p d L.1 ∧ ∀ x g a, L.1.signer x g a → Signs O L.2 x g a := fun p => by
    by_cases h : Names p
    · obtain ⟨d, e1, e2⟩ := slice_ok _ (description_room hℓ h)
      obtain ⟨-, -, -, K, S, a1, -, a2, -⟩ := all p d h e2
      exact ⟨d, (K, S), fun _ => ⟨e1, a1, a2⟩⟩
    · exact ⟨(alloc.vec.Vec.new U8).deref, (by constructor <;> exact fun _ _ => by first | exact True | exact fun _ => True | exact fun _ _ => True,
        by constructor <;> exact fun _ _ _ => by first | exact True | exact fun _ => True | exact fun _ _ => True), fun a => absurd a h⟩
  choose D L M using this
  exact ⟨D, L, M⟩
/-- Two hosts move together until the first is in a state from which it loses. -/
theorem together {Q σ σ' : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')}
    (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (mix : ∀ {τ : Type} (p : PMF τ) (a b : τ → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (Rel : σ → σ' → Prop) (Bad : σ → Prop) (v : α × σ → Bool) (v' : α × σ' → Bool) (hv : ∀ a s s', Rel s s' → v (a, s) = v' (a, s'))
    (lose : ∀ a s, Bad s → v (a, s) = false ∧ ∀ x, r 0 x) (stay : ∀ x s, Bad s → ∀ z ∈ (h x s).support, Bad z.2)
    (step : ∀ x s s', Rel s s' → ∃ (τ : Type) (μ : PMF τ) (F : τ → R x × σ) (F' : τ → R x × σ'), h x s = μ.map F ∧
      h' x s' = μ.map F' ∧ ∀ t, (F t).1 = (F' t).1 ∧ Rel (F t).2 (F' t).2 ∨ Bad (F t).2) :
    ∀ (p : Prog Q R α) s s', Rel s s' → r ((lawWith h p s).map v true) ((lawWith h' p s').map v' true) := by
  have bad : ∀ (p : Prog Q R α) s, Bad s → ∀ z ∈ (lawWith h p s).support, Bad z.2 := fun p => by
    induction p with
    | ret a => intro s b z hz; cases (PMF.mem_support_pure_iff ..).1 hz; exact b
    | draw p k ih => intro s b z hz; obtain ⟨c, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz; exact ih c s b z hz
    | ask x k ih => intro s b z hz; obtain ⟨c, a, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz; exact ih _ _ (stay x s b c a) z hz
  have zero (p : Prog Q R α) (s) (b : Bad s) : (lawWith h p s).map v true = 0 := (PMF.apply_eq_zero_iff ..).2 fun c => by
    obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff ..).1 c
    rw [(lose z.1 z.2 (bad p s b z hz)).1] at e; cases e
  intro p
  induction p with
  | ret a => intro s s' c; simp only [lawWith, PMF.pure_map, hv a s s' c]; exact refl _
  | draw p k ih => intro s s' c; simp only [lawWith, PMF.map_bind, PMF.bind_apply]; exact mix _ _ _ fun b => ih b s s' c
  | ask x k ih =>
    intro s s' c
    obtain ⟨τ, μ, F, F', e, e', hF⟩ := step x s s' c
    simp only [lawWith, PMF.map_bind, e, e', PMF.bind_map, PMF.bind_apply]
    refine mix _ _ _ fun t => ?_
    obtain a | a := hF t
    · simp only [Function.comp]; rw [← a.1]; exact ih _ _ _ a.2
    · simp only [Function.comp]; rw [zero _ _ a]
      obtain ⟨z, hz⟩ := (lawWith h (k (F t).1) (F t).2).support_nonempty
      exact (lose z.1 z.2 (bad _ _ a z hz)).2 _
/-- On each table the code loses no more often than the model's game behind the front. -/
theorem wins_le (R : Refines) (I : Identifies) (hℓ : ℓ ∈ lines) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least win) (A : Player φ κ (Forgery (G φ κ))) (g : Tables φ κ) (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (mix : ∀ {τ : Type} (p : PMF τ) (a b : τ → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (lost : (∀ x, φ.made x) ∨ ∀ x, r 0 x) : r (wins code k least win A g)
      (Common.fixed g (play (Outer.setup.via (face φ κ).text) (Outer.host false (face φ κ))
        (fun z m => (Outer.final k least win z m).via (face φ κ).text) (toModel A)) true) := by
  let X := code g
  obtain ⟨ack, id⟩ := @I X φ ℓ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hℓ (hc g)
  let vk (seed : Fin ℓ.n → Key) : Outer.Keys ℓ (φ.world κ) := fun j => if j ∉ κ.C then some (φ.pub (hk g.oracles (.identity (seed j)))) else none
  have first : Common.fixed g (Outer.setup.via (face φ κ).text) = (unif (Fin ℓ.n → Key)).map fun seed =>
      (vk seed, ⟨seed, vk seed, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, []⟩) := by
    have once : Once (Fin ℓ.n → Key) (Outer.setup (ℓ := ℓ) (W := φ.world κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => still_ite (calm_H _).still trivial) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    have : (fun j => (value (oracle g.oracles) seed (if j ∉ κ.C then (Rime.H (T := T φ κ) (.identity (seed j))).run else pure none)).map
        fun y => φ.pub y) = vk seed := funext fun j => by simp only [vk, value_ite]; split <;> rfl
    simp only [Outer.setup, value_bind, value_sample, value_each, value_pure]
    erw [value_sample, this]
  rw [play, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map, wins, PMF.bind_apply, PMF.bind_apply]
  refine mix _ _ _ fun seed => ?_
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
    · simpa using low _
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
  refine together r refl mix (fun s u => Sim g.oracles L (vk seed) s u.1 u.2) (fun s => s.void = true ∧ s.crashed = false ∧ ∀ x, r 0 x) _ _
    (fun z s u h => ?_) (fun z s h => ⟨by simp only [h.1, h.2.1]; rfl, h.2.2⟩) (fun x s h z hz => ?_) (fun x s u h => ?_) _ _ _ ?_
  · simp only [h.alive, h.valid, Bool.false_or, Bool.not_false, Bool.true_and, final_same h]
  · cases x with
    | inl o => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz; exact h
    | inr y => rw [host, if_pos h.1] at hz; cases (PMF.mem_support_pure_iff ..).1 hz; exact h
  · cases x with
    | inl o =>
      refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => .inl ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    | inr y =>
      refine ⟨_, unif (Key × Seed), fun τ => (returned (serve g.oracles τ.1 τ.2 y s)).getD (none, { s with crashed := true }), fun τ => ((under g.oracles τ (front (vk seed) (.inr y) u.1) u.2).1.1,
        (under g.oracles τ (front (vk seed) (.inr y) u.1) u.2).1.2, (under g.oracles τ (front (vk seed) (.inr y) u.1) u.2).2),
        (if_neg (by simp [h.valid])).trans (PMF.monad_map_eq_map _ _), ?_, fun τ => ?_⟩
      · exact (congrArg (PMF.map _) (front_law u.2 g (vk seed) y u.1)).trans (PMF.map_comp ..)
      · obtain ⟨a, s', e, h'⟩ := keeps M ack h τ y
        simp only [e, returned_ok, Option.getD_some]
        exact h'.imp (fun a => a) fun b => ⟨b.1, b.2.1, lost.resolve_left b.2.2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun j hj => ⟨made j hj, if_pos hj⟩, rfl, rfl, fun _ a => by simp at a, rfl,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      fun _ => ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩⟩

/-! ## Means and counts -/
theorem chance_le (R : Refines) (I : Identifies) (hℓ : ℓ ∈ lines) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least win) (A : Player φ κ (Forgery (G φ κ))) :
    chance code k least win A ≤ (Outer.game false (face φ κ) k least win).chance (toModel A) ∧
      ((∀ x, φ.made x) → chance code k least win A = (Outer.game false (face φ κ) k least win).chance (toModel A)) := by
  have : ∀ z, DiscreteMeasurableSpace ((face φ κ).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face φ κ).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg, tsum_fintype]
  rw [Outer.game, chance_on]
  have le := fun g => wins_le R I hℓ code hc k least win A g (· ≤ ·) le_refl
    (fun _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) (.inr fun _ => zero_le)
  have eq := fun all g => wins_le R I hℓ code hc k least win A g (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h]) (.inl all)
  generalize play _ _ _ (toModel A) = p at le eq ⊢
  have mean : lazy (face φ κ).ν p (fun _ => none) true = ∫⁻ g, Common.fixed g p true ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure := by
    simp only [← one]; exact drawn _ _ _ _ p _
  have ms : Measurable fun g : Tables φ κ => Common.fixed g p true := by simp only [← one]; exact measurable_fixed p _
  have up : (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code k least win A ≤ u),
      ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure) ≤ lazy (face φ κ).ν p (fun _ => none) true :=
    (iInf_le _ fun g => Common.fixed g p true).trans ((iInf_le _ ms).trans ((iInf_le _ le).trans mean.ge))
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) up, fun all => congrArg ENNReal.toReal (le_antisymm up ?_)⟩
  exact le_iInf fun u => le_iInf fun _ => le_iInf fun h => mean.le.trans (lintegral_mono fun g => (eq all g).ge.trans (h g))
/-- The front sends moves alone, two at most. -/
theorem front_moves (vk) (y : Call φ κ) (f : Front φ κ) : Law.Calls Sum.isLeft (front vk (.inr y) f) 0 ∧
    Law.Calls (!Sum.isLeft ·) (front vk (.inr y) f) 2 := by
  cases y <;> simp only [front, Option.elim, drop] <;> repeat' split
  all_goals first
    | exact ⟨trivial, trivial⟩
    | exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩⟩
    | exact ⟨⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩,
        ⟨one_le_two, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem calls_front (vk) (c : (face φ κ).O ⊕ Call φ κ → Bool) (c' : (face φ κ).O ⊕ Outer.Move ℓ (φ.world κ) → Bool) (w : ℕ)
    (h : ∀ x f, Law.Calls c' (front vk x f) (w * (c x).toNat)) : ∀ (p : Prog _ (Replies φ κ) α) f n, Law.Calls c p n →
    Law.Calls c' (p.serve (front vk) f) (w * n)
  | .ret _, _, _, _ => trivial
  | .draw _ k, f, n, a => fun b hb => calls_front vk c c' w h (k b) f n (a b hb)
  | .ask x k, f, n, a => calls_le (h x f) (fun r => calls_front vk c c' w h (k r.1) r.2 _ (a.2 _))
      (by rw [← Nat.mul_add, Nat.add_sub_cancel' a.1])

theorem carries_of (R : Refines) (I : Identifies) : Carries := fun φ ℓ hℓ κ code hc k least win A =>
  ⟨(chance_le R I hℓ code hc k least win A).1, (chance_le R I hℓ code hc k least win A).2,
    fun q h vk => calls_le (calls_front vk _ _ 1 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).1) _ _ q (h vk)) (fun _ => calls_pure _) (m := 0) (by omega),
    fun N h vk => calls_le (calls_front vk _ _ 2 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).2) _ _ N (h vk)) (fun _ => calls_pure _) (m := 0) (by omega)⟩
end Rime.Tie.OpenTie.Code
