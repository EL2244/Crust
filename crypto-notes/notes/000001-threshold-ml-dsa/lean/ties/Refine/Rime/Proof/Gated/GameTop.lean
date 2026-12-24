import Refine.Rime.Proof.Gated.GameReveal
import Refine.Rime.Proof.GameTop
/-! # Bound sessions: a win against the code is a win in the model's game -/
noncomputable section
namespace Rime.Tie.Gated.Play
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding Common.Hop
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type}

theorem keeps [Gates] [X : rime.Ext] {O : Oracles φ κ} {D L vk s l f m} (same : Same) (M : Meets O D L) (A : Acknowledges O)
    (h : Sim O L vk s l f m) (τ y) : Keeps O L vk τ y s l f m := by
  cases y
  exacts [keeps_name τ h _, keeps_start τ M h _, keeps_deliver τ M h _ _, keeps_recover τ M same h _ _, keeps_ack τ A h _ _,
    keeps_pair τ M h .., keeps_offer τ M h _, keeps_commit τ M h _ _, keeps_reveal τ M h .., keeps_sign τ M h _ _, keeps_respond τ M h _ _]
theorem final_same {O : Oracles φ κ} {L vk s l f m} (h : Sim O L vk s l f m) (k least weak z) :
    BoundSessions.Model.final k least weak z (judged s) = BoundSessions.Model.final k least weak z m := by
  have u : s.runs.map (·.1) = m.runs.map (·.1) := List.ext_getElem? fun n => by
    obtain ⟨e1, e2, -⟩ | ⟨x, y, _, e1, e2, -, a, -⟩ := h.runs.cases n <;> simp [*]
  have c (j) : (s.runs.map fun x => (x.1, (none : Option (Run φ κ)))).countP (·.1 = j) = m.runs.countP (·.1 = j) := by
    have := congrArg (List.countP (· = j)) u
    simpa [List.countP_map, comp_def] using this
  have w : BoundSessions.Model.Within k least (judged s) = BoundSessions.Model.Within k least m := by
    simp only [BoundSessions.Model.Within, judged, h.log, List.length_map, h.runs.1, c]
  have e1 : (judged s).description = m.description := h.desc
  have e2 : (judged s).log = m.log := h.log
  simp only [BoundSessions.Model.final, w, e1, e2]
theorem meets [X : rime.Ext] (R : Refines) (hρ : ρ ∈ served) {O : Oracles φ κ} (hc : Computes φ O) : ∃ D L, Meets O D L := by
  obtain ⟨-, -, -, all⟩ := @R X φ ρ hρ κ O hc
  have : ∀ p : Description (G φ κ), ∃ (d : Slice U8) (L : Links φ κ), Names p → slice (paramsBytes (wire φ κ) p) = ok d ∧
      Keys O p d L ∧ ∀ x g' a st, L.signer x g' a → Signs O L x g' a st := fun p => by
    by_cases h : Names p
    · obtain ⟨d, e1, e2⟩ := slice_ok _ (description_room hρ h)
      obtain ⟨-, -, L, a1, -, a2, -⟩ := all p d h e2
      exact ⟨d, L, fun _ => ⟨e1, a1, a2⟩⟩
    · exact ⟨(alloc.vec.Vec.new U8).deref, ⟨⟨fun _ _ _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ => True, fun _ _ _ _ => True,
        fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ => True, fun _ _ _ => True⟩,
        fun _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ _ _ _ => True⟩, fun a => absurd a h⟩
  choose D L M using this
  exact ⟨D, L, M⟩
/-- On each table the code loses no more often than the model's game behind the front. -/
theorem wins_le [Gates] (R : Refines) (same : Same) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least weak) (A : Player φ κ (Model.Output ρ (φ.world κ) × ℕ)) (g : Tables φ κ) (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (sum : ∀ (p : PMF (Fin ρ.n → Key)) (a b : _ → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (lost : (∀ x, φ.made x) ∨ ∀ x, r 0 x) : r (wins code k least weak A g)
      (Common.fixed g (play (BoundSessions.Model.setup.via (face φ κ).text) (BoundSessions.Model.host tests (face φ κ))
        (fun z m => (BoundSessions.Model.final k least weak z m).via (face φ κ).text) (toModel A)) true) := by
  let X := code g
  obtain ⟨id, ack, -⟩ := @R X φ ρ hρ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hρ (hc g)
  let vk (seed : Fin ρ.n → Key) : Model.Keys ρ (φ.world κ) := fun j => if j ∉ κ.C then some (φ.pub (Tie.hk g.oracles (.identity (seed j)))) else none
  have first : Common.fixed g (BoundSessions.Model.setup.via (face φ κ).text) = (unif (Fin ρ.n → Key)).map fun seed =>
      (vk seed, ⟨seed, vk seed, none, [], [], fun _ => .empty, []⟩) := by
    have once : Once (Fin ρ.n → Key) (BoundSessions.Model.setup (ρ := ρ) (W := φ.world κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => still_ite (calm_H _).still trivial) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    have : (fun j => (value (oracle g.oracles) seed (if j ∉ κ.C then (BoundSessions.H (T := T φ κ) (.identity (seed j))).run else pure none)).map
        fun y => φ.pub y) = vk seed := funext fun j => by simp only [vk, value_ite]; split <;> rfl
    simp only [BoundSessions.Model.setup, value_bind, value_sample, value_each, value_pure]
    erw [value_sample, this]
  rw [play, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map, wins, PMF.bind_apply, PMF.bind_apply]
  refine sum _ _ _ fun seed => ?_
  have ids : identities (κ := κ) seed = ok fun j => if j ∈ κ.C then none else
      if φ.made (Tie.hk g.oracles (.identity (seed j))) then some (φ.pub (Tie.hk g.oracles (.identity (seed j)))) else none :=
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
  have made (j) (hj : j ∉ κ.C) : φ.made (Tie.hk g.oracles (.identity (seed j))) = true := by
    by_contra a; exact good ⟨j, hj, by simp [hj, a]⟩
  rw [show (fun j => if j ∈ κ.C then none else if φ.made (Tie.hk g.oracles (.identity (seed j))) then
    some (φ.pub (Tie.hk g.oracles (.identity (seed j)))) else none) = vk seed from funext fun j => by
      by_cases hj : j ∈ κ.C <;> simp [vk, hj, made]]
  refine (show ∀ a b, a = b → r a b from fun a _ e => e ▸ refl a) _ _ (congrArg (fun p : PMF Bool => p true) ?_)
  simp only [comp_def, toModel]
  rw [show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', show ∀ q : Below φ κ (_ × Front φ κ), Prod.fst <$> q = q.bind fun a => .ret a.1 from fun _ => rfl,
    serve_bind', fixed_bind', nested]
  simp only [law_still g (still_final ..), Prog.serve, Common.fixed, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  refine lawWith_together (fun (s : State φ κ) u => Sim g.oracles L (vk seed) s.1 s.2 u.1 u.2) _ _ (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · simp only [h.alive, Bool.false_or, final_same h k least weak z]
  · cases x with
    | inl o =>
      refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    | inr y =>
      refine ⟨_, unif (Key × Seed), fun τ => (returned (serve g.oracles τ.1 τ.2 y s)).getD (none, { s.1 with crashed := true }, s.2), fun τ => ((under g.oracles τ (front (vk seed) (.inr y) u.1) u.2).1.1,
        (under g.oracles τ (front (vk seed) (.inr y) u.1) u.2).1.2, (under g.oracles τ (front (vk seed) (.inr y) u.1) u.2).2),
        PMF.monad_map_eq_map _ _, ?_, fun τ => ?_⟩
      · exact (congrArg (PMF.map _) (front_law u.2 g (vk seed) y u.1)).trans (PMF.map_comp ..)
      · obtain ⟨s', l', e, h'⟩ := keeps same M ack h τ y
        simp only [show serve g.oracles τ.1 τ.2 y s = _ from e, returned_ok, Option.getD_some]; exact ⟨trivial, h'⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun j hj => ⟨made j hj, if_pos hj⟩, rfl, rfl, fun _ a => by simp at a, rfl, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      fun _ => ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ => .inl rfl⟩

/-! ## Means and counts -/
theorem chance_le [Gates] (R : Refines) (same : Same) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least weak) (A : Player φ κ (Model.Output ρ (φ.world κ) × ℕ)) :
    chance code k least weak A ≤ (BoundSessions.Model.game tests (face φ κ) k least weak).chance (toModel A) ∧
      ((∀ x, φ.made x) → chance code k least weak A = (BoundSessions.Model.game tests (face φ κ) k least weak).chance (toModel A)) := by
  have : ∀ z, DiscreteMeasurableSpace ((face φ κ).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face φ κ).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg, tsum_fintype]
  rw [BoundSessions.Model.game, chance_on]
  have le := fun g => wins_le R same hρ code hc k least weak A g (· ≤ ·) le_refl
    (fun _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) (.inr fun _ => zero_le)
  have eq := fun all g => wins_le R same hρ code hc k least weak A g (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h]) (.inl all)
  generalize play _ _ _ (toModel A) = p at le eq ⊢
  have mean : lazy (face φ κ).ν p (fun _ => none) true = ∫⁻ g, Common.fixed g p true ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure := by
    simp only [← one]; exact drawn _ _ _ _ p _
  have ms : Measurable fun g : Tables φ κ => Common.fixed g p true := by simp only [← one]; exact measurable_fixed p _
  have up : (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code k least weak A ≤ u),
      ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure) ≤ lazy (face φ κ).ν p (fun _ => none) true :=
    (iInf_le _ fun g => Common.fixed g p true).trans ((iInf_le _ ms).trans ((iInf_le _ le).trans mean.ge))
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) up, fun all => congrArg ENNReal.toReal (le_antisymm up ?_)⟩
  exact le_iInf fun u => le_iInf fun _ => le_iInf fun h => mean.le.trans (lintegral_mono fun g => (eq all g).ge.trans (h g))
/-- The front sends moves alone, two at most. -/
theorem front_moves (vk) (y : Call φ κ) (f : Front φ κ) : Law.Calls Sum.isLeft (front vk (.inr y) f) 0 ∧
    Law.Calls (!Sum.isLeft ·) (front vk (.inr y) f) 2 := by
  cases y <;> simp only [front, Option.elim] <;> repeat' split
  all_goals first
    | exact ⟨trivial, trivial⟩
    | exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩⟩
    | exact ⟨⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩,
        ⟨one_le_two, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem calls_front (vk) (c : (face φ κ).O ⊕ Call φ κ → Bool) (c' : (face φ κ).O ⊕ BoundSessions.Model.Move ρ (φ.world κ) → Bool) (w : ℕ)
    (h : ∀ x f, Law.Calls c' (front vk x f) (w * (c x).toNat)) : ∀ (p : Prog _ (Replies φ κ) α) f n, Law.Calls c p n →
    Law.Calls c' (p.serve (front vk) f) (w * n)
  | .ret _, _, _, _ => trivial
  | .draw _ k, f, n, a => fun b hb => calls_front vk c c' w h (k b) f n (a b hb)
  | .ask x k, f, n, a => calls_le (h x f) (fun r => calls_front vk c c' w h (k r.1) r.2 _ (a.2 _))
      (by rw [← Nat.mul_add, Nat.add_sub_cancel' a.1])
/-- A program that makes no call of a hash passes a counter unchanged. -/
theorem count_none : ∀ (p : Below φ κ α) (n : ℕ), Law.Calls Sum.isLeft p 0 → NoDraw p →
    p.serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) n = (·, n) <$> p
  | .ret _, _, _, _ => rfl
  | .ask (.inl _) _, _, a, _ => absurd a.1 (by simp)
  | .ask (.inr y) k, n, a, b => congrArg (Prog.ask _) (funext fun r => count_none (k r) n (a.2 r) (b r))
theorem front_still (vk) (y : Call φ κ) (f : Front φ κ) : NoDraw (front vk (.inr y) f) := by
  cases y <;> simp only [front, Option.elim] <;> repeat' split
  all_goals first | exact trivial | exact fun _ => trivial | exact fun | none => trivial | some _ => fun _ => trivial
theorem tally_front (vk) : ∀ (p : Prog _ (Replies φ κ) α) (f : Front φ κ) (n : ℕ),
    Prod.fst <$> (p.serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) n).serve (front vk) f =
      (Prod.fst <$> p.serve (front vk) f).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) n
  | .ret _, _, _ => rfl
  | .draw _ k, f, n => congrArg (Prog.draw _) (funext fun b => tally_front vk (k b) f n)
  | .ask (.inl o) k, f, n => congrArg (Prog.ask _) (funext fun r => tally_front vk (k r) f _)
  | .ask (.inr y) k, f, n => by
    show Prog.bind (Prog.bind (front vk (.inr y) f) _) _ = (Prog.bind (Prog.bind (front vk (.inr y) f) _) _).serve _ n
    rw [assoc, assoc, serve_bind', count_none _ n (front_moves vk y f).1 (front_still vk y f)]
    show _ = Prog.bind (Prog.bind (front vk (.inr y) f) fun x => .ret (x, n)) _
    rw [assoc]
    exact congrArg (Prog.bind _) (funext fun r : _ × Front φ κ => tally_front vk (k r.1) r.2 n)

theorem carries_of [Gates] (R : Refines) (same : Same) : Carries := fun φ ρ hρ κ code hc k least weak A =>
  ⟨(chance_le R same hρ code hc k least weak _).1.trans (le_of_eq (congrArg _ (funext fun vk => serve_map' _ _ _ _))),
    (chance_le R same hρ code hc k least weak _).1.trans (le_of_eq (congrArg _ (funext fun vk => tally_front vk _ _ _))),
    fun all => ((chance_le R same hρ code hc k least weak _).2 all).trans (congrArg _ (funext fun vk => serve_map' _ _ _ _)),
    fun q h vk => calls_le (calls_front vk _ _ 1 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).1) _ _ q (h vk)) (fun _ => calls_pure _) (m := 0) (by omega),
    fun N h vk => calls_le (calls_front vk _ _ 2 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).2) _ _ N (h vk)) (fun _ => calls_pure _) (m := 0) (by omega)⟩
end Rime.Tie.Gated.Play
