import Refine.Rime87.Proof.GameReveal
import Common.Hops.Proof.Basic
/-! # A win against the code is a win in the model's game -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form] [Shown]
set_option linter.unusedSectionVars false
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding Common.Hop
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type}

theorem keeps [X : rime.Ext] {O : Oracles φ κ} {D L Z vk s f m} (hρ : ρ ∈ served) (M : Meets O D L) (A : Acknowledges O) (h : Sim O L Z vk s f m) (τ y)
    (hz : ∀ i, y = .start i ∨ (∃ b, y = .recover i b) → i ∉ Z) :
    Keeps O L Z vk τ y s f m := by
  cases y
  exacts [keeps_name τ h _, keeps_start τ M h _ (hz _ (.inl rfl)), keeps_deliver τ M h _ _, keeps_recover τ M h _ _ (hz _ (.inr ⟨_, rfl⟩)), keeps_ack τ A h _ _,
    keeps_pair τ M h hρ .., keeps_offer τ M h _, keeps_commit τ M h _ _, keeps_reveal τ M h .., keeps_sign τ M h _ _,
    keeps_respond τ M h _ _]
/-- The weak win does not read answers. -/
theorem final_heard (m : Model.State ρ (φ.world87 κ)) (k least weak z) (hw : Form.mode = .wanted → weak = true) :
    Model.final k least weak z { m with log := heard m.log } = Model.final k least weak z m := by
  by_cases e : Form.mode = .wanted
  swap
  · rw [show heard m.log = m.log from List.filter_eq_self.2 fun _ _ => by simp [read, e]]
  obtain rfl := hw e
  have u (gid) : Mldsa87.under (G := G φ κ) (heard m.log) gid = (Mldsa87.under m.log gid).filter fun x => read x.2 := by
    simp only [Mldsa87.under, heard, List.filter_map, List.filter_filter, comp_def, Bool.and_comm]
  have c {ι : Type} (p q : ι → Bool) (l : List ι) (h : ∀ x, p x = true → q x = true) : (l.filter q).countP p = l.countP p := by
    rw [List.countP_filter]; congr 1; funext x; cases e : p x <;> simp [e, h x]
  have c3 (l : List (Fin ρ.n × Note (G φ κ))) : sessionIds (G := G φ κ) (l.filter fun x => read x.2) = sessionIds (G := G φ κ) l := by
    rw [sessionIds, sessionIds, List.filterMap_filter]; congr 2; funext ⟨_, x⟩; cases x <;> simp [read]
  have c4 (l : List (Fin ρ.n × Note (G φ κ))) (j S con msg) : (j, Note.bind S con msg) ∈ l.filter (fun x => read x.2) ↔ (j, .bind S con msg) ∈ l := by
    simp [read]
  have w : Model.Within k least { m with log := heard m.log } = Model.Within k least m := by
    simp only [Model.Within, u, c3]
    rw [heard, c _ _ _ (by rintro ⟨_, _, x⟩; cases x <;> simp [read])]
    refine congrArg _ (congrArg _ (congrArg _ (forall_congr fun gid => ?_)))
    rw [c _ _ _ (by rintro ⟨_, x⟩; cases x <;> simp [read])]
  simp only [Model.final, w, u, c4, if_true]
theorem final_same {O : Oracles φ κ} {L Z vk s f m} (h : Sim O L Z vk s f m) (k least weak z) (hw : Form.mode = .wanted → weak = true) :
    Model.final k least weak z s.judged = Model.final k least weak z m := by
  have l : s.runs.map (·.1) = m.runs.map (·.1) := List.ext_getElem? fun n => by
    obtain ⟨e1, e2, -⟩ | ⟨x, y, _, e1, e2, -, a, -⟩ := h.runs.cases n <;> simp [*]
  have c (j) : (s.runs.map fun x => (x.1, (none : Option (Run (G φ κ))))).countP (·.1 = j) = m.runs.countP (·.1 = j) := by
    have := congrArg (List.countP (· = j)) l
    simpa [List.countP_map, comp_def] using this
  rw [← final_heard s.judged k least weak z hw, ← final_heard m k least weak z hw]
  have w : Model.Within k least { s.judged with log := heard s.judged.log } = Model.Within k least { m with log := heard m.log } := by
    simp only [Model.Within, State.judged, h.log, List.length_map, h.runs.1, c]
  have e1 : s.judged.description = m.description := h.desc
  have e2 : heard s.judged.log = heard m.log := h.log
  simp only [Model.final, w]
  simp only [e1, e2]
theorem each_ok {n : ℕ} {γ : Type} : ∀ (F : Fin n → Result γ) (v : Fin n → γ), (∀ j, F j = ok (v j)) → each n F = ok v := by
  induction n with
  | zero => intro _ v _; exact congrArg ok (funext fun i => i.elim0)
  | succ n ih =>
    intro F v h
    rw [each, h 0, bind_tc_ok, ih _ (fun i => v i.succ) fun i => h _, bind_tc_ok]
    exact congrArg ok (funext fun i => Fin.cases rfl (fun _ => rfl) i)
theorem description_room (hρ : ρ ∈ served) {p : Description (G φ κ)} (h : Names p) : (paramsBytes (wire φ κ) p).length ≤ Usize.max := by
  have n : ρ.n ≤ 8 := (allowed_sizes ρ (served_rows hρ)).1.2.2
  have l := h.1
  have : ((parties (G φ κ)).flatMap fun j => B.bytes (n := 2592) (p.keys j)).length = 2592 * ρ.n := by
    simp [List.length_flatMap, parties, Nat.mul_comm]
  have a : ((attempts ρ).elim [] le16).length ≤ 2 := by rw [attempt_length]; split <;> omega
  simp only [paramsBytes, Wire.attemptBytes, List.length_append, List.length_cons, List.length_nil]
  erw [this]; scalar_tac

theorem serve_bind' {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (k : α → Prog Q R β) (s : σ) : (p.bind k).serve h s = (p.serve h s).bind fun r => (k r.1).serve h r.2 := Law.serve_bind p k s
theorem nested {Q Q' Z σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (g : (z : Z) → V z)
    (F : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : (x : Q') → σ' → Prog Z V (R' x × σ')) : ∀ (p : Prog Q R α) s t,
    Common.fixed g ((p.serve F s).serve h t) = (lawWith (fun x (u : σ × σ') => (Common.fixed g ((F x u.1).serve h u.2)).map
      fun r => (r.1.1, r.1.2, r.2)) p (s, t)).map fun r => ((r.1, r.2.1), r.2.2)
  | .ret a, s, t => by simp only [Prog.serve, Common.fixed, lawWith, PMF.pure_map]
  | .draw p k, s, t => by simp only [Prog.serve, Common.fixed, lawWith, PMF.map_bind, nested g F h (k _)]
  | .ask x k, s, t => by
    simp only [Prog.serve, lawWith, serve_bind', fixed_bind', PMF.map_bind, PMF.bind_map, nested g F h (k _), comp_def]

theorem meets [X : rime.Ext] (R : Refines) (hρ : ρ ∈ served) {O : Oracles φ κ} (hc : Computes φ O) : ∃ D L, Meets O D L := by
  obtain ⟨-, -, -, all⟩ := @R X φ ρ hρ κ O hc
  have : ∀ p : Description (G φ κ), ∃ (d : Slice U8) (L : Links φ κ), Names p → slice (paramsBytes (wire φ κ) p) = ok d ∧
      Keys O p d L ∧ ∀ x g' a st, L.signer x g' a → Signs O L x g' a st := fun p => by
    by_cases h : Names p
    · obtain ⟨d, e1, e2⟩ := slice_ok _ (description_room hρ h)
      obtain ⟨-, -, L, a1, -, a2, -⟩ := all p d h e2
      exact ⟨d, L, fun _ => ⟨e1, a1, a2⟩⟩
    · exact ⟨(alloc.vec.Vec.new U8).deref, ⟨fun _ _ _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ _ => True,
        fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ => True,
        fun _ _ _ => True⟩, fun a => absurd a h⟩
  choose D L M using this
  exact ⟨D, L, M⟩
/-- On each table the code loses no more often than the model's game behind the front. -/
theorem wins_le (R : Refines) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least weak) (hw : Form.mode = .wanted → weak = true) (A : Player φ κ (Model.Output ρ (φ.world87 κ) × ℕ)) (g : Tables φ κ) (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (sum : ∀ (p : PMF (Fin ρ.n → Key)) (a b : _ → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (lost : (∀ x, φ.made x) ∨ ∀ x, r 0 x) : r (wins code k least weak A g)
      (Common.fixed g (play (Model.setup.via (face φ κ).text) (Model.host tests (face φ κ))
        (fun z m => (Model.final k least weak z m).via (face φ κ).text) (toModel A)) true) := by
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
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map, wins, PMF.bind_apply, PMF.bind_apply]
  refine sum _ _ _ fun seed => ?_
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
  refine (show ∀ a b, a = b → r a b from fun a _ e => e ▸ refl a) _ _ (congrArg (fun p : PMF Bool => p true) ?_)
  simp only [comp_def, toModel]
  rw [show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', show ∀ q : Below φ κ (_ × Front φ κ), Prod.fst <$> q = q.bind fun a => .ret a.1 from fun _ => rfl,
    serve_bind', fixed_bind', nested]
  simp only [law_still g (still_final ..), Prog.serve, Common.fixed, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  refine lawWith_together (fun s u => Sim g.oracles L ∅ (vk seed) s u.1 u.2) _ _ (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · simp only [h.alive, Bool.false_or, final_same h k least weak z hw]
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
      · obtain ⟨s', e, h'⟩ := keeps hρ M ack h τ y fun _ _ => Finset.notMem_empty _
        simp only [e, returned_ok, Option.getD_some]; exact ⟨trivial, h'⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun j hj => ⟨made j hj, if_pos hj⟩, rfl, rfl, fun _ a => by simp at a, rfl, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      fun _ => ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ => .inl rfl⟩

/-! ## Means and counts -/
theorem chance_le (R : Refines) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least weak) (hw : Form.mode = .wanted → weak = true) (A : Player φ κ (Model.Output ρ (φ.world87 κ) × ℕ)) :
    chance code k least weak A ≤ (Model.game tests (face φ κ) k least weak).chance (toModel A) ∧
      ((∀ x, φ.made x) → chance code k least weak A = (Model.game tests (face φ κ) k least weak).chance (toModel A)) := by
  have : ∀ z, DiscreteMeasurableSpace ((face φ κ).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face φ κ).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg, tsum_fintype]
  rw [Model.game, chance_on]
  have le := fun g => wins_le R hρ code hc k least weak hw A g (· ≤ ·) le_refl
    (fun _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) (.inr fun _ => zero_le)
  have eq := fun all g => wins_le R hρ code hc k least weak hw A g (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h]) (.inl all)
  generalize play _ _ _ (toModel A) = p at le eq ⊢
  have mean : lazy (face φ κ).ν p (fun _ => none) true = ∫⁻ g, Common.fixed g p true ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure := by
    simp only [← one]; exact drawn _ _ _ _ p _
  have ms : Measurable fun g : Tables φ κ => Common.fixed g p true := by simp only [← one]; exact measurable_fixed p _
  have up : (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code k least weak A ≤ u),
      ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure) ≤ lazy (face φ κ).ν p (fun _ => none) true :=
    (iInf_le _ fun g => Common.fixed g p true).trans ((iInf_le _ ms).trans ((iInf_le _ le).trans mean.ge))
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) up, fun all => congrArg ENNReal.toReal (le_antisymm up ?_)⟩
  exact le_iInf fun u => le_iInf fun _ => le_iInf fun h => mean.le.trans (lintegral_mono fun g => (eq all g).ge.trans (h g))
theorem assoc {Q γ : Type} {R : Q → Type} (p : Prog Q R α) (a : α → Prog Q R β) (b : β → Prog Q R γ) :
    (p.bind a).bind b = p.bind fun x => (a x).bind b := by
  induction p with
  | ret => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem serve_map' {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (k : α → β) (s : σ) : Prod.fst <$> (k <$> p).serve h s = k <$> (Prod.fst <$> p.serve h s) := by
  show Prog.bind ((p.bind fun a => .ret (k a)).serve h s) _ = Prog.bind (Prog.bind _ _) _
  rw [serve_bind', assoc, assoc]; rfl
/-- The front sends moves alone, two at most. -/
theorem front_moves (vk) (y : Call φ κ) (f : Front φ κ) : Law.Calls Sum.isLeft (front vk (.inr y) f) 0 ∧
    Law.Calls (!Sum.isLeft ·) (front vk (.inr y) f) 2 := by
  cases y <;> simp only [front, Option.elim] <;> repeat' split
  all_goals first
    | exact ⟨trivial, trivial⟩
    | exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩⟩
    | exact ⟨⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩,
        ⟨one_le_two, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem calls_front (vk) (c : (face φ κ).O ⊕ Call φ κ → Bool) (c' : (face φ κ).O ⊕ Model.Move ρ (φ.world87 κ) → Bool) (w : ℕ)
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

theorem carries_of (R : Refines) : Carries := fun φ ρ hρ κ code hc k least weak hw A =>
  ⟨(chance_le R hρ code hc k least weak hw _).1.trans (le_of_eq (congrArg _ (funext fun vk => serve_map' _ _ _ _))),
    (chance_le R hρ code hc k least weak hw _).1.trans (le_of_eq (congrArg _ (funext fun vk => tally_front vk _ _ _))),
    fun all => ((chance_le R hρ code hc k least weak hw _).2 all).trans (congrArg _ (funext fun vk => serve_map' _ _ _ _)),
    fun q h vk => calls_le (calls_front vk _ _ 1 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).1) _ _ q (h vk)) (fun _ => calls_pure _) (m := 0) (by omega),
    fun N h vk => calls_le (calls_front vk _ _ 2 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).2) _ _ N (h vk)) (fun _ => calls_pure _) (m := 0) (by omega)⟩
end Rime.Mldsa87.MaskedForm.Tie
