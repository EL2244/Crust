import Refine.Rime.Witness.Reach
import Refine.Rime.Proof.Hedged
/-! # Under a host that hedges the salt, an honest session makes a signature with a chance above zero -/
noncomputable section
namespace Rime.Tie.Witness.Hedged
variable [Form]
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Masked Common.Hop Finset Reach Rime.Tie.Witness.Whole
open Common hiding fixed
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-- The network of Witness/Reach, which names zeros as the bytes of the hedge. -/
def lifted (A : Net φ κ α) : Prog (Tie.Hedged.Sent φ κ) (Tie.Hedged.Heard φ κ) α :=
  A.via fun | .inl o => .ask (.inl o) .ret | .inr y => .ask (.inr (y, 0)) .ret
/-- The chance of the end of Witness/Reach with no crash, on the tables g, under the host of Statement/Hedged. -/
def signs (code : Tables φ κ → rime.Ext) (y : RecoveryData (G φ κ)) (A : Net φ κ (Read φ κ)) (g : Tables φ κ) : ENNReal :=
  ((unif (Fin ρ.n → Key)).bind fun seed => (returned (identities (κ := κ) (X := code g) seed)).elim (.pure false) fun vk =>
    (lawWith (Tie.Hedged.host code g) (lifted A) ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩).map
      fun z => !z.2.crashed && value (oracle g.oracles) () (ends y z.1 z.2.judged)) true
/-- At the row ρ, with no corrupt party and for some fixed description and data, this chance is measurable in the tables, and
its mean is above zero. -/
def Reaches (ρ : Row) : Prop := ρ ∈ served ∧ ∃ (φ : Fns) (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext), κ.C = ∅ ∧
  (∀ g, Computes (X := code g) φ g.oracles) ∧ ∃ p y who S, let A := network p (recordBytes p y) who S
    Measurable (signs code y A) ∧ 0 < ∫⁻ g, signs code y A g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure
omit [Form] in
/-- The runs: suites 1, 5 and 2, at 2 of 2. -/
def Runs : Prop := @Reaches { mode := .plain } (rowAt 12) ∧ @Reaches { mode := .plain } rowGauss ∧ @Reaches { mode := .flags } (rowAt 5)

def joint (g : Tables φ κ) (vk : Model.Keys ρ (φ.world κ)) (x : Tie.Hedged.Sent φ κ) (u : Front φ κ × Model.State ρ (φ.world κ)) :=
  (Common.fixed g ((Tie.Hedged.front vk x u.1).serve (Hedge.host (wire φ κ)) u.2)).map fun r => (r.1.1, r.1.2, r.2)
abbrev hedged (y : RecoveryData (G φ κ)) (A : Net φ κ (Read φ κ)) :=
  play (Model.setup.via (face φ κ).text) (Hedge.host (wire φ κ)) (fun z m => (ends y z m).via (face φ κ).text) (Tie.Hedged.toModel fun _ => lifted A)
theorem model_law (y) (A : Net φ κ (Read φ κ)) (g : Tables φ κ) : Common.fixed g (hedged y A) =
    (unif (Fin ρ.n → Key)).bind fun seed => (lawWith (joint g (keysAt g.oracles seed)) (lifted A)
      (Front.start, Reach.start (keysAt g.oracles seed) seed)).map fun z => value (oracle g.oracles) () (ends y z.1 z.2.2) := by
  have first : Common.fixed g (Model.setup.via (face φ κ).text) = (unif (Fin ρ.n → Key)).map fun seed =>
      (keysAt g.oracles seed, Reach.start (keysAt g.oracles seed) seed) := by
    have once : Once (Fin ρ.n → Key) (Model.setup (ρ := ρ) (W := φ.world κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => still_ite (calm_H _).still trivial) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    have : (fun j => (value (oracle g.oracles) seed (if j ∉ κ.C then (H (T := T φ κ) (.identity (seed j))).run else pure none)).map
        fun y => φ.pub y) = keysAt g.oracles seed := funext fun j => by simp only [keysAt, value_ite]; split <;> rfl
    simp only [Model.setup, value_bind, value_sample, value_each, value_pure]
    erw [value_sample, this]
  rw [hedged, play, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map]
  congr 1; funext seed
  simp only [comp_def, Tie.Hedged.toModel]
  rw [show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', show ∀ q : Tie.Hedged.Below φ κ (_ × Front φ κ), Prod.fst <$> q = q.bind fun a => .ret a.1 from fun _ => rfl,
    serve_bind', fixed_bind', nested]
  simp only [law_still g (still_ends ..), Prog.serve, Common.fixed, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  rfl
theorem code_law (R : Refines) (hρ : ρ ∈ served) (md : Form.mode ≠ .wanted) (code : Tables φ κ → rime.Ext)
    (hc : ∀ g, Computes (X := code g) φ g.oracles) (all : ∀ x, φ.made x) (y) (A : Net φ κ (Read φ κ)) (g : Tables φ κ) :
    signs code y A g = Common.fixed g (hedged y A) true := by
  let X := code g
  obtain ⟨id, ack, -⟩ := @R X φ ρ hρ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hρ (hc g)
  rw [model_law, signs]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun seed => ?_))
  have ids : identities (κ := κ) seed = ok (keysAt g.oracles seed) := each_ok _ _ fun j => by
    unfold keysAt; split
    · rfl
    · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
      rw [key_arr] at hr; dsimp only at hr
      rw [if_pos (all _)] at hr
      obtain ⟨y, rfl, a⟩ := hr
      rw [e, bind_tc_ok]; simp only [a, fixed, fix_B]
  rw [ids, returned_ok, Option.elim_some]
  refine lawWith_together (fun s u => Sim g.oracles L ∅ (keysAt g.oracles seed) s u.1 u.2 ∧ Tie.Hedged.Seeded s) _ _ (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · have (l : Model.Log ρ (φ.world κ)) : heard l = l := List.filter_eq_self.2 fun _ _ => by simp [read, md]
    have e : s.judged.log = u.2.log := (this _).symm.trans (h.1.log.trans (this _))
    have d : s.judged.description = u.2.description := h.1.desc
    simp only [h.1.alive, Bool.not_false, Bool.true_and, ends, e, d]
  · cases x with
    | inl o =>
      refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    | inr c =>
      obtain ⟨c', e₁, e₂⟩ := Tie.Hedged.step g M h.1 h.2 c.1 c.2
      refine ⟨_, unif (Key × Seed), fun τ => (returned (Tie.Hedged.serve g.oracles τ.1 τ.2 c s)).getD (none, { s with crashed := true }),
        fun τ => ((under g.oracles τ (front (keysAt g.oracles seed) (.inr c') u.1) u.2).1.1,
          (under g.oracles τ (front (keysAt g.oracles seed) (.inr c') u.1) u.2).1.2, (under g.oracles τ (front (keysAt g.oracles seed) (.inr c') u.1) u.2).2),
        PMF.monad_map_eq_map _ _, ?_, fun τ => ?_⟩
      · exact (congrArg (PMF.map _) (e₂.trans (front_law u.2 g _ c' u.1))).trans (PMF.map_comp ..)
      · obtain ⟨s', e, h'⟩ := keeps hρ M ack h.1 τ c' fun _ _ => Finset.notMem_empty _
        have z := Tie.Hedged.stays M h.1 h.2 e
        rw [← e₁] at e
        simp only [show Tie.Hedged.serve g.oracles τ.1 τ.2 c s = _ from e, returned_ok, Option.getD_some]; exact ⟨trivial, h', z⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, fun j hj => ⟨all _, if_pos hj⟩, rfl, rfl, fun _ a => by simp at a, rfl, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩, fun _ => ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ => .inl rfl⟩,
      fun _ a => by simp at a⟩
/-- Where the token does not depend on the salt, both hosts take the same steps. -/
theorem joint_eq {g : Tables φ κ} (flat : ∀ gid i hd salt salt', hs g.oracles (.token gid i hd salt) = hs g.oracles (.token gid i hd salt'))
    (vk y x u) : joint g vk (.inr (y, x)) u = both g vk (.inr y) u := by
  refine congrArg (PMF.map _) ?_
  by_cases hy : ∀ n b, y ≠ .commit n b
  · exact congrArg _ (Tie.Hedged.no_commit x _ _ (Tie.Hedged.front_plain vk hy _))
  simp only [not_forall, not_not] at hy
  obtain ⟨n, b, rfl⟩ := hy
  simp only [Tie.Hedged.front, front]
  split
  · rfl
  show Common.fixed g (Prog.bind (Hedge.host _ _ u.2) _) = Common.fixed g (Prog.bind (Model.host tests (face φ κ) (.inr _) u.2) _)
  rw [fixed_bind', fixed_bind']
  refine congrArg (PMF.bind · _) ?_
  cases e : u.2.processes[n]? with
  | none => simp only [Hedge.host, Model.host, Model.answer, e]; rfl
  | some z =>
    simp only [Hedge.host, e, Option.elim_some, Common.fixed]
    refine (answer_law g (.request n (.commit (handle b) _)) u.2).trans ((congrArg (PMF.map · _) (funext fun τ => ?_)).trans
      (answer_law g (.request n (.commit (handle b) (fixed 32 (b.val.drop 64)))) u.2).symm)
    rw [at_request _ τ _ n _ z.1 z.2 e, at_request _ τ _ n _ z.1 z.2 e, step_commit, step_commit]
    have v (t t' : Key) : valuesAt g.oracles z.1 z.2 (handle b) t = valuesAt g.oracles z.1 z.2 (handle b) t' :=
      congrArg (fun tk : Dig => let sd : Seed := φ.F.use z.2.rootKey (.sd tk)
        (⟨tk, nonceAt g.oracles z.2 tk, sd, (hs g.oracles (.commit z.1.gid z.2.i sd)).1, (hs g.oracles (.commit z.1.gid z.2.i sd)).2⟩ : Values ρ))
        (flat _ _ _ t t')
    rw [v _ (fixed 32 (b.val.drop 64))]
theorem law_eq {g : Tables φ κ} (flat : ∀ gid i hd salt salt', hs g.oracles (.token gid i hd salt) = hs g.oracles (.token gid i hd salt'))
    (vk) : ∀ (A : Net φ κ α) u, lawWith (joint g vk) (lifted A) u = lawWith (both g vk) A u
  | .ret _, _ => rfl
  | .draw p k, u => congrArg p.bind (funext fun b => law_eq flat vk (k b) u)
  | .ask (.inl _) k, _ => congrArg (PMF.bind _) (funext fun r => law_eq flat vk (k r.1) r.2)
  | .ask (.inr y) k, u => (congrArg (PMF.bind · _) (joint_eq flat vk y 0 u)).trans (congrArg (PMF.bind _) (funext fun r => law_eq flat vk (k r.1) r.2))
theorem reaches (R : Refines) {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) (md : Form.mode ≠ .wanted) (hn : ρ.n = 2) (ht : ρ.t = 2) :
    Reaches ρ := by
  obtain ⟨who, S, path⟩ := walks toy hρ md hn ht
  let O := oracles toy; let p := description toy; let y := record toy 0
  let A := network p (recordBytes p y) who S
  let code (t : Tables (fns ρ) (caps toy)) := outside (fns ρ) t.oracles
  have law := code_law R hρ md code (fun t => outside_computes ..) (fun _ => rfl) y A
  have : ∀ z, DiscreteMeasurableSpace ((face (fns ρ) (caps toy)).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face (fns ρ) (caps toy)).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (q : PMF Bool) : avg q (fun b => if b then 1 else 0) = q true := by simp [avg, tsum_fintype]
  refine ⟨hρ, _, _, code, rfl, fun t => outside_computes .., p, y, who, S, ?_, ?_⟩
  · show Measurable (signs code y A); rw [funext law]; simp only [← one]; exact measurable_fixed _ _
  show 0 < ∫⁻ t, signs code y A t ∂_
  simp only [law]
  rw [show (∫⁻ t, Common.fixed t (hedged y A) true ∂Measure.infinitePi fun z => ((face (fns ρ) (caps toy)).ν z).toMeasure) =
    lazy (face (fns ρ) (caps toy)).ν (hedged y A) (fun _ => none) true by simp only [← one]; exact (drawn _ _ _ _ _ _).symm, pos_iff_ne_zero]
  refine Forges.lazy_pos _ (tables O) (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with _ | _ | _
    · exact PMF.mem_support_uniformOfFintype (α := Wide.Stream) _
    · exact PMF.mem_support_uniformOfFintype (α := B (coding (fns ρ) (caps toy)).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  have flat (gid i hd salt salt') : hs (tables O).oracles (.token gid i hd salt) = hs (tables O).oracles (.token gid i hd salt') := by
    have long (s : Key) : (inputMasked (W' := (fns ρ).world (caps toy)) pre (.token gid i hd s)).length ≠ 104 := by
      simp only [inputMasked, Encoding.frame, List.flatMap_cons, List.flatMap_nil, List.length_append, length_B, le64, List.length_map, List.length_range]
      omega
    rw [hs, hs, read_tables hρ]
    show (O.shake256 (inputMasked (W' := (fns ρ).world (caps toy)) pre (.token gid i hd salt))).cut 0 64 =
      (O.shake256 (inputMasked (W' := (fns ρ).world (caps toy)) pre (.token gid i hd salt'))).cut 0 64
    simp only [O, oracles, if_neg (long _)]
  rw [model_law]
  simp only [law_eq flat]
  rwa [Reach.model_law] at path
omit [Form] in
theorem runs (h : ∀ [Form], Form.bound = false → Refines) : Runs :=
  ⟨@reaches { mode := .plain } _ (@h { mode := .plain } rfl) _ _ _ _ (toyAt 12) (List.mem_append_left _ (.head _)) nofun rfl rfl,
    @reaches { mode := .plain } _ (@h { mode := .plain } rfl) _ _ _ _ toyGauss (List.mem_append_right _ (.head _)) nofun rfl rfl,
    @reaches { mode := .flags } _ (@h { mode := .flags } rfl) _ _ _ _ (toyAt 5) (.head _) nofun rfl rfl⟩
end Rime.Tie.Witness.Hedged
