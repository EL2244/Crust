import ExactSeeds.SlotBatch.Statement.Matching
import ExactSeeds.SlotBatch.Proof.Prep.Top
/-! # Honest code meets all ties of a batch -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Common Design Rules
open SeedEngine.Setting (Program Plan Call real)
open SeedEngine.Proof.Honest
open ExactSeeds.Prep.Design (counted)
open SlotBatch.Proof.Batch (opensOn_law opensOn_eq)
open scoped BigOperators

section Calls
variable {G : SeedEngine.Setting} [G.Chosen] {X : G.Profile} {p : G.Plan}
theorem run_counted {c : G.Call → Bool} (hc : ∀ i n x y, c (.aside i n x y) = false) (hP : p.prog.Shape X) :
    (p.run X).Calls c (counted p).hashes := by
  refine .bind_le (a := 1) (.call_one _) (fun _ => .bind (inTurn_calls (m := 1) fun l => ?_) fun _ =>
    .bind (ask_calls (m := 1) _ fun _ => .call_one _) fun _ => .bind (.call_one _) fun _ =>
    .bind (ask_calls (m := 1) _ fun _ => .call_one _) fun _ => .bind (sends_calls hP (fun _ => .call_one _) _) fun _ =>
    .bind (b := Fintype.card G.H * (Fintype.card G.Place * 0) + (Fintype.card G.H * 1 + Fintype.card G.H * 1))
      (rounds_calls hP ..) fun y => ?_) ?_
  · cases p.lasting l.1 l.2
    exacts [trivial, .call_one _]
  · rcases y with ⟨a, _ | z⟩
    · trivial
    · exact .map (.bind (ask_calls _ fun _ => inTurn_calls fun _ => .ite (.call_zero (hc ..) _) trivial) fun _ =>
        .bind (ask_calls _ fun _ => .call_one _) fun _ => ask_calls _ fun _ => .call_one _)
  · simp only [counted]
    nlinarith [Nat.zero_le (Fintype.card G.H * SeedEngine.parts G.deep)]
end Calls

variable {N : ℕ} {D : Design N} {X : D.setting.Profile} {y : D.Order} {p : D.setting.Plan}
theorem no_target (y : D.Order) (x : D.setting.Place) : (program y).target x = none := by
  have e : (program y).role x = roleIn (G := D.setting) (y.slots.place x) (role y x) := rfl
  cases x <;> simp only [Program.target, e, role] <;> (try split_ifs) <;> rfl
/-- The plan with the program of an order and sums as replies. -/
def summing (y : D.Order) (p : D.setting.Plan) : D.setting.Plan := { p with prog := program y, rule := fun _ _ m => ∑ j, m j }
/-- On replies of honest code all ties hold. -/
theorem gap_zero (ok : D.Ok) (sh : (program y).Shape X) {t a} (h : (summing y p).Follows t a (program y).span) :
    (program y).gap ((summing y p).hand t) ((program y).inView a) = 0 := by
  have view : (program y).inView a = a := funext fun x => if_pos (no_target _ x)
  have moved (x) : (program y).role x = roleIn (G := D.setting) (y.slots.place x) ((flat y).role x) := rfl
  rw [(relaid y).gap]
  funext ι
  obtain ⟨_, c | l, rfl⟩ := ι
  · by_cases hc : D.Used y.r c
    · rw [gap_column y _ _ ok.times hc]
      exact sub_eq_zero.2 (entered_honest y _ _ ok.times hc p.priv fun x value e =>
        (plain_true (p := summing y p) sh h (.inr (.inl ⟨_, _, (moved x).trans (congrArg _ e)⟩))).trans
          (congrFun (congrFun (congrFun (congrFun (relaid y).truth _) _) _) _))
    · exact gap_column' y _ _ hc
  · by_cases hl : l < 1536 * y.r.gates
    · obtain ⟨d, -, hd⟩ := follows_iff.1 h
      obtain ⟨e₁, e₂⟩ := (hd (.sum l) (sh.places _).2).sum _ _ _ _ _ ((moved _).trans (congrArg _ (role_sum y hl)))
      have e₃ : a (.sum l) = ∑ j ∈ insert (y.further l) (univ.map (y.leader l)), d j (.sum l) :=
        e₂.trans ((sum_ite_mem univ _ _).trans (by rw [univ_inter]; rfl))
      rw [gap_gate y _ _ ok.times hl]
      refine sub_eq_zero.2 (eq_sub_of_add_eq ?_)
      refine Eq.trans ?_ (congrFun view (.sum l)).symm
      rw [e₃, e₁, show (summing y p).prog = program y from rfl, (relaid y).summed, (relaid y).privately, (relaid y).own]
      refine congrArg (· + _) ?_
      simp only [Program.privately, role_sum y hl]
      rw [← sum_fiberwise_of_maps_to (s := univ) (g := y.leader l) (t := insert (y.further l) (univ.map (y.leader l))) (by simp)]
      refine sum_congr rfl fun j _ => sum_congr rfl fun d hd => ?_
      rw [(mem_filter.1 hd).2]
      rfl
    · exact gap_gate' y _ _ hl
variable {π : D.Picker}
theorem plan_facts (ok : D.Ok) (hX : π.Serves X) (fits : p.Fits X) (rule : p.rule = fun _ _ m => ∑ j, m j) :
    p.prog.Good (π.matching p.prog) X ∧ π.get p.prog ≠ none ∧ (counted p).Bound (p.run X) ∧ (∀ t a, ¬ p.Refused t a) ∧
    ∀ t a, p.Follows t a p.prog.span → p.prog.gap (p.hand t) (p.prog.inView a) = 0 := by
  have parse := fits.parse p.salt fun _ _ => rfl
  have good := ((profile_ok matched ok hX).good _ _ parse).1
  obtain ⟨y, get⟩ := Option.ne_none_iff_exists'.1 (hX.2.2.2 _ _ parse).2.1
  have e : p.prog = program y := (π.ok _ _ get).2.symm
  have gap (t a) (f : p.Follows t a p.prog.span) : p.prog.gap (p.hand t) (p.prog.inView a) = 0 := by
    have same : p = summing y p := by rw [summing, ← e, ← rule]
    rw [same] at f ⊢
    exact gap_zero ok (e ▸ good.shape) f
  refine ⟨good, (hX.2.2.2 _ _ parse).2.1, ⟨run_counted (fun _ _ _ _ => rfl) good.shape, run_counted (fun _ _ _ _ => rfl) good.shape,
    run_counted (fun _ _ _ _ => rfl) good.shape, run_counted (fun _ _ _ _ => rfl) good.shape, run_names⟩, fun t a => ?_, gap⟩
  rintro (⟨r, -, -, -, no⟩ | ⟨f, -, no⟩)
  · exact no (e ▸ trivial)
  obtain ⟨d, h0, hd⟩ := follows_iff.1 f
  refine no (gap t a (follows_iff.2 ⟨d, h0, fun x hx => hd x (by_contra fun c => ?_)⟩))
  exact laid_loose (no_loose y) x (e ▸ good.shape.late x (not_le.1 c) hx :)
/-- A bound in the real world passes to the world over the preparation. -/
theorem to_world (h : D.Sound) (ok : D.Ok) (hX : π.Serves X) {k} (one : 1 ≤ k)
    (small : ∀ c ∈ X.used, k ≤ SeedEngine.residues (D.setting.ring c).Λ) {α : Type} {E : Prog _ _ α} {c : SeedEngine.Setting.Counts}
    (calls : c.Bound E) {F : α → Prop} {δ} (real : mean ((real X).law E) (fun r => ind (F r)) ≤ δ) (d)
    (hd : d = SeedEngine.Setting.conditioned π.matching ∨ d = SeedEngine.Setting.sampler tools) :
    mean ((π.world h X d).law E) (fun r => ind (F r)) ≤ δ + .ofReal (SeedEngine.Setting.bound X c k 1) := by
  have near : statDist ((SeedEngine.Setting.real X).law E) ((π.world h X d).law E) ≤ SeedEngine.Setting.bound X c k 1 := by
    rcases hd with rfl | rfl
    · rw [world_eq h ok hX, SeedEngine.sameWorld]
      exact SeedEngine.realizes _ ok.setting X _ (profile_ok matched ok hX) k 1 one small (.inl rfl) _ _ _ calls
    · exact sampled N D h π ok X hX k one small _ _ _ calls
  rw [statDist_comm] at near
  refine ((Coupled.of_statDist near).mean_le' fun _ => ind_le_one _).trans (add_le_add_left ?_ _)
  rw [one_mul]
  exact real
theorem passes : Passes := fun N D h π ok X hX k one small p fits rule => by
  obtain ⟨good, -, calls, never, -⟩ := plan_facts ok hX fits rule
  have real := SeedEngine.passesAlways _ ok.setting X _ p good fits never
  exact ⟨calls, real, to_world h ok hX one small calls real⟩

section Outputs
variable {G : SeedEngine.Setting} [G.Chosen] {B : Batch.Program N} {Δ : Batch.Dealing B} {K : Link G Δ} {L : Reading G N} {A : Mat}
  {X : G.Profile} {p : G.Plan}
/-- On uniform hidden streams, replies of honest code name the parts that uniform openings name. -/
theorem mean_gives (hB : B.Sound) (hp : Prepares K L A p.prog) (sh : p.prog.Shape X) (fits : p.Fits X)
    (gap : ∀ t a, p.Follows t a p.prog.span → p.prog.gap (p.hand t) (p.prog.inView a) = 0) (want : (Part → ℕ → Prop) → Prop)
    (t : G.Sets → G.Stream) : (mean (unif G.Stream) fun b => ind (∃ a, p.Follows (SeedEngine.Setting.pick b t) a p.prog.span ∧
      ¬ want (L.gives p.prog (p.prog.pub (p.prog.inView a))))) ≤
    mean (Batch.openings B (L.req p.prog)) fun o => ind (¬ want (o.Gives B 0 (L.req p.prog))) := by
  rw [hp.streams (SeedEngine.Setting.known t)]
  simp only [mean_bind', mean_pure']
  refine mean_le _ fun ε _ => ?_
  let s := (K.note L A p.prog (SeedEngine.Setting.known t) ε 0 0 .blank).start
    (Batch.heldParts (L.start Δ.rule p.prog 0) (L.req p.prog))
  rw [← show _ = Batch.openings B (L.req p.prog) from opensOn_law hB s, mean_map]
  refine mean_mono _ fun ξ _ => mean_le _ fun κ _ => ind_mono fun ⟨a, f, no⟩ yes => no ?_
  have values : p.prog.Values (p.hand (SeedEngine.Setting.pick (K.build p.prog (SeedEngine.Setting.known t) ε ξ κ) t)) := by
    refine ⟨fun s c => ⟨zero_mem _, by rw [fits.fresh]; rfl⟩, fun s l => ?_⟩
    show ((p.lasting s l).map _).getD 0 ∈ _
    rcases e : p.lasting s l with _ | ⟨v, y⟩
    exacts [zero_mem _, (fits.shared s l v y e).1]
  have kn : SeedEngine.Setting.known (p.hand (SeedEngine.Setting.pick (K.build p.prog (SeedEngine.Setting.known t) ε ξ κ) t)).t =
      SeedEngine.Setting.known t := Sim.known_pick ..
  have v := (hp.values _ p.priv (p.prog.inView a) p.prog.span ε ξ κ (Batch.opensOn s ξ) values
    ((Sim.pick_plus ..).trans (by rw [kn])) (by rw [kn]; exact Sim.gives_of hB (opensOn_eq ..).symm)).2.2 p.prog.depth_le_span
  rw [run_span sh f] at v
  obtain ⟨ties, exact⟩ := v.1.1 fun _ => gap _ a f
  rw [(v.2 ties exact).1]
  have all (F) : K.enters p.prog F ≤ p.prog.span := (hp.rounds.1 F).2.trans p.prog.depth_le_span
  convert yes using 1
  funext P i
  simp [Batch.Note.Gives, Batch.Note.Has, Link.note, all, Batch.Opened.upTo]
end Outputs
theorem outputs : Outputs := fun N D h π ok X hX k one small p fits rule want => by
  obtain ⟨good, get, calls, never, gap⟩ := plan_facts ok hX fits rule
  have hp := computed N D h π ok X _ get good.shape
  intro r short fails
  have real : mean ((real X).law (p.run X)) fails ≤ p.prog.nodeChance + short := by
    let E (hid : D.setting.Table) (rid : D.setting.Dg) : Prop := ∃ a, p.Follows (SeedEngine.Setting.pick (hid.src rid D.setting.plus)
      (p.known.src rid)) a p.prog.span ∧ ¬ want (π.reading.gives p.prog (p.prog.pub (p.prog.inView a)))
    have rare : (mean (unif D.setting.Table) fun hid => mean (lawWith (rh X) (p.run X) (SeedEngine.Setting.Real.first hid, fun _ => none))
        fun x => ind (E hid x.1.1)) ≤ short := by
      refine (mean_mono _ fun hid _ => (mean_name (fun rid => ind (E hid rid)) hid (Classical.arbitrary _)).le).trans ?_
      rw [mean_comm]
      exact mean_le _ fun x _ => (mean_part (fun t : D.setting.Table => t.src x.1.1 D.setting.plus)
        (fun t b => { t with src := update t.src x.1.1 (update (t.src x.1.1) D.setting.plus b) }) (fun _ _ => by simp)
        (fun _ _ => by simp) fun b => ind (∃ a, p.Follows (SeedEngine.Setting.pick b (p.known.src x.1.1)) a p.prog.span ∧
          ¬ want (π.reading.gives p.prog (p.prog.pub (p.prog.inView a))))).le.trans
        (mean_gives (batch_sound ok) hp good.shape fits gap want _)
    refine le_trans ?_ (add_le_add le_rfl rare)
    rw [Env.mean_law, add_comm, ← mean_add_const]
    refine (mean_bind _ _ _).le.trans (mean_mono _ fun hid _ => (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans ?_))
    refine le_trans ?_ (add_le_add le_rfl (SeedEngine.passes _ ok.setting X _ p good fits hid))
    refine le_trans (mean_mono _ fun x _ => ?_) (mean_add ..).le
    by_cases bad : E hid x.1.1
    · exact (ind_le_one _).trans (le_add_right (ind_pos bad).ge)
    · refine le_add_left (ind_mono fun no yes => no fun j hj => ?_)
      obtain ⟨f, e, g, y, -, out⟩ := yes.resolve_right (never _ _)
      refine ⟨_, out j hj, by_contra fun c => bad ⟨_, f, ?_⟩⟩
      rwa [Sim.showing_eq (Sim.tame hp.plain), ← e] at c
  exact ⟨real, to_world h ok hX one small calls real⟩
end ExactSeeds.SlotBatch.Prep.Proof
