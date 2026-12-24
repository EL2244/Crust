import MoulinMajority.Sealed.OnBytes.Fresh.Lines
import MoulinMajority.Sealed.OnBytes.Forks.Proof
import MoulinMajority.Sealed.OnBytes.Main
import Moulin.Proof.Gauss.Four.Base
/-! # From the process to the game on bytes -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Fresh
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
set_option exponentiation.threshold 2100
variable {G : Setup} {V α β : Type} {N : Setting G V} {D : Form G V}

theorem process_near (hG : G.Ok) {M} {A : Threshold.Adversary (layered D) α} {v : Gains} (mono : Mono v)
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun _ g => pure (Unhit g.log ∧ Forks g.log)) A ≤ (forkRoot v G M + √(forkTerm v G M)) ^ 2 := by
  have g := world_gains' (fin := hit D) hG hv hM; have t := world_tame (fin := hit D) hG hM
  have a := opens_by (fin := hit D) (fun _ g => pure (Unhit g.log ∧ Forks g.log)) (fun _ _ c s e _ => by rw [e]; exact pure_mono id) A
  have b := toTables G _ v M mono g t
  have c := (toLogged G _ v M mono g t).trans (add_le_add (logged_zero A) le_rfl)
  have d : √((keyed G).chance ((worldBy D (hit D)).run A)) ≤ forkRoot v G M + √(forkTerm v G M) :=
    b.trans ((add_le_add (Real.sqrt_le_sqrt (by unfold forkTerm; linarith)) le_rfl).trans_eq (add_comm ..))
  exact a.trans (Real.sqrt_le_iff.1 d).2
/-- The game for a fork, over both kinds of calls. -/
def mixedOnce (A : Threshold.Adversary (onBytes N) α) : Mixeds G Prop :=
  play (begun (onBytes N) G.corrupt <$> toRight (layered N.form).setup) (answering N) (fun _ g => pure (Once g.log ∧ Forks (asRead g).log)) A
theorem once_left (A : Threshold.Adversary (onBytes N) α) :
    forkOnce N A = (lazy (Octet.law G) ((mixedOnce A).via (onLeft N)) (fun _ => none) True).toReal := by
  rw [forkOnce, Model.adv, Env.Pr, Env.law_random, game_play, mixedOnce, via_play]
  refine congrArg (fun p => (lazy (Octet.law G) p (fun _ => none) True).toReal) ?_
  congr 1
  · rw [Hop.via_map, right_via]; rfl
  · funext x g; exact answer_left N x g
def bid : Command (types G V) ⊕ Bid → List (ℕ × Dig) | .inr (.open _ _ period seed) => [(period, seed)] | _ => []
theorem draws_add (w : Log (onBytes N)) (i run x y n j) : draws (w.add (.step i run x y n)) j = (if i = j then bid x else []) ++ draws w j := by
  unfold draws Log.add
  rw [List.filterMap_cons]
  by_cases q : i = j <;> rcases x with _ | _ | _ | _ <;> simp only [q, if_true, if_false, bid, List.nil_append, List.singleton_append]
/-- A start carries the period and the seed of its bid, and a copy that is no refusal comes from a copy. -/
def Carries (x : Command (types G V) ⊕ Bid) (o : Command (types G V) ⊕ Order G V) : Prop :=
  ((drawn o).map fun s => (s.1 % 2 ^ 64, s.2)).Sublist (bid x) ∧
  ∀ p p', o = .inr (.copy p p') → p = p' ∨ x = .inr (.copy p p')
theorem leaves_carries (pub x) : Leaves (Carries x) (ordered N pub x) := by
  rcases x with c | b
  · exact ⟨List.nil_sublist _, nofun⟩
  refine Rule.leaves_bind (P := fun o => Carries (.inr b) (.inr o)) ?_ fun o h => h
  have refused (p) : Carries (G := G) (V := V) (.inr b) (.inr (.copy p p)) := ⟨List.nil_sublist _, fun _ _ e => by cases e; exact .inl rfl⟩
  cases b with
  | copy => exact ⟨List.nil_sublist _, fun _ _ e => by cases e; exact .inr rfl⟩
  | feed => exact ⟨List.nil_sublist _, nofun⟩
  | «open» p task period seed =>
    simp only [Setting.order]
    split
    · refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
      show Carries (G := G) (V := V) (.inr (.open p task period seed)) (.inr (ite _ _ _))
      split
      · refine ⟨?_, nofun⟩
        simp only [drawn, List.map_cons, List.map_nil, bid, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt period.2]
        exact .refl _
      · exact refused p
    · exact refused p
theorem leaves_and {Z : Type} {W : Z → Type} {P P' : α → Prop} {p : Prog Z W α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
def Joined' (c : Config (onBytes N)) (t : List KeyInfo × Config (layered N.form)) : Prop :=
  asRead c = blank t.2 ∧ (∀ i, (c.state i).1.1.map (·.2.1) = t.1) ∧ (∀ i, ((sources t.2.log i).map fun s => (s.1 % 2 ^ 64, s.2)).Sublist (draws c.log i)) ∧
  ∀ i run p p' y notes, .step i run (.inr (.copy p p')) y notes ∈ t.2.log.events → p = p' ∨ .step i run (.inr (.copy p p')) y notes ∈ c.log.events
theorem once_right (A : Threshold.Adversary (onBytes N) α) :
    (lazy (Broad.law G) ((mixedOnce A).via (onRight N)) (fun _ => none) True).toReal ≤
      (model N.form).adv (.random (Oracle.law G)) G.corrupt (fun _ g => pure (Unhit g.log ∧ Forks g.log)) ((relay N α).run A) := by
  have := countable_turned (G := G)
  have l : (lazy (Broad.law G) ((mixedOnce A).via (onRight N)) (fun _ => none) True).toReal =
      (Game.on (laws (laws Fun.law Point.law) (Oracle.law G)) (begun (onBytes N) G.corrupt <$> second (layered N.form).setup)
        (fun x s => (answering N x s).via (reading N)) fun _ s => pure (@decide (Once s.log ∧ Forks (asRead s).log) (propDecidable _))).chance A := by
    rw [chance_on, ← lazy_turning, ← lazy_decide, Common.via_via, mixedOnce, via_play]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) ?_
    rw [Hop.via_map]
    erw [reading_right]
    simp only [Hop.play, _root_.map_bind]; rfl
  have r : (model N.form).adv (.random (Oracle.law G)) G.corrupt (fun _ g => pure (Unhit g.log ∧ Forks g.log)) ((relay N α).run A) =
      (Game.on (Oracle.law G) (begun (layered N.form) G.corrupt <$> (layered N.form).setup) (model N.form).answer
        fun (_ : α) g => pure (@decide (Unhit g.log ∧ Forks g.log) (propDecidable _))).chance ((relay N α).run A) := by
    rw [Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
    simp only [Hop.play, _root_.map_bind]; rfl
  rw [l, r, comp_on]
  refine on_le _ (fun _ => Joined') (fun g F F' h => ?_) (fun g x c t F F' e h => ?_) (fun g a c t e => ?_) A
  · refine le_of_eq_of_le (Sessions.mean_map ..) (le_of_le_of_eq ?_ ((Sessions.mean_bind ..).trans
      ((congrArg (fun p => avg (fixed g p) _) (Hop.via_map ..)).trans (Sessions.mean_map ..))).symm)
    refine avg_le_avg fun y m => (h (begun (onBytes N) G.corrupt y).1 (begun (onBytes N) G.corrupt y).2 (y.1.1, (begun (layered N.form) G.corrupt y).2)
      ⟨?_, leaves_at (leaves_via (setup_leaves _) _) y m, fun i => ?_, fun i run p x y notes u => ?_⟩).trans_eq (avg_pure ..).symm
    · simp only [asRead, blank, begun, List.map_map]; rfl
    · rw [show sources _ i = [] from List.filterMap_eq_nil_iff.2 fun e u => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 u; rfl]; exact List.nil_sublist _
    · simp [begun] at u
  · obtain ⟨s, c'⟩ := t
    obtain ⟨e₁, e₃, e₄, e₅⟩ := e
    have st : c.state = c'.state := congrArg Config.state e₁
    cases x with
    | oracle z =>
      refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (fixed g p) F') (host_oracle z s c')).trans (Sessions.mean_bind ..)).symm
      refine le_of_eq_of_le (Sessions.mean_bind g ((back N z).via turning) _ F) ?_
      exact avg_le_avg fun y _ => (avg_pure ..).trans_le ((h _ _ _ ⟨e₁, e₃, e₄, e₅⟩).trans_eq (avg_pure ..).symm)
    | corrupt i =>
      show avg (PMF.pure _) F ≤ avg (fixed g (_ <$> (second ((model N.form).answer (.corrupt i) c') >>= _))) F'
      rw [Model.answer, if_neg fun u => u.1]
      exact (avg_pure ..).trans_le ((h _ _ _ ⟨e₁, e₃, e₄, e₅⟩).trans_eq (avg_pure ..).symm)
    | ideal _ x => exact x.elim
    | step i run x =>
      have bad : c.log.Corrupt i ↔ c'.log.Corrupt i := by rw [← asRead_bad, e₁, (blank_equal c').bad]
      have started (t) : c.log.Started i run t ↔ c'.log.Started i run t := by rw [← asRead_started, e₁, (blank_equal c').started]
      have left {o} (f : Follows x o) : o.isLeft = x.isLeft := by
        have := congrArg Sum.isLeft f.1; simpa only [Sum.isLeft_map] using this
      refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (fixed g p) F') (host_step i run x s c')).trans (Sessions.mean_bind ..)).symm
      rw [answering]
      have lv := leaves_at (g := g) (leaves_via (leaves_via (leaves_and (leaves_ordered (N := N) s x) (leaves_carries s x)) (back N)) turning)
      by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
      swap
      · rw [if_neg u]
        refine (avg_pure ..).trans_le ((avg_const _ _).symm.trans_le (avg_le_avg fun o m => ?_))
        rw [Model.answer, if_neg fun v => u ⟨fun b => v.1 (bad.1 b), fun l t b => v.2.2 (left (lv o m).1 ▸ l) t ((started t).1 b)⟩]
        exact (h _ _ _ ⟨e₁, e₃, e₄, e₅⟩).trans_eq (avg_pure ..).symm
      rw [if_pos u]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      show avg (fixed g (Prog.via _ (_ >>= _))) F ≤ _
      rw [Hop.via_bind, reading_left, e₃, Sessions.mean_bind]
      refine avg_le_avg fun o m => ?_
      rw [Model.answer, if_pos ⟨fun b => u.1 (bad.2 b), trivial, fun l t b => u.2 (left (lv o m).1 ▸ l) t ((started t).2 b)⟩, Hop.via_map, reading_right,
        Sessions.mean_map, Sessions.mean_map]
      refine le_of_le_of_eq ?_ ((avg_bind ..).trans (avg_pure ..)).symm
      show _ ≤ avg (fixed g (second (Prog.serve _ (onOracles _) _ >>= _))) _
      rw [serve_link, bind_map_left, bind_map_left, second, second, Hop.via_bind, Sessions.mean_bind, acting, st]
      refine avg_le_avg fun y _ => (h _ _ (s, stepped c' i run o (y.1, []) ((c'.state i).1, y.2) ()) ⟨?_, fun j => ?_, fun j => ?_, fun j k p p' w notes v => ?_⟩).trans_eq
        (avg_pure (some (y.1, []), stepped c' i run o (y.1, []) ((c'.state i).1, y.2) ()) fun a => F' (a.1, s, a.2)).symm
      · have ev : c.log.events.map _ = c'.log.events.map blankEvent := congrArg (·.log.events) e₁
        have pb : c.log.pub = c'.log.pub := congrArg (·.log.pub) e₁
        simp only [asRead, blank, stepped, Log.add, List.map_cons, blankEvent, (lv o m).1.1, ev, pb, st]
      · by_cases q : j = i
        · subst q; simp only [stepped, update_self]; exact st ▸ e₃ j
        · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact e₃ j
      · have a : sources (c'.log.add (.step i run o y.1 [])) j = (if i = j then drawn o else []) ++ sources c'.log j := by
          rcases o with _ | _ | _ | _ | _ <;> by_cases q : i = j <;> simp [sources, Log.add, drawn, q]
        show ((sources (c'.log.add _) j).map _).Sublist (draws (c.log.add _) j)
        rw [a, draws_add, List.map_append]
        refine List.Sublist.append ?_ (e₄ j)
        split_ifs
        exacts [(lv o m).2.1, .refl _]
      · rcases List.mem_cons.1 v with v | v
        · cases v
          exact ((lv _ m).2.2 _ _ rfl).imp_right fun e : x = _ => by rw [← e]; exact List.mem_cons_self ..
        · exact (e₅ _ _ _ _ _ _ v).imp_right (.tail _)
  · obtain ⟨s, c'⟩ := t
    obtain ⟨e₁, -, e₄, e₅⟩ := e
    exact pure_mono fun v => ⟨⟨fun i run p p' y n m => (e₅ _ _ _ _ _ _ m).resolve_right (v.1.1 _ _ _ _ _ _), fun i => ((v.1.2 i).sublist (e₄ i)).of_map _⟩,
      by simpa only [Forks, e₁, blank_ages] using v.2⟩
theorem once_le (hG : G.Ok) (hN : N.Apart) (A : Threshold.Adversary (onBytes N) α) : forkOnce N A ≤
    (model N.form).adv (.random (Oracle.law G)) G.corrupt (fun _ g => pure (Unhit g.log ∧ Forks g.log)) ((relay N α).run A) + 1 / 2 ^ 2000 := by
  rw [once_left]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (swaps G V N hG hN _)).trans ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
  exact add_le_add (once_right A) le_rfl
theorem forkRare : ForkRare := fun G V α N M hG hN => by
  refine ⟨fun n A a m => ?_, fun n d h A hv m => (once_le hG hN A).trans (add_le_add (process_near hG (mono_relayed n d h _)
    (relay_gains relay_counts hv m) ((relay_counts G V N _).2.2 0 M A m).2.1) le_rfl)⟩
  have k := (relay_counts G V N _).2.2 n M A m
  have c0 := collide_counted (n + 4 * M) (own G M) (show (0 : ℝ) ≤ 1 / 2 ^ 512 by positivity)
  refine (once_le hG hN A).trans (add_le_add ((process_near hG (mono_counted _) ((tools.meets _ _ _ _ Threshold.Move.isOracle).1 _ _ (k.2.2 a)) k.2.1).trans_eq ?_) le_rfl)
  rw [show forkRoot (.counted (n + 4 * M)) G M = 0 from mul_zero _, zero_add]
  refine Real.sq_sqrt (add_nonneg ?_ c0)
  simp only [Gains.counted]; positivity
theorem onceWithin : OnceWithin := fun G V α N win A hG => by
  have : ∀ z, Countable (Octet.Ans G z) := fun z => by
    rcases z with z | z
    exacts [countable_turned (G := G) (.inr (.inl z)), countable_turned (G := G) (.inl z)]
  refine le_trans ?_ (add_le_add (forked_le (fun _ => 0) hG (fun ρ h => ?_) win A) le_rfl)
  swap
  · have := ((hG.2 ρ).2.2.resolve_left h.ne_empty).1
    unfold Setup.f; omega
  rw [reachOnce, reachForked, forkOnce, adv_bytes, adv_bytes, adv_bytes]
  refine Shared.Gauss.Four.last_le _ (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun g a c _ => ?_) A
  by_cases f : Once c.log ∧ Forks (asRead c).log
  · exact le_add_left ((PMF.coe_le_one _ _).trans_eq (by rw [map_pure, fixed_pure, @decide_eq_true _ (propDecidable _) f]; exact (PMF.pure_apply_self _).symm))
  refine le_add_right ?_
  simp only [_root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_mono fun v => ⟨v.1, fun i run x y t rid n l m => ?_⟩)
  exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ u => f ⟨v.2, j, rid, u⟩)).le
end MoulinMajority.Sealed.OnBytes.Fresh
