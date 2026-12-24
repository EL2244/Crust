import MoulinMajority.Sealed.Keys.Stored.More
import MoulinMajority.Sealed.Keys.Stored.Proof
import MoulinMajority.Sealed.Keys.Stored.OneKey
import MoulinMajority.Sealed.Keys.Witness.Quantum
/-! # Both events at once, no cap, and what stays -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Approvals (pubs)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.LateNames (fixed_torn torn_mono tornAt)
set_option exponentiation.threshold 600
set_option maxRecDepth 8000
variable {G : Setup} {W : Wire G}

def brokenAt (_ : Unit) (s : Seats W) : X Bool := (fun b : Bool => decide ((b = true ∨ s.Unpaired) ∧ Budget s.log ∧ Capped s.log)) <$> s.kept.torn
theorem broken_opens (A) : risk W (broken true) A ≤ (keyed G).chance ((worldBy W brokenAt).run A) := by
  refine opens_by _ (fun g a c s e st => le_of_eq (congrArg (fun p => fixed g p true) ?_)) A
  have k : kept c = s.kept := by simp only [kept, Seats.kept, e, st]
  have u : Unpaired c ↔ s.Unpaired := by simp only [Unpaired, Seats.Unpaired, e, st]
  simp only [broken, brokenAt, lifted, k, e, u, bind_pure_comp, Common.via_map, Functor.map_map, forall_true_left]
  exact congrArg (· <$> _) (funext fun _ => decide_eq_decide.2 Iff.rfl)
theorem broken_fixed (o : (z : Ora) → z.Ans) (s : Seats W) :
    fixed o (brokenAt () s) = .pure (decide (((s.kept.Torn fun ρ => o (.a ρ)) ∨ s.Unpaired) ∧ Budget s.log ∧ Capped s.log)) := by
  rw [brokenAt, fixed_map, fixed_torn, PMF.pure_map]
  exact congrArg _ (decide_eq_decide.2 (by rw [decide_eq_true_eq]))
theorem broken_chain {M A} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Outcome (W := W) (risk W (broken true) A) brokenAt (nothing G) (tornAt Win) A := by
  refine ⟨broken_opens A, guarded_by A, Core.books_by (fun o a s b => ?_) (fun o a w m J => ?_) (fun _ _ _ _ h _ => torn_renumbered h.ds.fair h.sr.stored) room hM,
    Naming.names_by G _, game_by _ _ A⟩
  · rw [broken_fixed]; exact PMF.pure_apply_of_ne _ _ fun u => b (of_decide_eq_true u.symm).2
  · rw [broken_fixed, fixed_torn]
    refine pure_le fun u => u.1.elim (torn_mono (kept_low J)) fun v => ?_
    have := unpaired_ends o () w m J
    rw [unpairedAt, decide_eq_true ⟨v, u.2⟩] at this
    simp at this
theorem joint_holds : Joint := fun G W M room => by
  have both {v : Gains} {A} mono c0 hv hM : Near (risk W (broken true) A) (checkError G + G.maxKeys / 2 ^ 146) (rootTerm v G (own G M) M) (addedTerm v G (own G M) M) :=
    near_up (near_by (nine Core.toBooks) room mono c0 hv hM (broken_chain room hM)) le_rfl (add_le_add (LateNames.storedConsistent G _ _ room.1) le_rfl)
  refine ⟨fun n A a m => ?_, fun n d k A caps m => both (mono_quantum n d k) (collide_quantum _ _ _ _ (by positivity))
    ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps) m⟩
  have u := both (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m
  rw [show rootTerm (.counted n) G (own G M) M = 0 by simp only [rootTerm, Gains.counted, mul_zero, add_zero], Near, add_zero] at u
  have e0 := added_nonneg G n (own G M) M
  have c0 : 0 ≤ checkError G := by unfold checkError; positivity
  unfold charge
  exact (Real.sqrt_le_sqrt_iff (by positivity)).1 u

/-! ## No cap -/
theorem capped_of_short {G : Setup} {W : Wire G} (w : Log (layered W)) (a : w.events.length ≤ G.maxKeys) (b : w.events.length ≤ G.maxReshares) : Capped w := by
  let f : Event (layered W) → Dig := fun e => match e with | .step _ _ _ y _ => (y.mark.map (·.2.1)).getD 0 | _ => 0
  have one (S : Set Dig) (h : ∀ rid ∈ S, ∃ t, Ran w t rid) : S.ncard ≤ w.events.length := by
    refine (Set.ncard_le_ncard (t := ((w.events.map f).toFinset : Set Dig)) (fun rid m => ?_) (Finset.finite_toSet _)).trans ?_
    · obtain ⟨t, i, run, x, y, n, notes, e, mk⟩ := h rid m
      simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map]
      exact ⟨_, e, by simp [f, mk]⟩
    · rw [Set.ncard_coe_finset]; exact (List.toFinset_card_le _).trans (by simp)
  refine ⟨(one _ fun r m => ?_).trans a, (one _ fun r m => ?_).trans b⟩
  · obtain ⟨_, h⟩ := m; exact ⟨_, h⟩
  · obtain ⟨_, _, _, h⟩ := m; exact ⟨_, h⟩
theorem log_grows {G : Setup} {W : Wire G} (x) (c : Config (layered W)) : Pay (fun _ => 0) ((model W).answer x c) 0
    fun y => y.2.log.events.length ≤ c.log.events.length + (!Threshold.Move.isOracle x).toNat := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => Nat.le_add_right ..)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret (Nat.le_add_right ..)
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => Nat.le_add_right ..), .ret (Nat.le_add_right ..)]
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret (Nat.le_add_right ..)
    exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun ⟨⟨y, s⟩, _⟩ _ => .ret (le_refl _)
theorem log_short {G : Setup} {W : Wire G} {α : Type} (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) (c : Config (layered W)) (M : ℕ)
    (h : Law.Calls (!Threshold.Move.isOracle ·) p M) : Pay (fun _ => 0) (p.serve (model W).answer c) 0 fun y => y.2.log.events.length ≤ c.log.events.length + M := by
  induction p generalizing c M with
  | ret a => exact Nat.le_add_right ..
  | draw q k ih => exact fun b hb => ih b c M (h b hb)
  | ask x k ih => exact Pay.bind (n := 0) (m := 0) (log_grows x c) fun r u => (ih r.1 r.2 _ (h.2 r.1)).mono le_rfl fun y v => by have := h.1; beta_reduce at *; omega

theorem capped_always (G : Setup) (W : Wire G) (α : Type) (o : (z : Oracle G) → Oracle.Ans G z) (A : Threshold.Adversary (layered W) α) (M : ℕ)
    (hM : Common.Sends Threshold.Move.isOracle A M) (a : #G.corrupt + M ≤ G.maxKeys) (b : #G.corrupt + M ≤ G.maxReshares) :
    ∀ y ∈ (fixed o ((model W).play G.corrupt A)).support, Capped y.2.log := fun y m => by
  have : Pay (fun _ => 0) ((model W).play G.corrupt A) 0 fun y => y.2.log.events.length ≤ #G.corrupt + M :=
    Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => (log_short _ _ M (hM _)).mono le_rfl fun y v => by simpa using v
  have l := this.support o y m
  exact capped_of_short _ (l.trans a) (l.trans b)
theorem uncapped : Uncapped := fun G W M A hM a b => by
  have := countable_oracle (G := G)
  rw [risk, risk, Model.adv, Model.adv, MoulinMajority.Threshold.pr_lazy, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_le (Oracle.law G) _ ((fun b => decide b) <$> (model W).game G.corrupt (broken true) A) (pure false) 1 0 fun g => ?_).trans ?_)
  swap; · rw [show lazy (Oracle.law G) (pure false : Prog (Oracle G) (Oracle.Ans G) Bool) (fun _ => none) = PMF.pure false from rfl]; simp
  rw [one_mul, add_zero, Model.game, Model.game, _root_.map_bind, _root_.map_bind, fixed_bind, fixed_bind, PMF.bind_apply, PMF.bind_apply]
  refine le_add_right (ENNReal.tsum_le_tsum fun y => ?_)
  by_cases m : y ∈ (fixed g ((model W).play G.corrupt A)).support
  · simp only [broken, capped_always G W _ g A M hM a b y m, implies_true, le_refl]
  · rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]

/-! ## Figures -/
theorem empty_steps (G : Setup) (n M : ℕ) (h : 2 ^ 120 ≤ M) : 1 ≤ addedTerm (.counted n) G (own G M) M := by
  have hM : (2 : ℝ) ^ 120 ≤ M := by exact_mod_cast h
  have one : (1 : ℝ) ≤ 2 ^ 17 * M ^ 2 / 2 ^ 256 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [mul_le_mul hM hM (by positivity) (by positivity)]
  have c1 : (1 : ℝ) ≤ own G M := by
    have : 1 ≤ own G M := Nat.succ_le_of_lt (by unfold own; positivity)
    exact_mod_cast this
  have col : 0 ≤ (Gains.counted n).collide 1 (own G M) (1 / 2 ^ 512) := by
    simp only [Gains.counted]; have : (0 : ℝ) ≤ n := by positivity
    have a : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) * n + own G M - 1 := by push_cast; linarith
    positivity
  unfold addedTerm
  have e1 : 0 ≤ 8 * (Gains.counted n).hideE 1 (own G M) (secrets G M / 2 ^ 512) := by simp only [Gains.counted]; positivity
  have e2 : 0 ≤ (Gains.counted n).hideE 1 (own G M) (1 / 2 ^ 256) := by simp only [Gains.counted]; positivity
  have e3 : 0 ≤ (Gains.counted n).freshE 1 (own G M) M (1 / 2 ^ 384) := by simp only [Gains.counted]; positivity
  have e4 : 0 ≤ (Gains.counted n).hideE 1 (own G M) (1 / 2 ^ 384) := by simp only [Gains.counted]; positivity
  have e5 : (0 : ℝ) ≤ 8 * (secrets G M : ℝ) ^ 2 / 2 ^ 513 := by positivity
  have e6 : (0 : ℝ) ≤ (M : ℝ) * G.n / 2 ^ 256 := by positivity
  have e7 : (0 : ℝ) ≤ 2 ^ 8 * (M : ℝ) ^ 2 * G.n / 2 ^ 512 := by positivity
  linarith

theorem moreFigures : MoreFigures := by
  unfold MoreFigures
  intro c v free
  refine ⟨⟨{ wider with maxKeys := 2 ^ 54 + 256, maxReshares := 2 ^ 54 + 256 }, ⟨rfl, ⟨wider_ok, by decide, by decide, by decide⟩, by decide, by decide⟩, ?_, ?_⟩,
    ⟨{ wider with maxRuns := 2 ^ 81, maxBatches := 2 ^ 73, maxAttempts := 2 ^ 78, maxKeys := 2 ^ 73 + 256, maxReshares := 2 ^ 73 + 256 },
      ⟨rfl, ⟨wider_ok, by decide, by decide, by decide⟩, by decide, by decide⟩, ?_⟩,
    ⟨{ wider with maxRuns := 2 ^ 81, maxBatches := 2 ^ 73, maxAttempts := 2 ^ 78, maxKeys := 2 ^ 23 }, rfl, rfl, ⟨wider_ok, by decide, by decide, by decide⟩, ?_⟩, empty_steps⟩
  case refine_2 =>
    have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
    generalize hG : ({ wider with maxKeys := 2 ^ 54 + 256, maxReshares := 2 ^ 54 + 256 } : Setup) = G
    have x : rootTerm v G (own G (2 ^ 54)) (2 ^ 54) ≤ (17 / 16 / 2 ^ 47 : ℝ) := by
      subst hG
      unfold rootTerm own secrets
      dsimp only [v, Gains.quantum, wider]
      refine le_trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (k := 130) ?_) zero_le_two) (by norm_num))
        (mul_le_mul_of_nonneg_left (root (k := 48) ?_) zero_le_two)) (root (k := 99) ?_ |>.trans_eq' rfl)) (mul_le_mul_of_nonneg_left (root (k := 112) ?_) zero_le_two)) ?_ <;> norm_num
    have x0 : 0 ≤ rootTerm v G (own G (2 ^ 54)) (2 ^ 54) := by unfold rootTerm; dsimp only [v, Gains.quantum]; positivity
    have e : addedTerm v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 120 : ℝ) := by
      subst hG
      have : √(2 * (1 * (2 : ℝ) ^ 32 + 1 * 2 ^ 64) * (1 * 2 ^ 128 + 1 * 2 ^ 64)) ≤ 2 ^ 97 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
      have e : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide 1 (own wider (2 ^ 54)) (1 / 2 ^ 512) ≤
          (2 * 2 ^ 97 + own wider (2 ^ 54)) ^ 2 * ((1 * 2 ^ 128 + 1 * 2 ^ 64 + own wider (2 ^ 54)) * (1 / 2 ^ 512)) := by
        simp only [Gains.quantum, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
        gcongr
      unfold addedTerm
      refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl e) le_rfl) le_rfl) le_rfl) ?_
      unfold own secrets
      dsimp only [v, Gains.quantum, wider]
      norm_num
    have game : checkError G + G.maxKeys / 2 ^ 146 ≤ (33 / 32 / 2 ^ 92 : ℝ) := by subst hG; unfold checkError; dsimp only [wider]; norm_num
    have r : √(charge v G (2 ^ 54)) ≤ 17 / 16 / 2 ^ 46 := Real.sqrt_le_iff.2 ⟨by positivity, (add_le_add game e).trans (by norm_num)⟩
    exact (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) x0) (add_le_add r x) 2).trans (by norm_num)
  all_goals
    unfold charge checkError addedTerm own secrets
    dsimp only [c, Gains.counted, wider]
    norm_num

/-! ## Records -/
theorem desk_appends (i) (q : Desk G) (x) : Pay (fun _ => 0) (q.step i W x) 0 fun y => ∃ l, y.2.records = q.records ++ l ∧ l.map (·.1) = y.1.stored.toList := by
  have still {y : Said G} {d : Desk G} (a : y.stored = none) (b : d.records = q.records) : ∃ l, (y, d).2.records = q.records ++ l ∧ l.map (·.1) = (y, d).1.stored.toList :=
    ⟨[], b.trans (List.append_nil _).symm, by rw [a]; rfl⟩
  rcases x with x | ⟨p, t, z⟩ | ⟨p, p'⟩ | ⟨p, z⟩
  · cases x <;> exact .ret (still rfl rfl)
  · rw [Desk.step]; split
    swap; · exact .ret (still rfl rfl)
    exact pay_ite (fun _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret (still rfl rfl))
      fun _ => .ret (still rfl rfl)
  · exact .ret (still rfl (by split_ifs <;> rfl))
  · rw [Desk.step]; split
    swap; · exact .ret (still rfl rfl)
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun y _ => ?_
    rcases y with _ | ⟨y, b', r⟩
    · exact .ret (still rfl rfl)
    exact .ret ⟨_, rfl, by cases r <;> rfl⟩
def wroteBy (i : Party G) : Event (layered W) → Option KeyInfo | .step j _ _ z _ => if j = i then z.stored else none | _ => none
theorem move_appends (x) (c : Config (layered W)) : Pay (fun _ => 0) ((model W).answer x c) 0 fun y => ∀ i, ∃ l l', (y.2.state i).2.records = (c.state i).2.records ++ l ∧
    y.2.log.events = l' ++ c.log.events ∧ l.map (·.1) = l'.reverse.filterMap (wroteBy i) := by
  have same (i) : ∃ l l', (c.state i).2.records = (c.state i).2.records ++ l ∧ c.log.events = l' ++ c.log.events ∧ l.map (·.1) = l'.reverse.filterMap (wroteBy i) :=
    ⟨[], [], (List.append_nil _).symm, rfl, rfl⟩
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => same)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret same
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => same), .ret same]
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret same
    have k (v) : Pay (fun _ => 0) ((layered W).step i run x v (c.state i)) 0 fun y => ∃ l, y.2.2.records = (c.state i).2.records ++ l ∧ l.map (·.1) = y.1.1.stored.toList :=
      Pay.map _ ((desk_appends (W := W) i (c.state i).2 x).via fun _ => Pay.free _)
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ ⟨l, a, b⟩ => .ret fun j => ?_
    by_cases e : j = i
    · subst e
      refine ⟨l, [.step j run x y.1 y.2], by simpa only [update_self] using a, rfl, b.trans ?_⟩
      simp only [List.reverse_singleton, List.filterMap_cons, wroteBy, if_true, List.filterMap_nil]
      cases y.1.stored <;> rfl
    · refine ⟨[], [.step i run x y.1 y.2], ?_, rfl, by simp [wroteBy, Ne.symm e]⟩
      rw [List.append_nil]; exact congrArg (·.2.records) (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state)
theorem grows_holds : Grows := fun G W o => ⟨fun x g y m i => let ⟨l, _, e, _⟩ := (move_appends x g).support o y m i; ⟨l, e.symm⟩, fun α A y m i => by
  let I (c : Config (layered W)) := ∀ i, (c.state i).2.records.map (·.1) = c.log.events.reverse.filterMap (wroteBy i)
  have all (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) (c) (h : I c) : Pay (fun _ => 0) (p.serve (model W).answer c) 0 fun y => I y.2 := by
    induction p generalizing c with
    | ret a => exact h
    | draw q k ih => exact fun b _ => ih b c h
    | ask x k ih =>
      refine Pay.bind (n := 0) (m := 0) (move_appends x c) fun r u => ih r.1 r.2 fun i => ?_
      obtain ⟨l, q, a, b, e⟩ := u i
      rw [a, b, List.map_append, List.reverse_append, List.filterMap_append, h i, e]
  have e' : (model W).play G.corrupt A = start' W >>= fun z => (A z.1).serve (model W).answer z.2 := by
    simp only [Model.play, start', bind_map_left]
  have start : Pay (fun _ => 0) (start' W) 0 fun y => I y.2 :=
    .map _ (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret fun _ => (List.filterMap_eq_nil_iff.2 fun e v => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 v); rfl).symm)
  refine ((Pay.bind (n := 0) (m := 0) start fun z h => all (A z.1) z.2 h).support o y (e' ▸ m) i).trans (List.filterMap_congr fun e _ => ?_)
  cases e <;> rfl⟩

/-! ## Pair keys -/
theorem paired : Paired := fun G W α o A ok y m n i j ne ci cj r mr r' mr' e => by
  obtain ⟨h, a, b⟩ := not_not.1 fun w => n ⟨i, ci, r, mr, .inr ⟨j, ne, cj, r', mr', e, w⟩⟩
  exact ⟨h, a, b, oneKey G W α o A ok y m i j h ne.symm ⟨r, mr, a⟩ ⟨r', mr', b⟩⟩
theorem keyStays : KeyStays := fun G W o => by
  refine ⟨fun c x z y m => ?_, fun g g' i j h z z' ne made u mu later => ?_⟩
  · cases x with
    | encaps j x =>
      rw [Kem.serve, fixed_map] at m
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact ⟨List.subset_cons_self .., fun _ _ => id⟩
    | secret j x =>
      rw [Kem.serve] at m; split_ifs at m
      swap; · cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨List.Subset.refl _, fun _ _ => id⟩
      rw [fixed_map] at m
      obtain ⟨s, ms, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      refine ⟨List.Subset.refl _, fun p k e => ?_⟩
      by_cases q : p = (j, x)
      · subst q; rw [e] at ms; cases (PMF.mem_support_pure_iff ..).1 ms; simp
      · rw [List.lookup_cons, beq_false_of_ne q]; exact e
  obtain ⟨s, s', -, -, rfl⟩ := mem_formed made mu
  have n : ((j, h.from i j) == (i, h.from j i)) = false := beq_false_of_ne fun w => ne (congrArg Prod.fst w).symm
  have n' : ((i, h.from j i) == (j, h.from i j)) = false := beq_false_of_ne fun w => ne (congrArg Prod.fst w)
  have e := later.2 (j, h.from i j) s (by simp only [List.lookup_cons, n]; simp)
  have e' := later.2 (i, h.from j i) s' (by simp)
  refine ⟨fun u' m => ?_, fun made' u' m => ?_⟩
  · obtain ⟨t, t', a, b, rfl⟩ := mem_formed (later.1 made) m
    obtain rfl := a _ e
    obtain rfl := b _ (by rw [Option.mem_def, List.lookup_cons, n']; exact e')
    rfl
  · obtain ⟨t, t', a, b, rfl⟩ := mem_formed made' m
    obtain rfl := a _ e'
    obtain rfl := b _ (by rw [Option.mem_def, List.lookup_cons, n]; exact e)
    exact funext fun k => Fin.xor_comm ..
theorem before_refl {G : Setup} (z : Vault G) : z.Before z := ⟨List.Subset.refl _, fun _ _ => id⟩
theorem before_trans {G : Setup} {a b c : Vault G} (h : a.Before b) (h' : b.Before c) : a.Before c := ⟨List.Subset.trans h.1 h'.1, fun x k e => h'.2 x k (h.2 x k e)⟩
theorem real_before {G : Setup} {W : Wire G} {α : Type} (o) (bad) (i : Party G) (p : Real G α) (z : Vault G) :
    ∀ y ∈ (fixed o (p.serve ((layered W).link bad i) z)).support, z.Before y.2 := by
  induction p generalizing z with
  | ret a => intro y m; cases (PMF.mem_support_pure_iff ..).1 m; exact before_refl _
  | draw q k ih =>
    intro y m
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih b z y m
  | ask x k ih =>
    intro y m
    replace m : y ∈ (fixed o ((layered W).link bad i x z >>= fun r => (k r.1).serve ((layered W).link bad i) r.2)).support := m
    rw [fixed_bind] at m
    obtain ⟨r, mr, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    refine before_trans ?_ (ih r.1 r.2 y m)
    cases x with
    | inl x =>
      rw [Scheme.link, fixed_map] at mr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 mr
      exact before_refl _
    | inr x => exact (keyStays G W o).1 _ x z r mr
theorem move_before {G : Setup} {W : Wire G} (o) (x) (g : Config (layered W)) : ∀ y ∈ (fixed o ((model W).answer x g)).support, g.shared.Before y.2.shared := fun y m => by
  cases x with
  | oracle z =>
    rw [Model.answer, fixed_map] at m
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact before_refl _
  | corrupt i => rw [Model.answer, if_neg fun u => u.1] at m; cases (PMF.mem_support_pure_iff ..).1 m; exact before_refl _
  | ideal c x =>
    rw [Model.answer] at m; split_ifs at m
    · rw [fixed_map] at m
      obtain ⟨r, mr, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact (keyStays G W o).1 _ x _ r mr
    · cases (PMF.mem_support_pure_iff ..).1 m; exact before_refl _
  | step i run x =>
    rw [Model.answer] at m; split_ifs at m
    swap; · cases (PMF.mem_support_pure_iff ..).1 m; exact before_refl _
    rw [fixed_bind] at m
    obtain ⟨v, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [fixed_bind] at m
    obtain ⟨⟨⟨a, s⟩, z⟩, mr, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 m
    exact real_before o _ i _ _ _ mr

theorem path_before {G : Setup} {W : Wire G} {α : Type} (o) (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) (g : Config (layered W)) :
    ∀ y ∈ (fixed o (p.serve (model W).answer g)).support, g.shared.Before y.2.shared := by
  induction p generalizing g with
  | ret a => intro y m; cases (PMF.mem_support_pure_iff ..).1 m; exact before_refl _
  | draw q k ih =>
    intro y m
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih b g y m
  | ask x k ih =>
    intro y m
    replace m : y ∈ (fixed o ((model W).answer x g >>= fun r => (k r.1).serve (model W).answer r.2)).support := m
    rw [fixed_bind] at m
    obtain ⟨r, mr, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact before_trans (move_before o x g r mr) (ih r.1 r.2 y m)

theorem later : Later := fun G W α o => ⟨fun _ _ _ => before_trans, real_before o, path_before o, fun A ok y m i j h held => by
  have all (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) (c) (h : AllMade c) : Pay (fun _ => 0) (p.serve (model W).answer c) 0 fun y => AllMade y.2 := by
    induction p generalizing c with
    | ret a => exact h
    | draw q k ih => exact fun b _ => ih b c h
    | ask x k ih => exact Pay.bind (n := 0) (m := 0) (known_step ok x h) fun r u => ih r.1 r.2 u
  have e₀ : (model W).play G.corrupt A = start' W >>= fun z => (A z.1).serve (model W).answer z.2 := by
    simp only [Model.play, start', bind_map_left]
  have start : Pay (fun _ => 0) (start' W) 0 fun y => AllMade y.2 :=
    .map _ (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret fun _ => ⟨fun _ _ v => (by cases v), fun _ v => by cases v⟩)
  have K := (Pay.bind (n := 0) (m := 0) start fun z h => all (A z.1) z.2 h).support o y (e₀ ▸ m)
  rcases held with ⟨r, mr, e⟩ | ⟨p, a, ma, e⟩
  exacts [(K i).2 r mr j h e, ((K i).1 p a ma).2.1 j h e]⟩
end MoulinMajority.Sealed.Keys
