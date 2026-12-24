import Fips204.Proof.RoundTrips
import Refine.MoulinMajorityFull.Stock.Controls.Proof.Follows
import Refine.MoulinMajorityFull.Stock.Controls.Proof.Fresh
import Refine.MoulinMajorityFull.Stock.Controls.Proof.Panic
/-! # The program that stores the zero key loses by a forgery -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Controls
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority TopWitness MeasureTheory
open scoped ENNReal
variable {R m N : ℕ}

theorem zero_decoded {c : Bytes} (hc : c.length = 48) : (zeroSignature c).length = 3309 ∧ Fips204.sigDecode Fips204.ml65 (zeroSignature c) =
    (c, .replicate _ (.replicate _ 0), some (.replicate _ (.replicate _ false))) :=
  (Fips204.roundTrips_hold Fips204.ml65 (.inr (.inl rfl))).2.2 _ _ _ hc (fun i j => by simp)
    (by simp [Fips204.weight, Vector.count_replicate])
theorem decoded_zero {c : Bytes} (hc : c.length = 48) : decoded (zeroSignature c) = ⟨c, 0, fun _ => false⟩ := by
  rw [decoded_eq (zero_decoded hc).2]
  unfold Fips204.toSig
  congr 1 <;> funext i <;> simp [Fips204.toVec, modq]
/-- Under the zero key, Verify accepts the zero vector with its commitment hash, if this hash serves SampleInBall. -/
theorem zero_accepts (g : Tables) (full : ¬ Short (g.H (ctOf g.H))) (r : Saved) (h1 : r.rho = 0) (h2 : r.t = 0) :
    Accepts g (r.pk g).encode [] (zeroSignature (ctOf g.H)) [] := by
  have hc : (ctOf g.H).length = 48 := take_length 48 (by norm_num) _
  have ct : (zeroSignature (ctOf g.H)).take 48 = ctOf g.H := by
    have := congrArg Prod.fst (zero_decoded hc).2
    rwa [Fips204.sigDecode_form] at this
  have t1 : (r.pk g).t1 = 0 := funext fun i => by simp [Saved.pk, h2, high_form, modpm]
  have key : (r.pk g).encode = PK.encode ⟨0, 0, 0⟩ := by rw [PK.encode_form, t1, show (r.pk g).rho = 0 from h1, PK.encode_form]
  refine (accepts_iff g r [] _ [] ?_).2 ⟨by simp, (zero_decoded hc).1, by rw [(zero_decoded hc).2]; rfl, ((verifies_iff g _ _ _).1 ?_).1⟩
  · rw [ct]; exact full
  · rw [Fips204.fixed_accepts, Fips204.pure_eq_true, decoded_zero hc, show (xof g).out = g.H from funext (out_eq g), key, t1]
    refine ⟨⟨(Finset.sup_lt_iff (by decide)).2 fun i _ => by simp [centred], ?_⟩, by simp [Common.weight]⟩
    simp only [Mat.app, scale, ringMul, Pi.sub_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Fin.val_zero,
      Nat.cast_zero, zero_mul, sub_zero]
    rfl

/-! ## No play breaks the program -/
theorem zeroFile_short {g : Tables} {c b : Bytes} (h : zeroFile g c = some b) : b.length < 2 ^ 64 := by
  unfold zeroFile at h
  split_ifs at h with l
  exact Option.some.inj h ▸ l
/-- The world is not broken, and each file is short. -/
def Whole {G : Setup} {g : Tables} (w : World (zeroKey G) g) : Prop := w.broke = false ∧ ∀ h, Fit (w.disk h)
theorem move_whole {G : Setup} (k : Kit G) (g : Tables) (u : Fin 3 → Sixty) (x : Move G) (w : World (zeroKey G) g) (hw : Whole w) :
    Whole (World.move k N (zeroKey G) g u x w).2 := by
  rcases x with z | f | ⟨ρ, data⟩ | ⟨h, c, hedge, n, f⟩ | ⟨h, x, f, c⟩
  · exact hw
  · exact hw
  · simp only [World.move]; split_ifs <;> exact hw
  · simp only [World.move]
    split_ifs
    · have : returned ((zeroKey G).start g (List.ofFn (w.seeds h)) hedge c n ⟨u, f, w.disk h, n⟩) =
          some (some (c, w.disk h) : Option ((zeroKey G).σ g)) := returned_ok _
      simp only [World.spawn, this]; exact hw
    · exact hw
  · simp only [World.move]
    split
    · next s _ =>
      split_ifs
      · let new : Dig → Option Bytes := fun a => (w.disk h a).or (zeroFile g s.1)
        have e : returned ((zeroKey G).call g x ⟨u, f, w.disk h, c⟩ s) =
            some ((.word true, (s.1, new)) : Shown × (zeroKey G).σ g) := returned_ok _
        have fit : Fit new := fun a b hb => by
          cases o : w.disk h a with
          | none => exact zeroFile_short (by simpa only [new, o, Option.none_or] using hb)
          | some y => exact hw.2 h a b (o.trans (by simpa only [new, o, Option.some_or] using hb))
        have keeps : Keeps' (w.disk h) new := fun a ha => by
          obtain ⟨y, o⟩ := Option.ne_none_iff_exists'.1 ha
          simp only [new, o, Option.some_or]
        have hk : Keeps' (w.disk h) ((zeroKey G).disk g (s.1, new)) ∧ Fit ((zeroKey G).disk g (s.1, new)) := ⟨keeps, fit⟩
        simp only [World.take, e, if_neg (not_not.2 hk)]
        refine ⟨hw.1, fun i => ?_⟩
        show Fit (update w.disk h new i)
        by_cases hi : i = h
        · subst hi; rw [update_self]; exact fit
        · rw [update_of_ne hi]; exact hw.2 i
      · exact hw
    · exact hw
theorem run_whole {G : Setup} {α : Type} (k : Kit G) (g : Tables) (p : Common.Prog (Move G) Move.Reply α) : ∀ w : World (zeroKey G) g, Whole w →
    ∀ e ∈ (distOn (fun x w => (PMF.uniformOfFintype (Fin 3 → Sixty)).map fun u => World.move k N (zeroKey G) g u x w) p w).support,
      Whole e.2 := by
  induction p with
  | ret a => intro w hw e he; simp only [distOn, PMF.support_pure, Set.mem_singleton_iff] at he; subst he; exact hw
  | draw q f ih =>
    intro w hw e he
    simp only [distOn, PMF.support_bind, Set.mem_iUnion] at he
    obtain ⟨b, -, he⟩ := he
    exact ih b w hw e he
  | ask x f ih =>
    intro w hw e he
    simp only [distOn, PMF.support_bind, Set.mem_iUnion, PMF.support_map] at he
    obtain ⟨y, ⟨u, -, rfl⟩, he⟩ := he
    exact ih _ _ (move_whole k g u x w hw) e he
theorem never_broken {G : Setup} (k : Kit G) (g : Tables) (A : Attacker G (Forgery G)) :
    (play k N (zeroKey G) g A).toOuterMeasure {e | e.2.broke} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro e he hb
  simp only [play, PMF.support_bind, Set.mem_iUnion] at he
  obtain ⟨s, -, he⟩ := he
  exact Bool.false_ne_true ((run_whole k g _ _ ⟨rfl, fun _ _ _ h => by cases h⟩ e he).1.symm.trans hb)
theorem zero_chance {G : Setup} (k : Kit G) (r : Rest) (A : Attacker G (Forgery G)) :
    chance k N (zeroKey G) r (fun _ _ _ => False) A = 0 := by
  simp only [chance, or_false, never_broken, upper_zero]
theorem plain_false : PlainFor (fun _ _ _ _ => False) N zeroKey := fun G k M _ _ _ _ _ r Y Z =>
  have low (q d h) : 0 ≤ plainBound q d h M G.maxKeys Y Z := add_nonneg (sq_nonneg _) (by positivity)
  ⟨fun _ _ _ _ _ _ _ _ _ _ => (zero_chance k r _).trans_le (low ..), fun _ _ _ _ _ _ => (zero_chance k r _).trans_le (low ..)⟩

/-! ## The forgers -/
theorem zero_pure (g : Tables) (x : Move (trio R)) (w : World (zeroKey (trio R)) g) :
    (PMF.uniformOfFintype (Fin 3 → Sixty)).map (fun u => World.move (kit R m) N (zeroKey _) g u x w) =
      PMF.pure (World.move (kit R m) N (zeroKey _) g 0 x w) := by
  have : (fun u => World.move (kit R m) N (zeroKey _) g u x w) = const _ (World.move (kit R m) N (zeroKey _) g 0 x w) :=
    funext fun u => by cases x <;> rfl
  rw [this, PMF.map_const]
/-- What the forger names at the tables g, on the committee c. -/
def named (g : Tables) (c : Bytes) : Forgery (trio R) :=
  ⟨j1, g.call (.hash (encode [label "cohort", c])), [], [], zeroSignature (ctOf g.H)⟩
theorem call_empty {G : Setup} (g : Tables) (x box) (e : box.disk = fun _ => none) (s : (zeroKey G).σ g) :
    returned ((zeroKey G).call g x box s) = some ((.word true, (s.1, fun _ => zeroFile g s.1)) : Shown × (zeroKey G).σ g) :=
  (returned_ok _).trans (congrArg (fun y => some (Shown.word true, s.1, y)) (funext fun a => by rw [e, Option.none_or]))
/-- From distinct seeds the forger's run is sure. No call fails, the disk holds the share, and the log holds the one call. -/
theorem run_forger (hN : 1 ≤ N) {x : Public} (hx : x = .withdrawVouches ∨ x = .approve [] [] []) (g : Tables) (s : Party (trio R) → Dig)
    (hs : s j1 ≠ s j2) : let c := committeeOf (TopWitness.keysOf s)
    ∃ w, from' (kit R m) N (zeroKey _) g (forger R x) s = PMF.pure (named g c, w) ∧ w.broke = false ∧
      (∀ a, w.disk j1 a = some ((rec0 c).bytes g)) ∧ ∃ e, w.log = [e] ∧ e.host = j1 ∧ e.call = x ∧ e.shown = .word true := by
  intro c
  set w0 : World (zeroKey (trio R)) g := { pk := TopWitness.keysOf s, seeds := s }
  set w1 : World (zeroKey (trio R)) g := { w0 with committees := (0, c) :: w0.committees }
  set w2 : World (zeroKey (trio R)) g := { w1 with
    proc := update w1.proc j1 (some (c, w1.disk j1)), calls := update w1.calls j1 0, made := w1.made + 1, started := update w1.started j1 (w1.made, c) }
  have h1 : World.move (kit R m) N (zeroKey _) g 0 (.committee 0 c) w0 = (true, w1) := by
    simp only [World.move]; exact if_pos (fits _ g s hs)
  have h2 : World.move (kit R m) N (zeroKey _) g 0 (.spawn j1 c (List.replicate 64 0) 0 calm) w1 = (true, w2) := by
    have hr : returned ((zeroKey (trio R)).start g (List.ofFn (w1.seeds j1)) (List.replicate 64 0) c 0 ⟨0, calm, w1.disk j1, 0⟩) =
        some (some (c, w1.disk j1) : Option ((zeroKey (trio R)).σ g)) := returned_ok _
    simp only [World.move]
    rw [if_pos ⟨rfl, ⟨_, List.mem_cons_self .., rfl⟩, List.length_replicate .., by norm_num⟩]
    simp only [World.spawn, hr]; rfl
  have hp : w2.proc j1 = some (c, w1.disk j1) := update_self (α := Party (trio R)) j1 _ w1.proc
  have hc : w2.calls j1 = 0 := update_self (α := Party (trio R)) j1 _ w1.calls
  have pass : w2.Passes (kit R m) N j1 x ∧ x.lastCount 0 < 2 ^ 64 ∧ (calm.fails = true → ∀ d, x ≠ .start d ∧ x ≠ .join d) := by
    rcases hx with rfl | rfl <;>
    exact ⟨⟨rfl, by simp [Public.strings], by simp [Public.nums], by rw [hc]; exact hN, by rw [hc]; norm_num, trivial,
      (fun d h => by cases h), fun d h => by rcases h with h | h <;> cases h⟩, (show 0 < 2 ^ 64 by norm_num), fun h => absurd h (by simp [calm])⟩
  have file : zeroFile g c = some ((rec0 c).bytes g) := if_pos (rec0_bytes_short g c ((committee_length s).trans_le (by norm_num)))
  have hr : returned ((zeroKey (trio R)).call g x ⟨0, calm, w2.disk j1, 0⟩ (c, w1.disk j1)) =
      some ((.word true, (c, fun _ => zeroFile g c)) : Shown × (zeroKey (trio R)).σ g) := call_empty g x _ rfl _
  have hk : Keeps' (w2.disk j1) ((zeroKey (trio R)).disk g (c, fun _ => zeroFile g c)) ∧
      Fit ((zeroKey (trio R)).disk g (c, fun _ => zeroFile g c)) := ⟨fun a h => absurd rfl h, fun _ _ => zeroFile_short⟩
  refine ⟨(World.move (kit R m) N (zeroKey _) g 0 (.ask j1 x calm 0) w2).2, ?_, ?_⟩
  · show distOn _ (forger R x (TopWitness.keysOf s)) w0 = _
    simp only [forger, starting, distOn, zero_pure, PMF.pure_bind]
    rw [h1]; dsimp only; rw [h2]; rfl
  · simp only [World.move, hp, if_pos pass, World.take, hr, if_neg (not_not.2 hk)]
    exact ⟨rfl, fun a => (congrFun (update_self (α := Party (trio R)) j1 _ w2.disk) a).trans file, _, rfl, rfl, rfl, rfl⟩
theorem named_valid (g : Tables) (full : ¬ Short (g.H (ctOf g.H))) {c : Bytes} (hc : CommitteeFits c) (w : World (zeroKey (trio R)) g)
    (hd : ∀ a, w.disk j1 a = some ((rec0 c).bytes g)) : Valid (kit R m) g (named g c) w (rec0 c).clear :=
  ⟨⟨rfl, by rw [clear_committee]; rfl, (rec0 c).bytes g, hd _, by rw [clear_called]; exact rec0_read g c hc⟩,
    zero_accepts g full _ (by simp only [Saved.clear, rec0]) (by simp only [Saved.clear, rec0])⟩
/-- At a table whose commitment hash serves SampleInBall, the forger with no approval wins once the seeds differ. -/
theorem plain_at (hN : 1 ≤ N) (g : Tables) (full : ¬ Short (g.H (ctOf g.H))) : 1 ≤ .ofReal (1 / 2 ^ 256) +
    (play (kit R m) N (zeroKey _) g (forger R .withdrawVouches)).toOuterMeasure
      {e | ¬ e.2.broke ∧ ForgesUnapproved (kit R m) g e.1 e.2 ∧ ForgesUnbacked (kit R m) g e.1 e.2} := by
  refine play_near _ N _ _ _ _ fun s hs => ?_
  obtain ⟨w, run, hb, hd, e, hl, -, ec, -⟩ := run_forger (m := m) hN (.inl rfl) g s hs
  have one : ∀ e' ∈ w.log, e'.call = .withdrawVouches := fun e' he => by rw [hl, List.mem_singleton] at he; exact he ▸ ec
  have v := named_valid (m := m) g full (committee_form g s hs) w hd
  rw [run, PMF.toOuterMeasure_pure_apply, if_pos]
  refine ⟨by simp [hb], ⟨⟨_, v⟩, ?_⟩, _, v, fun ρ _ => ?_⟩
  · rintro i ⟨e, he, -, -, f, ec⟩
    cases (one e he).symm.trans ec
  · refine lt_of_le_of_lt (Finset.card_le_card (t := (trio R).corrupt) fun j hj => ((Finset.mem_filter.1 hj).2).resolve_right ?_)
      (show 1 < 3 by norm_num)
    rintro ⟨_, _, -, -, -, -, newer, e, older, b, o', d, a, he, -, ec, -⟩
    cases (one e (by rw [he]; simp)).symm.trans ec
/-- The same for the forger whose call is an approval. -/
theorem approved_at (hN : 1 ≤ N) (g : Tables) (full : ¬ Short (g.H (ctOf g.H))) : 1 ≤ .ofReal (1 / 2 ^ 256) +
    (play (kit R m) N (zeroKey _) g (forger R (.approve [] [] []))).toOuterMeasure {e | ¬ e.2.broke ∧ ForgesApproved (kit R m) g e.1 e.2} := by
  refine play_near _ N _ _ _ _ fun s hs => ?_
  obtain ⟨w, run, hb, hd, e, hl, eh, ec, es⟩ := run_forger (m := m) hN (.inr rfl) g s hs
  rw [run, PMF.toOuterMeasure_pure_apply, if_pos]
  refine ⟨by simp [hb], ⟨_, named_valid g full (committee_form g s hs) w hd, fun ρ _ _ => ?_⟩, j1, (show j1 ∉ big.corrupt by decide),
    e, by simp [hl], eh, es, _, ec⟩
  refine lt_of_le_of_lt (add_le_add (Finset.card_le_card (t := {j1}) fun j hj => ?_) (Finset.card_le_card Finset.inter_subset_right))
    (show 1 + 1 < 3 by norm_num)
  obtain ⟨e', he, eh', -⟩ := (Finset.mem_filter.1 hj).2
  rw [hl, List.mem_singleton] at he
  exact Finset.mem_singleton.2 (eh'.symm.trans (he ▸ eh))
set_option exponentiation.threshold 400 in
/-- What is near 1 at each table whose commitment hash serves SampleInBall is near 1 in the mean. -/
theorem near_of {f : Drawn → ℝ≥0∞} (h1 : ∀ d, f d ≤ 1)
    (h : ∀ d, ¬ Short (d (.inl (.h (ctOf fun y => d (.inl (.h y)))))) → 1 ≤ .ofReal (1 / 2 ^ 256) + f d) : 1 - 1 / 2 ^ 255 ≤ upper f := by
  refine le_trans (by norm_num) (near_one (F := fun d => fixed d chain true) (ε := 1 / 2 ^ 256) (δ := 1 / 2 ^ 310) (by positivity)
    (by positivity) h1 (fixedP_true_measurable _) (fun d => ?_) chain_mean)
  by_cases short : Short (d (.inl (.h (ctOf fun y => d (.inl (.h y))))))
  · have : fixed d chain true = 1 := by
      rw [fixed_chain]; exact (congrArg (PMF.pure · true) (decide_eq_true short)).trans (PMF.pure_apply_self _)
    rw [this, add_assoc]; exact le_self_add
  · exact le_trans (h d short) (add_le_add_left le_add_self _)
theorem forger_wins (hN : 1 ≤ N) (r : Rest) : 1 - 1 / 2 ^ 255 ≤ upper fun d =>
    (play (kit R m) N (zeroKey _) (Tables.of (kit R m) r d) (forger R .withdrawVouches)).toOuterMeasure
      {e | ¬ e.2.broke ∧ ForgesUnapproved (kit R m) _ e.1 e.2 ∧ ForgesUnbacked (kit R m) _ e.1 e.2} :=
  near_of (fun _ => TopWitness.outer_le_one _ _) fun d full => plain_at hN (Tables.of (kit R m) r d) full
theorem forger_only {x : Public} (hx : okM (G := trio R) (.ask j1 x calm 0)) (pk) : Only okM (fun _ => True) (forger R x pk) :=
  ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨hx, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩
theorem forger_meets {x : Public} (hx : okM (G := trio (2 ^ 23)) (.ask j1 x calm 0)) : Meets fullKit N (forger _ x) 4 3 :=
  meets_of le_rfl le_rfl (by norm_num) le_rfl (fun _ => by simp [forger, starting, Law.Calls, Move.isOra])
    (fun _ => by simp [forger, starting, Law.Calls, Move.isOra]) (solved_two _ N (forger_only hx))

/-! ## Uniform streams -/
theorem calls_send {G : Setup} {α : Type} {c : Move G → Bool} {c' : Ask G → Bool} (e : ∀ y, c' (.send y trivial) = c y)
    (p : Common.Prog (Move G) Move.Reply α) (n : ℕ) (h : Law.Calls c p n) :
    Law.Calls c' (p.via (R' := ExpandA.Ask.Reply Move.Reply) fun y => .ask (.send y trivial) .ret) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b n (h b hb)
  | ask x f ih => exact ⟨(e x).symm ▸ h.1, fun r => (e x).symm ▸ ih r _ (h.2 r)⟩
theorem streams_met : Solved fullKit N (reading (narrowed (asReader plainForger))) 0 0 := solved_two _ N fun i => by
  have hr (pk) : Only (fun x : Ask (trio (2 ^ 23)) => ∃ y h, x = .send y h ∧ okM y) (fun _ => True) (asReader plainForger pk) := by
    unfold asReader
    refine Only.via (ok := okM) (fun y hy => ?_) (forger_only (x := .withdrawVouches) trivial pk)
    exact ⟨⟨_, _, rfl, hy⟩, fun _ => trivial⟩
  refine Only.run _ (fun _ => True) hr i trivial ?_ fun _ _ _ _ => trivial
  rintro _ s ⟨y, h, rfl, hy⟩ -
  exact ⟨hy, fun _ => trivial⟩
theorem streams_won (hN : 1 ≤ N) (r : Rest) {win : (g : Tables) → Forgery (trio R) → World (zeroKey (trio R)) g → Prop}
    (hw : ∀ g o w, ForgesUnapproved (kit R m) g o w ∧ ForgesUnbacked (kit R m) g o w → win g o w) :
    1 - 1 / 2 ^ 255 ≤ streamChance (kit R m) N (zeroKey _) r win (asReader (forger R .withdrawVouches)) := by
  unfold streamChance
  generalize PMF.uniformOfFintype (ExpandA.Spot → ExpandA.Stream) = p
  refine near_of (fun d => tsum_le_of p _ 1 fun x => ?_) fun d full => ?_
  · split_ifs
    · exact TopWitness.outer_le_one _ _
    · exact le_rfl
  · have e (c : ℝ≥0∞) : ∑' x, p x * c = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [← e (.ofReal _), ← ENNReal.tsum_add]
    refine (e 1).symm.trans_le (ENNReal.tsum_le_tsum fun x => ?_)
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    split_ifs with whole
    · have H : (onStreams (kit R m) r d fun p => ⟨x p, whole p⟩).H = fun y => d (.inl (.h y)) := funext fun _ => rfl
      rw [show given x (asReader (forger R .withdrawVouches)) = forger R .withdrawVouches from rfl]
      exact (plain_at (m := m) hN _ (by rw [H]; exact full)).trans (add_le_add_right (measure_mono fun e he => .inr (hw _ _ _ he.2)) _)
    · exact self_le_add_left (1 : ℝ≥0∞) _

set_option exponentiation.threshold 2000 in
theorem forgeryFails (hN : 1 ≤ N) : ForgeryFails N := by
  have met : Meets fullKit N plainForger 4 3 := forger_meets trivial
  have wins {win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop}
      (h : ∀ g o (w : World (zeroKey (trio (2 ^ 23))) g), ForgesUnapproved fullKit g o w ∧ ForgesUnbacked fullKit g o w → win fullKit g o w) :
      1 / 2 ≤ chance fullKit N (zeroKey _) rest0 (win fullKit) plainForger :=
    ((half_le 255 (by norm_num)).trans (forger_wins (R := 2 ^ 23) (m := 2 ^ 39) hN rest0)).trans
      (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (upperE_le_one fun _ => TopWitness.outer_le_one _ _))
        (upperE_mono fun d => measure_mono fun e he => .inr (h _ _ _ he.2)))
  have fails {win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop} {A} (hA : Meets fullKit N A 4 3)
      (h : 1 / 2 ≤ chance fullKit N (zeroKey _) rest0 (win fullKit) A) : Fails win N zeroKey :=
    ⟨not_plain hA rest0 h, not_quantum hA le_rfl rest0 h⟩
  have forged : Fails Forged N zeroKey := fails met (wins fun _ _ _ h => forged_of_unbacked h.2)
  have met' : Meets fullKit N approvingForger 4 3 := forger_meets rfl
  have wins' (r) : 1 - 1 / 2 ^ 255 ≤ upper fun d => (play fullKit N (zeroKey _) (Tables.of fullKit r d) approvingForger).toOuterMeasure
      {e | ¬ e.2.broke ∧ ForgesApproved fullKit _ e.1 e.2} :=
    near_of (fun _ => TopWitness.outer_le_one _ _) fun d full => approved_at hN (Tables.of fullKit r d) full
  refine ⟨fun _ => never_broken, ⟨plain_false, quantum_of (Circuits.plainFor_iff.2 plain_false)⟩, ⟨met, lifted_of met le_rfl⟩,
    forger_wins hN, ⟨met', lifted_of met' le_rfl⟩, wins', forged, fails met (wins fun _ _ _ h => h.2),
    fails met (wins fun _ _ w ⟨⟨⟨s, hs⟩, hu⟩, _⟩ => ⟨s, hs, underapproved_of _ met.1.1 w s _ _ hu⟩), fails met (wins fun _ _ _ h => h.1),
    fails met' (((half_le 255 (by norm_num)).trans (wins' rest0)).trans
      (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (upperE_le_one fun _ => TopWitness.outer_le_one _ _))
        (upperE_mono fun d => measure_mono fun e he => .inr he.2))),
    streams_met, fun r => streams_won hN r fun _ _ _ h => h.1,
    fun _ k r A => (streams_le k N _ r _ A (fun _ => 0) (fun _ => le_rfl) (fun _ _ _ => (zero_chance k _ _).le) 0 le_rfl
      (by simp only [ENNReal.ofReal_zero, mul_zero, tsum_zero, zero_le])).trans_eq (zero_add _),
    fun H => forged.1 (plain_of H).forged, fun H => ?_, fun H => forged.1 (followingBounds _ _ H).2.2.forged⟩
  obtain ⟨ok, tk, caps, reach, -, calls, room, sends, -, low, -⟩ := met
  have := (H _ _ 3 ok tk caps reach rest0 0 0).2 (asReader plainForger) 4 (fun i => calls_send (fun _ => rfl) _ _ (calls i)) room
    (fun i => calls_send (fun _ => rfl) _ _ (sends i)) streams_met
  have := ((half_le 255 (by norm_num)).trans (streams_won hN rest0 fun _ _ _ h => .inl (forged_of_unbacked h.2))).trans
    (this.trans (add_le_add_left low _))
  norm_num at this
end Refine.MoulinMajorityFull.Stock.Controls
