import Common.Tools.Law
import Graupel.Witness.Builds.Value.Claims
import Graupel.Witness.Builds.Claims
import Graupel.Witness.Release.Records
open Graupel.Proof
/-! # Graupel: a false value and builds that differ, under the premise -/
noncomputable section
namespace Graupel.Control.Inside
open Classical Finset Function Common Common.Threshold Graupel.Live
open Graupel.LastMessage (Does)
open Graupel.Release (Entry entries padInputs)
open scoped ENNReal
set_option maxRecDepth 100000
variable {E : Evaluator}
theorem near (v : Coefficients) (short : ∀ i, |v i| ≤ 1) : Within (coefficients (ringElement v)) 0 (2 ^ (-107 : ℝ)) := by
  refine Proof.Two.Actual.within_red ((Proof.Two.Actual.norm_le (b := 124) ((sum_le_card_nsmul _ _ 1 fun n _ => ?_).trans
    (by simp))).trans ?_)
  · exact (sq_le_one_iff_abs_le_one _).2 (short n)
  · have := mul_le_mul (Up.Sums.Wit.small_le (x := -107) 107 (by norm_num)) Up.Sums.Wit.q6_big (by positivity) (by positivity)
    exact le_trans (by norm_num) this
theorem neg_element (v : Coefficients) : ringElement (-v) = -ringElement v := by
  simp [ringElement, RingOk.element, sum_neg_distrib]
def par (x : RQ) : ℕ := (coefficients x 0).val % 2
def move (b : ℕ) (x : RQ) : RQ := if par x = b then 0 else if coefficients x 0 = 0 then 1 else -1
theorem unit : coefficients 1 0 = 1 := (Proof.Two.Actual.fits _ _ _ Live.inClear.host 1 1 ∅ le_rfl (by decide) one_pos).unit
theorem par_move (b : ℕ) (hb : b < 2) (x : RQ) : par (x + move b x) = b := by
  have big : 1 < Q := by decide +kernel
  have : Fact (1 < Q) := ⟨big⟩
  unfold move
  split_ifs with h z
  · rwa [add_zero]
  · unfold par at h ⊢
    rw [map_add, Pi.add_apply, unit, z, zero_add, ZMod.val_one]
    rw [z, ZMod.val_zero] at h
    omega
  · unfold par at h ⊢
    have pos : 1 ≤ (coefficients x 0).val := Nat.one_le_iff_ne_zero.2 fun e => z ((ZMod.val_eq_zero _).1 e)
    rw [map_add, map_neg, Pi.add_apply, Pi.neg_apply, unit, ← sub_eq_add_neg, ZMod.val_sub (by rw [ZMod.val_one]; exact pos), ZMod.val_one]
    omega
/-- Each build moves the half c1 of its products by 0, 1 or -1, so that a parity names the party. -/
def marked (E : Evaluator) : Evaluator :=
  { E with switch := fun i T j ct => T.timesLockSecret j ct + (0, move (if i = 1 then 1 else 0) (T.timesLockSecret j ct).2) }
theorem marked_right {κ : Keys} (short : ∀ i, |κ.ok i| ≤ 1) (h : E.Right κ) : (marked E).Right κ := by
  refine ⟨h.nonce, h.test, fun α k c v' i j _ _ => ?_⟩
  generalize (marked E).lockInput i κ.table ((marked E).eval κ.table α) k c v' j = ct
  have e : (marked E).switch i κ.table j ct = κ.table.timesLockSecret j ct +
    (0, move (if i = 1 then 1 else 0) (κ.table.timesLockSecret j ct).2) := rfl
  dsimp only
  rw [e]
  generalize κ.table.timesLockSecret j ct = y
  generalize (if i = 1 then 1 else 0) = b
  rw [show phase κ.ok (y + (0, move b y.2)) - phase κ.ok y = move b y.2 * ringElement κ.ok by
    simp only [phase, Prod.fst_add, Prod.snd_add]; ring]
  unfold move
  split_ifs
  · rw [zero_mul, map_zero]; exact Up.Sums.Wit.within_zero
  · rw [one_mul]; exact near _ short
  · rw [show -1 * ringElement κ.ok = ringElement (-κ.ok) by rw [neg_element]; ring]; exact near _ fun i => by rw [Pi.neg_apply, abs_neg]; exact short i
/-- The premise of CountsApart can be met inside the premise Correct. -/
theorem apart_met : ∃ (E : Evaluator) (F : Primitives E), E.Correct (2 ^ (-990 : ℝ)) ∧ (∀ table streams, E.passes (E.eval table streams)) ∧
    (∀ i j, E.valueAt i = E.valueAt j ∧ E.rejectAt i = E.rejectAt j) ∧ ∀ p p' : Secrets, p.id = 0 → p'.id = 1 → ∀ view a k k' v v',
      (Release.padInputs F p view a k v).1 ≠ (Release.padInputs F p' view a k' v').1 := by
  obtain ⟨E, all, right, alike⟩ := Luck.Every.everyBlock
  have same (i j : Party) : E.valueAt i = E.valueAt j ∧ E.rejectAt i = E.rejectAt j :=
    ⟨(alike.value i).trans (alike.value j).symm, (alike.reject i).trans (alike.reject j).symm⟩
  refine ⟨marked E, ⟨fun | .half c => if par c = 0 then 0 else 1 | .lock _ l => l 0 | _ => 0, (Live.silentPrimitives Live.inClear).prf⟩,
    le_trans (PMF.toOuterMeasure_mono _ fun κ m good => m.1 (marked_right ?_ good)) right, fun table s => all (E.eval table s),
    fun i j => by dsimp only [marked]; exact same i j,
    fun p p' id id' view a k k' v v' e => ?_⟩
  · exact law_sure Oracle.dist (fun _ => Builds.sure_short) κ (Out.law_random Oracle.dist keyGen ▸ m.2)
  have := congrFun (congrArg Context.ciphertexts e) 0
  have a0 (x : RQ) := par_move 0 (by decide) x
  have a1 (x : RQ) := par_move 1 (by decide) x
  simp [Release.padInputs, marked, id, id', a0, a1] at this
theorem contrast : Contrast := by
  obtain ⟨E, right, alike, all, often⟩ := excusesOften
  refine ⟨E, (marked E).switch, right, alike, le_trans (PMF.toOuterMeasure_mono _ fun κ m good => m.1 (marked_right ?_ good)) right,
    fun msg => ?_⟩
  · exact law_sure Oracle.dist (fun _ => Builds.sure_short) κ (Out.law_random Oracle.dist keyGen ▸ m.2)
  obtain ⟨prf, h⟩ := often (madeUp E) 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg (by simp) (by decide) (by decide) (by decide) (by simp) (by simp [Task.Has])
  refine ⟨prf, h, countsApart (marked E) ⟨madeUp _, prf⟩ 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg (by simp) (by decide) (by decide) (by simp) (by simp [Task.Has])
    (fun table s => all (E.eval table s)) 0 (by simp) 1 (by simp) (fun p p' id id' view a k k' v v' e => ?_) _root_.id⟩
  have := congrFun (congrArg Context.ciphertexts e) 0
  have a0 (x : RQ) : _ % 2 = _ := par_move 0 (by decide) x
  have a1 (x : RQ) : _ % 2 = _ := par_move 1 (by decide) x
  simp only [Release.padInputs, marked, madeUp, id, id', Prod.snd_add, if_true, if_neg (show (0 : Party) ≠ 1 by decide), a0, a1] at this
  simp at this
variable {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {D : Dealt} {t : Task} {I : Finset Attempt}
  {msg : Bytes} {rid : Digest}
theorem mem_entries' {w : Conf F T N} {x r e} (m : e ∈ entries F T N w x r) : ∃ i run vs t rid view live a k v,
    x = .step i run (.inr (.values vs)) ∧ State.run (w.state i) run = .told t rid view live ∧ (live a = some k ∧ vs a = some v) ∧
    Release.Opens w.state t.signers (State.secrets (w.state i)) a k v ∧
    e = (i, run, padInputs F (State.secrets (w.state i)) (F.hash (.values view vs)) a k v) := by
  unfold entries at m
  split at m
  swap; · cases m
  dsimp only at m
  split at m
  swap; · cases m
  next told =>
  obtain ⟨a, -, m⟩ := List.mem_filterMap.1 m
  obtain ⟨k, mk, m⟩ := Option.bind_eq_some_iff.1 m
  obtain ⟨v, value, m⟩ := Option.bind_eq_some_iff.1 m
  split_ifs at m with o
  exact ⟨_, _, _, _, _, _, _, a, k, v, rfl, told, ⟨mk, value⟩, o, (Option.some.inj m).symm⟩
theorem round_none {view vs j₀} {live : ByAttempt (Kept E × Pick)} (L : List Party) (nd : L.Nodup) : ∀ {w : Conf F T N} {l}, Kept' D w →
    (j₀ ∈ L → State.run (w.state j₀) 1 = .told t rid view live) →
    (∀ w' : Conf F T N, Kept' D w' → ∀ a, ∀ k ∈ live a, ∀ v ∈ vs a, ¬ Release.Opens w'.state t.signers (D.state E T N j₀).secrets a k v) →
    (∀ e ∈ l, e.1 ≠ j₀) → Noted g (round F T N 1 (.inr (.values vs)) L) w l fun r => ∀ e ∈ r.2.2, e.1 ≠ j₀ := by
  induction L with
  | nil => exact fun _ _ _ h => h
  | cons j L ih =>
    intro w l kept told shut none
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have same : Sure g ((model F T N).answer (.step j 1 (.inr (.values vs))) w) fun r => ∀ i, i ≠ j → r.2.state i = w.state i := by
      rw [Model.answer]
      split_ifs
      swap; · exact fun _ _ => rfl
      exact sure_skip fun _ => sure_skip fun _ => sure_pure.2 fun i ne => dif_neg ne
    refine sure_bind.2 (sure_map.2 ((same.and (kept.move _)).mono fun r ⟨same, kept'⟩ => Noted.map (ih nd kept' (fun m => ?_) shut fun e m => ?_)))
    · rw [same j₀ fun e => out (e ▸ m)]; exact told (.tail _ m)
    rcases List.mem_append.1 m with m | m
    swap; · exact none e m
    obtain ⟨i, run, vs', t', rid', view', live', a, k, v, x, now, value, o, rfl⟩ := mem_entries' m
    cases x
    rintro (rfl : j = j₀)
    cases (told (.head _)).symm.trans now
    exact shut w kept a k value.1 v value.2 ((kept j).secrets ▸ o)
def NoValues : Event (scheme F T N) → Prop | .step _ _ (.inr (.values _)) .. => False | _ => True
theorem none_first (pk) : Causing (NoValues (F := F) (T := T) (N := N)) (firstRounds F T N pk t I msg) := by
  have r {run x} (h : ∀ j o n, NoValues (F := F) (T := T) (N := N) (.step j run x o n) := by exact fun _ _ _ => trivial) :
      Causing NoValues (round F T N run x t.signers.toList) := within_round _ fun j _ => h j
  unfold firstRounds requested prepare
  refine Does.then (Does.then ?_ fun _ => Does.over r fun _ => trivial) fun ⟨⟨_, _⟩, _⟩ => ?_
  · refine Does.then ?_ fun _ => Does.then ?_ fun _ => Does.then ?_ fun _ => Does.then ?_ fun _ => trivial <;> exact r
  exact (within_asks _).then fun _ => (within_asks _).then fun _ => (within_asks _).then fun _ => Does.then r fun _ => trivial
def lied (v' : Fin P4) (y : Keys × Record × Conf F T N × List Entry) : Prog Oracle Oracle.Ans Prop :=
  (((fun _ a => (y.2.1.picks a).map (·.2.2)) <$> round F T N 1 (.inr (.values fun a => (y.2.1.values a).map fun _ => v')) t.signers.toList) >>=
    fun _ => breaker F T N y.1.table.pk msg).serve (Release.answer F T N) y.2.2 >>= fun r => Release.goal F T N r.2.2 r.1 r.2.1
theorem some_low {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ≥0∞) : ∃ x, f x ≤ mean (unif X) f :=
  let ⟨x, _, low⟩ := exists_min_image univ f univ_nonempty
  ⟨x, (mean_const (unif X) _).ge.trans (mean_mono _ fun y _ => low y (mem_univ _))⟩
theorem some_run {X : Type} [Fintype X] [Nonempty X] (p : X → Prog Oracle Oracle.Ans Prop) :
    ∃ x, (Env.random Oracle.dist).Pr (p x) ≤ (Env.random Oracle.dist).Pr (sample (unif X) >>= p) :=
  (some_low fun x => (Env.random Oracle.dist).law (p x) True).imp fun _ low => ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (low.trans_eq ((congrArg (fun q : PMF Prop => q True) (Env.law_sample_seq ..)).trans (PMF.bind_apply ..)).symm)
theorem few_hits {n : ℕ} [NeZero n] {V : Finset ℕ} (few : #V ≤ 56) : mean (unif (Fin n)) (fun v => ind (v.val ∈ V)) ≤ .ofReal (56 / n) := by
  refine (mean_ind_mem_le _ (ε := (n : ℝ≥0∞)⁻¹) (fun _ => by rw [PMF.uniformOfFintype_apply, Fintype.card_fin]) {v : Fin n | v.val ∈ V} 56 ?_).trans_eq ?_
  · refine (Set.encard_le_encard_of_injOn (t := V) (f := Fin.val) (fun _ m => m) Fin.val_injective.injOn).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast few
  · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast NeZero.pos n), ENNReal.ofReal_natCast, div_eq_mul_inv]; simp
theorem plaintext_kept {w : Conf F T N} (h : Kept' D w) (S m ct) : Release.plaintext (D.state E T N) S m ct = Release.plaintext w.state S m ct :=
  congrArg (fun x => Release.nearest m (coefficients x 0)) (sum_congr rfl fun j _ => by rw [(h j).secrets])
theorem sure_opens : Sure g keyGen fun κ => ∃ s, Opens κ.table.pk s :=
  fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩
theorem falseValue : FalseValue := fun E F T N C t I msg few many good any has passes => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have serve {α β : Type} (p : Player F T N α) (f : α → Player F T N β) (w) : (p >>= f).serve (Release.answer F T N) w =
      p.serve (Release.answer F T N) w >>= fun r => (f r.1).serve (Release.answer F T N) r.2 := Law.serve_bind ..
  have b (v' : Fin P4) : (Release.forge F T N C fun i => do
        let _ ← stopped F T N (fun _ => v') i.1.pk t I msg t.signers; breaker F T N i.1.pk msg) =
      (Env.random Oracle.dist).Pr (openingNoted F T N C t I msg >>= lied (t := t) (msg := msg) v') := by
    simp only [Release.forge, stopped_lie, Release.play, show (scheme F T N).setup = (fun d => (d.1, d.2, ())) <$> deal F T N from rfl,
      deal, openingNoted, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
    exact congrArg _ ((LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans
      (bind_congr fun a => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K => (pure_bind ..).trans
        ((congrArg (· >>= _) (serve ..)).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun _ => by
          simp only [lied, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]))))))))
  have key g : Sure g (openingNoted F T N C t I msg) fun y => ∃ V : Finset ℕ, #V ≤ 56 ∧ ∀ v' : Fin P4, v'.val ∉ V →
      Sure g (lied (t := t) (msg := msg) v' y) id := by
    refine sure_opens.bind fun κ opens a _ K _ => sure_map.2 ?_
    let D := dealtBy F T N κ a K
    have logs (v' : Fin P4) := Plays.lift (l := []) (plays_stopped (F := F) (g := g) (lie := fun _ => v') (msg := msg) D (fun _ => passes _)
      few many good any has _ (Subset.refl _)) .start
    simp only [Noted, stopped_lie, serve] at logs
    refine Sure.mono ((Builds.Value.sure_forall fun v' => sure_bind.1 (logs v')).and (Plays.noted (c := Causes NoValues) (K := fun _ => False)
      (fun _ x _ u _ e m => ?_) (none_first _) (plays_first (msg := msg) D few many good any has) .start nofun)) ?_
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := mem_entries m
      exact u Output.refused []
    rintro ⟨r, w, l⟩ ⟨logs, h, held, -, none⟩
    rcases h with failed | ⟨view, kept, told⟩
    · obtain ⟨⟨id, fails⟩, -⟩ := failed
      exact (fails (passes _)).elim
    let live (a : Attempt) := (kept j₀ a).bind fun k => (r.picks a).map (k, ·.2.2)
    let read (a : Attempt) (k : Kept E × Pick) := Release.plaintext (D.state E T N) t.signers P4 
      (E.valueAt (D.state E T N j₀).secrets.id (D.state E T N j₀).secrets.table k.1.block a.position k.2.2)
    refine ⟨univ.image fun a => ((live a).map (read a)).getD 0, card_image_le.trans_eq (by simp), fun v' out => ?_⟩
    refine sure_bind.2 (Noted.bind (Sure.and (logs v') (Noted.map (P := fun x => ∀ e ∈ x.2.2, e.1 ≠ j₀) (round_none (D := D) (live := live) _
      t.signers.nodup_toList held (fun _ => told.run j₀ m₀) (fun w' held' a k mk v mv o => out (mem_image.2 ⟨a, mem_univ _, ?_⟩))
      fun e m => (none e m).elim))) ?_)
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 mv
      rw [show live a = some k from mk, Option.map_some, Option.getD_some]
      exact (plaintext_kept held' ..).trans o.1
    rintro ⟨c, w, l⟩ ⟨⟨⟨rid, -, -, -, sh, -⟩, kept, -⟩, all⟩
    refine Sure.mono (Plays.noted (c := Causes fun _ => False) (K := fun e => e.1 ≠ j₀) (fun _ x _ u _ e m => ?_) (within_asks _)
      (plays_breaker _) kept all) ?_
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := mem_entries m
      exact (u Output.refused []).elim
    rintro ⟨_, _, l⟩ ⟨⟨rfl, rfl⟩, -, -, all⟩
    refine sure_unreleased sh few opens (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_
    rintro _ _ _ y z (⟨-, u⟩ | ⟨-, u⟩) each <;> cases u
    exact let ⟨_, run, _, e⟩ := each j₀ m₀ (good j₀ m₀).2; all _ e rfl
  have avg : (Env.random Oracle.dist).Pr (sample (unif (Fin P4)) >>= fun v' => Not <$> (openingNoted F T N C t I msg >>= lied (t := t) (msg := msg) v')) ≤
      56 / P4 + (Env.random Oracle.dist).Pr (openingNoted F T N C t I msg >>= fun _ => pure False) := by
    refine Builds.random_most (by positivity) fun g => ?_
    have swap : fixed g (sample (unif (Fin P4)) >>= fun v' => Not <$> (openingNoted F T N C t I msg >>= lied (t := t) (msg := msg) v')) =
        fixed g (openingNoted F T N C t I msg >>= fun y => sample (unif (Fin P4)) >>= fun v' => Not <$> lied (t := t) (msg := msg) v' y) := by
      simp only [_root_.map_bind, Hop.fixed_bind, Text.fixed_sample]
      exact PMF.bind_comm ..
    rw [swap]
    refine Builds.fixed_most ((key g).mono fun y ⟨V, few, h⟩ => le_add_right ?_)
    rw [Hop.fixed_bind, Text.fixed_sample, ← mean_ind_true, mean_bind]
    refine le_trans (mean_mono _ fun v' _ => ?_) (few_hits few)
    by_cases m : v'.val ∈ V
    · rw [ind_pos m]; exact mean_ind_le_one _ id
    · exact ((mean_ind_true _).trans (fixed_zero (p := Not <$> lied v' y) (sure_map.2 ((h v' m).mono fun _ u => not_not.2 u)))).trans_le zero_le
  rw [chance_zero (p := openingNoted F T N C t I msg >>= fun _ => pure False) _ fun g => sure_skip fun _ => id, add_zero] at avg
  obtain ⟨v', low⟩ := some_run fun v' : Fin P4 => Not <$> (openingNoted F T N C t I msg >>= lied (t := t) (msg := msg) v')
  rw [pr_not, ← b] at low
  exact ⟨v', sub_le_comm.1 (low.trans avg)⟩
end Graupel.Control.Inside
namespace Graupel.Control
theorem falseValue : FalseValue := Inside.falseValue
theorem apartInside : ApartInside := Inside.apart_met
theorem contrast : Contrast := Inside.contrast
end Graupel.Control
