import Graupel.Keygen.Joins.Proof.Staged.Step
import Graupel.Keygen.Joins.Witness.ReleaseOrder
import Graupel.Keygen.Joins.Witness.ReleaseRun
import Graupel.Keygen.Joins.Witness.ReleaseSign
/-! # The counts after key generation: the claims, proved -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common Common.Threshold Whole Whole.Relay Whole.Joins.Relay
open Graupel.Control (Dealt Conf Player ReadUnder notingUnder Causing StepsOf sure_bind sure_map sure_serve_bind)
open Graupel.Release (Entry nearest)
open Whole.Control (rate Sizes honestly)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {D α β : Type} {c : Count} {g : (z : Oracle) → z.Ans}

/-! ## From the states of a dealer to the stored states -/
theorem sure_alone {p : Prog Oracle Oracle.Ans β} {P} (h : Graupel.Control.Sure g p P) (t) :
    Graupel.Control.Sure g ((p.via Routing.alone.route).serve (keeps Routing.alone.ν) t) fun r => P r.1 := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem sure_move {x s} {P : _ → Prop} (h : Graupel.Control.Sure g (((plain F T N C).signing T N C c D).answer x s.1) fun r => ∀ t, P (r.1, r.2, t)) :
    Graupel.Control.Sure g ((counted F T N C c D).answer x s) P := sure_map.2 ((sure_alone h _).mono fun r v => v r.2)
variable (T N C) in
/-- The later game holds the record f, no two tables, and the log, the record and the honest states of w. -/
def Beside (f : Formed) (s : (counted F T N C c D).S) (u : Conf F T N × List Entry) : Prop := (∀ i ∈ honest N C, i ∈ s.1.1.1) ∧ s.1.1.2.1 = f ∧
  ¬ s.1.1.2.2 ∧ s.1.2.1.log = u.1.log ∧ (∀ i ∈ honest N C, s.1.2.1.state i = u.1.state i) ∧ s.1.2.2 = u.2
variable (F T N C c D) in
abbrev ended (last : β → (counted F T N C c D).S → Prog Oracle Oracle.Ans Prop) : After D β := let G := counted F T N C c D
  ⟨G.S, G.Q, G.R, G.isOracle, G.init, G.answer, G.store, last⟩
theorem sure_beside {last : β → _} {f : Formed} {S : Finset Party} (sub : S ⊆ honest N C) {p : Player F T N β} (h : Causing (StepsOf S) p) :
    ∀ {s u P}, Beside T N C f s u → Graupel.Control.Sure g (p.serve (notingUnder (c.test T N C f) (carrying 0)) u) P →
    Graupel.Control.Sure g ((p.via (moved (D := D) F T N C c)).serve (closes (ended F T N C D c last)) s) fun r =>
      ∃ u, P (r.1, u) ∧ Beside T N C f r.2 u := by
  induction p with
  | ret a => exact fun b e => ⟨_, e, b⟩
  | draw q k ih => exact fun b e v m => ih v (h v) b (e v m)
  | ask x k ih =>
    rintro ⟨⟨⟨S', f', split⟩, w', l'⟩, t⟩ ⟨w, l⟩ P b e
    cases x with
    | oracle z => exact ih _ (h.2 _ trivial) b e
    | ideal _ x => exact x.elim
    | corrupt i =>
      have := sure_map.1 (sure_bind.1 e)
      rw [Model.answer, if_neg fun c => c.1] at this
      exact ih _ (h.2 _ trivial) b this
    | step i run x =>
      have hi := sub (h.1 Output.refused [])
      obtain ⟨ins, rfl, no, log, same, rfl⟩ := b
      dsimp only at ins no log same
      have e := sure_map.1 (sure_bind.1 e)
      refine sure_bind.2 (sure_move ?_)
      refine sure_pos (ins i hi) (sure_map.2 ?_)
      have note (r) : Tamper.Release.entries F T N (c.test T N C f') (carrying 0) w' (.step i run x) r =
          Tamper.Release.entries F T N (c.test T N C f') (carrying 0) w (.step i run x) r := by
        rcases x with _ | (_ | _ | _ | _ | _ | _ | v')
        any_goals rfl
        rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
        any_goals rfl
        unfold Tamper.Release.entries
        dsimp only
        rw [same i hi]
      have : IsEmpty (scheme F T N).Ask := inferInstanceAs (IsEmpty Empty)
      rw [answer_form (S := scheme F T N)] at e
      show Graupel.Control.Sure g ((model F T N).answer (.step i run x) w') _
      rw [answer_form (S := scheme F T N), log, same i hi]
      split_ifs at e ⊢
      · refine fun v m => sure_map.2 ((sure_map.1 (e v m)).mono fun y e t => ih _ (h.2 _ trivial) (u := (_, _)) ⟨ins, rfl, no, ?_, fun j n => ?_, ?_⟩ e)
        · exact congrArg (Log.add · _) log
        · show (after (S := scheme F T N) w' i run x y).state j = (after (S := scheme F T N) w i run x y).state j
          by_cases q : j = i
          · subst q; simp only [after, update_self]
          · simp only [after, update_of_ne q]; exact same j n
        · exact congrArg (· ++ _) (note _)
      · exact fun t => ih _ (h.2 _ trivial) (u := (_, _)) ⟨ins, rfl, no, log, same, congrArg (· ++ _) (note _)⟩ e
theorem sure_last {f s u a} {P : Prop → Prop} (b : Beside (F := F) (c := c) (D := D) T N C f s u)
    (h : Graupel.Control.Sure g (Release.goal F T N u.2 a u.1) P) : Graupel.Control.Sure g ((counted F T N C c D).last a s) P := by
  obtain ⟨-, -, no, log, -, e⟩ := b
  refine sure_map.2 (sure_alone (P := P) (sure_map.2 ?_) _)
  have : Release.goal F T N s.1.2.2 a s.1.2.1 = Release.goal F T N u.2 a u.1 := by rw [e]; unfold Release.goal Model.forged; rw [log]
  exact (this ▸ h).mono fun w v => (propext (or_iff_right no)).symm ▸ v
variable (N C) in
/-- The values of a full list of stores, as those of a dealer. -/
def asDealt (t : Table) (X : Party → RQ) (y : Digest × (Party × Party → Key)) (K : Party × Party → Key) : Dealt :=
  ⟨t, y.1, X, fun x => if x.2.val < N then if x.1 ∈ C ∨ x.2 ∈ C then y.2 x else K x else 0⟩
theorem beside_start {t f X y K} {l : List (Stored D)} (h : Full T N C t f X y K 128 l) (ne : (honest N C).Nonempty) :
    Beside T N C f (l.foldr (counted F T N C c D).store (counted F T N C c D).init) ((asDealt N C t X y K).start F C, []) := by
  have all (l : List (Stored D)) (la : ∀ z ∈ l, z.formed = f ∧ ∃ i ∈ honest N C, z.secrets =
      inside N ⟨i, T, N, t, y.1, X i, fun j => if j ∈ C then y.2 (min i j, max i j) else K (min i j, max i j)⟩) :
      let s := l.foldr (counted F T N C c D).store (counted F T N C c D).init
      ¬ s.1.1.2.2 ∧ s.1.2.2 = [] ∧ s.1.2.1.log.events = ((asDealt N C t X y K).start F C : Conf F T N).log.events ∧ (s.1.1.1.Nonempty → s.1.2.1.log.pub = t ∧ s.1.1.2.1 = f) ∧
        ∀ z ∈ l, z.secrets.id ∈ s.1.1.1 ∧ s.1.2.1.state z.secrets.id = (asDealt N C t X y K).state E T N z.secrets.id := by
    induction l with
    | nil => exact ⟨id, rfl, rfl, fun e => absurd e not_nonempty_empty, nofun⟩
    | cons z l ih =>
      obtain ⟨a, b, c', d, e⟩ := ih fun z m => la z (.tail _ m)
      obtain ⟨ef, i, hi, es⟩ := la z (.head _)
      have own : fresh z.secrets = (asDealt N C t X y K).state E T N z.secrets.id := by
        obtain ⟨lt, out⟩ : i.val < N ∧ i ∉ C := (mem_filter.1 hi).2
        rw [es]
        refine congrArg (fun k => (⟨⟨i, T, N, t, y.1, X i, k⟩, _, _⟩ : State E)) (funext fun j => ?_)
        rcases le_total i j with u | u
        · simp only [asDealt, inside, min_eq_left u, max_eq_right u, out, false_or]
        · simp only [asDealt, inside, min_eq_right u, max_eq_left u, out, or_false, lt, (show j.val ≤ i.val from u).trans_lt lt, if_true]
      refine ⟨fun u => u.elim a fun u => u.2 (by rw [es]; exact (d u.1).1.symm), b, c', fun _ => ⟨congrArg Secrets.table es, ef⟩, fun z' m => ?_⟩
      by_cases q : z'.secrets.id = z.secrets.id
      · rw [q]; exact ⟨mem_insert_self .., (update_self ..).trans own⟩
      · have := e z' ((List.mem_cons.1 m).resolve_left fun u => q (u ▸ rfl))
        exact ⟨mem_insert_of_mem this.1, (update_of_ne q ..).trans this.2⟩
  obtain ⟨a, b, c', d, e⟩ := all l h.1
  have one i (m : i ∈ honest N C) := (h.2 i m i.isLt).elim fun z u => u.2 ▸ e z u.1
  obtain ⟨i, m⟩ := ne
  obtain ⟨d, d'⟩ := d ⟨i, (one i m).1⟩
  refine ⟨fun i m => (one i m).1, d', a, ?_, fun i m => (one i m).2, b⟩
  generalize (l.foldr (counted F T N C c D).store (counted F T N C c D).init).1.2.1.log = w at c' d
  cases w; cases c'; cases d; rfl

/-! ## From fixed answers to a chance -/
theorem chance_at {G : After D α} {Q : Made → Prop} (A : Unit → Whole.Joins.Control.Player G α)
    (h : ∀ d ∈ Drawn.law.support, ∀ f x K P g, P.coin = d.coin → Q d.made → Sizes T N C d.made f P → Gives g P →
      Graupel.Control.Sure g ((A ()).serve (answers T N C G (Whole.Relay.own T N C) d.whole) (false, Early.opening f x K, Whole.Joins.firstRest G))
        fun r => Graupel.Control.Sure g ((Whole.Joins.host T N C (fun _ => True) G).last r.1 r.2.2) id) :
    rate T N C Q ≤ Whole.Joins.forge T N C (fun _ => True) G A := by
  refine le_of_le_of_eq ?_ (congrArg (fun a => Host.chance N C { Whole.Joins.host T N C (fun _ => True) G with answer := a } A) answer_eq)
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1
    (le_of_le_of_eq ?_ (Trials.chance_eq (Whole.Joins.Control.under T N C G (Whole.Relay.own T N C)) N C A).symm)
  refine (core (Q := Q) id Drawn.coin (fun _ => rfl) (fun d f x K => (A ()).serve
    (answers T N C G (Whole.Relay.own T N C) d.whole) (false, Early.opening f x K, Whole.Joins.firstRest G) >>= fun r =>
      (Whole.Joins.host T N C (fun _ => True) G).last r.1 r.2.2)
      fun d hd f x K P g e a b c => sure_bind.2 (h d hd f x K P g e a b c)).trans_eq (congrArg _ (funext fun d => ?_))
  rw [Whole.Joins.Relay.nu_eq]
  symm
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
/-- A program of the signing game that ends well from each dealer's states, under the test of a true record, ends well after the relay. -/
theorem after_relay {last : β → (counted F T N C c D).S → Prog Oracle Oracle.Ans Prop} {S : Finset Party} {Q : Made → Prop} (fit : Whole.Relay.Fit T N C) (sub : S ⊆ honest N C) (o : D)
    (p : PK → Player F T N β) (moves : ∀ pk, Causing (StepsOf S) (p pk)) (bit : ∀ κ, Q κ → κ.bit = 1)
    (h : ∀ κ f g (Δ : Dealt), Q κ → (T ≤ #(honest N C) → f.key T N C = some (ringElement κ.ok)) → (∃ s, Graupel.Control.Opens Δ.table.pk s) →
      ReadUnder (c.test T N C f) (carrying 0) g (p Δ.table.pk) (Δ.start F C) [] fun r => ∀ s, Beside T N C f s r.2 →
        Graupel.Control.Sure g (last r.1 s) id) :
    rate T N C Q ≤ Whole.Joins.forge T N C (fun _ => True) (ended F T N C D c last)
      (Whole.Joins.Control.winning C _ o fun t => (p t.pk).via (moved (D := D) F T N C c)) := by
  refine chance_at _ fun d hd f x K P g e q sz gives => sure_serve_bind.2 ?_
  let ρ := Whole.Relay.plain d f x K P 0 fun _ J => J
  refine (sure_relays (ρ := ρ) fit gives (edits_honestly e) fun ι low high s mid j hj => passes (ρ := ρ) sz
    (Path.k4_true (ρ := ρ) fit sz (fun _ _ => rfl) fun _ => sum_eq_zero fun _ _ => mul_zero _) mid hj low high (fun _ => bit _ q)
    (fun _ => lists_plain (ρ := ρ) fit sz (keeps_same (ρ := ρ) fun _ _ => rfl) rfl rfl hj)
    fun _ => Path.check_all (ρ := ρ) fit (fun _ _ => rfl) e).mono ?_
  rintro y ⟨v, st, l, r, y₀, held, full, rec⟩
  refine sure_closing st ?_
  rw [held, v]
  refine (sure_beside sub (moves _) (beside_start full ⟨_, fit.lead_mem⟩) (h d.made r _ (asDealt N C _ _ y₀ ρ.K) q (fun many =>
    (key_eq many rec).trans (congrArg _ (true_sum (Nat.zero_lt_of_lt fit.few) many
      (Path.true_shares (ρ := ρ) fit (Path.opened_ok (ρ := ρ) sz) rfl fun _ _ => rfl)))) ⟨_, opens_at hd sz⟩)).mono ?_
  rintro z ⟨u, a, b⟩
  exact a _ b

/-! ## The claims -/
theorem test_iff {x y} (fixed : Steady E x y) {f : Formed} {κ : Made} (e : f.key T N C = some (ringElement κ.ok)) (κ₀ p a k v) :
    Count.released.test (E := E) T N C f κ₀ p a k v ↔ Opening x y v κ := by
  simp only [Count.test, e, Option.mem_def, Option.some.injEq, exists_eq_left', Tamper.Release.Opens, fixed.1, fixed.2.1, Opening, phase,
    Control.carrying_ok]
open Graupel.Control (read_shut read_open among_stopped within_asks) in
theorem decides : Decides := fun E F T N C t I msg few many good any has most inner pass x y fixed v' D d => by
  have sub : t.signers ⊆ honest N C := fun j m => mem_filter.2 ⟨mem_univ _, good j m⟩
  have enough := many.trans (card_le_card sub)
  have fit : Whole.Relay.Fit T N C := ⟨Graupel.Control.room_of many good, most, few, inner⟩
  have spare (c : Count) (Q : Made → Prop) (bit : ∀ κ, Q κ → κ.bit = 1)
      (h : ∀ κ f, Q κ → f.key T N C = some (ringElement κ.ok) → ∀ p a k, c.test (E := E) T N C f (carrying 0) p a k v') :=
    after_relay (F := F) (c := c) (last := (spared (counted F T N C c D)).last) fit sub d
      (fun pk => Graupel.Control.stopped F T N (fun _ => v') pk t I msg t.signers >>= fun p => (p, ·) <$> Graupel.Control.breaker F T N pk msg)
      (fun pk => (among_stopped _ pk).then fun _ => (within_asks _).over fun _ => trivial) bit fun κ f g Δ q key _ =>
        Graupel.Control.Sure.mono (read_open Δ (fun _ => pass ..) few many good any has fixed (h κ f q (key enough)))
          fun _ u _ b => sure_map.2 (sure_last b u)
  refine ⟨after_relay (F := F) (c := .released) (last := (counted F T N C .released D).last) fit sub d
    (fun pk => Graupel.Control.stopped F T N (fun _ => v') pk t I msg t.signers >>= fun _ => Graupel.Control.breaker F T N pk msg)
    (fun pk => (among_stopped _ pk).then fun _ => within_asks _) (fun _ q => q.1) fun κ f g Δ q key opens =>
      Graupel.Control.Sure.mono (read_shut Δ (fun _ => pass ..) few many good any has
        (fun _ _ _ u => q.2 ((test_iff fixed (key enough) ..).1 u)) opens) fun _ u _ b => sure_last b u,
    spare .released _ (fun _ q => q.1) fun κ f q key _ _ _ => (test_iff fixed key ..).2 q.2, spare .answered _ (fun _ => id) fun _ _ _ _ _ _ _ => trivial⟩
theorem met : Met := by
  have fits (x y : Ciphertext) : ∃ E : Evaluator, (∀ table streams, E.passes (E.eval table streams)) ∧ Steady E x y :=
    ⟨{ Graupel.Control.fixedAt 0 0 with valueAt := fun _ _ _ _ _ => x, rejectAt := fun _ _ _ _ _ => y }, fun _ _ => trivial,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  have zero (m) (low : 2 ≤ m) (most : m ≤ 2 ^ 40) : nearest m (coefficients 0 0) = 0 := by simpa using Graupel.Control.nearest_bit m 0 low most
  let u : RQ := algebraMap ZQ RQ ((1 : Fin 2) * Q / P : ℕ)
  have one : nearest P (coefficients u 0) = 1 := Graupel.Control.nearest_bit P 1 (by decide) (by decide)
  have unit : coefficients 1 0 = 1 := (Proof.Two.Actual.fits _ _ _ Live.inClear.host 1 1 ∅ le_rfl (by decide) one_pos).unit
  have flat (κ : Made) (z : RQ) : phase κ.ok (z, 0) = z := by simp only [phase, zero_mul, add_zero]
  refine ⟨⟨(0, 0), (0, 0), fits _ _, fun κ => ?_⟩, ⟨(0, 0), (u, 0), fits _ _, fun κ e => ?_⟩, (0, 0), (0, u), fits _ _, fun T N C => ?_⟩
  · rw [Opening, flat]; exact ⟨zero _ (by decide) (by decide), zero _ (by decide) (by decide)⟩
  · rw [Opening, flat, flat, one] at e; exact one_ne_zero e.2
  let key (v : Coefficients) : Made := ⟨0, v, 0, 0⟩
  have h0 : (∀ i, |(0 : Pair).1 i| ≤ 4) ∧ ∀ i, |(0 : Pair).2 i| ≤ 4 := ⟨fun _ => by simp, fun _ => by simp⟩
  have t (b : Bool) : (b.toNat : ℤ) ∈ ternary.support := (PMF.mem_support_map_iff ..).2 ⟨(b, false), Rates.mem_unif _, by simp⟩
  have pos (b : Bool) (Q : Made → Prop) (q : Q (key fun _ => b.toNat)) : 0 < rate T N C fun κ => κ.bit = 1 ∧ Q κ := by
    refine Rates.rate_pos T N C (κ := key fun _ => b.toNat) ?_ ⟨funext fun k => if_pos ?_, q⟩ fun p => ?_
    · refine Rates.mem_bind (Rates.zero_parts ((PMF.mem_support_map_iff ..).2 ⟨2, Rates.mem_unif _, rfl⟩)) (Rates.mem_bind (Rates.mem_each fun _ => t b)
        (Rates.mem_bind (Rates.mem_each fun _ => Rates.mem_each fun i => ?_) (Rates.mem_bind (Proof.Sign.mem_stockKey.2 h0) (Rates.mem_pure _))))
      split_ifs
      exacts [t false, Rates.mem_pure _]
    · have auto (k) : (Rates.withKey 0).value (.auto k) = 0 := by simp [Made.value, correlation, Rates.withKey, polyMul, part]
      have : (Rates.withKey 0).tested k = 0 := by
        unfold Made.tested
        simp only [Rates.withKey_square, auto, zero_pow two_ne_zero, sum_const_zero, mul_zero, add_zero]
        fin_cases k <;> rfl
      rw [show (key fun _ => b.toNat).tested k = (Rates.withKey 0).tested k from rfl, this, Int.cast_zero, ZMod.val_zero]; exact Nat.zero_le _
    · cases p with
      | ok k => show 2 * |(b.toNat : ℤ)| < _; cases b <;> decide
      | product j k =>
        have z : lockInRows ((key fun _ => b.toNat).g j) = 0 := funext fun _ => by unfold lockInRows; dsimp only; split_ifs <;> rfl
        rw [Made.value, z, Proof.Bind.elt_zero, zero_mul, ← Proof.Bind.elt_zero, leftInverse_invFun RingOk.element_bijective.1]
        show 2 * |(0 : ℤ)| < _
        decide
      | sk a k => exact Rates.withKey_small h0 (.sk a k)
      | square a k => exact Rates.withKey_small h0 (.square a k)
      | lock a k => exact Rates.withKey_small h0 (.lock a k)
      | s1 k => exact Rates.withKey_small h0 (.s1 k)
      | s2 k => exact Rates.withKey_small h0 (.s2 k)
      | auto k => exact Rates.withKey_small h0 (.auto k)
  have read (b : Bool) : coefficients (phase (key fun _ => b.toNat).ok (0, u)) 0 = b.toNat * coefficients u 0 := by
    have : ringElement (fun _ => (b.toNat : ℤ)) = coefficientElement fun _ => (b.toNat : ZQ) := by
      rw [coefficientElement_eq]; exact (ringElement_eq_iff ..).2 fun _ => by simp
    have back (v) : coefficients (coefficientElement v) = v := by rw [coefficients, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
    simp only [phase, key, zero_add, this, u, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, back, Pi.smul_apply,
      unit, smul_eq_mul, mul_comm]
  refine ⟨pos false _ ⟨?_, ?_⟩, pos true _ fun e => ?_⟩
  · rw [flat]; exact zero _ (by decide) (by decide)
  · rw [read]; simpa using zero P (by decide) (by decide)
  · have := e.2
    rw [read, Bool.toNat_true, Nat.cast_one, one_mul, one] at this
    exact one_ne_zero this
end Graupel.Keygen.Joins.Control
