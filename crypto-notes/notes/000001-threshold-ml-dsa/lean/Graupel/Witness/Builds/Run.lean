import Graupel.Proof.Top.LiveTop
import Graupel.Witness.Builds.Sum
import Graupel.Witness.Reuse.Real
open Graupel.Proof
/-! # Graupel: the run of the coordinator in the variant, and with uniform pads -/
noncomputable section
namespace Graupel.Builds
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Graupel.Reuse (random_mono fixed_mono)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {g : (z : Oracle) → z.Ans} {msg : Bytes}

/-! ## The run up to step W2 -/
variable (F msg) in
/-- The dealer's keys, the corrupt share, and the first rounds. -/
def front : Prog Oracle Oracle.Ans ((Keys × RQ) × Record × Conf F 2 3) := do
  let d ← dealer F
  ((d.1, stolen F d.2), ·) <$> (firstRounds F 2 3 d.1.table.pk pair {0} msg).serve (model F 2 3).answer d.2
theorem few : #({2} : Finset Party) < 2 := by decide
theorem many : 2 ≤ #pair.signers := by decide
theorem good : ∀ j ∈ pair.signers, j.val < 3 ∧ j ∉ ({2} : Finset Party) := by decide
theorem has : ∀ a ∈ ({0} : Finset Attempt), pair.Has a := fun a m => by rw [mem_singleton.1 m]; show 0 < 7 * (0 + 1); omega
theorem first : (0 : Party) ∈ pair.signers := by decide
theorem second : (1 : Party) ∈ pair.signers := by decide
theorem sure_short : Sure g keyGen fun κ => ∀ i, |κ.ok i| ≤ 1 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ _ _ i => Up.Sums.Wit.trit_small (Up.Sums.Wit.of_each m i)
variable (F g msg) in
/-- What holds after W2, for the dealer's draws a and K. -/
def After (y : (Keys × RQ) × Record × Conf F 2 3) : Prop := ∃ a K, y.1.2 = (dealt F 2 3 y.1.1 a K 2).share ∧
  (Failed g (dealtBy F 2 3 y.1.1 a K) pair y.2.2 ∨
    ∃ view kept, Live.Told F 2 3 g (C := {2}) (dealtBy F 2 3 y.1.1 a K) pair {0} msg y.2.1 y.2.2 view kept)
theorem after_keys (κ : Keys) (a K) : Sure g (((κ, (dealt F 2 3 κ a K 2).share), ·) <$>
    (firstRounds F 2 3 κ.table.pk pair {0} msg).serve (model F 2 3).answer ((dealtBy F 2 3 κ a K).start F {2}))
    fun y => y.1.1 = κ ∧ After F g msg y :=
  sure_map.2 (Sure.mono (plays_first (dealtBy F 2 3 κ a K) few many good (singleton_nonempty _) has) fun _ h => ⟨rfl, a, K, rfl, h⟩)
theorem sure_front : Sure g (front F msg) fun y => (∀ i, |y.1.1.ok i| ≤ 1) ∧ After F g msg y :=
  sure_bind.2 (sure_short.bind fun κ short a _ K _ => (after_keys κ a K).mono fun _ h => ⟨h.1 ▸ short, h.2⟩)
variable (F) in
def finish (P : (LockPlace → ℤ) → Prop) (y : (Keys × RQ) × Record × Conf F 2 3) : Prog Oracle Oracle.Ans Prop :=
  (fun x => Right P y.1.1 x.1) <$> (Control.round F 2 3 1 (.inr (.values y.2.1.values)) pair.signers.toList >>= fun z =>
    asks F 2 3 (guess y.1.2 y.2.1 z)).serve (model F 2 3).answer y.2.2
theorem reads_eq (P) : reads F P msg = (Env.random Oracle.dist).Pr (front F msg >>= finish F P) := by
  have serve {α β : Type} (p : Player F 2 3 α) (f : α → Player F 2 3 β) (w) : (p >>= f).serve (model F 2 3).answer w =
      p.serve (model F 2 3).answer w >>= fun r => (f r.1).serve (model F 2 3).answer r.2 := Law.serve_bind ..
  simp only [reads, spy, front, finish, serve, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
theorem opens_eq : opens F msg = (Env.random Oracle.dist).Pr (front F msg >>= fun y => opensIn F y.1.1 y.2.1 y.2.2.state) := by
  simp only [opens, front, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
variable (F g) in
def OpensAt (κ : Keys) (r : Record) (w : Conf F 2 3) : Prop :=
  ∃ y ∈ r.picks 0, ∃ v' ∈ r.values 0, ∃ kept α view, let s := sceneOf F g κ pair r w 0 y v' kept α view
    (∀ j ∈ pair.signers, (kept j).block = s.block ∧
      ∃ live, State.run (w.state j) 1 = .told pair r.rid view live ∧ live 0 = some (kept j, y.2.2)) ∧ s.Accepted ∧ Calm F s
theorem sure_opensIn (κ r) (w : Conf F 2 3) : Sure g (opensIn F κ r w.state) (· ↔ OpensAt F g κ r w) := by
  unfold opensIn
  split
  · rename_i wt k ct c v' e e'
    refine Sure.next (sure_each_eq fun _ => sure_ask _) (sure_pure.2 ⟨fun u => ⟨_, e, _, e', u⟩, ?_⟩)
    rintro ⟨y, m, v, m', u⟩
    cases e.symm.trans m
    cases e'.symm.trans m'
    exact u
  · rename_i no
    exact ⟨False.elim, fun ⟨⟨wt, k, ct, c⟩, m, v, m', _⟩ => no wt k ct c v m m'⟩

/-! ## Step W3 -/
variable {κ : Keys} {a₀ : Fin (2 - 1) → RQ} {K : Party × Party → Key} {r : Record} {w : Conf F 2 3} {view kept}
theorem listed (h : Live.Told F 2 3 g (C := {2}) (dealtBy F 2 3 κ a₀ K) pair {0} msg r w view kept) {j} (m : j ∈ pair.signers) :
    On (fun a => ((kept j a).bind fun k => (r.picks a).map (k, ·.2.2)).isSome) r.values := fun b => by
  rw [h.values b]
  by_cases n : b ∈ ({0} : Finset Attempt)
  · obtain ⟨_, _, -, -, made, -⟩ := h.made b n
    dsimp only
    rw [made j m]; cases r.picks b <;> simp
  · simp [h.out b n]
theorem sure_guess {share y} {z : ByParty Output} {a b} (pick : r.picks 0 = some y) (e₀ : responsesIn (z 0) 0 = some a)
    (e₁ : responsesIn (z 1) 0 = some b) : Sure g (guess share r z) (· = some (g (.lockMatrix r.rid 0 y.2.2.1 none),
      reading share (g (.lockMatrix r.rid 0 y.2.2.1 none)) (a.1 + b.1))) := by
  unfold guess
  rw [pick, e₀, e₁]
  rfl
/-- An attempt that opens, and what the sum of the bare locks then shows. -/
theorem opened (h : Live.Told F 2 3 g (C := {2}) (dealtBy F 2 3 κ a₀ K) pair {0} msg r w view kept) (apart : Apart E)
    (exact : Proof.Two.Up.Setup.Exact (setup E 2 3 {2}) κ.below) (short : ∀ i, |κ.ok i| ≤ 1) (opens : OpensAt F g κ r w) :
    ∃ y v' k α, r.picks 0 = some y ∧ r.values 0 = some v' ∧
      (∀ j ∈ pair.signers, kept j 0 = some (k j) ∧ (k j).block = E.eval κ.table α) ∧
      let s := sceneOf F g κ pair r w 0 y v' k α view
      ∀ (L : LockShare) (π : LockPlace), π.val < 128 → L π = bare F s 0 π + bare F s 1 π →
        reading (dealt F 2 3 κ a₀ K 2).share (s.B 4) L π = product (s.B 4) κ.ok π := by
  obtain ⟨y, pick, v', value, k, α, view', live, acc, calm⟩ := opens
  have told j (m : j ∈ pair.signers) : view' = view ∧ kept j 0 = some (k j) := by
    obtain ⟨l, run, e⟩ := (live j m).2
    obtain ⟨-, -, ev, el⟩ := Run.told.inj (run.symm.trans (h.run j m))
    rw [el] at e
    dsimp only at e
    rw [show r.picks 0 = some y from pick] at e
    refine ⟨ev, ?_⟩
    cases u : kept j 0 with
    | none => rw [u] at e; cases e
    | some v => rw [u] at e; exact congrArg some (congrArg Prod.fst (Option.some.inj e))
  obtain rfl := (told 0 first).1
  obtain ⟨formed, p, found, values⟩ := h.scene (v' := v') (α := α) many good pick fun j m => ⟨(told j m).2, (live j m).1⟩
  have passes : E.passes (E.eval κ.table α) := by
    obtain ⟨b, u, ok, -, made, -⟩ := h.made 0 (mem_singleton_self _)
    have : b = E.eval κ.table α :=
      (congrArg Kept.block (Option.some.inj ((made 0 first).symm.trans (told 0 first).2))).trans (live 0 first).1
    exact this ▸ ok
  have fine := (offsetOf_spec found).1
  have right : v' = (sceneOf F g κ pair r w 0 y v' k α view').value :=
    (Option.some.inj (value.symm.trans (values apart.value))).trans (value_right formed few exact passes fine apart calm)
  exact ⟨y, v', k, α, pick, value, fun j m => ⟨(told j m).2, (live j m).1⟩, fun L π low sum =>
    reading_eq (s := sceneOf F g κ pair r w 0 y v' k α view') rfl formed p few exact passes fine apart short right acc calm low sum⟩
/-- In the variant, an attempt that opens gives the product. -/
theorem finish_right (h : Live.Told F 2 3 g (C := {2}) (dealtBy F 2 3 κ a₀ K) pair {0} msg r w view kept) (apart : Apart E)
    (ignores : Ignores F) (exact : Proof.Two.Up.Setup.Exact (setup E 2 3 {2}) κ.below) (short : ∀ i, |κ.ok i| ≤ 1)
    (opens : OpensAt F g κ r w) {P} (hP : ∀ rid ct, P (product (g (.lockMatrix rid 0 ct none)) κ.ok)) :
    Sure g (finish F P ((κ, (dealt F 2 3 κ a₀ K 2).share), r, w)) id := by
  obtain ⟨y, pick, v', value, k, α, view', live, acc, calm⟩ := opens
  have told j (m : j ∈ pair.signers) : view' = view ∧ kept j 0 = some (k j) := by
    obtain ⟨l, run, e⟩ := (live j m).2
    obtain ⟨-, -, ev, el⟩ := Run.told.inj (run.symm.trans (h.run j m))
    rw [el] at e
    dsimp only at e
    rw [show r.picks 0 = some y from pick] at e
    refine ⟨ev, ?_⟩
    cases u : kept j 0 with
    | none => rw [u] at e; cases e
    | some v => rw [u] at e; exact congrArg some (congrArg Prod.fst (Option.some.inj e))
  obtain rfl := (told 0 first).1
  obtain ⟨formed, p, found, values⟩ := h.scene (v' := v') (α := α) many good pick fun j m => ⟨(told j m).2, (live j m).1⟩
  have passes : E.passes (E.eval κ.table α) := by
    obtain ⟨b, u, ok, -, made, -⟩ := h.made 0 (mem_singleton_self _)
    have : b = E.eval κ.table α :=
      (congrArg Kept.block (Option.some.inj ((made 0 first).symm.trans (told 0 first).2))).trans (live 0 first).1
    exact this ▸ ok
  have fine := (offsetOf_spec found).1
  have right : v' = (sceneOf F g κ pair r w 0 y v' k α view').value :=
    (Option.some.inj (value.symm.trans (values apart.value))).trans (value_right formed few exact passes fine apart calm)
  obtain ⟨cmd, sh⟩ := h.shape
  refine sure_map.2 (Plays.bind (round_message sh (by omega) (fun j m => (good j m).2) fun j m =>
    ⟨_, rfl, step_responses (h.run j m) (h.alive j m) (listed h m)⟩) ?_)
  rintro ⟨z, w'⟩ ⟨-, yes, -, -⟩
  generalize hs : sceneOf F g κ pair r w 0 y v' k α view' = s at formed p found right acc calm live fine
  have eS : s.S = pair.signers := by rw [← hs]; rfl
  have eκ : s.κ = κ := by rw [← hs]; rfl
  have eB : s.B = fun i => g (.lockMatrix s.rid s.a y.2.2.1 (lockTag i s.v')) := by rw [← hs]; rfl
  have sent j (m : j ∈ pair.signers) : responsesIn (z j) 0 =
      some (responseOf F g (s.p j) s.S s.rid s.view' s.a ((s.kept j, y.2.2.1, s.c), s.v')) := by
    obtain ⟨o, e', e, -⟩ := yes j m
    rw [show z j = _ from e', show o = _ from e]
    dsimp only [responsesIn]
    rw [(told j m).2, show r.picks 0 = some y from pick, show r.values 0 = some v' from value, ← hs]
    rfl
  refine Sure.mono (plays_asks (sure_guess pick (sent 0 first) (sent 1 second)) w') ?_
  rintro ⟨_, _⟩ ⟨rfl, -⟩
  refine ⟨_, rfl, fun π low => ?_, hP _ _⟩
  have four : g (.lockMatrix r.rid 0 y.2.2.1 none) = s.B 4 := by rw [← hs]; rfl
  have one j (m : j ∈ pair.signers) := lock_eq (F := F) (g := g) (s := s) (j := j) (ct := y.2.2.1) (π := π)
    (by rw [p j (eS ▸ m), eκ]; rfl) (by rw [p j (eS ▸ m)]; rfl) (by have := (live j m).1; rw [← hs] at this ⊢; exact this) eB
    (by rw [eS]; exact low)
  have same : named F s 1 = named F s 0 := named_same apart ignores
  have pads := congrFun (pads_cancel formed .lock ⟨s.view', s.a, named F s 0⟩) π
  have pairs {M : Type} [AddCommMonoid M] (f : Party → M) : ∑ j ∈ s.S, f j = f 0 + f 1 := by
    rw [eS]; exact sum_pair (by decide)
  rw [pairs] at pads
  subst eκ
  dsimp only
  rw [four]
  refine reading_eq eS formed p few exact (by rw [← hs]; exact passes) fine apart short (by rw [← hs] at right ⊢; exact right)
    acc calm low ?_
  rw [Pi.add_apply, one 0 first, one 1 second, same, add_add_add_comm]
  exact (congrArg _ pads).trans (add_zero _)
theorem closed (failed : Failed g (dealtBy F 2 3 κ a₀ K) pair w) : ¬ OpensAt F g κ r w := by
  rintro ⟨_, -, _, -, _, _, _, live, -⟩
  obtain ⟨_, run, -⟩ := (live 0 first).2
  cases run.symm.trans (failed.2 0 first).2.1
/-- A program that is right whenever the attempt opens on a good key. -/
theorem opens_le {ε : ℝ} (pos : 0 ≤ ε) (right : E.Correct ε) (p : (Keys × RQ) × Record × Conf F 2 3 → Prog Oracle Oracle.Ans Prop)
    (h : ∀ g κ a K r w view kept, Live.Told F 2 3 g (C := {2}) (dealtBy F 2 3 κ a K) pair {0} msg r w view kept →
      Proof.Two.Up.Setup.Exact (setup E 2 3 {2}) κ.below → (∀ i, |κ.ok i| ≤ 1) → OpensAt F g κ r w →
      Sure g (p ((κ, (dealt F 2 3 κ a K 2).share), r, w)) id) :
    opens F msg - (ε + 2 ^ (-193 : ℝ)) ≤ (Env.random Oracle.dist).Pr (front F msg >>= p) := by
  let bad (κ : Keys) : Prop := ¬ Proof.Two.Up.Setup.Exact (setup E 2 3 {2}) κ.below
  have one : opens F msg ≤ (Env.random Oracle.dist).Pr (front F msg >>= p) +
      (Env.random Oracle.dist).Pr (front F msg >>= fun y => pure (bad y.1.1)) := by
    rw [opens_eq]
    refine random_le _ fun g => fixed_le (sure_front.mono ?_)
    rintro ⟨⟨κ, share⟩, r, w⟩ ⟨short, a, K, e, after⟩
    dsimp only at short e after
    subst e
    by_cases opens : OpensAt F g κ r w
    swap
    · rw [fixed_zero ((sure_opensIn κ r w).mono fun _ u v => opens (u.1 v))]; exact zero_le
    refine (PMF.coe_le_one ..).trans ?_
    by_cases exact : bad κ
    · rw [fixed_one (p := pure (bad κ)) exact]; exact le_add_self
    rcases after with failed | ⟨view, kept, told⟩
    · exact (closed failed opens).elim
    · rw [fixed_one (h g κ a K r w view kept told (not_not.1 exact) short opens)]; exact le_self_add
  have two : (Env.random Oracle.dist).Pr (front F msg >>= fun y => pure (bad y.1.1)) ≤
      (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) := by
    refine random_mono fun g => ?_
    rw [front, dealer, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    refine fixed_mono (sure_all _ fun κ => ?_)
    by_cases e : bad κ
    · rw [fixed_one (p := pure (bad κ)) e]; exact PMF.coe_le_one ..
    · refine (fixed_zero ?_).trans_le zero_le
      intro a _ K _
      exact (after_keys (F := F) (msg := msg) κ a K).bind (f := fun y => pure (bad y.1.1)) (P' := Not) fun _ h => h.1 ▸ e
  have three : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) ≤ ε + 2 ^ (-193 : ℝ) := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg pos (Real.rpow_nonneg zero_le_two _))
      (inexact_le (by decide) (by decide) few pos right)
  linarith

/-! ## Uniform pads -/
theorem fixed_most {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {f f' : α → Prog Z V Prop} {b : ℝ≥0∞}
    (h : Sure g p fun a => fixed g (f a) True ≤ b + fixed g (f' a) True) :
    fixed g (p >>= f) True ≤ b + fixed g (p >>= f') True := by
  induction p with
  | ret a => exact h
  | draw q k ih =>
    have one : ∑' x, q x * b = b := ENNReal.tsum_mul_right.trans (by rw [q.tsum_coe, one_mul])
    refine (PMF.bind_apply ..).trans_le ((ENNReal.tsum_le_tsum fun x => ?_).trans_eq
      (ENNReal.tsum_add.trans (congrArg₂ _ one (PMF.bind_apply ..).symm)))
    by_cases m : x ∈ q.support
    · exact (mul_le_mul_right (ih x (h x m)) _).trans_eq (mul_add ..)
    · rw [not_not.1 m, zero_mul]; exact zero_le
  | ask z k ih => exact ih _ h
theorem random_most {p p' : Prog Oracle Oracle.Ans Prop} {b : ℝ} (pos : 0 ≤ b)
    (h : ∀ g, fixed g p True ≤ .ofReal b + fixed g p' True) :
    (Env.random Oracle.dist).Pr p ≤ b + (Env.random Oracle.dist).Pr p' := by
  have := (Hop.fixes Unit Empty Unit Oracle Unit (fun _ => Unit) Oracle.Ans Oracle.dist (pure ((), ())) (fun e => e.elim)
    (fun _ _ => pure true) fun _ => pure ()).2.2 ((fun a => decide a) <$> p) (pure false) ((fun a => decide a) <$> p') 0 (.ofReal b)
    ENNReal.zero_ne_top ENNReal.ofReal_ne_top fun g => by
      rw [Hop.fixed_map, Hop.fixed_map, decided, decided, zero_mul, zero_add, add_comm]; exact h g
  rw [add_comm]
  simpa [lazy_map, decided, Env.Pr, Out.law_random, lazy_pure, pos] using this
theorem sure_skip' {β : Type} {q : PMF β} {f : β → Prog Oracle Oracle.Ans Prop} (h : ∀ u, Sure g (f u) id) :
    Sure g (sample q >>= f) id := fun u _ => h u
/-- A program whose result follows from a draw. -/
theorem fixed_draw {β : Type} (q : PMF β) {f : β → Prog Oracle Oracle.Ans Prop} {P : β → Prop}
    (h : ∀ u, Sure g (f u) fun x => x → P u) : fixed g (sample q >>= f) True ≤ q.map P True := by
  refine le_of_le_of_eq (fixed_mono (f' := fun u => pure (P u)) (sure_all _ fun u => ?_)) ?_
  · by_cases e : P u
    · rw [fixed_one (p := pure (P u)) e]; exact PMF.coe_le_one ..
    · exact (fixed_zero ((h u).mono fun _ v x => e (v x))).trans_le zero_le
  · rw [bind_pure_comp, Hop.fixed_map, Text.fixed_sample]
theorem pad_values (u) {p : Secrets} {x : Context} : (p.id = 0 → padValue (padded F u) p pair.signers .lock x =
      u (x.view, x.attempt, x.ciphertexts)) ∧
    (p.id = 1 → padValue (padded F u) p pair.signers .lock x = -u (x.view, x.attempt, x.ciphertexts)) := by
  have one : pair.signers.erase 0 = {1} := by decide
  have zero : pair.signers.erase 1 = {0} := by decide
  constructor <;> intro e <;> unfold padValue <;> rw [e] <;> dsimp only
  · rw [one, sum_eq_single 1 (fun j _ ne => by simp [ne]) (by simp), if_pos (by decide), if_pos (mem_singleton_self _)]
    rfl
  · rw [zero, sum_eq_single 0 (fun j _ ne => by simp [ne]) (by simp), if_neg (by decide), if_pos (mem_singleton_self _)]
    rfl
theorem bare_padded (u) (s : Scene E) (i) : bare (padded F u) s i = bare F s i := rfl
variable (F) in
/-- Step W3 at both signers, with the table u for the pads on the lock. -/
def closing (y : (Keys × RQ) × Record × Conf F 2 3) (u : Digest × Attempt × Digest → LockShare) :
    Prog Oracle Oracle.Ans (ByParty Output) := each 128 fun j => let s : State E := y.2.2.state j
  if j ∈ pair.signers then (fun o => some o.1) <$>
    (step s 1 (.values y.2.1.values)).via (primitives (padded F u) s.secrets.keys) else pure none
variable (F) in
def finishPadded (y : (Keys × RQ) × Record × Conf F 2 3) : Prog Oracle Oracle.Ans Prop :=
  sample (unif (Digest × Attempt × Digest → LockShare)) >>= fun u => closing F y u >>= fun z =>
    Right (fun _ => True) y.1.1 <$> guess y.1.2 y.2.1 z
theorem readsPadded_eq : readsPadded F msg = (Env.random Oracle.dist).Pr (front F msg >>= finishPadded F) := by
  unfold finishPadded
  simp only [readsPadded, front, closing, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
variable (F) in
def Agrees (y : (Keys × RQ) × Record × Conf F 2 3) : Prop :=
  ∃ v' ∈ y.2.1.values 0, ∃ h ∈ lockHash F (y.2.2.state (0 : Party)) v', h ∈ lockHash F (y.2.2.state (1 : Party)) v'
theorem agree_eq : agree F msg = (Env.random Oracle.dist).Pr (front F msg >>= fun y => pure (Agrees F y)) := by
  simp only [agree, front, Agrees, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
/-- The attempt after step W2, with what each signer sends in step W3 under the table u. -/
theorem closes (told : Live.Told F 2 3 g (C := {2}) (dealtBy F 2 3 κ a₀ K) pair {0} msg r w view kept) {y v' k α}
    (pick : r.picks 0 = some y) (value : r.values 0 = some v')
    (hk : ∀ j ∈ pair.signers, kept j 0 = some (k j) ∧ (k j).block = E.eval κ.table α) :
    let s := sceneOf F g κ pair r w 0 y v' k α view
    (∀ j ∈ pair.signers, lockHash F (w.state j) v' = some (named F s j)) ∧
    ∀ share u, Sure g (closing F ((κ, share), r, w) u >>= guess share r) fun x => ∃ L, x = some (s.B 4, reading share (s.B 4) L) ∧
      ∀ π : LockPlace, π.val < 128 → L π = bare F s 0 π + bare F s 1 π +
        u (s.view', s.a, named F s 0) π - u (s.view', s.a, named F s 1) π := by
  obtain ⟨-, p, -, -⟩ := told.scene (v' := v') many good pick hk
  intro s
  have table j (m : j ∈ pair.signers) : (s.p j).table = s.κ.table := by rw [p j m]; rfl
  have id j (m : j ∈ pair.signers) : (s.p j).id = j := by rw [p j m]; rfl
  refine ⟨fun j m => ?_, fun share u => ?_⟩
  · unfold lockHash
    rw [told.run j m]
    dsimp only
    rw [(hk j m).1, pick, show (State.secrets (w.state j)).table = s.κ.table from table j m,
      show (State.secrets (w.state j)).id = j from id j m]
    simp only [Option.bind_some, Option.map_some, (hk j m).2]
    rfl
  refine Sure.bind (sure_each (P := fun j o => j ∈ pair.signers → responsesIn o 0 =
    some (responseOf (padded F u) g (s.p j) s.S s.rid s.view' s.a ((s.kept j, y.2.2.1, s.c), s.v'))) fun j => ?_) fun z sent => ?_
  · dsimp only
    split_ifs with m
    swap; · exact fun v => (m v).elim
    refine sure_map.2 (sure_code ((step_responses (F := padded F u) (told.run j m) (told.alive j m) (listed told m)).mono
      fun o e _ => ?_))
    rw [e]
    dsimp only [responsesIn]
    rw [(hk j m).1, pick, value]
    rfl
  refine (sure_guess pick (sent 0 first) (sent 1 second)).mono ?_
  rintro _ rfl
  refine ⟨_, rfl, fun π low => ?_⟩
  have one j (m : j ∈ pair.signers) := lock_eq (F := padded F u) (g := g) (s := s) (j := j) (ct := y.2.2.1) (π := π)
    (table j m) (id j m) (hk j m).2 rfl low
  rw [Pi.add_apply, one 0 first, one 1 second, show s.S = pair.signers from rfl, (pad_values u).1 (id 0 first),
    (pad_values u).2 (id 1 second), bare_padded, bare_padded]
  show bare F s 0 π + u (s.view', s.a, named F s 0) π + (bare F s 1 π + -u (s.view', s.a, named F s 1) π) = _
  ring
theorem shows : Shows := fun E F msg ε apart ignores pos right => by
  rw [reads_eq, readsPadded_eq]
  refine ⟨opens_le pos right _ fun g κ a K r w view kept told exact short opens =>
    finish_right told apart ignores exact short opens fun _ _ => trivial,
    opens_le pos right _ fun g κ a K r w view kept h exact short opens => ?_⟩
  obtain ⟨y, v', k, α, pick, value, hk, reads⟩ := opened h apart exact short opens
  refine sure_skip' fun u => ?_
  have := (closes h pick value hk).2 (dealt F 2 3 κ a K 2).share u
  rw [← _root_.map_bind]
  refine sure_map.2 (this.mono ?_)
  rintro _ ⟨L, rfl, sum⟩
  refine ⟨_, rfl, fun π low => reads L π low ?_, trivial⟩
  rw [sum π low, named_same apart ignores,
    add_sub_cancel_right]
theorem hidden : Hidden := fun E F msg => by
  rw [readsPadded_eq, agree_eq]
  refine random_most (by positivity) fun g => fixed_most (sure_front.mono ?_)
  rintro ⟨⟨κ, share⟩, r, w⟩ ⟨-, a, K, e, h⟩
  dsimp only at e h
  subst e
  obtain failed | ⟨view, kept, told⟩ := h
  · refine (fixed_zero (sure_skip fun u => Sure.bind (P := fun z : ByParty Output => z 0 = some .refused) ((sure_each
      (P := fun j o => j = 0 → o = some Output.refused) fun j => ?_).mono fun _ v => v 0 rfl) fun z e => ?_)).trans_le zero_le
    · by_cases e : j = 0
      swap; · exact sure_all _ fun _ v => (e v).elim
      subst e
      dsimp only
      rw [if_pos first]
      unfold step
      simp only [(failed.2 0 first).2.1]
      exact fun _ => rfl
    · unfold guess
      rw [e]
      cases r.picks 0 <;> exact fun ⟨_, m, _⟩ => nomatch m
  rcases pick : r.picks 0 with _ | y
  · refine (fixed_zero (sure_skip fun u => sure_skip fun z => ?_)).trans_le zero_le
    unfold guess
    rw [pick]
    exact fun ⟨_, m, _⟩ => nomatch m
  obtain ⟨v', value⟩ : ∃ v', r.values 0 = some v' := ⟨_, by rw [told.values 0, pick, Option.map_some]⟩
  obtain ⟨b, str, -, ⟨id, eb⟩, made, -⟩ := told.made 0 (mem_singleton_self _)
  obtain ⟨k, hk⟩ : ∃ k : Party → Kept E, ∀ j ∈ pair.signers, kept j 0 = some (k j) ∧ (k j).block = E.eval κ.table (g (.streams id)) :=
    ⟨_, fun j m => ⟨made j m, eb⟩⟩
  obtain ⟨hash, sends⟩ := closes told pick value hk
  generalize sceneOf F g κ pair r w 0 y v' k (g (.streams id)) view = s at hash sends
  generalize (dealt F 2 3 κ a K 2).share = share
  by_cases same : named F s 0 = named F s 1
  · rw [fixed_one (p := pure (Agrees F ((κ, share), r, w))) ⟨v', value, _, hash 0 first, same ▸ hash 1 second⟩]
    exact (PMF.coe_le_one ..).trans le_add_self
  let shift (π : LockPlace) : ZMod (2 ^ 11) :=
    (2 ^ 11 * (((Q + 2) / 3 : ℕ) * lockProduct (s.B 4) (lockColumns (coefficients share)) π : ZQ).val / Q : ℕ)
  have ne : (s.view', s.a, named F s 0) ≠ (s.view', s.a, named F s 1) := fun e => same (congrArg (·.2.2) e)
  refine le_trans ((fixed_draw _ fun u => ?_).trans ((guess_le ne (fun π => bare F s 0 π + bare F s 1 π + shift π)
    fun π => product (s.B 4) κ.ok π).trans guess_small)) le_self_add
  rw [← _root_.map_bind]
  refine sure_map.2 ((sends share u).mono ?_)
  rintro _ ⟨L, rfl, sum⟩ ⟨_, ⟨⟩, right, -⟩ π low
  refine Eq.trans (congrArg third ?_) (right π low)
  rw [sum π low]
  show _ = _ + shift π
  ring
end Graupel.Builds
