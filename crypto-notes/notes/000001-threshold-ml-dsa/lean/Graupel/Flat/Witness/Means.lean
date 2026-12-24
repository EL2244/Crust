import Graupel.Flat.Witness.RunSpec
import Graupel.Turns.Crew.Proof.Hosting
import Graupel.Witness.Builds.Run
import Graupel.Witness.Reuse.Count
/-! # Flat Graupel: means over tables, late draws and steps that agree -/
noncomputable section
namespace Graupel.Flat.Witness
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_all sure_skip chance_zero)
open Graupel.Live (fixed_one fixed_zero decided)
open Graupel.Turns.Crew (Only only_call only_each only_mapM only_digest)
open scoped ENNReal

/-! ## Bounds at fixed tables -/
section
variable {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z} (ν : (z : Z) → PMF (V z))
theorem most_beside [∀ z, Countable (V z)] {p p' : Prog Z V Prop} {b : ℝ} (pos : 0 ≤ b)
    (h : ∀ g, fixed g p True ≤ .ofReal b + fixed g p' True) : (Env.random ν).Pr p ≤ b + (Env.random ν).Pr p' := by
  have := (Hop.fixes Unit Empty Unit Z Unit (fun _ => Unit) V ν (pure ((), ())) (fun e => e.elim)
    (fun _ _ => pure true) fun _ => pure ()).2.2 ((fun a => decide a) <$> p) (pure false) ((fun a => decide a) <$> p') 0 (.ofReal b)
    ENNReal.zero_ne_top ENNReal.ofReal_ne_top fun g => by
      rw [Hop.fixed_map, Hop.fixed_map, decided, decided, zero_mul, zero_add, add_comm]; exact h g
  rw [add_comm]
  simpa [lazy_map, decided, Env.Pr, Out.law_random, lazy_pure, pos] using this
theorem random_mono [∀ z, Countable (V z)] {p p' : Prog Z V Prop} (h : ∀ g, fixed g p True ≤ fixed g p' True) :
    (Env.random ν).Pr p ≤ (Env.random ν).Pr p' := by
  simpa using most_beside ν le_rfl fun g => (h g).trans le_add_self
/-- A program whose result follows from a draw. -/
theorem fixed_draw (q : PMF β) {f : β → Prog Z V Prop} {P : β → Prop}
    (h : ∀ u, Sure g (f u) fun x => x → P u) : fixed g (sample q >>= f) True ≤ q.map P True := by
  refine le_of_le_of_eq (Reuse.fixed_mono (f' := fun u => pure (P u)) (sure_all _ fun u => ?_)) ?_
  · by_cases e : P u
    · rw [fixed_one (p := pure (P u)) e]; exact PMF.coe_le_one ..
    · exact (fixed_zero ((h u).mono fun _ v x => e (v x))).trans_le zero_le
  · rw [bind_pure_comp, Hop.fixed_map, Proof.Text.fixed_sample]
/-- A draw that the first part does not read may come after it. -/
theorem fixed_late {γ : Type} (q : PMF β) (p : Prog Z V α) (f : β → α → Prog Z V γ) :
    fixed g (sample q >>= fun u => p >>= f u) = fixed g (p >>= fun a => sample q >>= fun u => f u a) := by
  simp only [Hop.fixed_bind, Proof.Text.fixed_sample]
  exact PMF.bind_comm ..

/-! ## A cell that is read late -/
/-- The call at z₀ is answered by v. -/
def plant (z₀ : Z) (v : V z₀) (z : Z) : Prog Z V (V z) := if h : z₀ = z then pure (h ▸ v) else call z
theorem lazy_set (z₀ : Z) (v : V z₀) (p : Prog Z V α) (T : Tab V) :
    lazy ν p (update T z₀ (some v)) = lazy ν (p.via (plant z₀ v)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask z k ih =>
    show _ = lazy ν (plant z₀ v z >>= fun r => (k r).via (plant z₀ v)) T
    by_cases e : z₀ = z
    · subst e
      rw [lazy, update_self, plant, dif_pos rfl]
      exact ih v T
    · rw [lazy, update_of_ne (Ne.symm e), plant, dif_neg e]
      show _ = lazy ν (.ask z _) T
      rw [lazy]
      cases T z with
      | some w => exact ih w T
      | none => exact congrArg (ν z).bind (funext fun w => by rw [update_comm e]; exact ih w _)
theorem lazy_early (z₀ : Z) (p : Prog Z V α) (T : Tab V) (h : T z₀ = none) :
    lazy ν p T = (ν z₀).bind fun v => lazy ν p (update T z₀ (some v)) := by
  induction p generalizing T with
  | ret a => exact (PMF.bind_const ..).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b T h)).trans (PMF.bind_comm ..)
  | ask z k ih =>
    by_cases e : z = z₀
    · subst e
      simp only [lazy, h, update_self]
    · simp only [lazy, update_of_ne e]
      cases T z with
      | some w => exact ih w T h
      | none =>
        refine (congrArg _ (funext fun w => ih w _ ((update_of_ne (Ne.symm e) ..).trans h))).trans ((PMF.bind_comm ..).trans ?_)
        exact congrArg _ (funext fun v => congrArg _ (funext fun w => by rw [update_comm e]))
theorem lazy_late {K : Z → Prop} {p : Prog Z V α} (early : Only (¬ K ·) p) (z : α → Z) (hz : ∀ a, K (z a)) (f : α → Prog Z V β)
    (T : Tab V) (new : ∀ z, K z → T z = none) :
    lazy ν (p >>= f) T = lazy ν (p >>= fun a => sample (ν (z a)) >>= fun v => (f a).via (plant (z a) v)) T := by
  induction p generalizing T with
  | ret a => exact (lazy_early ν _ _ T (new _ (hz a))).trans (congrArg _ (funext fun v => lazy_set ..))
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (early b) T new)
  | ask y k ih =>
    show lazy ν (.ask y _) T = lazy ν (.ask y _) T
    simp only [lazy]
    cases T y with
    | some w => exact ih w (early.2 w) T new
    | none => exact congrArg (ν y).bind (funext fun w => ih w (early.2 w) (update T y (some w)) fun x m =>
        (update_of_ne (fun e : x = y => early.1 (e ▸ m)) ..).trans (new x m))
theorem fixed_plant (z₀ : Z) (v : V z₀) (p : Prog Z V α) : fixed g (p.via (plant z₀ v)) = fixed (update g z₀ v) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih =>
    show fixed g (plant z₀ v z >>= fun r => (k r).via (plant z₀ v)) = _
    by_cases e : z₀ = z
    · subst e
      rw [fixed, update_self, plant, dif_pos rfl]
      exact ih v
    · rw [fixed, update_of_ne (Ne.symm e), plant, dif_neg e]
      exact ih _
/-- If the first part reads no cell of K, the cell z a is fresh for the second part. -/
theorem fresh_most [∀ z, Countable (V z)] {K : Z → Prop} {p : Prog Z V α} (early : Only (¬ K ·) p) (z : α → Z) (hz : ∀ a, K (z a))
    {f f' : α → Prog Z V Prop} {b : ℝ} (pos : 0 ≤ b) (h : ∀ g, Sure g p fun a =>
      ((ν (z a)).bind fun v => fixed (update g (z a) v) (f a)) True ≤ .ofReal b + fixed g (f' a) True) :
    (Env.random ν).Pr (p >>= f) ≤ b + (Env.random ν).Pr (p >>= f') := by
  rw [Env.Pr, Out.law_random, lazy_late ν early z hz f _ fun _ _ => rfl, ← Out.law_random]
  refine most_beside ν pos fun g => Builds.fixed_most ((h g).mono fun a u => le_of_eq_of_le ?_ u)
  simp only [Hop.fixed_bind, Proof.Text.fixed_sample, fixed_plant]
end

/-! ## The calls of a step -/
variable {E : Evaluator} {Q' β γ : Type} {R : Q' → Type} {n : ℕ} {P : Q' → Prop}
theorem only_listed {L : Fin n → Option β} {f : Fin n → β → Prog Q' R γ} (h : ∀ a v, Only P (f a v)) : Only P (forEach L f) :=
  only_each fun a => by cases L a; exacts [trivial, (h a _).map]
theorem only_pick {H : Bytes → Prog Q' R Out} (h : ∀ y, Only P (H y)) (A μ w) : Only P (pick H A μ w) := by
  unfold pick firstPick
  exact Only.bind (only_each fun _ => h _) fun _ => Only.bind (only_each fun _ => (h _).map) fun _ => trivial
theorem only_pure (a : β) : Only P (pure a : Prog Q' R β) := trivial
/-- The signing round that an input starts, or 0. -/
def stage : Input → ℕ | .sign .. => 1 | .keys _ => 2 | .values _ => 3 | _ => 0
/-- Each call of a step meets P, if this holds for the acts that the input can reach. -/
theorem only_step {X : Acts R E} {x : Input} (label : ∀ z, Only P (X.oracle (.label z))) (shake : ∀ y, Only P (X.shake y))
    (hash : ∀ y, Only P (X.hash y)) (commit : ∀ t u d, Only P (X.commit t u d)) (reveal : ∀ t d L o, Only P (X.reveal t d L o))
    (test : ∀ d j c o, Only P (X.test d j c o)) (body : ∀ t L y, Only P (X.body t L y))
    (key : stage x = 1 → ∀ y c m W, Only P (X.key y c m W)) (value : stage x = 2 → ∀ y c r o, Only P (X.value y c r o))
    (response : stage x = 3 → ∀ y z m, Only P (X.response y z m)) (s : State E) (r : ℕ) : Only P (step X s r x) := by
  have toss (t d L o) : Only P (X.toss t d L o) :=
    (only_each fun _ => Only.ite (test ..) (only_pure _)).bind fun _ => Only.ite (label _).map (only_pure _)
  have tell (h : stage x = 2) (p v a y) : Only P (X.tell p v a y) := (hash _).bind fun _ => value h ..
  have close (h : stage x = 3) (p d I μ v a y) : Only P (X.close p d I μ v a y) := by
    obtain ⟨⟨⟨_, _⟩, _, _⟩, _⟩ := y
    exact (hash _).bind fun _ => (only_each fun _ => hash _).bind fun _ => (hash _).bind fun _ => (hash _).bind fun _ =>
      (response h ..).map
  unfold step
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine Only.ite ?_ ?_
    | with_reducible exact toss ..
    | with_reducible exact tell rfl ..
    | with_reducible exact close rfl ..
    | with_reducible exact key rfl ..
    | with_reducible exact hash _
    | with_reducible exact label _
    | with_reducible exact commit ..
    | with_reducible exact reveal ..
    | with_reducible exact body ..
    | with_reducible exact only_digest shake ..
    | with_reducible exact only_pick shake ..
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine only_listed fun _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_mapM (fun _ => ?_) _
    | split
    | exact trivial
    | exact fun _ => trivial
section
variable {P : Call E → Prop} (p : Secrets)
theorem only_pad {S m x} (h : ∀ j, P (.prf j (.pad (min p.id j) (max p.id j) m x))) : Only P (pad (E := E) p S m x) :=
  (only_each fun j => by split_ifs; exacts [only_call (h j), trivial]).map
/-- The party's own step, where P holds for all calls but those that bad names. -/
theorem only_own {x : Input} {φ} (ora : ∀ z, (∀ id k r, z ≠ .inl (.inner (.inl (.last id k r)))) → P (.oracle z))
    (last : stage x = 3 → ∀ z, P (.oracle z)) (hash : ∀ y, P (.hash y)) (opener : ∀ j u c, P (.prf j (.coins j u .opener c)))
    (prf : ∀ m, (m = .key → stage x = 1) → (m = .value → stage x = 2) → (m = .lock ∨ m = .response → stage x = 3) →
      (∀ j i k c, P (.prf j (.pad i k m c))) ∧ ∀ j u c, P (.prf j (.coins j u (.noise m) c))) (s : State E) (r : ℕ) :
    Only P (step { Acts.own p with fits := φ } s r x) := by
  refine only_step (fun _ => only_call (ora _ fun _ _ _ e => by cases e)) (fun _ => only_call (ora _ fun _ _ _ e => by cases e)) (fun _ => only_call (hash _))
    (fun _ _ _ => (only_call (opener ..)).bind fun _ => (only_call (ora _ fun _ _ _ e => by cases e)).map) (fun _ _ _ _ => only_pure _)
    (fun _ _ _ _ => (only_call (ora _ fun _ _ _ e => by cases e)).map) (fun _ _ _ => ?_) (fun h _ _ _ _ => ?_) (fun h _ _ _ _ => ?_) (fun h _ _ _ => ?_) s r
  · have := prf .w nofun nofun (by simp)
    exact (only_call (this.2 ..)).bind fun _ => (only_pad p fun _ => this.1 ..).map
  · have := prf .key (fun _ => h) nofun (by simp)
    exact (only_call (this.2 ..)).bind fun _ => (only_pad p fun _ => this.1 ..).map
  · have := prf .value nofun (fun _ => h) (by simp)
    exact (only_call (this.2 ..)).bind fun _ => (only_pad p fun _ => this.1 ..).map
  · have a := prf .lock nofun nofun fun _ => h
    have b := prf .response nofun nofun fun _ => h
    dsimp only [Acts.own]
    unfold matrices
    with_reducible
      refine Only.bind (Only.bind (only_each fun _ => ?_) fun _ => Only.bind ?_ fun _ => only_pure _) fun _ =>
        Only.bind ?_ fun _ => Only.bind ?_ fun _ => (only_pad p fun _ => a.1 ..).bind fun _ =>
        (only_pad p fun _ => b.1 ..).bind fun _ => only_pure _
    exacts [only_call (last h _), only_call (last h _), only_call (a.2 ..), only_call (b.2 ..)]
end

/-! ## Moves of a coordinator -/
variable {F : Primitives E} {T N : ℕ} {α : Type} {K : Input → Prop} {O : Oracle → Prop}
  {st st' : State E → ℕ → Input → Code E (Output × State E)}
variable (F T N K O) in
/-- The move calls an oracle of O, or gives a party an input of K. -/
def Within : Move (scheme F T N) → Prop
  | .oracle z => O z
  | .step _ _ x => ∀ p, ∀ y ∈ input p x, K y
  | _ => True
/-- Steps that agree on the inputs of K give one run. -/
theorem serve_same (same : ∀ s r x, K x → st s r x = st' s r x) {p : Player F T N α} (h : Only (Within F T N K O) p) (w) :
    p.serve (answerWith F T N st) w = p.serve (answerWith F T N st') w := h.serve_eq (fun x w u => by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rfl
  · simp only [answerWith]
    cases e : input (w.state i : State E).secrets x with
    | none => rfl
    | some y => simp only [Option.elim]; rw [same (w.state i) r y (u _ _ e)]
  · rfl
  · rfl) w
/-- The oracles that such a run calls. -/
theorem only_serve (calls : ∀ s r x, K x → Only (fun | .oracle z => O z | _ => True) (st s r x)) {p : Player F T N α}
    (h : Only (Within F T N K O) p) (w) : Only O (p.serve (answerWith F T N st) w) := by
  induction p generalizing w with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b) w
  | ask x k ih =>
    refine Only.bind (p := answerWith F T N st x w) ?_ fun r => ih r.1 (h.2 _) r.2
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact ⟨h.1, fun _ => trivial⟩
    · refine Only.ite (Only.map ?_) (only_pure _)
      cases e : input (w.state i : State E).secrets x with
      | none => trivial
      | some y => exact (calls _ _ _ (h.1 _ _ e)).via (by rintro (_ | _ | _) u; exacts [only_call u, trivial, trivial])
    · trivial
    · exact x.elim
theorem within_rounds {run x} (h : ∀ j p, ∀ y ∈ input p (x j), K y) (l) : Only (Within F T N K O) (rounds F T N run x l) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact ⟨h j, fun _ => ih.bind fun _ => trivial⟩
theorem within_round {run x} (h : ∀ p, ∀ y ∈ input p x, K y) (l) : Only (Within F T N K O) (round F T N run x l) :=
  within_rounds (fun _ => h) l
theorem within_messages {run} {y : Party → Input} (h : ∀ j, K (y j)) (l) :
    Only (Within F T N K O) (rounds F T N run (fun j => .inr (y j)) l) :=
  within_rounds (fun j _ _ e => by have := h j; generalize y j = z at e this; cases z <;> cases e <;> exact this) l
theorem within_message {run} {y : Input} (h : K y) (l) : Only (Within F T N K O) (round F T N run (.inr y) l) :=
  within_messages (fun _ => h) l
theorem within_start {run t} (h : K (.start t)) (l) : Only (Within F T N K O) (round F T N run (.inl (.other (.inl t))) l) :=
  within_round (fun _ _ e => by cases e; exact h) l
theorem within_sign {run k S msg rid I} (h : K (.sign S rid I msg)) (l) :
    Only (Within F T N K O) (round F T N run (.inl (.sign ⟨k, S, msg, .inr (rid, I)⟩)) l) :=
  within_round (fun _ _ e => by
    simp only [input, Option.mem_def] at e
    split_ifs at e
    cases e; exact h) l
variable (early : ∀ x, stage x = 0 → K x) (hash : ∀ y, O (.inl (.inner (.inl (.H y)))))
include early in
theorem within_gather (t) : Only (Within F T N K O) (gather F T N t) :=
  ((within_start (early _ rfl) _).bind fun _ => (within_message (early _ rfl) _).map).bind fun _ =>
    (within_message (early _ rfl) _).map
include early in
theorem within_prepare (t) : Only (Within F T N K O) (prepare F T N t) :=
  (within_gather early t).bind fun _ => (within_message (early _ rfl) _).map
theorem within_opening (first : ∀ x, stage x = 1 → K x) (pk t rid I msg) : Only (Within F T N K O) (opening F T N pk t rid I msg) :=
  (within_sign (first _ rfl) _).map
include hash in
theorem within_shake (y) : Only (Within F T N K O) (shake F T N y) := ⟨hash y, fun _ => trivial⟩
include hash in
theorem within_offset (A μ w) : Only (Within F T N K O) (pickOffset F T N A μ w) := by
  unfold pickOffset
  with_reducible refine Only.bind (only_each fun _ => ?_) fun _ => Only.bind (only_each fun _ => Only.map ?_) fun _ => only_pure _
  exacts [within_shake hash _, within_shake hash _]
include hash in
theorem within_telling (second : ∀ x, stage x = 2 → K x) (table t rid W k msg) :
    Only (Within F T N K O) (telling F T N table t rid W k msg) :=
  (only_digest (within_shake hash) ..).bind fun _ => (only_listed fun _ _ => (within_offset hash ..).map).bind fun _ =>
    (within_message (second _ rfl) _).bind fun _ => only_pure _
include hash in
theorem within_first (soon : ∀ x, stage x ≠ 3 → K x) (table t I msg lie) :
    Only (Within F T N K O) (firstRounds F T N table t I msg lie) :=
  (within_prepare (fun _ e => soon _ (by omega)) t).bind fun _ => (within_opening (fun _ e => soon _ (by omega)) ..).bind fun _ =>
    within_telling hash (fun _ e => soon _ (by omega)) ..

/-! ## Counts of moves -/
open Graupel.Reuse (Few few_call few_pure few_each few_ite few_elim)
theorem few_asks {p : Prog Oracle Oracle.Ans α} (h : Few p n) : Few (asks F T N p) n := h.via fun _ => few_call _
theorem few_rounds {run x} (S : Finset Party) : Few (rounds F T N run x S.toList) 128 := by
  have each (l : List Party) : Few (rounds F T N run x l) l.length := by
    induction l with
    | nil => trivial
    | cons j l ih => exact ((few_call _).bind fun _ => ih.bind (m := 0) fun _ => few_pure _).mono (by simp only [List.length_cons]; omega)
  exact (each _).mono (by simpa using card_le_univ S)
theorem few_gather {t} : Few (gather F T N t) 384 :=
  ((few_rounds _).bind fun _ => (few_rounds _).map).bind fun _ => (few_rounds _).map
theorem few_prepare {t} : Few (prepare F T N t) 512 := few_gather.bind fun _ => (few_rounds _).map
theorem few_opening {pk t rid I msg} : Few (opening F T N pk t rid I msg) 128 := (few_rounds _).map
theorem few_offset {A μ w} : Few (pickOffset F T N A μ w) 32 := by
  refine Few.mono (n := 16 * 1 + (16 * 1 + 0)) ?_ (by decide)
  delta pickOffset
  with_reducible refine Few.bind (few_each fun _ => ?_) fun _ => Few.bind (few_each fun _ => Few.map ?_) fun _ => few_pure _
  exacts [few_call _, few_call _]
theorem few_digest {pk msg} : Few (digest (shake F T N) pk msg) 2 := ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem few_telling {table t rid W k msg} : Few (telling F T N table t rid W k msg) 1922 :=
  few_digest.bind fun _ => (few_each (n := 32) fun _ => few_elim (few_pure _) fun _ => few_offset.map.map).bind fun _ =>
    (few_rounds _).bind (m := 0) fun _ => few_pure _
theorem few_first {table t I msg lie} : Few (firstRounds F T N table t I msg lie) 2562 :=
  few_prepare.bind fun _ => few_opening.bind fun _ => few_telling
theorem few_closing {r l lie} : Few (closing F T N r l lie) 128 := few_rounds _
end Graupel.Flat.Witness
