import Rep3.EndToEnd.SetUp
/-! One real instance against one instance of the distinguisher. The string `x` that the party `hid` sends its predecessor is unseen,
and is not needed until all honest parties have joined. -/
namespace Faest.Rep3.E2E.Ctr
open SetUp
variable (D : Scenario) (M : Simulation D.C)

def hid : Party := D.corrupt.getD 0 + 2

theorem hid_honest : D.corrupt ≠ some (hid D) ∧ D.corrupt ≠ some (hid D + 2) := by
  unfold hid; cases D.corrupt with
  | none => exact ⟨nofun, nofun⟩
  | some c => revert c; decide

def log (m : Move D.C) (I : Instance D.C) : Instance D.C := { I with history := I.history ++ [m.action] }

def enter (i : Party) (f : Seed × Seed) (m : Move D.C) (I : Instance D.C) : Instance D.C :=
  ⟨I.history ++ [m.action], fun j => if j = i then f else I.fresh j, fun j => if j = i then m.pk else I.pk j, I.stream⟩

def streamOf (job : Job) (f : Party → Seed × Seed) (x : Seed) : Stream :=
  (bvOfFn (M.length job) (ctrStream D.counter (x ^^^ (f (hid D + 2)).2))).getLsbD

def close (job : Job) (I : Instance D.C) (x : Seed) : Instance D.C := { I with stream := some (streamOf D M job I.fresh x) }

def newcomer (m : Move D.C) (I : Instance D.C) : Option Party :=
  match m.action with
  | .join i _ _ => if D.corrupt = some i ∨ (joined I.history i).isSome then none else some i
  | _ => none

def viewOf (job : Job) (I : Instance D.C) : View Result :=
  I.stream.elim (D.setUpView I) fun σ => (D.setting I).real (fun i => D.protocol job (I.pk i) i) σ I.history

/-- A move of the distinguisher, if `p` is a value of `x` that was drawn early. -/
noncomputable def step (m : Move D.C) (I : Instance D.C) (p : Option Seed) (K : Instance D.C → Option Seed → Rat) : Rat :=
  (newcomer D m I).elim (K (log D m I) p) fun i => avg fun a : Seed => avg fun b : Seed =>
    if allJoined D.corrupt (I.history ++ [m.action]) then avg fun x : Seed => K (close D M m.job (enter D i (a, b) m I) (p.getD x)) none
    else K (enter D i (a, b) m I) p

noncomputable def realStep (m : Move D.C) (N : Net Result) (K : Net Result → Rat) : Rat :=
  avg fun a : Seed => avg fun b : Seed =>
    K (act D.corrupt ((D.protocol m.job m.pk).start (fun _ => ctrStream D.counter) (a, b)) N m.action)

theorem rotate (F : Seed → Seed → Seed → Rat) :
    (avg fun a => avg fun b => avg fun x => F x a b) = avg fun x => avg fun a => avg fun b => F x a b :=
  (avg_congr fun _ => avg_comm _).trans (avg_comm _)

theorem step_avg (m I p) (K : Seed → Instance D.C → Option Seed → Rat) :
    step D M m I p (fun I p => avg fun x => K x I p) = avg fun x => step D M m I p (K x) := by
  unfold step
  cases newcomer D m I with
  | none => rfl
  | some i =>
    simp only [Option.elim_some]
    refine Eq.trans (avg_congr fun a => avg_congr fun b => ?_) (rotate _)
    split
    · exact avg_comm _
    · rfl

theorem step_defer (m I) {K : Instance D.C → Option Seed → Rat} (h : ∀ I, K I none = avg fun x => K I (some x)) :
    step D M m I none K = avg fun x => step D M m I (some x) K := by
  unfold step
  cases newcomer D m I with
  | none => exact h _
  | some i =>
    simp only [Option.elim_some]
    refine Eq.trans (avg_congr fun a => avg_congr fun b => ?_) (rotate _)
    split
    · simp only [Option.getD_some, Option.getD_none, avg_const]
    · exact h _

def withX (f : Party → Seed × Seed) (x : Seed) (i : Party) : Seed × Seed := (if i = hid D then x else (f i).1, (f i).2)

def code (job : Job) (I : Instance D.C) (x : Seed) (i : Party) : Bits → Bits → Proc Result :=
  (D.protocol job (I.pk i)).start (fun _ => ctrStream D.counter) (withX D I.fresh x i) i

def Rel (job : Job) (N : Net Result) (I : Instance D.C) (p : Option Seed) : Prop :=
  ∃ x, N = netAfter D.corrupt (code D job I x) I.history ∧
    if allJoined D.corrupt I.history then job.Proper ∧ I.stream = some (streamOf D M job I.fresh x)
    else I.stream = none ∧ p = if (joined I.history (hid D)).isSome then some x else none

variable {D M}

theorem rel_start (job) : Rel D M job {} {} none :=
  ⟨0, rfl, (ite_eq_right fun h : allJoined D.corrupt [] = true => Bool.false_ne_true (allJoined_iff.1 h _ (hid_honest D).1)).mpr ⟨rfl, rfl⟩⟩

theorem Rel.view {job N I p} (r : Rel D M job N I p) (reads : ∀ pk, job.Proper → (D.protocol job pk).Reads (M.length job)) :
    N.view D.corrupt = viewOf D job I := by
  obtain ⟨x, rfl, r⟩ := r
  obtain ⟨h1, h2⟩ := hid_honest D
  have hf (i j) (e : D.corrupt = some j) : string (withX D I.fresh x) i j = string I.fresh i j := by
    unfold string withX; split
    next y => exact ite_eq_right fun z => h2 (by rw [e, y, z])
    next => rfl
  split at r
  case isFalse e =>
    rw [viewOf, r.1]
    exact view_congr (π := fun i => D.protocol job (I.pk i) i) hf fun y => absurd y e
  rw [viewOf, r.2]
  refine view_congr (π := fun i => D.protocol job (I.pk i) i) hf fun _ i ident input a a' b b' _ ha hb => ?_
  refine reads _ r.1 _ _ _ _ _ _ _ fun n hn => ?_
  obtain ⟨f1, f2⟩ := (by decide : ∀ i : Party, i ≠ i + 2 + 2 ∧ i + 1 + 2 = i) i
  simp only [Received, string, ite_eq_right f1, f2, ite_true, withX, Scenario.setting] at ha hb
  simp only [Setting.streams, show (D.setting I).hidden = hid D from rfl, withX]
  constructor
  · by_cases e : i = hid D
    · subst e; rw [ite_eq_right h2] at ha
      simp [streamOf, hn, ha.1]
    · have : a = a' := by split at ha <;> simp only [ha]
      simp only [ite_eq_right e, this]; rfl
  · by_cases e : i + 1 = hid D
    · rw [e] at f2; rw [e, ite_eq_right h1, ite_eq_left rfl] at hb
      simp [streamOf, hn, hb.1, e, f2, BitVec.xor_comm]
    · have : b = b' := by rw [ite_eq_right e] at hb; split at hb <;> simp only [hb]
      simp only [ite_eq_right e, this]; rfl

/-- A move in which no honest party joins for the first time. -/
theorem Rel.log {m : Move D.C} {N I p} (r : Rel D M m.job N I p) (e : newcomer D m I = none) (k) :
    Rel D M m.job (act D.corrupt k N m.action) (log D m I) p := by
  obtain ⟨x, rfl, r⟩ := r
  have idle {i a b} (h : m.action = .join i a b) : D.corrupt = some i ∨ (joined I.history i).isSome = true :=
    Decidable.byContradiction fun n => by simp only [newcomer, h, ite_eq_right n] at e; cases e
  have same (j) (hj : D.corrupt ≠ some j) : (joined (I.history ++ [m.action]) j).isSome = (joined I.history j).isSome := by
    cases h : m.action with
    | join i a b =>
      by_cases y : i = j
      · subst y; simp [(idle h).resolve_left hj]
      · simp [y]
    | _ => simp
  have all : allJoined D.corrupt (I.history ++ [m.action]) = allJoined D.corrupt I.history := by
    rw [Bool.eq_iff_iff, allJoined_iff, allJoined_iff]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [same j hj]
  refine ⟨x, Eq.trans ?_ (netAfter_snoc _ (code D m.job I x) _ _).symm, ?_⟩
  · cases h : m.action with
    | join i a b => simp only [act, join_idle _ (idle h)]
    | _ => rfl
  · simp only [Ctr.log, all, same _ (hid_honest D).1]; exact r

theorem step_real {m : Move D.C} {N I p} (r : Rel D M m.job N I p) (proper : ∀ i a b, m.action = .join i a b → m.job.Proper)
    {K : Instance D.C → Option Seed → Rat} {K' : Net Result → Rat} (defer : ∀ I, K I none = avg fun x => K I (some x))
    (next : ∀ N I p, Rel D M m.job N I p → K' N = K I p) : realStep D m N K' = step D M m I p K := by
  cases e : newcomer D m I with
  | none => simp only [realStep, step, e, Option.elim_none, next _ _ _ (r.log e _), avg_const]
  | some i =>
  obtain ⟨ident, input, hm, hc, hj⟩ : ∃ a b, m.action = .join i a b ∧ D.corrupt ≠ some i ∧ ¬ (joined I.history i).isSome = true := by
    unfold newcomer at e; split at e
    next a b hm =>
      split at e
      next => cases e
      next n => cases e; exact ⟨a, b, hm, n ∘ .inl, n ∘ .inr⟩
    next => cases e
  obtain ⟨x, rfl, r⟩ := r
  rw [ite_eq_right fun h => hj (allJoined_iff.1 h i hc)] at r
  have key (x' a b : Seed) (p' : Option Seed) (hx : i ≠ hid D → x' = x)
      (hp : p' = if (joined (I.history ++ [m.action]) (hid D)).isSome then some x' else none) :
      K' (act D.corrupt ((D.protocol m.job m.pk).start (fun _ => ctrStream D.counter) (if i = hid D then x' else a, b))
        (netAfter D.corrupt (code D m.job I x) I.history) m.action) =
      if allJoined D.corrupt (I.history ++ [m.action]) then
        avg fun y : Seed => K (close D M m.job (enter D i (a, b) m I) (p'.getD y)) none
      else K (enter D i (a, b) m I) p' := by
    have net : act D.corrupt ((D.protocol m.job m.pk).start (fun _ => ctrStream D.counter) (if i = hid D then x' else a, b))
        (netAfter D.corrupt (code D m.job I x) I.history) m.action =
        netAfter D.corrupt (code D m.job (enter D i (a, b) m I) x') (I.history ++ [m.action]) := by
      rw [netAfter_snoc, netAfter_congr (code := code D m.job I x) (code' := code D m.job (enter D i (a, b) m I) x') fun j _ y => ?_]
      · simp only [hm, act, code, enter, withX, ite_true]
      · have n : j ≠ i := fun z => hj (z ▸ y)
        simp only [code, enter, withX, ite_eq_right n]
        split
        next z => rw [hx (z ▸ n.symm)]
        next => rfl
    rw [net]; split
    next y =>
      rw [hp, ite_eq_left (allJoined_iff.1 y _ (hid_honest D).1)]
      simp only [Option.getD_some, avg_const]
      exact next _ _ _ ⟨x', rfl, (ite_eq_left y).mpr ⟨proper _ _ _ hm, rfl⟩⟩
    next y => exact next _ _ _ ⟨x', rfl, (ite_eq_right y).mpr ⟨r.1, hp⟩⟩
  by_cases hi : i = hid D
  · rw [r.2, ← hi, ite_eq_right hj, step_defer D M m I defer]
    refine avg_congr fun x' => ?_
    simp only [step, e, Option.elim_some]
    refine (avg_const (α := Seed) _).symm.trans (avg_congr fun a => avg_congr fun b => ?_)
    rw [← key x' a b (some x') (absurd hi) (by simp [hm, hi]), ite_eq_left hi]
  · simp only [step, e, Option.elim_some]
    refine avg_congr fun a => avg_congr fun b => ?_
    rw [← key x a b p (fun _ => rfl) (by simp only [hm, joined_join, ite_eq_right hi, Option.or_none]; exact r.2), ite_eq_right hi]

end Faest.Rep3.E2E.Ctr
