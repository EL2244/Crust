import Pingo.Powers.Proof.Defs
/-! The ideal world as one host. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}

variable (G) in
/-- The state of the ideal world. -/
abbrev Both := G.Sim × G.Func × Tb G

/-- The functionality after *pass* or *fail*. -/
def judge (s : G.Func) (i : G.Party) (ν : G.Nonce) (y : Option G.Named) : G.Func :=
  match s.runs i ν with
  | .live _ j v =>
    match s.pools v.pid, y with
    | some P, some y =>
      if ∀ l, Honest P.lay l → P.lay.S l ∈ P.started then { s with
        runs := s.runs.set i ν (.passed v.pid (issued P.lay s.secrets v.pid (P.named.getD y) j))
        pools := update s.pools v.pid (some { P with named := some (P.named.getD y) }) }
      else { s with runs := s.runs.set i ν .stopped }
    | _, _ => { s with runs := s.runs.set i ν .stopped }
  | _ => s

/-- The pool of a name at a start. -/
def poolOf (φ : G.Func) (L : G.Lay) (pid : G.Dg) : G.Pool := (φ.pools pid).getD ⟨L, ∅, none⟩

/-- The functionality after a start. -/
def begun (φ : G.Func) (i : G.Party) (ν : G.Nonce) (L : G.Lay) (j : Fin G.T) (pid : G.Dg) : G.Func :=
  { φ with
    runs := φ.runs.set i ν (.live L j ⟨pid, []⟩)
    pools := update φ.pools pid (some { poolOf φ L pid with started := insert i (poolOf φ L pid).started }) }

/-- The ideal world. -/
def host : (c : G.Call) → Both G → PMF (Call.Ans G c × Both G)
  | .hash z, t => (ro (Hash.law G) z t.2.2).map fun r => (r.1, t.1, t.2.1, r.2)
  | .fix k, t => .pure ((), { t.1 with known := some (t.1.known.getD k) },
      { t.2.1 with known := some (t.2.1.known.getD k.secrets) }, t.2.2)
  | .draw i, t =>
    if i ∉ G.corrupt ∧ t.2.1.known.isSome then (unif G.Nonce).map fun ν => (some ν, t.1,
      { t.2.1 with runs := if t.2.1.runs i ν = .unused then t.2.1.runs.set i ν .drawn else t.2.1.runs }, t.2.2)
    else .pure (none, t)
  | .start i ν x, t =>
    if t.2.1.runs i ν = .drawn then
      match opens i ν x with
      | none => .pure (none, t.1, { t.2.1 with runs := t.2.1.runs.set i ν .stopped }, t.2.2)
      | some (L, j) => (ro (Hash.law G) (.name x) t.2.2).bind fun r =>
        (t.1.log.send t.1.table L j ⟨r.1, []⟩).map fun o =>
          (some (r.1, o.1), { t.1 with runs := t.1.runs.set i ν (.live L j ⟨r.1, []⟩), log := o.2 },
            begun t.2.1 i ν L j r.1, r.2)
    else .pure (none, t)
  | .reply i ν e, t =>
    match t.1.runs i ν with
    | .live L j v =>
      if v.len < 31 then (lawWith (ro (Hash.law G)) (advance call L v e) t.2.2).bind fun r =>
        match r.1 with
        | none => .pure (.stop, { t.1 with runs := t.1.runs.set i ν .stopped }, t.2.1, r.2)
        | some v' => (t.1.log.send t.1.table L j v').map fun o =>
          (o.1, { t.1 with runs := t.1.runs.set i ν (.live L j v'), log := o.2 }, t.2.1, r.2)
      else .pure (.stop, t)
    | _ => .pure (.stop, t)
  | .verdict i ν y, t =>
    match t.1.runs i ν with
    | .live L j v =>
      if v.len < 31 then .pure ((), t) else
        .pure ((), { t.1 with runs := t.1.runs.set i ν .stopped },
          judge t.2.1 i ν (if t.1.log.Passes t.1.table L j v y then some (named L v (mix t.1.own t.1.table)) else none), t.2.2)
    | _ => .pure ((), t)
  | .result i ν, t => .pure ((t.2.1.runs i ν).output, t)
  | .pieces A pid, t => .pure (if t.2.1.runs.Passed pid then some fun p => t.2.1.secrets (pid, p) A else none, t)
  | .plain A x, t => (ro (Hash.law G) (.name x) t.2.2).map fun r =>
    (if t.2.1.known.isSome ∧ G.parse x = none then some (t.2.1.secrets (r.1, none) A) else none, t.1, t.2.1, r.2)

theorem func_answer (c : G.FCall) (φ : G.Func) (T : Tb G) : G.func.answer c (φ, T) =
    (lawWith (ro (Hash.law G)) (functionality c φ) T).map fun r => (r.1.1, r.1.2, r.2) := rfl

theorem func_hash (z : G.Hash) (φ : G.Func) (T : Tb G) : G.func.answer (.hash z) (φ, T) =
    (ro (Hash.law G) z T).map fun r => (r.1, φ, r.2) :=
  ext_mean fun _ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans ((mean_congr _ fun _ _ => mean_pure _ _).trans
    (mean_map _ _ _).symm))

theorem func_plain (A : G.Group) (x : G.Name) (φ : G.Func) (T : Tb G) : G.func.answer (.plain A x) (φ, T) =
    (ro (Hash.law G) (.name x) T).map fun r =>
      (if φ.known.isSome ∧ G.parse x = none then some (φ.secrets (r.1, none) A) else none, φ, r.2) := by
  refine ext_mean fun ψ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm))
  exact mean_congr _ fun _ _ => (mean_pure _ _).trans (congrArg ψ (Prod.ext (@if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl) rfl))

theorem func_judge (i ν y) (φ : G.Func) (T : Tb G) : G.func.answer (.judge i ν y) (φ, T) =
    .pure ((), judge φ i ν y, T) := by
  rw [func_answer]
  simp only [functionality, judge]
  cases φ.runs i ν with
  | live L j v =>
    simp only
    cases φ.pools v.pid with
    | none => exact PMF.pure_map _ _
    | some P =>
      cases y with
      | none => exact PMF.pure_map _ _
      | some y => simp only; split_ifs <;> exact PMF.pure_map _ _
  | _ => exact PMF.pure_map _ _

theorem func_advance (L : G.Lay) (v : G.View) (e : G.Str) (φ : G.Func) (T : Tb G) :
    lawWith G.func.answer (advance (fun z => call (FCall.hash z)) L v e) (φ, T) =
      (lawWith (ro (Hash.law G)) (advance call L v e) T).map fun r => (r.1, φ, r.2) := by
  unfold advance
  cases G.read L (v.len + 1) e with
  | none => exact (PMF.pure_map (fun r : Option G.View × Tb G => (r.1, φ, r.2)) (none, T)).symm
  | some m =>
    refine ext_mean fun ψ => (mean_bind _ _ _).trans ?_
    refine Eq.trans ?_ ((mean_map _ _ _).trans (mean_bind _ _ _)).symm
    refine (congrArg (mean · _) (func_hash _ φ T)).trans ((mean_map _ _ _).trans ?_)
    exact mean_congr _ fun _ _ => Eq.symm ((mean_pure _ _).trans (mean_pure _ ψ).symm)

theorem func_start (i ν x) (φ : G.Func) (T : Tb G) : G.func.answer (.start i ν x) (φ, T) =
    if φ.runs i ν = .drawn then
      match opens i ν x with
      | none => .pure (none, { φ with runs := φ.runs.set i ν .stopped }, T)
      | some (L, j) => (ro (Hash.law G) (.name x) T).map fun r => (some r.1, begun φ i ν L j r.1, r.2)
    else .pure (none, φ, T) := by
  rw [func_answer]
  simp only [functionality]
  split_ifs
  · cases opens i ν x with
    | none => exact PMF.pure_map _ _
    | some y =>
      refine ext_mean fun ψ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm))
      exact mean_congr _ fun r _ => mean_pure _ _
  · exact PMF.pure_map _ _

theorem ideal_answer (c : G.Call) (t : Both G) : G.ideal.answer c t = host c t := by
  obtain ⟨σ, φ, T⟩ := t
  show (lawWith G.func.answer (simulator c σ) (φ, T)).map (fun r => (r.1.1, r.1.2, r.2)) = _
  refine ext_mean fun ψ => (mean_map _ _ _).trans ?_
  cases c with
  | hash z =>
    refine (mean_bind _ _ _).trans ((congrArg (mean · _) (func_hash z φ T)).trans ?_)
    refine (mean_map _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
    exact mean_congr _ fun _ _ => mean_pure _ _
  | plain A x =>
    refine (mean_bind _ _ _).trans ((congrArg (mean · _) (func_plain A x φ T)).trans ?_)
    refine (mean_map _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
    exact mean_congr _ fun _ _ => mean_pure _ _
  | fix k =>
    refine (mean_bind _ _ _).trans ((mean_map _ _ _).trans ((mean_pure _ _).trans ?_))
    exact (mean_pure _ _).trans (mean_pure _ _).symm
  | draw i =>
    refine (mean_bind _ _ _).trans ((mean_map _ _ _).trans ?_)
    simp only [functionality, host, Runs.draw]
    split_ifs
    · refine (mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
      exact mean_congr _ fun _ _ => (mean_pure _ _).trans (mean_pure _ _)
    · exact (mean_pure _ _).trans ((mean_pure _ _).trans (mean_pure _ _).symm)
  | result i ν =>
    refine (mean_bind _ _ _).trans ((mean_map _ _ _).trans ((mean_pure _ _).trans ?_))
    exact (mean_pure _ _).trans (mean_pure _ _).symm
  | pieces A pid =>
    refine (mean_bind _ _ _).trans ((mean_map _ _ _).trans ((mean_pure _ _).trans ?_))
    exact (mean_pure _ _).trans (mean_pure _ _).symm
  | start i ν x =>
    refine (mean_bind _ _ _).trans ((congrArg (mean · _) (func_start i ν x φ T)).trans ?_)
    simp only [host]
    split_ifs
    · cases opens i ν x with
      | none => exact (mean_pure _ _).trans ((mean_pure _ _).trans (mean_pure _ _).symm)
      | some y =>
        refine (mean_map _ _ _).trans (Eq.trans ?_ (mean_bind _ _ _).symm)
        refine mean_congr _ fun r _ => (mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
        exact mean_congr _ fun _ _ => mean_pure _ _
    · exact (mean_pure _ _).trans ((mean_pure _ _).trans (mean_pure _ _).symm)
  | reply i ν e =>
    simp only [simulator, host]
    cases σ.runs i ν with
    | live L j v =>
      simp only
      split_ifs
      · refine (mean_lawWith_seq _ _ _ _ _).trans ((congrArg (mean · _) (func_advance L v e φ T)).trans ?_)
        refine (mean_map _ _ _).trans (Eq.trans ?_ (mean_bind _ _ _).symm)
        refine mean_congr _ fun r _ => ?_
        obtain ⟨o, T'⟩ := r
        cases o with
        | none => exact (mean_pure _ _).trans (mean_pure _ _).symm
        | some v' =>
          refine (mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
          exact mean_congr _ fun _ _ => mean_pure _ _
      · exact (mean_pure _ _).trans (mean_pure _ _).symm
    | _ => exact (mean_pure _ _).trans (mean_pure _ _).symm
  | verdict i ν y =>
    simp only [simulator, host]
    cases σ.runs i ν with
    | live L j v =>
      simp only
      by_cases lt : v.len < 31
      · simp only [if_pos lt]; exact (mean_pure _ _).trans (mean_pure _ _).symm
      · simp only [if_neg lt]
        refine (mean_bind _ _ _).trans ((congrArg (mean · _) (func_judge i ν _ φ T)).trans ?_)
        exact (mean_pure _ _).trans ((mean_pure _ _).trans (mean_pure _ _).symm)
    | _ => exact (mean_pure _ _).trans (mean_pure _ _).symm

/-- The first state of the ideal world, for the simulator's streams and the hidden pieces. -/
def Both.first (own : G.Table) (σ : G.Secrets) : Both G :=
  (⟨own, none, fun _ _ => .unused, ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none⟩⟩,
    ⟨σ, none, fun _ _ => .unused, fun _ => none⟩, fun _ => none)

theorem ideal_mean {α : Type} (A : Prog G.Call (Call.Ans G) α) (g : α → ℝ≥0∞) :
    mean (G.ideal.law A) g = mean G.streams fun own => mean G.streams fun t =>
      mean (lawWith host A (Both.first own t.secrets)) fun r => g r.1 := by
  rw [Env.mean_law, show G.ideal.answer = host from funext fun c => funext fun t => ideal_answer c t]
  refine (mean_bind _ _ _).trans (mean_congr _ fun own _ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans ?_))
  exact mean_congr _ fun t _ => (mean_map _ _ _).trans (mean_pure _ _)

theorem ideal_beside {α : Type} (A : Prog G.Call (Call.Ans G) α) (g : α × G.Secrets → ℝ≥0∞) :
    mean (beside G.ideal (·.2.1.hid) A) g = mean G.streams fun own => mean G.streams fun t =>
      mean (lawWith host A (Both.first own t.secrets)) fun r => g (r.1, t.secrets) := by
  rw [beside, mean_bind, show G.ideal.answer = host from funext fun c => funext fun t => ideal_answer c t]
  refine (mean_bind _ _ _).trans (mean_congr _ fun own _ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans ?_))
  exact mean_congr _ fun t _ => (mean_map _ _ _).trans ((mean_pure _ _).trans (mean_map _ _ _))

end Pingo.Powers.Proof
