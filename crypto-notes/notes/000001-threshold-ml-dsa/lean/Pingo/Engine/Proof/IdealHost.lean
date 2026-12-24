import Pingo.Engine.Proof.Defs
/-! The ideal world as one host, with the draw of the coins as a parameter, and the coins drawn at the start. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


variable (G) in
/-- The state of the ideal world. -/
abbrev Both := G.Sim × G.Func × Tb G

/-- The pool of a name at a start. -/
def poolOf (D : G.Dg → PMF (G.Att → ℤ)) (φ : G.Func) (L : G.Lay) (pid : G.Dg) : PMF G.Pool :=
  match φ.pools pid with
  | some P => .pure P
  | none => (D pid).map fun E => ⟨L, E, ∅, none⟩

/-- The functionality after *pass* or *fail*. -/
def judge (s : G.Func) (i : G.Party) (ν : G.Nonce) (g : Option G.Dg) : G.Func :=
  match s.runs i ν with
  | .live _ _ v =>
    match s.pools v.pid, g with
    | some P, some g =>
      if P.Allows g then { s with
        runs := s.runs.set i ν (.passed v.pid (P.masked (s.bits v.pid), g))
        pools := update s.pools v.pid (some { P with digest := some g }) }
      else { s with runs := s.runs.set i ν .stopped }
    | _, _ => { s with runs := s.runs.set i ν .stopped }
  | _ => s

/-- The functionality after a start. -/
def begun (φ : G.Func) (i : G.Party) (ν : G.Nonce) (L : G.Lay) (j : Fin G.T) (pid : G.Dg) (P : G.Pool) : G.Func :=
  { φ with
    runs := φ.runs.set i ν (.live L j ⟨pid, []⟩)
    pools := update φ.pools pid (some { P with started := insert i P.started }) }

/-- The ideal world, where `D pid` draws the coins of a name. -/
def host (D : G.Dg → PMF (G.Att → ℤ)) : (c : G.Call) → Both G → PMF (Call.Ans G c × Both G)
  | .hash z, t => (ro (Hash.law G) z t.2.2).map fun r => (r.1, t.1, t.2.1, r.2)
  | .fix k, t => .pure ((), { t.1 with known := some (t.1.known.getD k) },
      { t.2.1 with known := some (t.2.1.known.getD k.bits) }, t.2.2)
  | .draw i, t =>
    if i ∉ G.corrupt ∧ t.2.1.known.isSome then (unif G.Nonce).map fun ν => (some ν, t.1,
      { t.2.1 with runs := if t.2.1.runs i ν = .unused then t.2.1.runs.set i ν .drawn else t.2.1.runs }, t.2.2)
    else .pure (none, t)
  | .start i ν x, t =>
    if t.2.1.runs i ν = .drawn then
      match opens i ν x with
      | none => .pure (none, t.1, { t.2.1 with runs := t.2.1.runs.set i ν .stopped }, t.2.2)
      | some (L, j) => (ro (Hash.law G) (.name x) t.2.2).bind fun r => (poolOf D t.2.1 L r.1).bind fun P =>
        (t.1.log.send t.1.table (P.masked (t.2.1.bits r.1)) L j ⟨r.1, []⟩).map fun o =>
          (some (r.1, o.1), { t.1 with
            runs := t.1.runs.set i ν (.live L j ⟨r.1, []⟩), masked := update t.1.masked r.1 (P.masked (t.2.1.bits r.1)),
            log := o.2 }, begun t.2.1 i ν L j r.1 P, r.2)
    else .pure (none, t)
  | .reply i ν e, t =>
    match t.1.runs i ν with
    | .live L j v =>
      if v.len < last L then (lawWith (ro (Hash.law G)) (advance call L v e) t.2.2).bind fun r =>
        match r.1 with
        | none => .pure (.stop, { t.1 with runs := t.1.runs.set i ν .stopped }, t.2.1, r.2)
        | some v' => (t.1.log.send t.1.table (t.1.masked v.pid) L j v').map fun o =>
          (o.1, { t.1 with runs := t.1.runs.set i ν (.live L j v'), log := o.2 }, t.2.1, r.2)
      else .pure (.stop, t)
    | _ => .pure (.stop, t)
  | .verdict i ν y, t =>
    match t.1.runs i ν with
    | .live L j v =>
      if v.len < last L then .pure ((), t) else
        .pure ((), { t.1 with runs := t.1.runs.set i ν .stopped },
          judge t.2.1 i ν (if t.1.log.Passes t.1.table L j v y then some v.now else none), t.2.2)
    | _ => .pure ((), t)
  | .result i ν, t => .pure ((t.2.1.runs i ν).output, t)
  | .bits A pid, t => .pure (if t.2.1.runs.Passed pid then some (t.2.1.bits pid A) else none, t)

variable (law : PMF ℤ)

theorem func_answer (c : G.FCall) (φ : G.Func) (T : Tb G) : (G.func law).answer c (φ, T) =
    (lawWith (ro (Hash.law G)) (functionality law c φ) T).map fun r => (r.1.1, r.1.2, r.2) := rfl

theorem func_hash (z : G.Hash) (φ : G.Func) (T : Tb G) : (G.func law).answer (.hash z) (φ, T) =
    (ro (Hash.law G) z T).map fun r => (r.1, φ, r.2) :=
  ext_mean fun ψ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans ((mean_congr _ fun _ _ => mean_pure _ _).trans
    (mean_map _ _ _).symm))

theorem func_judge (i ν g) (φ : G.Func) (T : Tb G) : (G.func law).answer (.judge i ν g) (φ, T) =
    .pure ((), judge φ i ν g, T) := by
  rw [func_answer]
  simp only [functionality, judge]
  cases φ.runs i ν with
  | live L j v =>
    simp only
    cases φ.pools v.pid with
    | none => exact PMF.pure_map _ _
    | some P =>
      cases g with
      | none => exact PMF.pure_map _ _
      | some g => simp only; split_ifs <;> exact PMF.pure_map _ _
  | _ => exact PMF.pure_map _ _

theorem func_advance (L : G.Lay) (v : G.View) (e : G.Str) (φ : G.Func) (T : Tb G) :
    lawWith (G.func law).answer (advance (fun z => call (FCall.hash z)) L v e) (φ, T) =
      (lawWith (ro (Hash.law G)) (advance call L v e) T).map fun r => (r.1, φ, r.2) := by
  unfold advance
  cases G.read L (v.len + 1) e with
  | none => exact (PMF.pure_map (fun r : Option G.View × Tb G => (r.1, φ, r.2)) (none, T)).symm
  | some m =>
    refine ext_mean fun ψ => (mean_bind _ _ _).trans ?_
    refine Eq.trans ?_ ((mean_map _ _ _).trans (mean_bind _ _ _)).symm
    refine (congrArg (mean · _) (func_hash law _ φ T)).trans ((mean_map _ _ _).trans ?_)
    exact mean_congr _ fun _ _ => Eq.symm ((mean_pure _ _).trans (mean_pure _ ψ).symm)

theorem func_start (i ν x) (φ : G.Func) (T : Tb G) : (G.func law).answer (.start i ν x) (φ, T) =
    if φ.runs i ν = .drawn then
      match opens i ν x with
      | none => .pure (none, { φ with runs := φ.runs.set i ν .stopped }, T)
      | some (L, j) => (ro (Hash.law G) (.name x) T).bind fun r =>
        (poolOf (fun _ => Subgaussian.pi fun _ => law) φ L r.1).map fun P =>
          (some (r.1, P.masked (φ.bits r.1)), begun φ i ν L j r.1 P, r.2)
    else .pure (none, φ, T) := by
  rw [func_answer]
  simp only [functionality]
  split_ifs
  · cases opens i ν x with
    | none => exact PMF.pure_map _ _
    | some y =>
      refine ext_mean fun ψ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans (Eq.trans ?_ (mean_bind _ _ _).symm))
      refine mean_congr _ fun r _ => Eq.trans ?_ (mean_map _ _ _).symm
      simp only [poolOf, Prog.bind]
      cases φ.pools r.1 with
      | some P => refine (mean_pure _ _).trans ?_; symm; exact mean_pure _ _
      | none =>
        refine (mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
        exact mean_congr _ fun _ _ => mean_pure _ _
  · exact PMF.pure_map _ _

theorem ideal_answer (c : G.Call) (t : Both G) :
    (G.ideal law).answer c t = host (fun _ => Subgaussian.pi fun _ => law) c t := by
  obtain ⟨σ, φ, T⟩ := t
  show (lawWith (G.func law).answer (simulator c σ) (φ, T)).map (fun r => (r.1.1, r.1.2, r.2)) = _
  refine ext_mean fun ψ => (mean_map _ _ _).trans ?_
  cases c with
  | hash z =>
    refine (mean_bind _ _ _).trans ((congrArg (mean · _) (func_hash law z φ T)).trans ?_)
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
  | bits A pid =>
    refine (mean_bind _ _ _).trans ((mean_map _ _ _).trans ((mean_pure _ _).trans ?_))
    exact (mean_pure _ _).trans (mean_pure _ _).symm
  | start i ν x =>
    refine (mean_bind _ _ _).trans ((congrArg (mean · _) (func_start law i ν x φ T)).trans ?_)
    simp only [host]
    split_ifs
    · cases opens i ν x with
      | none => exact (mean_pure _ _).trans ((mean_pure _ _).trans (mean_pure _ _).symm)
      | some y =>
        refine (mean_bind _ _ _).trans (Eq.trans ?_ (mean_bind _ _ _).symm)
        refine mean_congr _ fun r _ => (mean_map _ _ _).trans (Eq.trans ?_ (mean_bind _ _ _).symm)
        refine mean_congr _ fun P _ => (mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
        exact mean_congr _ fun _ _ => mean_pure _ _
    · exact (mean_pure _ _).trans ((mean_pure _ _).trans (mean_pure _ _).symm)
  | reply i ν e =>
    simp only [simulator, host]
    cases σ.runs i ν with
    | live L j v =>
      simp only
      split_ifs
      · refine (mean_lawWith_seq _ _ _ _ _).trans ((congrArg (mean · _) (func_advance law L v e φ T)).trans ?_)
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
      by_cases lt : v.len < last L
      · simp only [if_pos lt]; exact (mean_pure _ _).trans (mean_pure _ _).symm
      · simp only [if_neg lt]
        refine (mean_bind _ _ _).trans ((congrArg (mean · _) (func_judge law i ν _ φ T)).trans ?_)
        exact (mean_pure _ _).trans ((mean_pure _ _).trans (mean_pure _ _).symm)
    | _ => exact (mean_pure _ _).trans (mean_pure _ _).symm

end Pingo.Engine.Proof
