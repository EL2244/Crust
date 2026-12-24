import Lang.CStmt
import Lang.WfBoth
/-! The run of statements without what they show, and how it relates to the run of Lang/CStmt. -/
namespace Threshold.Lang.C

section
universe u
variable {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) (emit : Ev Store → m Unit)
def Span.run (ρ : Places) (s : St) (y : Span) : OptionT m Region := do
  let o ← defined emit (y.off.eval (ρ.view s))
  let n ← defined emit (y.len.eval (ρ.view s))
  check emit (0 ≤ o ∧ 0 ≤ n ∧ o + n ≤ (ρ.at y.a).len)
  pure (ρ.ptr ⟨y.a, o.toNat, n.toNat⟩)
/-- Test, body and i++, where the counter x holds k. -/
def again (x : Nat) (test : St → Option Int) (body : St → OptionT m St) (k : Nat) (s : St) : OptionT m St := do
  if (← defined emit (test s)) = 0 then pure (s.set x junk) else
    let s ← body s
    if s.var x = k ∧ k + 1 < 2 ^ 64 then again x test body (k + 1) (s.set x (k + 1)) else defined emit none
termination_by 2 ^ 64 - k
def moved (ρ : Places) (s : St) (dst src : Span) : OptionT m (Region × St) := do
  let q ← src.run emit ρ s
  let r ← { dst with len := src.len }.run emit ρ s
  check emit (apart r q)
  pure (r, copy r q s)

/-- top: in the body of an entry. -/
def S.run : S → Bool → Places → St → OptionT m St
  | .skip, _, _, s => pure s
  | .ret, top, _, _ => do check emit top; failure
  | .seq a b, top, ρ, s => do b.run top ρ (← a.run top ρ s)
  | .set x o e, _, ρ, s => do pure (s.set x.x (← defined emit (stored (ρ.view (x.enter s)) x.t (s.var x.x) o e)).toNat)
  | .put _ t a i o e, _, ρ, s => do
    let j ← defined emit (i.eval (ρ.view s))
    check emit (0 ≤ j ∧ j < (ρ.at a).len)
    let v ← defined emit (stored (ρ.view s) t (rd ((ρ.view s).arr a) j.toNat) o e)
    pure (s.change (ρ.at a).a (wr · ((ρ.at a).off + j.toNat) v.toNat))
  | .ite c a b, top, ρ, s => do
    if (← defined emit (c.eval (ρ.view s))) = 0 then pure (b.leave (← b.run top ρ s)) else pure (a.leave (← a.run top ρ s))
  | .for i x lo hi last body, top, ρ, s => do
    let k := (← defined emit (stored (ρ.view (s.set x junk)) .u64 0 none lo)).toNat
    let s := s.set x k
    let hi ← if last.isSome then (do pure (.cast .u64 (.lit (← defined emit (stored (ρ.view s) .u64 0 none hi)).toNat))) else pure hi
    again emit x (fun s => (E.bin .lt (.var i .u64 x) hi).eval (ρ.view s)) (fun s => do pure (body.leave (← body.run top ρ s))) k s
  | .call f body res dst args arrs, _, ρ, s => do
    let s := dst.elim s (·.enter s)
    let vs ← defined emit (E.pass (ρ.view s) f.ps args)
    let rs ← arrs.mapM (Span.run emit ρ s)
    check emit (rs.length = f.only.length ∧ (rs.zipIdx.zip f.only).all fun ((r, j), only) => !only || rs.zipIdx.all fun (q, k) => j == k || apart r q)
    let ρ' : Places := rs ++ fresh s.arrs.size f.locals
    let t ← body.run false ρ' ⟨(vs ++ .replicate (f.nv - vs.length) junk).toArray, s.arrs ++ (f.locals.map fun l => zeros (l.size.getD 0)).toArray⟩
    let v ← defined emit (res.mapM fun (r, e) => stored (ρ'.view t) r 0 none e)
    let s : St := ⟨s.vars, t.arrs.extract 0 s.arrs.size⟩
    match dst with
    | some x => pure (s.set x.x (← defined emit (v >>= x.t.conv)).toNat)
    | none => pure s
  | .xof d dst parts, _, ρ, s => do
    let rs ← parts.mapM (Span.run emit ρ s)
    let r ← dst.run emit ρ s
    pure (s.write r (← OptionT.lift (Threshold.xof ask d (rs.flatMap fun r => (s.read r).toList) r.len)).toArray)
  | .reveal x e, _, ρ, s => do
    let v ← defined emit (stored (ρ.view (x.enter s)) .u64 0 none e)
    emit (.reveal [v.toNat])
    pure (s.set x.x (← defined emit (x.t.conv v)).toNat)
  | .reveals _ dst src, _, ρ, s => do let (r, s) ← moved emit ρ s dst src; emit (.reveal (s.read r).toList); pure s
  | .patch dst src, _, ρ, s => do pure (← moved emit ρ s dst src).2
  | .commit a b, top, ρ, s => do
    check emit top
    emit (.commit ((s.read (← a.run emit ρ s)).toList, (s.read (← b.run emit ρ s)).toList))
    pure s
  | .reply a b, _, ρ, s => do emit (.reply (s.read (← a.run emit ρ s)).toList (s.read (← b.run emit ρ s)).toList); pure s

end

section
variable {O : Oracle} {α : Type} {ρ : Places} {s : St}
theorem tell_quiet (l : List (Option Int)) : tell keepMarks l = (pure () : Comp Unit) := rfl
theorem defined_quiet (o : Option α) : defined keepMarks o = (defined keepAll o : Comp α) := by cases o <;> rfl
theorem check_quiet (b : Bool) : check keepMarks b = (check keepAll b : Comp Unit) := by cases b <;> rfl
theorem open_quiet (e : E) : e.open keepMarks s = (defined keepAll (e.eval s) : Comp Int) := by
  simp only [E.open, tell_quiet, pure_bind, defined_quiet]
theorem store_quiet (t : Ty) (x : Nat) (o : Option B) (e : E) : store keepMarks s t x o e = (defined keepAll (stored s t x o e) : Comp Int) := by
  simp only [store, tell_quiet, pure_bind, defined_quiet]
theorem place_quiet : Span.place keepMarks ρ s = (Span.run keepAll ρ s : Span → Comp Region) := by
  funext y; simp only [Span.place, Span.run, open_quiet, check_quiet]
theorem rounds_quiet (x : Nat) (test : St → Option Int) (body : St → Comp St) (k : Nat) : ∀ s,
    rounds keepMarks x (fun s => defined keepAll (test s)) body k s = again keepAll x test body k s := by
  induction e : 2 ^ 64 - k using Nat.strongRecOn generalizing k with
  | ind n ih =>
    intro s; rw [rounds, again]
    refine congrArg (_ >>= ·) (funext fun v => ?_)
    split
    · rfl
    · refine congrArg (_ >>= ·) (funext fun t => ?_)
      split
      · exact ih _ (by omega) _ rfl _
      · rfl
theorem copied_quiet (y z : Span) : copied keepMarks ρ s y z = (moved keepAll ρ s y z : Comp _) := by
  simp only [copied, moved, place_quiet, check_quiet]
theorem exec_quiet (c : S) : ∀ top ρ s, c.exec (askO O) keepMarks top ρ s = c.run (askO O) keepAll top ρ s := by
  induction c <;> intro top ρ s <;>
    simp only [S.exec, S.run, open_quiet, store_quiet, place_quiet, rounds_quiet, copied_quiet, check_quiet, defined_quiet, tell_quiet,
      pure_bind, *] <;> rfl
end

universe u v
variable {m : Type → Type u} {n : Type → Type v} [Monad m] [Monad n] (M : MRel m n) {ask : XQ → m Chunk} {ask' : XQ → n Chunk}
  {emit : Ev Store → m Unit} {emit' : Ev Store → n Unit} (he : ∀ e, M.R (emit e) (emit' e))
include he
theorem rel_defined {α : Type} (o : Option α) : M.opt.R (defined emit o) (defined emit' o) := by
  cases o
  · exact M.opt.bind (M.lift (he _)) fun _ => M.fail
  · exact M.opt.pure _
theorem rel_open (s : St) (e : E) : M.opt.R (e.open emit s) (e.open emit' s) := M.opt.bind (M.lift (he _)) fun _ => rel_defined M he _
theorem rel_store (s : St) (t : Ty) (x : Nat) (o : Option B) (e : E) : M.opt.R (store emit s t x o e) (store emit' s t x o e) :=
  M.opt.bind (M.lift (he _)) fun _ => rel_defined M he _
theorem rel_place (ρ : Places) (s : St) (y : Span) : M.opt.R (y.place emit ρ s) (y.place emit' ρ s) :=
  M.opt.bind (rel_open M he ..) fun _ => M.opt.bind (rel_open M he ..) fun _ => M.opt.bind (M.check he _) fun _ => M.opt.pure _
theorem rel_copied (ρ : Places) (s : St) (y z : Span) : M.opt.R (copied emit ρ s y z) (copied emit' ρ s y z) :=
  M.opt.bind (rel_place M he ..) fun _ => M.opt.bind (rel_place M he ..) fun _ => M.opt.bind (M.check he _) fun _ => M.opt.pure _
theorem rel_rounds {x : Nat} {test : St → OptionT m Int} {test' : St → OptionT n Int} {body : St → OptionT m St} {body' : St → OptionT n St}
    (h1 : ∀ s, M.opt.R (test s) (test' s)) (h2 : ∀ s, M.opt.R (body s) (body' s)) (k : Nat) :
    ∀ s, M.opt.R (rounds emit x test body k s) (rounds emit' x test' body' k s) := by
  induction e : 2 ^ 64 - k using Nat.strongRecOn generalizing k with
  | ind j ih =>
    intro s; rw [rounds, rounds.eq_1 emit']
    refine M.opt.bind (h1 s) fun v => ?_
    by_cases z : v = 0
    · simp only [z, if_true]; exact M.opt.pure _
    · simp only [z, if_false]
      refine M.opt.bind (h2 s) fun t => ?_
      split
      · exact ih _ (by omega) _ rfl _
      · exact rel_defined M he _
theorem rel_exec (ha : ∀ q, M.R (ask q) (ask' q)) (c : S) : ∀ top ρ s, M.opt.R (c.exec ask emit top ρ s) (c.exec ask' emit' top ρ s) := by
  induction c with
  | skip => exact fun _ _ _ => M.opt.pure _
  | ret => exact fun _ _ _ => M.opt.bind (M.check he _) fun _ => M.fail
  | seq a b iha ihb => exact fun _ _ _ => M.opt.bind (iha ..) fun _ => ihb ..
  | set => exact fun _ _ _ => M.opt.bind (rel_store M he ..) fun _ => M.opt.pure _
  | put => exact fun _ _ _ => M.opt.bind (rel_open M he ..) fun _ => M.opt.bind (M.check he _) fun _ => M.opt.bind (rel_store M he ..) fun _ => M.opt.pure _
  | ite c a b iha ihb =>
    refine fun _ _ _ => M.opt.bind (rel_open M he ..) fun v => ?_
    by_cases z : v = 0
    · simp only [z, if_true]; exact M.opt.bind (ihb ..) fun _ => M.opt.pure _
    · simp only [z, if_false]; exact M.opt.bind (iha ..) fun _ => M.opt.pure _
  | «for» i x lo hi last body ih =>
    refine fun top ρ _ => M.opt.bind (rel_store M he ..) fun _ => ?_
    have k := fun hi j s => rel_rounds M he (x := x) (fun s => rel_open M he (ρ.view s) (E.bin .lt (.var i .u64 x) hi))
      (fun s => M.opt.bind (ih top ρ s) fun t => M.opt.pure (body.leave t)) j s
    cases last
    · exact M.opt.bind (M.opt.pure _) fun _ => k ..
    · exact M.opt.bind (M.opt.bind (rel_store M he ..) fun _ => M.opt.pure _) fun _ => k ..
  | call f body res dst args arrs ih =>
    refine fun _ _ _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.bind (rel_defined M he _) fun _ => M.opt.bind (M.opt.mapM (rel_place M he _ _) _) fun _ =>
      M.opt.bind (M.check he _) fun _ => M.opt.bind (ih ..) fun _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.bind (rel_defined M he _) fun _ => ?_
    cases dst
    · exact M.opt.pure _
    · exact M.opt.bind (rel_defined M he _) fun _ => M.opt.pure _
  | xof => exact fun _ _ _ => M.opt.bind (M.opt.mapM (rel_place M he _ _) _) fun _ => M.opt.bind (rel_place M he ..) fun _ =>
      M.opt.bind (M.lift (M.xof ha ..)) fun _ => M.opt.pure _
  | reveal => exact fun _ _ _ => M.opt.bind (rel_store M he ..) fun _ => M.opt.bind (M.lift (he _)) fun _ =>
      M.opt.bind (rel_defined M he _) fun _ => M.opt.pure _
  | reveals => exact fun _ _ _ => M.opt.bind (rel_copied M he ..) fun _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | patch => exact fun _ _ _ => M.opt.bind (rel_copied M he ..) fun _ => M.opt.pure _
  | commit => exact fun _ _ _ => M.opt.bind (M.check he _) fun _ => M.opt.bind (rel_place M he ..) fun _ => M.opt.bind (rel_place M he ..) fun _ =>
      M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | reply => exact fun _ _ _ => M.opt.bind (rel_place M he ..) fun _ => M.opt.bind (rel_place M he ..) fun _ =>
      M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
theorem rel_hexec (ha : ∀ q, M.R (ask q) (ask' q)) (c : Stmt) : ∀ ρ s, M.opt.R (hexec ask emit c ρ s) (hexec ask' emit' c ρ s) := by
  induction c with
  | skip => exact fun _ _ => M.opt.pure _
  | stop => exact fun _ _ => M.fail
  | seq a b iha ihb => exact fun _ _ => M.opt.bind (iha ..) fun _ => ihb ..
  | set => exact fun _ _ => M.opt.bind (M.value he ..) fun _ => M.opt.pure _
  | put => exact fun _ _ => M.opt.bind (M.shown he ..) fun _ => M.opt.bind (M.value he ..) fun _ => M.opt.bind (M.check he _) fun _ => M.opt.pure _
  | ite c a b iha ihb =>
    refine fun _ _ => M.opt.bind (M.shown he ..) fun v => ?_
    by_cases z : v = 0
    · simp only [z, if_true]; exact ihb ..
    · simp only [z, if_false]; exact iha ..
  | «for» i lo hi body ih => exact fun _ _ => M.opt.bind (M.shown he ..) fun _ => M.opt.bind (M.shown he ..) fun _ => M.loop (fun _ _ => ih ..) ..
  | call h body res x args arrs ih =>
    exact fun _ _ => M.opt.bind (M.opt.mapM (M.value he _) _) fun _ => M.opt.bind (M.opt.mapM (M.region he _) _) fun _ =>
      M.opt.bind (M.check he _) fun _ => M.opt.bind (ih ..) fun _ => M.opt.bind (M.value he ..) fun _ => M.opt.pure _
  | xof => exact fun _ _ => M.opt.bind (M.opt.mapM (M.region he _) _) fun _ => M.opt.bind (M.region he ..) fun _ =>
      M.opt.bind (M.lift (he _)) fun _ => M.opt.bind (M.lift (M.xof ha ..)) fun _ => M.opt.pure _
  | reveal => exact fun _ _ => M.opt.bind (M.value he ..) fun _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | reveals | commit =>
    exact fun _ _ => M.opt.bind (M.region he ..) fun _ => M.opt.bind (M.region he ..) fun _ =>
      M.opt.bind (M.check he _) fun _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | reply => exact fun _ _ => M.opt.bind (M.region he ..) fun _ => M.opt.bind (M.region he ..) fun _ =>
      M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _

end Threshold.Lang.C
