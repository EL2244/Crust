import Lang.RStmt
import Lang.WfBoth
/-! The run of statements without what they show, and how it relates to the run of Lang/RStmt. -/
namespace Threshold.Lang.Rust

section
universe u
variable {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) (emit : Ev Store → m Unit)
def Span.run (ρ : Places) (s : St) (y : Span) : OptionT m Region :=
  match y.kind with
  | .whole => pure (ρ.at y.a)
  | k => do
    let o ← defined emit (y.off.eval (ρ.view s) .u64)
    let n ← match k with | .part n => pure n | _ => defined emit (y.len.eval (ρ.view s) .u64)
    check emit (o ≤ (ρ.at y.a).len ∧ n ≤ (ρ.at y.a).len - o)
    pure (ρ.ptr ⟨y.a, o, n⟩)
/-- dst.copy_from_slice(src) -/
def moved (ρ : Places) (s : St) (dst src : Span) : OptionT m (Region × St) := do
  let r ← dst.run emit ρ s
  let q ← src.run emit ρ s
  check emit (r.len = q.len ∧ dst.a ≠ src.a)
  pure (r, copy r q s)

/-- top: in the body of an entry. -/
def S.run : S → Bool → Places → St → OptionT m St
  | .skip, _, _, s => pure s
  | .ret, top, _, _ => do check emit top; failure
  | .seq a b, top, ρ, s => do b.run top ρ (← a.run top ρ s)
  | .set x o e, _, ρ, s => do pure (s.set x.x (← defined emit (stored (ρ.view (x.enter s)) x.t (s.var x.x) o e)))
  | .put _ t a i o e, _, ρ, s => do
    let j ← defined emit (i.eval (ρ.view s) .usize)
    check emit (j < (ρ.at a).len)
    let v ← defined emit (stored (ρ.view s) t (rd ((ρ.view s).arr a) j) o e)
    pure (s.change (ρ.at a).a (wr · ((ρ.at a).off + j) v))
  | .ite c a b, top, ρ, s => do
    if (← defined emit (c.eval (ρ.view s) .bool)) = 0 then pure (b.leave (← b.run top ρ s)) else pure (a.leave (← a.run top ρ s))
  | .for _ x lo hi body, top, ρ, s => do
    let l ← defined emit (lo.eval (ρ.view s) .u64)
    let h ← defined emit (hi.eval (ρ.view s) .u64)
    check emit (hi.ty = some .u64)
    pure ((← loop (fun k s => do pure (body.leave (← body.run top ρ (s.set x k)))) (h - l) l s).set x junk)
  | .call f body res dst args arrs, _, ρ, s => do
    let s := dst.elim s (·.enter s)
    let vs ← defined emit (E.pass (ρ.view s) (f.ps.map (·, false)) args)
    let rs ← arrs.mapM (Span.run emit ρ s)
    let ρ' : Places := rs ++ fresh s.arrs.size f.locals
    let t ← body.run false ρ' ⟨(vs ++ .replicate (f.nv - vs.length) junk).toArray, s.arrs ++ (f.locals.map fun l => zeros (l.size.getD 0)).toArray⟩
    let v ← defined emit (res.mapM fun (r, e) => e.eval (ρ'.view t) r)
    check emit (dst.all fun x => res.all fun r => widens r.1 x.t)
    let s : St := ⟨s.vars, t.arrs.extract 0 s.arrs.size⟩
    pure (dst.elim s fun x => s.set x.x (v.getD 0))
  | .xof d dst parts, _, ρ, s => do
    let r ← dst.run emit ρ s
    let rs ← parts.mapM (Span.run emit ρ s)
    pure (s.write r (← OptionT.lift (Threshold.xof ask d (rs.flatMap fun r => (s.read r).toList) r.len)).toArray)
  | .reveal x e, _, ρ, s => do
    let v ← defined emit (e.eval (ρ.view (x.enter s)) .u64)
    emit (.reveal [v])
    pure (s.set x.x (v % x.t.lim))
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
theorem tell_quiet (l : List (Option Nat)) : tell keepMarks l = (pure () : Comp Unit) := rfl
theorem defined_quiet (o : Option α) : defined keepMarks o = (defined keepAll o : Comp α) := by cases o <;> rfl
theorem check_quiet (b : Bool) : check keepMarks b = (check keepAll b : Comp Unit) := by cases b <;> rfl
theorem open_quiet (t : Ty) (e : E) : e.open keepMarks s t = (defined keepAll (e.eval s t) : Comp Nat) := by
  simp only [E.open, tell_quiet, pure_bind, defined_quiet]
theorem store_quiet (t : Ty) (x : Nat) (o : Option B) (e : E) : store keepMarks s t x o e = (defined keepAll (stored s t x o e) : Comp Nat) := by
  simp only [store, tell_quiet, pure_bind, defined_quiet]
theorem place_quiet : Span.place keepMarks ρ s = (Span.run keepAll ρ s : Span → Comp Region) := by
  funext y; obtain ⟨_, _, _, k, _, _, _⟩ := y; cases k <;> simp only [Span.place, Span.run, open_quiet, check_quiet]
theorem copied_quiet (y z : Span) : copied keepMarks ρ s y z = (moved keepAll ρ s y z : Comp _) := by
  simp only [copied, moved, place_quiet, check_quiet]
theorem exec_quiet (c : S) : ∀ top ρ s, c.exec (askO O) keepMarks top ρ s = c.run (askO O) keepAll top ρ s := by
  induction c <;> intro top ρ s <;>
    simp only [S.exec, S.run, open_quiet, store_quiet, place_quiet, copied_quiet, check_quiet, defined_quiet, tell_quiet, pure_bind, *] <;> rfl
end

universe u v
variable {m : Type → Type u} {n : Type → Type v} [Monad m] [Monad n] (M : MRel m n) {ask : XQ → m Chunk} {ask' : XQ → n Chunk}
  {emit : Ev Store → m Unit} {emit' : Ev Store → n Unit} (he : ∀ e, M.R (emit e) (emit' e))
include he
theorem rel_defined {α : Type} (o : Option α) : M.opt.R (defined emit o) (defined emit' o) := by
  cases o
  · exact M.opt.bind (M.lift (he _)) fun _ => M.fail
  · exact M.opt.pure _
theorem rel_open (s : St) (t : Ty) (e : E) : M.opt.R (e.open emit s t) (e.open emit' s t) := M.opt.bind (M.lift (he _)) fun _ => rel_defined M he _
theorem rel_store (s : St) (t : Ty) (x : Nat) (o : Option B) (e : E) : M.opt.R (store emit s t x o e) (store emit' s t x o e) :=
  M.opt.bind (M.lift (he _)) fun _ => rel_defined M he _
theorem rel_place (ρ : Places) (s : St) (y : Span) : M.opt.R (y.place emit ρ s) (y.place emit' ρ s) := by
  obtain ⟨_, _, _, k, _, _, _⟩ := y
  cases k
  · exact M.opt.pure _
  · exact M.opt.bind (rel_open M he ..) fun _ => M.opt.bind (M.opt.pure _) fun _ => M.opt.bind (M.check he _) fun _ => M.opt.pure _
  · exact M.opt.bind (rel_open M he ..) fun _ => M.opt.bind (rel_open M he ..) fun _ => M.opt.bind (M.check he _) fun _ => M.opt.pure _
theorem rel_copied (ρ : Places) (s : St) (y z : Span) : M.opt.R (copied emit ρ s y z) (copied emit' ρ s y z) :=
  M.opt.bind (rel_place M he ..) fun _ => M.opt.bind (rel_place M he ..) fun _ => M.opt.bind (M.check he _) fun _ => M.opt.pure _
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
  | «for» i x lo hi body ih =>
    exact fun top ρ _ => M.opt.bind (rel_open M he ..) fun _ => M.opt.bind (rel_open M he ..) fun _ => M.opt.bind (M.check he _) fun _ =>
      M.opt.bind (M.loop (fun k s => M.opt.bind (ih top ρ _) fun t => M.opt.pure (body.leave t)) ..) fun _ => M.opt.pure _
  | call f body res dst args arrs ih =>
    exact fun _ _ _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.bind (rel_defined M he _) fun _ => M.opt.bind (M.opt.mapM (rel_place M he _ _) _) fun _ =>
      M.opt.bind (ih ..) fun _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.bind (rel_defined M he _) fun _ => M.opt.bind (M.check he _) fun _ => M.opt.pure _
  | xof => exact fun _ _ _ => M.opt.bind (rel_place M he ..) fun _ => M.opt.bind (M.opt.mapM (rel_place M he _ _) _) fun _ =>
      M.opt.bind (M.lift (M.xof ha ..)) fun _ => M.opt.pure _
  | reveal => exact fun _ _ _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.bind (rel_defined M he _) fun _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | reveals => exact fun _ _ _ => M.opt.bind (rel_copied M he ..) fun _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | patch => exact fun _ _ _ => M.opt.bind (rel_copied M he ..) fun _ => M.opt.pure _
  | commit => exact fun _ _ _ => M.opt.bind (M.check he _) fun _ => M.opt.bind (rel_place M he ..) fun _ => M.opt.bind (rel_place M he ..) fun _ =>
      M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | reply => exact fun _ _ _ => M.opt.bind (rel_place M he ..) fun _ => M.opt.bind (rel_place M he ..) fun _ =>
      M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _

end Threshold.Lang.Rust
