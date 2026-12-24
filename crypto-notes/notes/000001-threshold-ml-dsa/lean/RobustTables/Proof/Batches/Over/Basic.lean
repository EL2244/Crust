import RobustTables.Proof.Batches.Over.Plan
import Common.KeyOnly.Proof.Fixed
import MoulinCores.Proof.Cells

/-! # Rules for code under fixed oracles, and the calls of the batches that are not quiet -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α β : Type}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key}

/-- The lemmas on names and tables of the base do not read this choice. -/
def plain : Run.Draws := ⟨Unit, fun _ => .pure (), fun _ _ _ => .pure 0, fun _ _ _ _ _ => .pure 0, fun _ _ _ _ _ _ _ _ _ => rfl⟩
theorem setAt_at {ι : Type} {nm : ι → ℕ} (i : Injective nm) (v : ι → β) (f) (a : ι) : setAt nm v f (nm a) = v a := by
  letI := plain; exact Run.Touch.setAt_at i v f a
theorem setAt_off {ι : Type} {nm : ι → ℕ} (v : ι → β) (f) {m : ℕ} (h : ∀ a, m ≠ nm a) : setAt nm v f m = f m := by
  letI := plain; exact Run.Touch.setAt_off v f h
theorem name_one (ok : Y.Ok) (rid : F.Dg) (S : Finset p.Party) : Injective (Y.name rid S) := fun _ _ e => (ok.names _ _ _ _ _ _ e).2.2
theorem nameOf_inj (ok : Y.Ok) : Injective (nameOf Y) := fun i i' e => by
  obtain ⟨a, b, c⟩ := ok.names _ _ _ _ _ _ e
  exact Prod.ext a (Prod.ext b c)
/-- A host that answers by a function and keeps its state. -/
theorem lawWith_fixed {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {h : (x : Q) → σ → PMF (R x × σ)} {k : (z : Z) → Prog Q R (V z)} {v : (z : Z) → V z} {s : σ}
    (e : ∀ z, lawWith h (k z) s = .pure (v z, s)) (x : Prog Z V α) : lawWith h (x.via k) s = (fixed v x).map (·, s) := by
  induction x with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l f ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z f ih =>
    show lawWith h (k z >>= fun r => (f r).via k) s = _
    rw [lawWith_seq, e, PMF.pure_bind]; exact ih _
/-- A host that keeps its state, around code with a state of its own. -/
theorem lawWith_still {Q Z σ τ : Type} {R : Q → Type} {V : Z → Type} {h : (x : Q) → σ → PMF (R x × σ)} {k : (z : Z) → τ → Prog Q R (V z × τ)}
    {k' : (z : Z) → τ → PMF (V z × τ)} {s : σ} (e : ∀ z t, lawWith h (k z t) s = (k' z t).map (·, s)) (x : Prog Z V α) (t : τ) :
    lawWith h (x.serve k t) s = (lawWith k' x t).map (·, s) := by
  induction x generalizing t with
  | ret a => exact (PMF.pure_map (·, s) (a, t)).symm
  | draw l f ih => exact (congrArg l.bind (funext fun b => ih b t)).trans (PMF.map_bind ..).symm
  | ask z f ih =>
    show lawWith h (k z t >>= fun r => (f r.1).serve k r.2) s = ((k' z t).bind _).map _
    rw [lawWith_seq, e, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- A program that makes no marked call, under a host that answers all other calls by a function. -/
theorem lawWith_idle {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} (e : ∀ x, o x = false → ∃ v, ∀ s, h x s = .pure (v, s))
    {x : Prog Q R α} (hx : x.Calls o 0) (s s' : σ) : lawWith h x s = ((lawWith h x s').map (·.1)).map (·, s) := by
  induction x with
  | ret a => show PMF.pure _ = ((PMF.pure _).map _).map _; rw [PMF.pure_map, PMF.pure_map]
  | draw l f ih =>
    show l.bind _ = ((l.bind _).map _).map _
    rw [PMF.map_bind, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (hx b))
  | ask z f ih =>
    have c : o z = false := by simpa using hx.1
    obtain ⟨v, hv⟩ := e z c
    show (h z s).bind _ = (((h z s').bind _).map _).map _
    rw [hv, hv, PMF.pure_bind, PMF.pure_bind]; exact ih v (by simpa [c] using hx.2 v)

/-! ## The left side -/
section Left
variable (e : Eng E)
@[simp] theorem runL_pure (a : α) : runL X g (pure a) e = .pure (a, e) := rfl
@[simp] theorem runL_bind (c) (k : α → Code Y _ _ β) : runL X g (c >>= k) e = (runL X g c e).bind fun r => runL X g (k r.1) r.2 := lawWith_seq ..
@[simp] theorem runL_map (f : α → β) (c) : runL X g (f <$> c) e = (runL X g c e).map fun r => (f r.1, r.2) := lawWith_map ..
@[simp] theorem runL_sample (μ : PMF α) : runL X g (sample μ) e = μ.map (·, e) := rfl
theorem runL_ite (P : Prop) [Decidable P] (c c' : Code Y _ _ α) : runL X g (if P then c else c') e = if P then runL X g c e else runL X g c' e := by
  split_ifs <;> rfl
@[simp] theorem runL_ask (c : E.Call) : runL X g (lift (ports.ask c)) e = eng X g.hash c e := lawWith_call (hostL X g) (.inl c) e
@[simp] theorem runL_party (x : Y.firm.Whole α) : runL X g (party x) e = (fixed g.left x).map (·, e) :=
  lawWith_fixed (fun z => lawWith_call (hostL X g) (.inr (.inl z)) e) x
@[simp] theorem runL_hidden (a : Name) : runL X g (own (V := Inner.Val) (.inr a)) e = .pure (g.hidden a, e) := lawWith_call (hostL X g) (.inr (.inr a)) e
end Left

/-! ## The right side -/
section Right
variable (w : Y.firm.State)
@[simp] theorem runR_pure (a : α) : runR N g key (pure a) w = .pure (a, w) := rfl
@[simp] theorem runR_bind (c) (k : α → Relay Y E β) : runR N g key (c >>= k) w = (runR N g key c w).bind fun r => runR N g key (k r.1) r.2 := lawWith_seq ..
@[simp] theorem runR_map (f : α → β) (c) : runR N g key (f <$> c) w = (runR N g key c w).map fun r => (f r.1, r.2) := lawWith_map ..
@[simp] theorem runR_sample (μ : PMF α) : runR N g key (sample μ) w = μ.map (·, w) := rfl
theorem runR_ite (P : Prop) [Decidable P] (c c' : Relay Y E α) : runR N g key (if P then c else c') w = if P then runR N g key c w else runR N g key c' w := by
  split_ifs <;> rfl
@[simp] theorem runR_relay (x : Y.firm.Move) : runR N g key (relay x) w = fixed g.right (Firm.move C C'.1 N key x w) :=
  lawWith_call (hostR N g key) (.inl (.inr x)) w
@[simp] theorem runR_own (z : Y.firm.Early) : runR N g key (own (V := Own.Val) (.inr z)) w = .pure (g.own z, w) := lawWith_call (hostR N g key) (.inr (.inr z)) w
@[simp] theorem runR_inner (x : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) :
    runR N g key (inner x) w = (fixed (fun z => g.hash (.inl z)) x).map (·, w) :=
  lawWith_fixed (fun z => lawWith_call (hostR N g key) (.inr (.inl (.inl z))) w) x
@[simp] theorem runR_engine (s : Copy Y E) (c : E.Call) : runR N g key (s.engine X c) w = (engOn X g.hash s c).map (·, w) := by
  rw [Copy.engine, runR_map, engOn, eng, runR, lawWith_still (k' := funcHost X g.hash) ?_]
  · simp only [PMF.map_comp]; rfl
  rintro ((u | z) | z) f
  · exact runR_inner ..
  · exact runR_inner ..
  · exact (runR_map w _ _).trans ((congrArg (PMF.map _) (lawWith_call (hostR N g key) (.inr (.inl (.inr z))) w)).trans
      ((PMF.pure_map ..).trans (PMF.pure_map (·, w) _).symm))
end Right

/-! ## Code of the holders -/
section Party
variable (o : Ora Y)
@[simp] theorem fixed_early (z : Y.firm.Early) : fixed o (early z) = .pure (o.early z) := rfl
@[simp] theorem fixed_keysOf (a : Name) : fixed o (keysOf (X := Y.firm) a) = .pure (o.keys a) := rfl
/-- Code for a first family of calls reads the functions of this family. -/
theorem fixed_lift {Q Z : Type} {A : Q → Type} {V : Z → Type} (v : (z : Q ⊕ Z) → Two A V z) (x : Prog Q A α) :
    fixed v (lift x) = fixed (fun z => v (.inl z)) x := fixed_via _ _ _ (fun _ => rfl) x
theorem fixed_each {Z : Type} {V : Z → Type} (v : (z : Z) → V z) {n : ℕ} (k : Fin n → Prog Z V β) (y : Fin n → β) (e : ∀ a, fixed v (k a) = .pure (y a)) :
    fixed v (each n k) = .pure y := by
  letI := plain; exact Run.Touch.each_pure v k y e
theorem fixed_remake (A : Mat) (a : Name) (j : p.Party) (c : Y.firm.Claimed) : fixed o (remake early A a j c) = .pure (remade o j A a c) := by
  rw [remake, fixed_bind, fixed_early, PMF.pure_bind, fixed_bind,
    fixed_each o _ (fun l => if l ∈ (members a).erase j then o.early (.pad a s(j, l) (c.keys l)) else 0) fun l => by split_ifs <;> rfl, PMF.pure_bind]
  rfl
end Party

/-! ## The calls of the batches that are not quiet -/
variable (h : Hashes E) (m : E.Mem) (s : E.Sim) (f : (F.setting C C').Func)
theorem eng_hash (z) : eng X h (.inl z) ((m, s), f) = .pure (h z, (m, s), f) := by
  rcases z with z | z <;> simp only [eng, code, Extra.front, lawWith_map, up, lawWith_call, funcHost, adversary, fixed_map, fixed_call, PMF.pure_map]
theorem eng_fix (k marks) : eng X h (.inr (.fix k marks)) ((m, s), f) = .pure (.done,
    (m, { s with base := { s.base with known := some (s.base.known.getD k) }, marks := some (s.marks.getD marks) }),
    { f with known := some (f.known.getD fun P => (k P).src) }) := by
  simp only [eng, code, Extra.front, Extra.simulator, Setting.simulator, lawWith_map, via_map, via_call, up, lawWith_call, funcHost, adversary,
    fixed_pure, PMF.pure_map]
theorem eng_draw (j) : eng X h (.inr (.draw j)) ((m, s), f) = if j ∉ C ∧ f.known.isSome then (unif F.Dg).map fun a => (.salt (some a), (m, s),
    { f with count := update f.count j (f.count j + 1), salt := update f.salt j (some a), stood := update f.stood j f.store })
    else .pure (.salt none, (m, s), f) := by
  simp only [eng, code, Extra.front, Extra.simulator, lawWith_map, up, lawWith_call, funcHost, user]
  split_ifs
  · simp only [fixed_map, fixed_sample, PMF.map_comp]; rfl
  · simp only [fixed_pure, PMF.pure_map]
theorem eng_result (j n) : eng X h (.inr (.result j n)) ((m, s), f) =
    .pure (.result (match f.stand j n with | .passed out => some out | _ => none), (m, s), f) := by
  simp only [eng, code, Extra.front, Extra.simulator, lawWith_map, up, lawWith_call, funcHost, user, fixed_pure, PMF.pure_map]
  cases f.stand j n <;> rfl
/-- What a start does to the functionality. -/
def started (X : Rules F C C') (h : Hashes E) (j : p.Party) (t : Bytes) (f : (F.setting C C').Func) : Option (F.Dg × ℕ) × (F.setting C C').Func :=
  (X.request t).elim (none, f) fun o => if j ∈ o.crew ∧ f.salt j = some (o.salt j) then
    let rid : F.Dg := h (.inl (.name (.inr t)))
    let B : (F.setting C C').Record := (f.records rid).getD ⟨.inr t, ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩, fun _ c => c.elim,
      f.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
    let f' := { f with salt := update f.salt j none }
    if B.x = .inr t ∧ B.priv j = none then (some (rid, f.count j), { f'.note rid { B with priv := update B.priv j (some ()) } with
      stand := put f.stand j (f.count j) (.joined rid) }) else (none, f')
  else (none, f)
/-- What the simulator and the tallies do after the functionality has taken a start. -/
def joinCode (X : Rules F C C') (j : p.Party) (t : Bytes) (rid : F.Dg) (n : ℕ) (u : E.Mem × E.Sim) :
    Prog (Lower E) Lower.Ans (Option F.Dg × E.Mem × E.Sim) := (X.profile.parse (.inr t)).elim (pure (none, u)) fun y => do
  let o ← (Setting.simulator X.profile matching (.started j n (.inr t) rid) u.2.base).via fun c => up (.inr c)
  Extra.commits' X.profile (fun z => call (R := Lower.Ans) (.inr z)) (Extra.simulator X.profile matching up) u.1 j n false
    ⟨y, ⟨rid, []⟩, .joining, 0, fun _ => rid⟩ { u.2 with base := o.2 }
/-- Its law. It makes no call of the functionality, so any state serves. -/
def joining (X : Rules F C C') (h : Hashes E) (j : p.Party) (t : Bytes) (rid : F.Dg) (n : ℕ) (u : E.Mem × E.Sim) : PMF (Option F.Dg × E.Mem × E.Sim) :=
  (lawWith (funcHost X h) (joinCode X j t rid n u) (firstFunc fun _ => (default, 0))).map (·.1)
theorem joinCode_law (j t rid n u) : lawWith (funcHost X h) (joinCode X j t rid n u) f = (joining X h j t rid n u).map (·, f) := by
  refine lawWith_idle (o := Sum.isLeft) (fun x e => ?_) ?_ _ _
  · rcases x with x | x
    · cases e
    · exact ⟨_, fun _ => rfl⟩
  have tally (v : Extra.Course (F.setting C C')) (x : E.Sim) : (Extra.commits' X.profile (fun z => call (R := Lower.Ans) (.inr z))
      (Extra.simulator X.profile matching up) u.1 j n false v x).Calls Sum.isLeft 0 := by
    unfold Extra.commits'
    dsimp only
    split_ifs
    · simp only [Extra.simulator, Bool.false_eq_true, false_and, if_false, pure_bind, bind_assoc]
      exact fun _ _ => ⟨le_rfl, fun _ => trivial⟩
    · trivial
  unfold joinCode
  cases e : X.profile.parse (.inr t) with
  | none => trivial
  | some y =>
    simp only [Option.elim_some, Setting.simulator, e, via_bind, via_sample, via_pure, bind_assoc, pure_bind]
    exact fun a => tally _ _
/-- A start calls the functionality once. -/
theorem eng_start (j t) : eng X h (.inr (.start j (.inr t) ())) ((m, s), f) = let r := started X h j t f
    r.1.elim (.pure (.refused, (m, s), r.2)) fun b => (joining X h j t b.1 b.2 (m, s)).map fun a => (.started b.1 a.1, a.2, r.2) := by
  have u : funcHost X h (.inl (.inl (.start j (.inr t) ()))) f = .pure (started X h j t f) := by
    simp only [funcHost, user, started, Rules.profile]
    cases X.request t with
    | none => rfl
    | some o =>
      simp only [Option.map_some, Option.elim_some]
      refine (apply_ite (fixed _) ..).trans ((ite_congr (propext ?_) (fun _ => ?_) fun _ => rfl).trans (apply_ite PMF.pure ..).symm)
      · exact ⟨fun a => ⟨a.1, a.2.1⟩, fun a => ⟨a.1, a.2, trivial, fun _ _ => False.elim, fun _ c => c.elim, fun _ c => c.elim⟩⟩
      · rw [fixed_bind, fixed_call, PMF.pure_bind, fixed_pure]
        congr!
  have q : X.request t = none → (started X h j t f).1 = none := fun e => by simp only [started, e, Option.elim_none]
  simp only [eng, code, Extra.front, Extra.simulator, bind_assoc, lawWith_seq, up, lawWith_call, u, PMF.pure_bind]
  generalize started X h j t f = r at q
  obtain ⟨_ | ⟨rid, n⟩, f'⟩ := r
  · simp only [pure_bind, lawWith_pure, PMF.pure_map, Option.elim_none, PMF.pure_bind]
  have e := joinCode_law (X := X) h f' j t rid n (m, s)
  unfold joinCode at e
  cases c : X.profile.parse (.inr t) with
  | none => exact absurd (q (Option.map_eq_none_iff.1 c)) nofun
  | some y =>
    rw [c] at e
    simp only [Option.elim_some, lawWith_seq] at e ⊢
    simp only [lawWith_map, PMF.bind_map, comp_def]
    rw [← PMF.map_bind]
    refine (congrArg (fun z => (PMF.map _ z).map _) e).trans ?_
    simp only [PMF.map_comp]; rfl

end RobustTables.Batch.Over
