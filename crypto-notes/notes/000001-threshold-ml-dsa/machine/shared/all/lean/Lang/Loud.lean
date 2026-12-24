import Lang.PrintC
import Lang.Types
import Lang.Trace
/-! The printers write public expressions plainly, so compilers may branch on any part of them. In a checked program all these
values are public: the program that shows them in its leakage passes the check too, and has the same other events. -/
namespace Threshold.Lang

/-- The value of e, which the division puts into the leakage. -/
def Expr.shownIf (e : Expr) (b : Bool) : Expr := if b then .bin .and .u64 e (.bin .div .u64 e (.lit 1)) else e
/-- Shows each value that C.expr h pub prints plainly. -/
def Expr.loud (h : Head) (pub : Bool) : Expr → Expr
  | .lit n => .lit n
  | .len a => .len a
  | .var x => (Expr.var x).shownIf (pub || C.Expr.isPub h (.var x))
  | .get a i => (Expr.get a (i.loud h true)).shownIf (pub || C.Expr.isPub h (.get a i))
  | .tab T i => (Expr.tab T (i.loud h true)).shownIf true
  | .bin o w a b => (Expr.bin o w (a.loud h pub) (b.loud h (pub || o.isShift))).shownIf (pub || C.Expr.isPub h (.bin o w a b))
  | .sel c a b => (Expr.sel (c.loud h pub) (a.loud h pub) (b.loud h pub)).shownIf (pub || C.Expr.isPub h (.sel c a b))
  | .low w e => .low w (e.loud h pub)
  | .fit w e => .fit w (e.loud h pub)
def Slice.loud (h : Head) (x : Slice) : Slice := ⟨x.a, x.off.loud h true, x.len.loud h true⟩
/-- Conditions, bounds, indices, offsets and lengths are printed plainly. -/
def Stmt.loud (h : Head) : Stmt → Stmt
  | .skip => .skip
  | .stop => .stop
  | .seq a b => .seq (a.loud h) (b.loud h)
  | .set x e => .set x (e.loud h false)
  | .put a i e => .put a (i.loud h true) (e.loud h false)
  | .ite c a b => .ite (c.loud h true) (a.loud h) (b.loud h)
  | .for i lo hi b => .for i (lo.loud h true) (hi.loud h true) (b.loud h)
  | .call g b res x args arrs => .call g (b.loud g) (res.loud g false) x (args.map (·.loud h false)) (arrs.map (·.loud h))
  | .xof d y ys => .xof d (y.loud h) (ys.map (·.loud h))
  | .reveal x e => .reveal x (e.loud h false)
  | .reveals y z => .reveals (y.loud h) (z.loud h)
  | .commit y z b => .commit (y.loud h) (z.loud h) b
  | .reply y z => .reply (y.loud h) (z.loud h)
def Proc.loud (p : Proc) : Proc := { p with body := p.body.loud p.head }

variable {h : Head} {l pub b : Bool} {Γ Δ : Levels} {s : St} {e : Expr}

theorem level_eq (l : Bool) : ∀ (ls : List Lab) (i : Nat), level l ls i = (ls[i]?.map (·.at l)).getD false
  | [], i => by
    show Nat.beq ((0 >>> i) &&& 1) 1 = false
    rw [Nat.zero_shiftRight]; rfl
  | x :: ls, 0 => by
    show Nat.beq ((2 * mask l ls + cond (x.at l) 1 0) &&& 1) 1 = x.at l
    rw [Nat.and_one_is_mod]
    cases x.at l
    · rw [show (2 * mask l ls + cond false 1 0) % 2 = 0 by simp]; rfl
    · rw [show (2 * mask l ls + cond true 1 0) % 2 = 1 by simp]; rfl
  | x :: ls, i + 1 => by
    have : (2 * mask l ls + cond (x.at l) 1 0) / 2 = mask l ls := by cases x.at l <;> simp <;> omega
    show Nat.beq (((2 * mask l ls + cond (x.at l) 1 0) >>> (i + 1)) &&& 1) 1 = _
    rw [Nat.shiftRight_succ_inside, this]
    exact level_eq l ls i
theorem level_pub {α : Type} {xs : List α} {f : α → Lab} {i : Nat} {d : α} (hp : (f (xs.getD i d) == .pub) = true) :
    level l (xs.map f) i = false := by
  rw [level_eq, List.getElem?_map]
  cases e : xs[i]? with
  | none => rfl
  | some x => rw [List.getD_eq_getElem?_getD, e, beq_iff_eq] at hp; exact congrArg (Lab.at l) hp
/-- What the C printer takes for public is public at every level. -/
theorem isPub_low : ∀ {e : Expr}, C.Expr.isPub h e = true → e.hi (h.env l) = false := by
  intro e
  induction e with
  | var x => exact fun he => level_pub he
  | get a i ih =>
    intro he; simp only [C.Expr.isPub, Bool.and_eq_true] at he
    exact Bool.or_eq_false_iff.2 ⟨level_pub he.1, ih he.2⟩
  | _ => simp_all [C.Expr.isPub, Expr.hi]

theorem shownIf_eval : (e.shownIf b).eval s = e.eval s := by
  cases b
  · rfl
  · show (e.eval s).bind (fun x => ((e.eval s).bind fun y => some (y / 1)).bind fun z => some (x &&& z)) = _
    cases e.eval s <;> simp
theorem shownIf_hi : (e.shownIf b).hi Γ = e.hi Γ := by cases b <;> simp [Expr.shownIf, Expr.hi]
theorem shownIf_narrow (he : e.narrow = true) : (e.shownIf b).narrow = true := by cases b <;> simp [Expr.shownIf, Expr.narrow, he]
theorem shownIf_ok (he : e.ok Γ = true) (hb : b = true → e.hi Γ = false) : (e.shownIf b).ok Γ = true := by
  cases b <;> simp_all [Expr.shownIf, Expr.ok, Expr.hi, Op.first, Op.second, Op.wide]

theorem loud_eval (e : Expr) : ∀ pub, (e.loud h pub).eval s = e.eval s := by
  induction e <;> intro _ <;> simp only [Expr.loud, shownIf_eval, Expr.eval, *]
theorem loud_hi (e : Expr) : ∀ pub, (e.loud h pub).hi Γ = e.hi Γ := by
  induction e <;> intro _ <;> simp only [Expr.loud, shownIf_hi, Expr.hi, *]
theorem loud_narrow (e : Expr) : ∀ pub, e.narrow = true → (e.loud h pub).narrow = true := by
  induction e with
  | bin o w a b iha ihb =>
    intro pub he
    refine shownIf_narrow ?_
    cases o <;> try exact he
    exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 he).imp (iha _) (ihb _))
  | sel c a b _ iha ihb =>
    intro pub he
    exact shownIf_narrow (Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 he).imp (iha _) (ihb _)))
  | lit | low | fit => exact fun _ he => he
  | _ => exact fun _ he => nomatch he
theorem loud_ok (e : Expr) : ∀ pub, e.ok (h.env l) = true → (pub = true → e.hi (h.env l) = false) → (e.loud h pub).ok (h.env l) = true := by
  have low : ∀ {e : Expr} {pub : Bool}, (pub = true → e.hi (h.env l) = false) → (pub || C.Expr.isPub h e) = true → e.hi (h.env l) = false :=
    fun hp hb => (Bool.or_eq_true_iff.1 hb).elim hp isPub_low
  induction e with
  | lit | len => exact fun _ he _ => he
  | var x => exact fun _ he hp => shownIf_ok he (low hp)
  | get a i ih =>
    intro pub he hp
    simp only [Expr.ok, Bool.and_eq_true, Bool.not_eq_true'] at he
    exact shownIf_ok (by simp [Expr.ok, loud_hi, he.2, ih true he.1 fun _ => he.2]) fun hb => by simpa [Expr.hi, loud_hi] using low hp hb
  | tab T i ih =>
    intro pub he hp
    simp only [Expr.ok, Bool.and_eq_true, Bool.not_eq_true'] at he
    exact shownIf_ok (by simp [Expr.ok, loud_hi, he.2, ih true he.1 fun _ => he.2]) fun _ => by simp [Expr.hi, loud_hi, he.2]
  | bin o w a b iha ihb =>
    intro pub he hp
    refine shownIf_ok ?_ fun hb => by simpa [Expr.hi, loud_hi] using low hp hb
    simp only [Expr.ok, Expr.hi, loud_hi, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
      Bool.or_eq_false_iff] at he hp ⊢
    refine ⟨⟨⟨⟨iha _ he.1.1.1.1 fun e => (hp e).1, ihb _ he.1.1.1.2 fun e => ?_⟩, he.1.1.2⟩, he.1.2⟩,
      he.2.imp id fun k => ⟨k.1.imp (loud_narrow _ _) id, k.2.imp (loud_narrow _ _) id⟩⟩
    exact (Bool.or_eq_true_iff.1 e).elim (fun e => (hp e).2) fun e => he.1.2 (by cases o <;> first | rfl | cases e)
  | sel c a b ihc iha ihb =>
    intro pub he hp
    refine shownIf_ok ?_ fun hb => by simpa [Expr.hi, loud_hi] using low hp hb
    simp only [Expr.ok, Expr.hi, Bool.and_eq_true, Bool.or_eq_false_iff] at he hp ⊢
    exact ⟨⟨ihc _ he.1.1 fun e => (hp e).1.1, iha _ he.1.2 fun e => (hp e).1.2⟩, ihb _ he.2 fun e => (hp e).2⟩
  | low w e ih | fit w e ih => exact fun pub he hp => ih pub he hp
theorem loud_ok0 (he : e.ok (h.env l) = true) : (e.loud h false).ok (h.env l) = true := loud_ok e false he nofun
theorem loud_pub (he : e.pub (h.env l) = true) : (e.loud h true).pub (h.env l) = true := by
  simp only [Expr.pub, Bool.and_eq_true, Bool.not_eq_true', loud_hi] at he ⊢
  exact ⟨loud_ok e true he.1 fun _ => he.2, he.2⟩
theorem loud_slice {x : Slice} (hx : x.ok (h.env l) = true) : (x.loud h).ok (h.env l) = true :=
  Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 hx).imp loud_pub loud_pub)

theorem loud_anyVar : ∀ (vs : List Var) (es : List Expr), anyVar Γ vs (es.map (·.loud h false)) = anyVar Γ vs es
  | [], _ => by simp [anyVar]
  | _ :: _, [] => rfl
  | _ :: vs, _ :: es => by simp only [List.map_cons, anyVar, loud_hi, loud_anyVar vs es]
theorem loud_anyArr : ∀ (ps : List Arr) (xs : List Slice), anyArr Γ ps (xs.map (·.loud h)) = anyArr Γ ps xs
  | [], _ => by simp [anyArr]
  | _ :: _, [] => rfl
  | _ :: ps, _ :: xs => by simp only [List.map_cons, anyArr, loud_anyArr ps xs]; rfl
theorem loud_argsIn : ∀ (j : Nat) (es : List Expr), argsIn (h.env l) Δ j es = true → argsIn (h.env l) Δ j (es.map (·.loud h false)) = true
  | _, [], _ => rfl
  | j, e :: es, he => by
    simp only [List.map_cons, argsIn, Bool.and_eq_true, loud_hi] at he ⊢
    exact ⟨⟨loud_ok0 he.1.1, he.1.2⟩, loud_argsIn _ es he.2⟩
theorem loud_arrsIn : ∀ (j : Nat) (xs : List Slice), arrsIn (h.env l) Δ j xs = true → arrsIn (h.env l) Δ j (xs.map (·.loud h)) = true
  | _, [], _ => rfl
  | j, x :: xs, he => by
    simp only [List.map_cons, arrsIn, Bool.and_eq_true] at he ⊢
    exact ⟨⟨loud_slice he.1.1, he.1.2⟩, loud_arrsIn _ xs he.2⟩
theorem loud_arrsOut : ∀ (j : Nat) (ps : List Arr) (xs : List Slice), arrsOut Γ Δ j ps (xs.map (·.loud h)) = arrsOut Γ Δ j ps xs
  | _, [], _ => by simp [arrsOut]
  | _, _ :: _, [] => rfl
  | j, _ :: ps, _ :: xs => by simp only [List.map_cons, arrsOut, loud_arrsOut (j + 1) ps xs]; rfl
theorem loud_callOk {g : Head} {k : Bool} {res : Expr} {x : Option Nat} {args : List Expr} {arrs : List Slice}
    (hc : callOk (h.env l) (g.env k) g res x args arrs = true) :
    callOk (h.env l) (g.env k) g (res.loud g false) x (args.map (·.loud h false)) (arrs.map (·.loud h)) = true := by
  simp only [callOk, Bool.and_eq_true, loud_arrsOut] at hc ⊢
  refine ⟨⟨⟨loud_argsIn _ _ hc.1.1.1, loud_arrsIn _ _ hc.1.1.2⟩, hc.1.2⟩, ?_⟩
  cases x with
  | none => exact loud_ok0 hc.2
  | some x => have := hc.2; simp only [resOut, Bool.and_eq_true, loud_hi] at this ⊢; exact ⟨loud_ok0 this.1, this.2⟩

theorem Stmt.loud_ok (c : Stmt) : ∀ {h : Head} {l : Bool}, c.ok (h.env l) = true → (c.loud h).ok (h.env l) = true := by
  induction c with
  | skip | stop => exact fun _ => rfl
  | call g b res x args arrs ih =>
    intro h l hc
    simp only [Stmt.loud, Stmt.ok, loud_anyVar, loud_anyArr] at hc ⊢
    revert hc
    cases (anyVar (h.env l) g.vars args || anyArr (h.env l) g.params arrs) <;>
      exact fun hc => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 hc).imp loud_callOk ih)
  | xof d y ys =>
    intro h l hc
    simp only [Stmt.loud, Stmt.ok, Bool.and_eq_true, List.all_map, List.all_eq_true, Function.comp_def] at hc ⊢
    exact ⟨⟨loud_slice hc.1.1, fun x hx => loud_slice (hc.1.2 x hx)⟩, hc.2⟩
  | reply y z =>
    intro h l hc
    simp only [Stmt.loud, Stmt.ok, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨loud_slice hc.1.1, loud_slice hc.1.2⟩, hc.2⟩
  | seq a b iha ihb => exact fun hc => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 hc).imp iha ihb)
  | ite c a b iha ihb =>
    intro h l hc
    simp only [Stmt.loud, Stmt.ok, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨loud_pub hc.1.1, iha hc.1.2⟩, ihb hc.2⟩
  | «for» i lo hi b ih =>
    intro h l hc
    simp only [Stmt.loud, Stmt.ok, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨loud_pub hc.1.1, loud_pub hc.1.2⟩, ih hc.2⟩
  | _ => intro h l hc; simp_all [Stmt.loud, Stmt.ok, loud_hi, loud_ok0, loud_pub, loud_slice]

variable {O : Oracle}
theorem loud_value : value keepMarks s (e.loud h pub) = value keepMarks s e := by unfold value; rw [loud_eval]; rfl
theorem loud_shown : shown keepMarks s (e.loud h pub) = shown keepMarks s e := by unfold shown; rw [loud_value]
theorem loud_region {x : Slice} : region keepMarks s (x.loud h) = region keepMarks s x := by
  unfold region; simp only [Slice.loud, loud_shown]; rfl
theorem Stmt.loud_exec (c : Stmt) : ∀ (h : Head) (s : St), exec (askO O) keepMarks (c.loud h) s = exec (askO O) keepMarks c s := by
  induction c <;> intro h s <;>
    simp only [Stmt.loud, exec, loud_value, loud_shown, loud_region, List.mapM_map, Function.comp_def, *]

/-- **Plainly printed values are public.** -/
theorem Proc.loud_checked {p : Proc} (hp : p.entryChecked = true) : p.loud.entryChecked = true := by
  simp only [Proc.entryChecked, Bool.and_eq_true] at hp ⊢
  exact ⟨⟨⟨Stmt.loud_ok _ hp.1.1.1, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩
theorem Proc.loud_marks (O : Oracle) (p : Proc) (ins : List Bytes) : marks O p.loud ins = marks O p ins := by
  cases hf : p.head.fits 0 (ins.map (·.length))
  · unfold marks; rw [trace_of_not_fits O p ins hf, trace_of_not_fits O p.loud ins hf]
  · rw [marks_of_fits O p ins hf, marks_of_fits O p.loud ins hf]
    unfold den; rw [show p.loud.body = p.body.loud p.head from rfl, Stmt.loud_exec]; rfl

end Threshold.Lang
