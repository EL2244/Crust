import Refine.Glaze.Proof.Reader
/-! # Rules for steps that may refuse or not end -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

namespace Rules
variable {α β γ δ : Type}
theorem on {x : Result α} {f : α → Result γ} {s : Option β} {S : Option δ} {Q : α → β → Prop} {R : γ → δ → Prop}
    (h : Runs x s Q) (h0 : s = none → S = none) (h' : ∀ a y, s = some y → Q a y → Runs (f a) S R) : Runs (x >>= f) S R := by
  cases s with
  | none => cases (show x = .div from h); rw [h0 rfl]; show _ = _; simp
  | some y => exact Runs.step (spec_mono h fun a ha => h' a y rfl ha)
theorem run_ok (a : α) (f : α → Run β) : ((liftM (.ok a : Except Abort α) : Run α) >>= f).run = (f a).run := rfl
theorem run_err (e : Abort) (f : α → Run β) : ((liftM (.error e : Except Abort α) : Run α) >>= f).run = some (.error e) := rfl
theorem run_opt (o : Option α) (f : α → Run β) : ((liftM o : Run α) >>= f).run = o >>= fun a => (f a).run := by
  cases o <;> rfl
theorem run_call (x : Option (Option α)) (e : Abort) (f : α → Run β) :
    (Run.call x e >>= f).run = x >>= fun o => o.elim (some (.error e)) fun a => (f a).run := by
  rcases x with _ | _ | _ <;> rfl
theorem run_bind (x : Run α) (f : α → Run β) :
    (x >>= f).run = x.run >>= fun r => match r with | .ok a => (f a).run | .error e => some (.error e) := by
  rcases x with _ | _ | _ <;> rfl
theorem run_pure (a : α) : (pure a : Run α).run = some (.ok a) := rfl
theorem run_throw (e : Abort) : (throw e : Run α).run = some (.error e) := rfl
theorem need_pos {p : Prop} (h : p) (e : Abort) : need p e = .ok () := if_pos h
theorem need_neg {p : Prop} (h : ¬ p) (e : Abort) : need p e = .error e := if_neg h
theorem ok_bind (a : α) (f : α → Except Abort β) : ((.ok a : Except Abort α) >>= f) = f a := rfl
theorem err_bind (e : Abort) (f : α → Except Abort β) : ((.error e : Except Abort α) >>= f) = .error e := rfl
theorem map_get {l : List α} (f : α → β) [Inhabited β] {i : ℕ} (h : i < l.length) : (l.map f)[i]! = f l[i] := by
  rw [getElem!_pos _ _ (by simpa using h), List.getElem_map]
theorem two_cast (x : Usize) (a : Std.Array U8 2#usize) (i : U16) (hi : i = UScalar.cast .U16 x)
    (ha : a.val = List.map (@UScalar.mk .U8) i.bv.toLEBytes) : bytes a.val = two x.val := by
  have := toLE_bytes 2 i.bv
  rw [ha]
  refine this.trans ?_
  have e : i.bv.toNat = x.val % 256 ^ 2 := by rw [hi]; exact UScalar.cast_val_eq ..
  rw [e, two]
  simp only [le, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
  congr 1
  · exact Fin.ext (by simp only [Fin.ofNat]; omega)
  · congr 1; exact Fin.ext (by simp only [Fin.ofNat]; omega)
/-- A parser that reads in turn. -/
theorem parse_bind (p : Parse α) (f : α → Parse β) (s : Bytes) :
    (p >>= f).run s = (p.run s) >>= fun x => (f x.1).run x.2 := rfl
theorem parse_pure (a : α) (s : Bytes) : (pure a : Parse α).run s = some (a, s) := rfl
theorem all_none {p : Parse α} {s : Bytes} (h : p.run s = none) : p.all s = .error .malformed := by simp [Parse.all, h]
theorem all_some {p : Parse α} {s s' : Bytes} {x : α} (h : p.run s = some (x, s')) :
    p.all s = if s' = [] then .ok x else .error .malformed := by
  cases s' <;> simp [Parse.all, h]

theorem parsed_cases {α β : Type} {R : α → β → Prop} {p : Parse β} {s r x r'} (h : Parsed R p s r (x, r')) :
    (p.run s = none ∧ x = .Err .Malformed) ∨ ∃ y s' a, p.run s = some (y, s') ∧ x = .Ok a ∧ R a y ∧ Left r' s' := by
  have h := h.2
  split at h
  · rename_i y s' e; obtain ⟨a, h1, h2, h3⟩ := h; exact .inr ⟨y, s', a, e, h1, h2, h3⟩
  · rename_i e; exact .inl ⟨e, h⟩
theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x) := rfl
theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem from_err {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- The operator ? and pairs, for simp. -/
theorem tries : (∀ {T E : Type} (x : T), core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x)) ∧
    (∀ {T E : Type} (e : E), core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e))) ∧
    (∀ {T E : Type} (e : E), core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e)) ∧
    (∀ {A B : Type} (x : A) (f : A → Result B), ((ok x : Result A) >>= f) = f x) ∧
    ∀ {A B C : Type} (f : A → B → C) (a : A) (b : B), Std.uncurry f (a, b) = f a b :=
  ⟨branch_ok, branch_err, from_err, fun x f => bind_tc_ok x f, fun _ _ _ => rfl⟩
/-- A fold that may refuse, as a fold on results. -/
def stuck (g : α → ℕ → Run α) (r : Except Abort α) (k : ℕ) : Option (Except Abort α) :=
  match r with | .ok t => (g t k).run | .error e => some (.error e)
theorem foldlM_run (g : α → ℕ → Run α) (l : List ℕ) (t : α) : (l.foldlM g t).run = l.foldlM (stuck g) (.ok t) := by
  have err (e : Abort) (l : List ℕ) : l.foldlM (stuck g) (.error e) = some (.error e) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldlM_cons]; exact ih
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, run_bind]
    refine congrArg (fun f => (g t a).run >>= f) (funext fun r => ?_)
    cases r with
    | ok t => exact ih t
    | error e => exact (err e l).symm
theorem put_used (p : session.Pool) (b : Usize) (x : session.Block) (v : Vec session.Block) (hv : v.val = p.state.val.set b.val x) :
    poolOf { p with state := v } = (poolOf p).put b.val (blockOf x) := by
  simp only [poolOf, Pool.put, hv, List.map_set]
theorem words_put {p : session.Pool} (h : PoolWords p) (b : Usize) (x : session.Block) (v : Vec session.Block)
    (hv : v.val = p.state.val.set b.val x) (hx : BlockWords x) : PoolWords { p with state := v } :=
  ⟨h.coins, h.link, h.toss, fun y hy => by
    rw [show ({ p with state := v } : session.Pool).state = v from rfl, hv] at hy
    rcases List.mem_or_eq_of_mem_set hy with m | rfl
    exacts [h.state y m, hx]⟩
theorem wipe_put (P : Pool) (Γ : Setting) (b : ℕ) (x y : Block) : ((P.put b x).wipe Γ b).put b y = (P.wipe Γ b).put b y := by
  simp only [Pool.put, Pool.wipe, List.set_set]

end Rules

end Refine.Glaze
