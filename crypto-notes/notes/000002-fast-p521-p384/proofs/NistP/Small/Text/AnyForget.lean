import NistP.Small.Text.Any
import NistP.Small.Text.Survey
/-! # What calls on secrets show and leave, as text, for all values of cpu and all lengths -/
namespace NistP.Small.Text
variable [Routines]
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym
variable {C : Curve} {D : Dump} {X : Format C.p} {F : Calls}

/-- As `timed`, with any words for CPU, PACE, MODE, the length and CHOICE as further arguments. -/
def anyTimed (size : ℕ) (curve peer : List ℕ) : String :=
  edits (timed size curve peer) [("uint64_t *out) {", "uint64_t *out, uint64_t cpu, uint64_t pace, uint64_t mode, size_t length, uint64_t choice) {
  fastp_curve c;
  copy(c.opaque, kept.opaque, sizeof c / 8), c.opaque[CPU] = cpu, c.opaque[PACE] = pace, c.opaque[MODE] = mode, c.opaque[CHOICE] = choice;"),
    ("static const fastp_curve c =", "static const fastp_curve kept ="), (s!"digest, {size})", "digest, length)")]

def anyPlan (P : Program) (far : List String) (entries : List (String × List ℕ)) : Q.Plan :=
  (Q.find P far [] (fun f n => if n == 16 && (f == "" || f == "curve.c:digest_of") || n == 8 * curveWords then some (.ptr .all) else if n == 8 * peerWords then some (.ptr (.range (8 * peerTables) 8)) else none) entries []).1
theorem Planned.any {P far entries P' entries' K} (hp : P = P') (he : entries = entries') (_ : Isa.Kernel.Hint (anyPlan P' far entries') K) (h : quietBy K P' far entries' [] = true) :
    Planned P far entries [] := ⟨K, by subst_vars; exact h⟩

/-- As `anyCaller`; the work area is shown, and the array of a short digest holds the secret words too. -/
def leftCaller (D : Dump) (head : List ℕ) (a mask value skew : ℕ) (short : Bool) : String :=
  edits (anyCaller D head a mask value skew short) [("  if (0) copy(out", "  if (1) copy(out"), (s!"in + {moreAt D a + 2}, ", "in + 18, ")]
def leftEntry (D : Dump) (a n : ℕ) : Sum := { anyEntry D a n with objs := (anyEntry D a n).objs.take 1 ++ (entry D a n true).objs.tail }

/-- As Forgets, for the inputs whose length, input `moreAt D a + 1` of sign, is short or long. -/
def ForgetsAny (P : Program) (Y : Outside) (D : Dump) (a : ℕ) (short : Bool) (but : ℕ → Bool) : Prop :=
  let u := leftEntry D a (stated D a short)
  let apt (x : List W) : Prop := let n := (x.getD (moreAt D a + 1) 0).toNat; a = 2 → if short then n < D.form.size ∧ n ≤ unshifted D else D.form.size ≤ n
  ∃ φ : List W → List W, (∀ m args x, apt x → P.Loaded m → Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → Edge.Call P Y u.name args m (u.Gives m args (φ x))) ∧
    ∀ x x', apt x → apt x' → (∀ i, 27 ≤ i → x.getD i 0 = x'.getD i 0) → (φ x).getLast? = (φ x').getLast? → Equally (cellsOf (outBytes D.form.size a)) but (φ x) (φ x')

def known' (a : ℕ) (short : Bool) : List Bool := if a = 2 then (lengthTests 2 short []).map (·.1) else []
def fansAfter (D : Dump) (a : ℕ) (short : Bool) (but : ℕ → Bool) (ws : List Way) (h : Fan) : Bool :=
  (fanned (ws.map fun w => (w, taint 27 w.base w.rev)) 27 (cellsOf (outBytes D.form.size a)) but (fun _ => true) h (known' a short)).any fun w => Nat.blt (moreAt D a + 1) w.1.base &&
    marked (lengthTest (moreAt D a + 1) D.form.size D.form.bits short) ((known' a short).map fun _ => true) (w.1.tests.take (known' a short).length) (known' a short)
def leftAfter (D : Dump) (a : ℕ) (short : Bool) : List (List (List Bool)) := (leftPaths D a (stated D a short)).map (·.map (known' a short ++ ·))
def fanAfter (a : ℕ) (short : Bool) (ws : List Way) : Fan := (Plot.fanOf ws 40 (known' a short)).1

theorem marked_on {ok} {v : Isa.Sym.SV → W} (k : ∀ t b, ok t b = true → (v t ≠ 0 ↔ b = true)) : ∀ {π ts}, marked ok (π.map fun _ => true) (List.take π.length ts) π = true →
    ∀ i b, π[i]? = some b → (v (ts.getD i .poison) ≠ 0 ↔ b = true)
  | c :: π, t :: ts, h, i, b, e => by
    simp only [List.map_cons, List.length_cons, List.take_succ_cons, marked, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    cases i with
    | zero => cases e; exact k t _ h.1
    | succ i => exact marked_on k h.2 i b e

/-- STATUS: if the check on paths passes, a call over machines that obey forgets its secrets, for all values of cpu and lengths that its driver admits. -/
theorem forgets_any {R : C.S} {P T} {aids : List Fn} {jobs n r a short but Y f J control} (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true)
    (h : (decide (n ≤ D.form.size ∧ stated D a short = n ∧ D.form.size ≤ 72 ∧ D.form.bits < 2 ^ 64) && (outsides D n r).all fun u => (P.funcs.lookup u.name).isNone) = true)
    (c : Walks P rules (jobs.map (·.sum) ++ outsides D n r) (leftEntry D a n) (fansAfter D a short but)) (O : Obeys Y C D R X f) (Lv : Leaves Y D J control) : ForgetsAny P Y D a short but := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, rfl, h3, h4⟩, h5⟩ := h
  obtain ⟨F, t, -, -, -, hs, -⟩ := world' h1 hr.symm U wf (List.all_eq_true.1 h5) O Lv
  obtain ⟨ws, k, w, c⟩ := c
  simp only [fansAfter, Option.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at c
  obtain ⟨v, e, lt, mk⟩ := c
  obtain ⟨-, φ, p1, p2, -⟩ := fanned_sound (F := F) (Y := Y) (List.forall_mem_map.2 fun x hx => ⟨(w x hx).good t rules_ok hs, rfl⟩)
    (Q := fun x y => ∀ m args, P.Loaded m → Sym.Ins m _ _ args x → (List.zip _ args).Pairwise (PairOk _) → Edge.Call P Y _ args m ((leftEntry D a (stated D a short)).Gives m args y))
    (fun w g _ x o m args ld I pw => g.follows m args x ld I pw (Way.Good.on g o)) _ _ _ e
  have on (x : List W) (fit : a = 2 → if short = true then (x.getD (moreAt D a + 1) 0).toNat < D.form.size ∧ (x.getD (moreAt D a + 1) 0).toNat ≤ unshifted D else D.form.size ≤ (x.getD (moreAt D a + 1) 0).toNat) :
      On F v.1 (known' a short) x := by
    by_cases z : a = 2
    · refine marked_on (v := den (v.1.at F x)) (fun t b => ?_) mk
      exact lengthTest_sound h3 h4 (by rw [show v.1.at F x _ = _ from Fn.nodes_in F v.1.fn x _ lt]; exact fit z)
    · simp only [known', z, if_false]; nofun
  exact ⟨φ, fun m args x fit => p1 x (on x fit) m args, fun x x' a b s => p2 x x' s (on x a) (on x' b)⟩

end NistP.Small.Text
