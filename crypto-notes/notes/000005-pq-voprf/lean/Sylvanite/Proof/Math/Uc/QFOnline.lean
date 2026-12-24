import Sylvanite.Proof.Math.Uc.QFSound
import Sylvanite.Proof.Math.Quantum.SearchInst
import Sylvanite.Proof.Math.Uc.QFVirt
/-! Online extraction of keys from a sound view predicate on the linked oracle. -/
open ENNReal Filter
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

section Marks
variable {K Y E : Type} {R : K → Type} {R₂ : Y → Type} {M : Reg (K ⊕ Y)} {α β : Type}

abbrev LE' (R : K → Type) (R₂ : Y → Type) (M : Reg (K ⊕ Y)) (β E : Type) :=
  Comp (LQ R R₂ M β ⊕ E) (SumR LR fun _ => Unit)

def skipL (c : LE' R R₂ M β E α) : LG R R₂ M β α :=
  c.subst fun | .inl x => ask x | .inr _ => pure ()

open Classical in
noncomputable def guardL (g : E → Part R → β) (ok : E → β → Prop) :
    LE' R R₂ M β E α → LG R R₂ M β (Option α)
  | .pure a => .pure (some a)
  | .query (.inl x) k => .query x fun r => guardL g ok (k r)
  | .query (.inr e) k => .query (.inl (.inr (g e))) fun b => if ok e b then guardL g ok (k ()) else .pure none
  | .sample p k => .sample p fun b => guardL g ok (k b)

theorem guardL_liftL (g : E → Part R → β) (ok) {γ} (p : LG R R₂ M β γ) (k : γ → LE' R R₂ M β E α) :
    guardL g ok (liftL p >>= k) = p >>= fun a => guardL g ok (k a) := by
  induction p with
  | pure a => rfl
  | query x f ih => exact congrArg (Comp.query x) (funext ih)
  | sample p f ih => exact congrArg (Comp.sample p) (funext ih)

variable {Q : Type} {R' : Q → Type} {M' : Reg Q}

/-- A translation of the calls, with the marks kept. -/
def onMarks (h : ∀ x : LQ R R₂ M β, GameX R' M' β (LR x)) :
    ∀ x : LQ R R₂ M β ⊕ E, GameE R' M' β E (SumR LR (fun _ => Unit) x)
  | .inl x => toE (h x)
  | .inr e => mark e

variable [DecidableEq Q] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

theorem skip_onMarks (h : ∀ x : LQ R R₂ M β, GameX R' M' β (LR x)) (c : LE' R R₂ M β E α) :
    skip (c.subst (onMarks h)) = (skipL c).subst h := by
  rw [skipL, subst_subst, skip, subst_subst]
  congr 1
  funext x
  rcases x with x | e
  · exact (skip_toE (E := E) (h x)).trans (subst_ask ..).symm
  · rfl

theorem guard_onMarks (h : ∀ x : LQ R R₂ M β, GameX R' M' β (LR x)) {g : E → Part R → β}
    {g' : E → Part R' → β} (hg : ∀ e, h (.inl (.inr (g e))) = askX (.inr (g' e))) (ok)
    (c : LE' R R₂ M β E α) : guard g' ok (c.subst (onMarks h)) = (guardL g ok c).subst h := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  | query x k ih =>
    rcases x with x | e
    · rw [subst_query, guard_bind, onMarks, guard_toE, guardL, subst_query, bind_map_left]
      exact congrArg _ (funext ih)
    · rw [guardL, subst_query, subst_query, hg]
      refine congrArg (Comp.query _) (funext fun b => ?_)
      show _ = Comp.subst h _
      split_ifs
      · exact ih ()
      · rfl
end Marks

theorem bind_eq_bind' {Q : Type} {R : Q → Type} {α β} (c : Comp Q R α) (k : α → Comp Q R β) :
    c >>= k = c.bind k := rfl

theorem flat_val {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    {M : Reg Q} {α β} (P : Prog R M Q R α) (g : α → ℝ≥0∞) :
    wp ((toX β (toGame P)).sim coX []) (out fun o => g o.1) (start R M) = Ex ((Final.qrom R M).run P) g := by
  rw [sim_toX, ← cval, ← law_eq_cval, ← qrom_run_eq_law]

theorem run_liftR_at {Q : Type} {R : Q → Type} {M : Reg Q} {α} (H : ∀ q, R q) (p : Comp Q R α)
    (s : Ket M.W × Unit) : (liftR p : Prog R M Q R α).run
      (stepAt (fun _ : Unit => H) fun q u => PMF.pure (H q, u)) s = (p.eval H).map (·, s) := by
  induction p with
  | pure a => simp [liftR, PMF.pure_map]
  | query q k ih => simp [liftR, stepAt, PMF.pure_map] at ih ⊢; exact ih _
  | sample p k ih => simp [liftR, PMF.map_bind] at ih ⊢; simp [ih]

theorem _root_.Sylvanite.Mean.add_const' {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    {f : (∀ q, R q) → ℝ≥0∞} {v} (h : Mean f v) (c : ℝ≥0∞) : Mean (fun H => f H + c) (v + c) :=
  h.add (by simp [Mean, ex_const])

namespace Foreign
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK Lk : Type}
  (F : Foreign RK T RZ N Ref Key Ld CK) [DecidableEq Ref] [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A] [Nonempty A]
  [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype Lk] [DecidableEq Lk] [Nonempty Lk]
  {M : Reg (Q3 K T Z)} {α : Type}

def toL {γ} (p : Comp (Q3 K T Z) (R3 RK A RZ) γ) : LG RK (RY A RZ) M (Option Key) γ :=
  p.subst fun
    | .inl c => askL (.inl (.inl (.inr (.ask c))))
    | .inr y => askL (.inr y)

variable {F} (nice : F.Found → Prop)

open Classical in
/-- World 1, stopped at the first key that is not nice, with a mark at each new reference. -/
noncomputable def marked : F.Ctx A M α → Ren.Fixed Ref Key →
    LE' RK (RY A RZ) M (Option Key) (Ld × F.Found) (Ld ⊕ α)
  | .pure a, _ => .pure (.inr a)
  | .sample p k, s => .sample p fun b => marked (k b) s
  | .query (.inl o) k, s => .query (.inl (.inl (.inl (.inl o)))) fun r => marked (k r) s
  | .query (.inr (.inl (.inr (.load l)))) k, s => liftL (toL (onKZ (F.load l))) >>= fun
    | none => marked (k none) s
    | some x => if (s.lookup (F.ref x.1)).isSome then marked (k (some x.1)) s else
      if nice x then .query (.inr (l, x)) fun _ =>
        marked (k (some x.1)) (s ++ [(F.ref x.1, some (F.keyOf x.1))]) else .pure (.inl l)
  | .query (.inr x) k, s => liftL (toL (F.one x s)) >>= fun o => marked (k o.1) o.2

open Classical in
noncomputable def plain : F.Ctx A M α → Ren.Fixed Ref Key →
    Prog (R3 RK A RZ) M (Q3 K T Z) (R3 RK A RZ) (Ld ⊕ α)
  | .pure a, _ => .pure (.inr a)
  | .sample p k, s => .sample p fun b => plain (k b) s
  | .query (.inl o) k, s => .query (.inl o) fun r => plain (k r) s
  | .query (.inr (.inl (.inr (.load l)))) k, s => liftR (onKZ (F.load l)) >>= fun
    | none => plain (k none) s
    | some x => if (s.lookup (F.ref x.1)).isSome then plain (k (some x.1)) s else
      if nice x then plain (k (some x.1)) (s ++ [(F.ref x.1, some (F.keyOf x.1))]) else .pure (.inl l)
  | .query (.inr x) k, s => liftR (F.one x s) >>= fun o => plain (k o.1) o.2

theorem flat_toL {γ} (p : Comp (Q3 K T Z) (R3 RK A RZ) γ) :
    (toL (M := M) (Key := Key) p).subst flatL = toX (Option Key) (toGame (liftR p)) := by
  simp only [toL, toX, toGame, liftR, subst_subst]
  congr 1; funext x; rcases x with c | y <;> rfl

theorem skipL_liftL {E β γ δ} (p : LG RK (RY A RZ) M β γ) (k : γ → LE' RK (RY A RZ) M β E δ) :
    skipL (liftL p >>= k) = p >>= fun a => skipL (k a) := by
  simp only [skipL, subst_bind, liftL, subst_subst]; congr 1; exact subst_ask_id p

theorem flat_skip (c : F.Ctx A M α) (s) :
    (skipL (marked nice c s)).subst flatL = toX (Option Key) (toGame (plain nice c s)) := by
  have b : ∀ {γ δ} (p : Prog (R3 RK A RZ) M (Q3 K T Z) (R3 RK A RZ) γ) (k : γ → Prog _ M _ _ δ),
      toX (Option Key) (toGame (p >>= k)) = toX (Option Key) (toGame p) >>= fun a => toX _ (toGame (k a)) :=
    fun p k => by simp only [toX, toGame, subst_bind]
  induction c generalizing s with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)
  | query x k ih =>
    rcases x with o | (q | l | l) | n
    · exact congrArg (Comp.query _) (funext fun r => ih r s)
    case inr.inl.inr.load =>
      rw [marked, plain, skipL_liftL, subst_bind, flat_toL, b]
      congr 1; funext o
      rcases o with _ | x
      · exact ih _ _
      · dsimp only; split_ifs
        exacts [ih _ _, ih _ _, rfl]
    all_goals
      rw [marked, plain, skipL_liftL, subst_bind, flat_toL, b]
      · exact congrArg _ (funext fun o => ih _ _)
      all_goals simp

/-! ### The stop at keys that are not nice -/

def SameKeys (s s' : Ren.Fixed Ref Key) : Prop := ∀ r, s.lookup r = s'.lookup r

theorem one_same (H : ∀ q : Q3 K T Z, R3 RK A RZ q) (x : CQ K T Z Ref Ld N)
    (hx : ∀ l, x ≠ .inl (.inr (.load l))) {s s' : Ren.Fixed Ref Key} (h : SameKeys s s') :
    ∃ p : PMF (CR RK A RZ CK x), ∃ u : Ren.Fixed Ref Key, (F.one x s).eval H = p.map (·, u ++ s) ∧
      (F.one x s').eval H = p.map (·, u ++ s') := by
  rcases x with (q | l | l) | n
  · exact ⟨PMF.pure (H q), [], by simp [one], by simp [one]⟩
  · exact ⟨PMF.pure (), l.map (·, none), by simp [one, PMF.pure_map], by simp [one, PMF.pure_map]⟩
  · exact absurd rfl (hx l)
  · refine ⟨((F.one (.inr n) s).eval H).map Prod.fst, [], ?_, ?_⟩ <;> simp only [one, ← h _] <;>
      cases (s.lookup (F.colN n)).join <;> simp only [eval_bind, PMF.map_bind] <;>
      first
      | (simp [PMF.pure_map]; done)
      | (congr 1; funext o; cases o <;> simp [PMF.pure_map])

theorem at_le (H : ∀ q : Q3 K T Z, R3 RK A RZ q) {b : Ld → ℝ≥0∞} {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1)
    (hb : ∀ l x, some x ∈ ((onKZ (F.load l)).eval H).support → ¬ nice x → 1 ≤ b l)
    (c : F.Ctx A M α) {s s'} (h : SameKeys s s') (st) :
    Ex ((c.sim (onCalls F.one) s).run (stepAt (fun _ : Unit => H) fun q u => PMF.pure (H q, u)) st)
      (fun o => g o.1.1) ≤
    Ex ((plain nice c s').run (stepAt (fun _ : Unit => H) fun q u => PMF.pure (H q, u)) st)
      fun o => o.1.elim b g := by
  induction c generalizing s s' st with
  | pure a => simp [plain, ex_pure]
  | sample p k ih =>
    simp only [plain, sim_sample, run_sample, ex_bind]
    exact ex_mono _ fun b _ => ih b h st
  | query x k ih =>
    have other : ∀ x : CQ K T Z Ref Ld N, (∀ l, x ≠ .inl (.inr (.load l))) →
        ∀ (u : CR RK A RZ CK x × _ → ℝ≥0∞) (u' : CR RK A RZ CK x × _ → ℝ≥0∞),
        (∀ r t t', SameKeys t t' → u (r, t) ≤ u' (r, t')) →
        Ex ((F.one x s).eval H) u ≤ Ex ((F.one x s').eval H) u' := fun x hx u u' hu => by
      obtain ⟨p, w, e, e'⟩ := one_same H x hx h
      rw [e, e', ex_map, ex_map]
      exact ex_mono _ fun r _ => hu _ _ _ fun r => by simp [List.lookup_append, h r]
    rcases x with o | (q | l | l) | n
    · simp only [plain, sim_query, onCalls, run_bind, run_map, run_query, ex_bind, ex_map, run_ask]
      exact ex_mono _ fun o _ => ih _ h _
    case inr.inl.inr.load =>
      simp only [plain, sim_query, onCalls, one, run_bind, run_liftR_at, ex_bind, ex_map, eval_map]
      refine ex_mono _ fun o ho => ?_
      rcases o with _ | x
      · exact ih _ (by simpa using h) _
      · dsimp only; split_ifs with h1 h2
        · refine ih _ (fun r => ?_) _
          by_cases e : r = F.ref x.1
          · subst e
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1
            simp [List.lookup_append, h _, hv]
          · simp [List.lookup_append, h r, List.lookup_cons, beq_false_of_ne e]
        · exact ih _ (fun r => by simp [List.lookup_append, h r]) _
        · simp only [run_pure, ex_pure, Sum.elim_inl]
          exact (ex_le_of_le _ fun _ _ => hg _).trans (hb l x ho h2)
    all_goals
      rw [plain]
      · simp only [sim_query, onCalls, run_bind, run_liftR_at, ex_bind, ex_map]
        exact other _ (by simp) _ _ fun r t t' ht => ih _ ht _
      all_goals simp

theorem cost_one {co} (hP : ∀ k n, (F.point k n).QBound co) (x : CQ K T Z Ref Ld N)
    (hx : ∀ l, x ≠ .inl (.inr (.load l))) (s) :
    (F.one (A := A) x s).QBound (wHash (RK := RK) (RZ := RZ) (A := A) (M := M) (.inr x) +
      (co + 1) * wOut (RK := RK) (RZ := RZ) (A := A) (M := M) (.inr x)) := by
  rcases x with (q | l | l) | n
  · exact (Cost.ask _).map _
  · exact .pure _ _
  · exact absurd rfl (hx l)
  · simp only [one, wHash, wOut, mul_one, zero_add]
    split
    · exact .pure _ _
    · refine Cost.bind (Cost.subst (fun x => ?_) (Cost.subst (w' := fun _ => 1) (fun _ => Cost.ask _) (hP _ _))) ?_
      · cases x <;> exact Cost.ask _
      · rintro (_ | t)
        exacts [.pure _ _, (Cost.ask _).map _]

theorem cost_onKZ {γ} {p : Comp (K ⊕ Z) (SumR RK RZ) γ} {n} (h : p.QBound n) :
    (onKZ (T := T) (A := A) p).QBound n := Cost.subst (fun x => by cases x <;> exact Cost.ask _) h

/-- The calls of a context, each counted with the queries that answer it. -/
def wAll (cl co : ℕ) (x : Op (R3 RK A RZ) M ⊕ CQ K T Z Ref Ld N) : ℕ :=
  wHash x + cl * wLoad x + (co + 1) * wOut x

theorem cost_plain {cl co} (hL : ∀ l, (F.load l).QBound cl) (hP : ∀ k n, (F.point k n).QBound co)
    {c : F.Ctx A M α} {t} (h : c.Cost (wAll cl co) t) (s) :
    (plain nice c s).Cost (weight 1 fun _ => 1) t := by
  have lift : ∀ {γ} {p : Comp (Q3 K T Z) (R3 RK A RZ) γ} {n}, p.QBound n →
      (liftR p : Prog (R3 RK A RZ) M (Q3 K T Z) (R3 RK A RZ) γ).Cost (weight 1 fun _ => 1) n :=
    fun h => by unfold liftR; exact Cost.subst (w := fun _ => 1) (fun _ => by exact Cost.ask _) h
  induction h generalizing s with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b s
  | query x k n _ ih =>
    rcases x with (I | q) | (q | l | l) | n
    · exact .query (Sum.inl (Op.act I)) _ _ fun r => ih r s
    · exact .query (Sum.inl (Op.query q)) _ _ fun r => ih r s
    case inr.inl.inr.load =>
      rw [plain]
      refine ((lift (cost_onKZ (hL l))).bind (m := n) ?_).mono (by simp [wAll, wHash, wLoad, wOut])
      rintro (_ | x)
      · exact ih _ _
      · dsimp only; split_ifs
        exacts [ih _ _, ih _ _, .pure _ _]
    all_goals
      rw [plain]
      · exact ((lift (cost_one (M := M) hP _ (by simp) s)).bind fun o => ih _ _).mono (by simp [wAll, wLoad])
      all_goals simp

/-! ### The guarded game is below the checked one -/

open Classical in
noncomputable def gOf (x : Ld × F.Found) : Part RK → Option Key := if nice x.2 then x.2.2 else fun _ => none
def okOf (x : Ld × F.Found) (k : Option Key) : Prop := k = some (F.keyOf x.2.1)

theorem guard_le (H : ∀ y : T ⊕ Z, RY A RZ y) (g : α → ℝ≥0∞) (c : F.Ctx A M α) (s L ψ) :
    wp (((guardL (gOf nice) okOf (marked nice c s)).subst (fixL H)).sim coX L)
      (out fun o => o.1.elim 0 (Sum.elim (fun _ => 0) g)) ψ ≤
    wp ((c.simE (checked (F := F) H) s).sim coX L) (out fun o => o.1.elim 0 fun a => g a.1) ψ := by
  induction c generalizing s L ψ with
  | pure a => exact le_rfl
  | sample p k ih => exact ex_mono _ fun b _ => ih b s L ψ
  | query x k ih =>
    rcases x with (I | q) | (q | l | l) | n
    iterate 2
      simp only [marked, guardL, subst_query, simE, checked, fixL, askX, ← bind_eq_bind', wp_sim_bind,
        wp_sim_map]
      exact wp_mono _ (fun o φ => ih _ _ _ _) _
    case inr.inl.inr.load =>
      simp only [marked, guardL_liftL, subst_bind, simE, checked, toL, onKZ, subst_subst, ← bind_eq_bind',
        wp_sim_bind, bind_assoc]
      refine le_of_eq_of_le (congrArg (fun p => wp (Comp.sim coX p L) _ ψ) ?_) (wp_mono _ ?_ _)
      · congr 1; funext x; cases x <;> rfl
      rintro ⟨_ | ⟨ck, e⟩, L'⟩ φ
      · exact ih _ _ _ _
      · dsimp only; split_ifs with h1 h2
        · exact ih _ _ _ _
        · rw [guardL, show gOf nice (l, ck, e) = e from if_pos h2]
          refine (wp_sim_query ..).trans_le (le_of_le_of_eq (wp_mono _ ?_ _) (wp_sim_query ..).symm)
          rintro ⟨o, L⟩ φ
          simp only [Comp.bind]
          by_cases e : o = some (F.keyOf ck)
          · subst e
            rw [if_pos (by rfl), if_pos rfl]; exact ih _ _ _ _
          · rw [if_neg (by exact e)]; exact (zero_mul _).trans_le zero_le
        · exact (zero_mul _).trans_le zero_le
    all_goals
      rw [marked]
      · simp only [guardL_liftL, subst_bind, simE, checked, toL, subst_subst, ← bind_eq_bind', wp_sim_bind,
          wp_sim_map]
        refine le_of_eq_of_le (congrArg (fun p => wp (Comp.sim coX p L) _ ψ) ?_)
          (wp_mono _ (fun o φ => ih _ _ _ _) _)
        congr 1; funext x; cases x <;> rfl
      all_goals simp

/-! ### The game with marks on the linked oracle -/

variable {V : Links (T ⊕ Z)} (U : Links.Virt RK (RY (T := T) A RZ) Lk M) (η : ∀ y : T ⊕ Z, RY A RZ y)

variable (V) in
def down (x : LQ RK (RY A RZ) M (Option Key)) :
    GameX (SumR RK (VR (RY (T := T) A RZ) Lk)) U.reg (Option Key) (LR x) := (U.call V η x).subst flatL

theorem down_toL {γ} (p : Comp (Q3 K T Z) (R3 RK A RZ) γ) :
    (toL (Key := Key) p).subst (down V U η) = toX _ (inGame (reads (linked V η p))) := by
  simp only [toL, toX, inGame, reads, linked, subst_subst]
  congr 1; funext x
  rcases x with c | y
  · rfl
  · simp only [askL, subst_ask, down, Links.Virt.call, liftR, subst_subst]; rfl

theorem det_linked {γ} {p : Comp (Q3 K T Z) (R3 RK A RZ) γ} (h : p.Det) :
    (linked (Lk := Lk) V η p).Det := by
  refine h.subst ?_
  rintro (c | y)
  · exact .ask _
  · refine Det.subst ?_ fun _ => .ask _
    unfold Links.link; split_ifs
    · exact .pure _
    · split
      exacts [.query _ _ fun _ => .pure _, .query _ _ fun _ => .query _ _ fun _ => .pure _]

theorem cost_linked {γ} {p : Comp (Q3 K T Z) (R3 RK A RZ) γ} {n} (h : p.QBound n) :
    (linked (Lk := Lk) V η p).QBound (3 * n) := by
  refine Cost.subst (w := fun _ => 3 * 1) ?_ (h.smul 3)
  rintro (c | y)
  · exact (Cost.ask _).mono (by simp)
  · show (liftR _ : Comp _ _ _).Cost _ _
    unfold liftR
    refine Cost.subst (w := fun _ => 1) (fun _ => by exact Cost.ask _) ?_
    unfold Links.link; split_ifs
    · exact .pure _ _
    · split
      exacts [((Cost.ask _).map _).mono (by simp),
        (Cost.bind (w := fun _ => 1) (n := 1) (m := 1) (by exact Cost.ask _)
          fun _ => by exact (Cost.ask _).map _).mono (by decide)]

theorem bind_liftL {γ δ E} (p : LG RK (RY A RZ) M (Option Key) γ) (k : γ → LE' RK (RY A RZ) M (Option Key) E δ) :
    (liftL p >>= k).subst (onMarks (down V U η)) =
      toE (p.subst (down V U η)) >>= fun a => (k a).subst (onMarks (down V U η)) := by
  simp only [subst_bind, liftL, toE, subst_subst, subst_ask, onMarks]

theorem cost_marked {cl co} (hL : ∀ l, (F.load l).QBound cl) (hP : ∀ k n, (F.point k n).QBound co)
    (W : CX (SumR RK (VR (RY (T := T) A RZ) Lk)) U.reg (Option Key) ⊕ (Ld × F.Found) → ℕ) (a mk : ℕ)
    (h₀ : ∀ I, W (.inl (.inl (.inl (.act I)))) = 0) (h₁ : ∀ q, W (.inl (.inl (.inl (.query q)))) ≤ a)
    (h₂ : ∀ q, W (.inl (.inl (.inr (.ask q)))) ≤ a) (h₃ : ∀ e, W (.inr e) ≤ mk)
    {c : F.Ctx A M α} {t} (h : c.Cost (fun x => a * 3 * wAll cl co x + mk * wLoad x) t) (s) :
    ((marked nice c s).subst (onMarks (down V U η))).Cost W t := by
  have lift : ∀ {γ} {p : Comp (Q3 K T Z) (R3 RK A RZ) γ} {n}, p.QBound n →
      (toE ((toL (Key := Key) p).subst (down V U η))).Cost W (a * (3 * n)) := fun h => by
    simp only [down_toL, toE, toX, inGame, reads, subst_subst]
    exact Cost.subst (w := fun _ => a * 1) (fun q => (Cost.ask _).mono (by simpa using h₂ q))
      ((cost_linked η h).smul a)
  induction h generalizing s with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b s
  | query x k n _ ih =>
    rcases x with (I | q) | (q | l | l) | n
    · rw [marked, subst_query]
      refine (Cost.bind (n := 0) ?_ fun r => ih r s).mono (by simp)
      simp only [onMarks, down, Links.Virt.call, toE, subst_map, askL, subst_ask, flatL, askX]
      exact ((Cost.ask _).mono (h₀ _).le).map _
    · rw [marked, subst_query]
      refine (Cost.bind (n := a + (a + a)) ?_ fun r => ih r s).mono (by simp [wAll, wHash, wLoad, wOut]; omega)
      simp only [onMarks, down, Links.Virt.call, toE, subst_bind, askL, subst_ask, flatL, askX]
      exact ((Cost.ask _).mono (h₁ _)).bind fun _ => ((Cost.ask _).mono (h₁ _)).bind fun _ =>
        (Cost.ask _).mono (h₁ _)
    case inr.inl.inr.load =>
      rw [marked, bind_liftL]
      refine ((lift (cost_onKZ (hL l))).bind (m := mk + n) ?_).mono
        (by simp [wAll, wHash, wLoad, wOut, mul_assoc, add_assoc])
      rintro (_ | x)
      · exact (ih _ _).mono (by omega)
      · dsimp only; split_ifs
        exacts [(ih _ _).mono (by omega), ((Cost.ask _).mono (h₃ _)).bind fun _ => ih _ _, .pure _ _]
    all_goals
      rw [marked, bind_liftL]
      · exact ((lift (cost_one (M := M) hP _ (by simp) s)).bind fun o => ih _ _).mono
          (by simp [wAll, wLoad, mul_assoc])
      all_goals simp

theorem tri_marked (hd : ∀ l, (F.load l).Det) (c : F.Ctx A M α) (s L) :
    Tri (fun (x : Ld × F.Found) L => nice x.2 ∧
      L.evalLog (linked (Lk := Lk) V η (onKZ (F.load x.1))) = some (some x.2))
      ((marked nice c s).subst (onMarks (down V U η))) L fun _ _ => True := by
  induction c generalizing s L with
  | pure a => trivial
  | sample p k ih => exact fun b _ => ih b s L
  | query x k ih =>
    rcases x with o | (q | l | l) | n
    · rw [marked, subst_query]; exact Tri.bind ((Tri.toE _ _).mono fun a L _ => ih a s L)
    case inr.inl.inr.load =>
      rw [marked, bind_liftL, down_toL]
      refine Tri.bind ((Tri.reads (det_linked η ((hd l).subst ?_)) L).mono ?_)
      · rintro (c | z) <;> exact .ask _
      rintro (_ | x) L' h
      · exact ih _ _ _
      · dsimp only; split_ifs with h1 h2
        exacts [ih _ _ _, ⟨⟨h2, h.1⟩, ih _ _ _⟩, trivial]
    all_goals
      rw [marked, bind_liftL]
      · exact Tri.bind ((Tri.toE _ _).mono fun a L _ => ih _ _ L)
      all_goals simp

/-- The number of calls on the linked oracle. -/
def calls (cl co q n nO : ℕ) : ℕ := 3 * (q + cl * n + (co + 1) * nO)

theorem insens_left {Y : Type} {R₂ : Y → Type} [DecidableEq Y] [∀ y, Fintype (R₂ y)] [∀ y, Nonempty (R₂ y)]
    {β} {rel : K → Prop} {e} {g : Part RK → β} (h : Insens rel e g) :
    Insens (R := SumR RK R₂) (fun _ => True) e fun p => g p.left := by
  refine ⟨fun p c _ => ?_, fun _ _ _ h => absurd trivial h⟩
  rcases c with c | y
  · have u : ∀ o, Part.left (Function.update p (.inl c) o) = Function.update (Part.left p) c o := fun o => by
      funext k; by_cases e : k = c
      · subst e; simp [Part.left]
      · simp [Part.left, e]
    simp only [u]
    by_cases hc : rel c
    · exact h.rel _ c hc
    · exact (pr_eq_zero fun u _ hu => hu (h.off _ c u hc)).trans_le zero_le
  · have u : ∀ o, Part.left (Function.update p (.inr y) o) = Part.left p := fun o => by
      funext k; simp [Part.left]
    simp only [u]
    exact (pr_eq_zero fun u _ hu => hu rfl).trans_le zero_le

variable {cl co m e εA} (S : F.Sound A Lk V cl co m e εA)

theorem online_at {c : F.Ctx A M α} {q n nO} (ht : c.Cost (wAll cl co) (q + cl * n + (co + 1) * nO))
    (hn : c.Cost wLoad n) {g : Ld ⊕ α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    rt (valFlat ((skipL (marked S.nice c [])).subst (U.call V η)) g) ≤
      rt (valFlat ((guardL (gOf S.nice) okOf (marked S.nice c [])).subst (U.call V η)) (·.elim 0 g) +
        (calls cl co q n nO * rt (8 * m (calls cl co q n nO))) ^ 2) +
        calls cl co q n nO * (8 * rt (2 * n * e)) := by
  classical
  set s := calls cl co q n nO
  have cm := fun W a mk h₀ h₁ h₂ h₃ => cost_marked (V := V) S.nice U η S.cost S.costP W a mk h₀ h₁ h₂ h₃
    ((ht.smul (a * 3)).add (hn.smul mk)) []
  have c1 := cm (Sum.elim (wqX fun _ => True) fun _ => 0) 1 0 (fun _ => rfl) (fun _ => le_rfl)
    (fun _ => by simp [wqX, wq, weight]) fun _ => le_rfl
  have c2 := cm (Sum.elim (fun | .inl (.inr (.prog ..)) => 1 | _ => 0) fun _ => 0) 0 0 (fun _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl
  have c3 := cm (wx fun _ => True) 1 0 (fun _ => rfl) (fun _ => by simp only [wx]; split_ifs <;> simp)
    (fun _ => by simp [wx]) fun _ => le_rfl
  have c4 := cm wm 0 1 (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl
  simp only [one_mul, zero_mul, add_zero, zero_add] at c1 c2 c3 c4
  have emp : ∀ b, start (SumR RK (VR (RY (T := T) A RZ) Lk)) U.reg b ≠ 0 → b.2 = fun _ => none :=
    fun b hb => by by_contra hn; exact hb (if_neg hn)
  have := online_search (t := 0) (s := s) (L := []) (ψ := start _ U.reg) (Good := S.Good η) (rel := fun _ => True)
    (g := fun x p => gOf S.nice x p.left) (ok := okOf) (e := e)
    (d := fun x => wqX (fun _ => True) x * rt (8 * m s) +
      (match x with | .inl (.inr (.prog ..)) => 1 | _ => 0 : ℕ) * 1)
    (fun x => insens_left (rel := S.rel) (by
      unfold gOf; split_ifs with h
      exacts [S.insens _ h, (Insens.const _).mono zero_le]))
    (fun x L db h hG => by
      simp only [okOf, gOf, if_pos h.1]
      exact S.ok η _ L _ h.2 h.1 _ (fun q r e => view_of_get e db) hG)
    (fun _ h => absurd trivial h)
    (by
      rintro (((I | q) | (q | ⟨q, r⟩)) | g)
      · exact .inr trivial
      · exact .inr ⟨m s, fun _ c _ => S.cap η s c, by simp [wqX, wq, weight]⟩
      · exact .inr ⟨m s, S.cap η s q, by
          simp only [wqX, wq, weight, Sum.elim_inl, if_true, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
          exact rt_mono (by gcongr; norm_num)⟩
      · exact .inl (by simp)
      · exact .inr trivial)
    (fun _ => by simp [wqX]) c1
    (Dl := s * rt (8 * m s))
    (((c1.costE (rt (8 * m s))).add (c2.costE 1)).mono (fun x => by cases x <;> simp) (by simp [s, calls]))
    c3 c4 (zero_add _).le (tri_marked S.nice U η S.det c [] [])
    (fun b hb => by simp [size, emp b hb])
    (onGood_start (S.empty η)) hg
  rw [skip_onMarks, guard_onMarks (g := gOf S.nice) _ (fun _ => rfl), nsq_start, rt_one, mul_one, mul_one] at this
  simp only [valFlat, subst_subst]
  exact this

theorem real_le {c : F.Ctx A M α} {t} (ht : c.Cost (wAll cl co) t) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Ex (F.w1 c) g ≤ valFlat (skipL (marked S.nice c [])) (Sum.elim (fun _ => 0) g) +
      8 * ((t + 1 : ℕ) : ℝ≥0∞) ^ 2 * εA := by
  classical
  let bad : ∀ q : Q3 K T Z, R3 RK A RZ q → Prop
    | .inr (.inr z), r => S.bad z r
    | _, _ => False
  let z : Ld ⊕ α → Q3 K T Z := fun o => .inr (.inr (o.elim S.src fun _ => S.z₀))
  have hb := hit_output (M := M) (bad := bad) (m := εA) (by
    rintro (c | t | z)
    exacts [(pr_eq_zero fun _ _ h => h).trans_le zero_le, (pr_eq_zero fun _ _ h => h).trans_le zero_le,
      S.rare z]) ((cost_plain S.nice S.cost S.costP ht []).map z)
  have e : valFlat (skipL (marked S.nice c [])) (Sum.elim (fun _ => 0) g) =
      Ex ((Final.qrom _ M).run (plain S.nice c [])) (Sum.elim (fun _ => 0) g) := by
    rw [valFlat, flat_skip]; convert flat_val (plain S.nice c []) _
  rw [e]
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [pr_eq_ex]
  have h1 : ∀ o : Ld ⊕ α, Sum.elim (fun _ => 0) g o ≤ 1 := by rintro (_ | a) <;> simp [hg]
  refine le_of_le_of_eq ((mean_qrom _ hg).le_add (ε := 0)
    ((mean_qrom _ h1).add (mean_qrom _ fun _ => ?_)) fun H => ?_) (add_zero _)
  · split_ifs <;> simp
  simp only [evalAt, ex_map]
  erw [run_map, run_bind, run_map]
  simp only [ex_map, ex_bind, add_zero, ← ex_add]
  refine (at_le S.nice H (b := fun l => if S.bad (S.src l) (H (.inr (.inr (S.src l)))) then 1 else 0) hg
    (fun l x hx hn => by rw [if_pos (S.src_bad H l x hx hn)]) c (fun _ => rfl) _).trans
    (ex_mono _ fun o _ => ?_)
  rcases o with ⟨l | a, st⟩
  · erw [run_liftR_at]; simp [z, bad, PMF.pure_map, ex_pure]
  · exact le_self_add

include S in
/-- **Online extraction of keys.** -/
theorem Sound.online : F.Online A
    (fun q n nO => calls cl co q n nO * rt (8 * m (calls cl co q n nO)))
    (fun q n nO => calls cl co q n nO * (8 * rt (2 * n * e)) +
      rt (8 * ((q + cl * n + (co + 1) * nO + 1 : ℕ) : ℝ≥0∞) ^ 2 * εA)) := by
  intro M α c q n nO hq hn hO g hg v hv
  obtain ⟨U, hU⟩ := V.exists_virt (R := RK) (R₂ := RY (T := T) A RZ) (Lk := Lk) M
  have ht : c.Cost (wAll cl co) _ := (hq.add (hn.smul cl)).add (hO.smul (co + 1))
  have h1 : ∀ o : Ld ⊕ α, Sum.elim (fun _ => 0) g o ≤ 1 := by rintro (_ | a) <;> simp [hg]
  have h2 : ∀ o : Option (Ld ⊕ α), o.elim 0 (Sum.elim (fun _ => 0) g) ≤ 1 := by
    rintro (_ | a) <;> simp [h1]
  have a := (hU _ _ _ _ h1).rt_le ((hU _ _ (guardL (gOf S.nice) okOf (marked S.nice c [])) _ h2).add_const' _)
    fun η => online_at U η S ht hn h1
  have b : valFlat (guardL (gOf S.nice) okOf (marked S.nice c [])) (·.elim 0 (Sum.elim (fun _ => 0) g)) ≤ v := by
    refine le_trans ?_ hv
    rw [← (mean_valAt _ h2).limsup_eq]
    exact limsup_le_limsup (.of_forall fun D => ex_mono _ fun H _ => guard_le S.nice H g c [] [] _)
  refine (rt_mono (real_le S ht hg)).trans ((rt_add_le _ _).trans ?_)
  rw [← add_assoc]
  gcongr
  exact a.trans (add_le_add (rt_mono (by gcongr)) le_rfl)

end Foreign
end Sylvanite.Quantum
