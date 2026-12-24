import Sylvanite.Proof.Math.Uc.QMixSkel
import Sylvanite.Proof.Math.Uc.QMixTab
import Sylvanite.Proof.Math.Quantum.ClaimTools
import Sylvanite.Proof.Math.Protocol.Omu.Queries
/-! Replacing the inside client, against any outside world. -/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open ENNReal
namespace Sylvanite.Final.Uc.Swap
open Quantum Model Inside Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α τ : Type} [DecidableEq Q] {S : Scheme Q R Leak}
  {M : Reg Q} {free : Q → Prop} [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  (h : ∀ x : XQ (R := R) M free, τ → PMF (XR (Leak := Leak) M free x × τ)) (fr : Q → Bool)

/-! ### The table as an oracle -/

noncomputable def lookT (P : Log Q R) (q : Q) (t : τ) : Comp Q R (R q × τ) :=
  match P.get q with
  | some r => pure (r, t)
  | none => if fr q then (·, t) <$> ask q else coin (h (.inl (.inr q)) t)

def get {St : Type} : List (ℕ × St) → ℕ → Option St
  | [], _ => none
  | a :: l, i => if i = a.1 then some a.2 else get l i

def del {St : Type} : List (ℕ × St) → ℕ → List (ℕ × St)
  | [], _ => []
  | a :: l, j => if j = a.1 then del l j else a :: del l j

def put {St : Type} (l : List (ℕ × St)) (j : ℕ) (v : Option St) : List (ℕ × St) :=
  v.elim (del l j) fun v => (j, v) :: del l j

theorem get_del {St : Type} (l : List (ℕ × St)) (j i) :
    get (del l j) i = if i = j then none else get l i := by
  induction l with
  | nil => simp [get, del]
  | cons a l ih => simp only [del]; split_ifs <;> simp_all [get]

theorem lookup_put {St : Type} (l : List (ℕ × St)) (j v) :
    get (put l j v) = Function.update (get l) j v := by
  funext i
  by_cases e : i = j <;> cases v <;> simp [put, get, get_del, e]

def tbl (H : ∀ q, R q) (l : List Q) : Log Q R := l.map fun q => ⟨q, H q⟩

theorem get_tbl (H : ∀ q, R q) (l : List Q) (q) :
    (tbl H l).get q = if q ∈ l then some (H q) else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases e : q = a
    · subst e; simp only [List.mem_cons, true_or, if_true]; exact Log.get_cons_self ..
    · simp only [List.mem_cons, e, false_or]; exact (Log.get_cons_ne e _ _).trans ih

theorem get_app' (T L : Log Q R) (q) : Log.get (T ++ L) q = (T.get q).or (L.get q) :=
  List.dlookup_append ..

theorem overQuery_congr {L L' : Log Q R} (q : Query R M) (e : ∀ x ∈ M.D, L.get x = L'.get x) :
    overQuery L q = overQuery L' q := by
  have h1 : (overQuery L q).at' = (overQuery L' q).at' := funext fun w => by
    simp only [overQuery]
    cases e' : q.at' w with
    | none => rfl
    | some c => simp [Option.filter, e c (q.dom w c e')]
  have h2 : (overQuery L q).σ = (overQuery L' q).σ := funext fun H =>
    q.σ_congr fun x hx => by rw [e x hx]
  revert h1 h2
  cases overQuery L q; cases overQuery L' q
  rintro rfl rfl; rfl

variable (I : Inside S)

abbrev TS := List (ℕ × I.St) × Log Q R × τ

/-- The four operations and the outside world, as programs that ask the table. -/
noncomputable def innerT : ∀ x : In S M free, TS (τ := τ) I → Comp Q R (x.Ans × TS (τ := τ) I)
  | .out x, n => (fun o => (o.1, n.1, n.2.1, o.2)) <$> coin (h x n.2.2)
  | .hash q, n => (fun o => (o.1, n.1, n.2.1, o.2)) <$> lookT h fr n.2.1 q n.2.2
  | .query q, n => readAll ask (M.D.toList.filter fr) >>= fun H => (fun o => (o.1, n.1, n.2.1, o.2)) <$>
      coin (h (.inl (.inl (.query (overQuery (n.2.1 ++ tbl H (M.D.toList.filter fr)) q)))) n.2.2)
  | .start j ck t xs, n => (fun o => ((o.1.1.1, o.1.1.2.map Prod.fst),
      put n.1 j (o.1.1.2.map Prod.snd), o.1.2 ++ n.2.1, o.2)) <$>
      (I.start ck t xs).sim (lookT h fr n.2.1) n.2.2
  | .finish j resp, n => match get n.1 j with
    | none => pure (none, n)
    | some st => (fun o => (some o.1.1, put n.1 j (some o.1.2), n.2.1, o.2)) <$>
        (I.finish st resp).sim (lookT h fr n.2.1) n.2.2

variable {fr} (made : List (Scheme.Given Leak)) (hfr : I.foreign (refs made) = fr)
include hfr

theorem lift_onTable {β} (c : Comp Q R β) (P T t) (hT : ∀ x, ¬ fr x → T.get x = none) :
    Lift (fun a b => a.1.1 = b.1.1 ∧ a.2 = b.1.2 ∧ a.1.2 = b.2 ∧ ∀ x, ¬ fr x → b.2.get x = none) 0
      ((onTable (M := M) (free := free) made I c P T).run h t)
      ((c.sim (lookT h fr P) t).run (ro (unif R)) T) := by
  rw [onTable, run_subst, run_sim, run_sim]
  refine Lift.map_left (Lift.map_right ((run_lift_zero
    (fun (a : Log Q R × τ) (b : τ × Log Q R) => b = (a.2, a.1) ∧ ∀ x, ¬ fr x → a.1.get x = none) ?_ c
    ⟨rfl, hT⟩).mono ?_ le_rfl))
  · rintro q ⟨T, t⟩ _ ⟨rfl, hT⟩
    simp only [compose, look, lookT, hfr]
    cases P.get q with
    | some r => simp only [pure_def, run_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, hT⟩
    | none =>
      by_cases hf : fr q
      · simp only [hf, if_true, run_map, run_ask, run_coin, PMF.map_comp]
        exact .of_map _ _ _ fun o ho => ⟨rfl, rfl, fun x hx =>
          ((ro_facts ho).2 x (by rintro rfl; exact hx hf)).trans (hT x hx)⟩
      · simp only [hf, run_map, run_ask, run_coin, PMF.map_comp, Bool.false_eq_true, if_false]
        exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, hT⟩
  · rintro ⟨a, T, t⟩ ⟨_, _⟩ ⟨rfl, rfl, e⟩; exact ⟨rfl, rfl, rfl, e⟩

theorem run_inner (c : SProg S M free α) (t : τ) :
    ((c.sim (inner made I) (fun _ => none, [], [])).run h t).map (·.1.1) =
      Sylvanite.out (unif R) (Prod.fst <$> c.sim (innerT h fr I) ([], [], t)) [] := by
  rw [Sylvanite.out, run_map, run_sim, run_sim]
  simp only [PMF.map_comp]
  have key := run_lift_zero (h := compose (inner made I) h)
    (h' := compose (innerT h fr I) (ro (unif R))) (fun (a : Inner I × τ) (b : TS I × Log Q R) =>
    a = ((get b.1.1, b.1.2.1, b.2), b.1.2.2) ∧ ∀ x, ¬ fr x → b.2.get x = none) ?_ c
    (s := ((fun _ => none, [], []), t)) (t := (([], [], t), [])) ⟨rfl, fun _ _ => rfl⟩
  · exact close_zero (key.close fun a b e => e.1)
  rintro (x | q | q | ⟨j, ck, t, xs⟩ | ⟨j, r⟩) _ ⟨⟨l, P, t⟩, T⟩ ⟨rfl, hT⟩
  · simp only [compose, inner, innerT, run_map, run_ask, run_coin, PMF.map_comp]
    exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, hT⟩
  · simp only [compose, inner, innerT, run_map, PMF.map_comp]
    have := lift_onTable h I made hfr (ask q) P T t hT
    rw [sim_ask] at this
    refine Lift.map_left (Lift.map_right (this.mono ?_ le_rfl))
    rintro ⟨⟨a, T⟩, t⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, e⟩; exact ⟨rfl, rfl, e⟩
  · simp only [compose, inner, innerT, hfr, run_bind, run_map, run_ask, run_coin, PMF.map_comp,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine Lift.bind_same _ fun o ho => ?_
    have hf := readAll_facts _ ho
    have : overQuery (P ++ o.2) q = overQuery (P ++ tbl o.1 (M.D.toList.filter fr)) q :=
      overQuery_congr q fun x hx => by
        rw [get_app', get_app', get_tbl]
        congr 1
        split_ifs with e
        · exact hf.1 x e
        · exact (hf.2 x e).trans (hT x (by simpa [hx] using e))
    rw [this]
    exact .of_map _ _ _ fun _ _ => ⟨trivial, rfl, fun x hx => (hf.2 x (by simp [hx])).trans (hT x hx)⟩
  · simp only [compose, inner, innerT, run_map, PMF.map_comp]
    refine Lift.map_left (Lift.map_right ((lift_onTable h I made hfr _ P T t hT).mono ?_ le_rfl))
    rintro ⟨⟨a, T⟩, t⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, e⟩
    exact ⟨rfl, by simp only [Function.comp_def, lookup_put], e⟩
  · simp only [compose, inner, innerT]
    cases get l j with
    | none => simp only [pure_def, run_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, hT⟩
    | some st =>
      simp only [run_map, PMF.map_comp]
      refine Lift.map_left (Lift.map_right ((lift_onTable h I made hfr _ P T t hT).mono ?_ le_rfl))
      rintro ⟨⟨a, T⟩, t⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, e⟩
      exact ⟨rfl, by simp only [Function.comp_def, lookup_put], e⟩

omit hfr

/-! ### Under a fixed table -/

/-- The handler answers the inputs in `fr` by `F`. -/
def Reads (fr : Q → Bool) (F : ∀ q, R q) {τ : Type} (g : ∀ q, τ → PMF (R q × τ)) : Prop :=
  ∀ q t, fr q → g q t = PMF.pure (F q, t)

def Clear (fr : Q → Bool) (P : Log Q R) : Prop := ∀ q, fr q → P.get q = none

abbrev Ask (S : Scheme Q R Leak) := S.CK × Bytes × List Bytes

/-- Draws a state for a started session. -/
noncomputable def attach {A B : Type} (κ : A → PMF B) (o : (Leak × Option (Bytes × A)) × Log Q R) :
    PMF ((Leak × Option (Bytes × B)) × Log Q R) :=
  o.1.2.elim (PMF.pure ((o.1.1, none), o.2)) fun r => (κ r.2).map fun y => ((o.1.1, some (r.1, y)), o.2)

/-- Fit sessions of `I₁` are those of `I₂` with further coins, up to `ε`. -/
structure Alike (I₁ I₂ : Inside S) (fr : Q → Bool) (F : ∀ q, R q) (Fit : Ask S → Prop) (ε : ℝ≥0∞) where
  κ : I₂.St → PMF I₁.St
  ok : I₂.St → Prop
  clear : ∀ ck t xs, (I₂.start ck t xs).Ends fun o => Clear fr o.2
  good : ∀ ck t xs, Fit (ck, t, xs) → ∀ {τ : Type} (g : ∀ q, τ → PMF (R q × τ)), Reads fr F g → ∀ s,
    ∀ o ∈ ((I₂.start ck t xs).run g s).support, ∀ r ∈ o.1.1.2, ok r.2
  keep : ∀ st r, ok st → (I₂.finish st r).Ends fun o => ok o.2
  start : ∀ ck t xs, Fit (ck, t, xs) → ∀ {τ : Type} (g : ∀ q, τ → PMF (R q × τ)), Reads fr F g → ∀ s,
    Close ε ((I₁.start ck t xs).run g s)
      (((I₂.start ck t xs).run g s).bind fun o => (attach κ o.1).map (·, o.2))
  finish : ∀ st, ok st → ∀ r {τ : Type} (g : ∀ q, τ → PMF (R q × τ)), Reads fr F g → ∀ s,
    (((I₂.finish st r).run g s).bind fun o => (κ o.1.2).map fun y => ((o.1.1, y), o.2)) =
      (κ st).bind fun y => (I₁.finish y r).run g s

variable (fr) (F : ∀ q, R q)

noncomputable def lookF (P : Log Q R) (q : Q) (t : τ) : PMF (R q × τ) := (lookT h fr P q t).eval F
noncomputable def atF (x : In S M free) (n : TS (τ := τ) I) : PMF (x.Ans × TS (τ := τ) I) :=
  (innerT h fr I x n).eval F

theorem reads_lookF {P : Log Q R} (hP : Clear fr P) : Reads fr F (lookF h fr F P) := fun q t e => by
  simp [lookF, lookT, hP q e, e, PMF.pure_map]

theorem ends_run {Q β σ : Type} {R : Q → Type} {c : Comp Q R β} {P : β → Prop} (hc : c.Ends P)
    (g : ∀ q, σ → PMF (R q × σ)) (s) :
    ∀ o ∈ (c.run g s).support, P o.1 := by
  induction hc generalizing s with
  | pure a ha => intro o ho; cases (PMF.mem_support_pure_iff _ _).1 ho; exact ha
  | query q k _ ih =>
    intro o ho
    obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ _ o ho
  | sample p k _ ih =>
    intro o ho
    obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ _ o ho

theorem atF_start (j ck t xs n) : atF h fr I F (.start j ck t xs) n =
    ((I.start ck t xs).run (lookF h fr F n.2.1) n.2.2).map fun o => ((o.1.1.1, o.1.1.2.map Prod.fst),
      put n.1 j (o.1.1.2.map Prod.snd), o.1.2 ++ n.2.1, o.2) := by
  simp only [atF, innerT, eval_map, eval_sim]; rfl

theorem atF_finish (j r n) : atF h fr I F (.finish j r) n = (get n.1 j).elim (PMF.pure (none, n)) fun st =>
    ((I.finish st r).run (lookF h fr F n.2.1) n.2.2).map fun o =>
      (some o.1.1, put n.1 j (some o.1.2), n.2.1, o.2) := by
  simp only [atF, innerT]
  cases get n.1 j with
  | none => rfl
  | some st => simp only [eval_map, eval_sim]; rfl

/-- The other operations do not touch the sessions. -/
theorem atF_other (x : In S M free) (hs : ∀ j ck t xs, x ≠ .start j ck t xs) (hf : ∀ j r, x ≠ .finish j r)
    (P t) : ∃ μ : PMF (x.Ans × τ), ∀ (I : Inside S) l,
      atF h fr I F x (l, P, t) = μ.map fun o => (o.1, l, P, o.2) := by
  rcases x with x | q | q | _ | _
  · exact ⟨h x t, fun I l => by simp [atF, innerT]⟩
  · exact ⟨lookF h fr F P q t, fun I l => by simp [atF, innerT, lookF]⟩
  · exact ⟨((readAll ask (M.D.toList.filter fr)).eval F).bind fun H =>
      h (.inl (.inl (.query (overQuery (P ++ tbl H (M.D.toList.filter fr)) q)))) t,
      fun I l => by simp [atF, innerT, PMF.map_bind]⟩
  · exact absurd rfl (hs _ _ _ _)
  · exact absurd rfl (hf _ _)

theorem clear_append {P P' : Log Q R} (a : Clear fr P) (b : Clear fr P') : Clear fr (P ++ P') :=
  fun q e => by rw [get_app', a q e, b q e]; rfl

theorem clear_atF (hc : ∀ ck t xs, (I.start ck t xs).Ends fun o => Clear fr o.2) (x n)
    (hn : Clear fr n.2.1) : ∀ o ∈ (atF h fr I F x n).support, Clear fr o.2.2.1 := by
  obtain ⟨l, P, t⟩ := n
  by_cases hs : ∃ j ck t xs, x = .start j ck t xs
  · obtain ⟨j, ck, t, xs, rfl⟩ := hs
    rw [atF_start]; intro o ho
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact clear_append fr (ends_run (hc ..) _ _ a ha) hn
  by_cases hf : ∃ j r, x = .finish j r
  · obtain ⟨j, r, rfl⟩ := hf
    rw [atF_finish]; intro o ho
    cases e : get l j <;> simp only [e, Option.elim] at ho
    · cases (PMF.mem_support_pure_iff _ _).1 ho; exact hn
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact hn
  obtain ⟨μ, e⟩ := atF_other h fr F x (by simpa using hs) (by simpa using hf) P t
  rw [e]; intro o ho
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact hn

/-- Draws a state for every session. -/
noncomputable def drawAll {A B : Type} (κ : A → PMF B) : List (ℕ × A) → PMF (List (ℕ × B))
  | [] => PMF.pure []
  | a :: l => (κ a.2).bind fun y => (drawAll κ l).map ((a.1, y) :: ·)

theorem drawAll_del {A B : Type} (κ : A → PMF B) (l : List (ℕ × A)) (j) :
    (drawAll κ l).map (del · j) = drawAll κ (del l j) := by
  induction l with
  | nil => exact PMF.pure_map ..
  | cons a l ih =>
    by_cases e : j = a.1 <;>
      simp [drawAll, del, e, PMF.map_bind, PMF.map_comp, Function.comp_def, ← ih]
    exact e ▸ ih

theorem drawAll_get {A B : Type} (κ : A → PMF B) (l : List (ℕ × A)) (j) :
    (drawAll κ l).map (fun t => (get t j, del t j)) = (get l j).elim ((drawAll κ (del l j)).map (none, ·))
      fun a => (κ a).bind fun y => (drawAll κ (del l j)).map (some y, ·) := by
  induction l with
  | nil => simp [drawAll, get, del, PMF.pure_map]
  | cons a l ih =>
    by_cases e : j = a.1
    · simp [drawAll, get, del, e, PMF.map_bind, PMF.map_comp, Function.comp_def, ← drawAll_del]
    · have : ∀ y : B, ((drawAll κ l).map fun t => (get t j, (a.1, y) :: del t j)) = _ := fun y =>
        (PMF.map_comp (fun t => (get t j, del t j)) _ (Prod.map id ((a.1, y) :: ·))).symm.trans
          (congrArg _ ih)
      simp only [drawAll, get, del, e, if_false, PMF.map_bind, PMF.map_comp, Function.comp_def, this]
      cases get l j with
      | none => simp [PMF.map_comp, Function.comp_def]
      | some b =>
        simp only [Option.elim, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map, id]
        exact PMF.bind_comm ..

theorem drawAll_none {A B : Type} (κ : A → PMF B) (l : List (ℕ × A)) (j) (e : get l j = none) :
    ∀ t ∈ (drawAll κ l).support, get t j = none := fun t ht => by
  have : (get t j, del t j) ∈ ((drawAll κ l).map fun t => (get t j, del t j)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨t, ht, rfl⟩
  rw [drawAll_get, e] at this
  obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
  exact (congrArg Prod.fst e).symm

/-- Records the starts. -/
def note (x : In S M free) (l : List (Ask S)) : SProg S M free (x.Ans × List (Ask S)) :=
  (·, match x with | .start _ ck t xs => (ck, t, xs) :: l | _ => l) <$> op x

def wStart : In S M free → ℕ | .start .. => 1 | _ => 0

namespace Alike
variable {fr F} {I₁ I₂ : Inside S} {Fit : Ask S → Prop} {ε : ℝ≥0∞} (A : Alike I₁ I₂ fr F Fit ε)

open Classical in
noncomputable def κ' (s : I₂.St) : PMF (I₁.St ⊕ I₂.St) :=
  if A.ok s then (A.κ s).map .inl else PMF.pure (.inr s)

@[reducible] noncomputable def mid : Inside S where
  St := I₁.St ⊕ I₂.St
  foreign := I₂.foreign
  start ck t xs := I₂.start ck t xs >>= fun o => coin (attach A.κ' o)
  finish
    | .inl y, r => Prod.map id .inl <$> I₁.finish y r
    | .inr y, r => I₂.finish y r >>= fun o => (o.1, ·) <$> coin (A.κ' o.2)

theorem late {β} (c : SProg S M free β) (t : τ) :
    (c.run (atF h fr I₂ F) ([], [], t)).map Prod.fst = (c.run (atF h fr A.mid F) ([], [], t)).map Prod.fst := by
  have := run_kernel (h := atF h fr I₂ F) (h' := atF h fr A.mid F)
    (fun n => (drawAll A.κ' n.1).map (·, n.2)) (fun n => Clear fr n.2.1)
    (clear_atF h fr I₂ F A.clear) ?_ c ([], [], t)
    (fun _ _ => rfl)
  · have := congrArg (PMF.map Prod.fst) this
    simp only [drawAll, PMF.pure_map, PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def] at this
    refine Eq.trans ?_ this
    exact congrArg _ (funext fun a => (PMF.map_const ..).symm)
  rintro x ⟨l, P, t⟩ hP
  by_cases hs : ∃ j ck t xs, x = .start j ck t xs
  · obtain ⟨j, ck, t', xs, rfl⟩ := hs
    simp only [atF_start, mid, run_bind, run_coin, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    rw [PMF.bind_comm]
    congr 1; funext ⟨⟨⟨a, o⟩, E⟩, t⟩
    cases o with
    | none =>
      simp only [attach, put, Option.elim, Option.map_none, PMF.pure_map, ← drawAll_del, PMF.map_comp]
      rfl
    | some o =>
      simp only [attach, put, Option.elim, Option.map_some, drawAll, ← drawAll_del, PMF.map_comp,
        PMF.map_bind, Function.comp_def]
      exact PMF.bind_comm ..
  by_cases hf : ∃ j r, x = .finish j r
  · obtain ⟨j, r, rfl⟩ := hf
    simp only [atF_finish, PMF.bind_map, Function.comp_def]
    cases e : get l j with
    | none =>
      simp only [Option.elim, PMF.pure_bind, PMF.map_comp]
      exact (bind_congr_support _ fun u hu => by rw [drawAll_none _ l j e u hu]; rfl).symm
    | some st =>
      let G (u : Option A.mid.St × List (ℕ × A.mid.St)) : PMF _ := u.1.elim (PMF.pure (none, u.2, P, t))
        fun y => ((A.mid.finish y r).run (lookF h fr F P) t).map fun o =>
          (some o.1.1, (j, o.1.2) :: u.2, P, o.2)
      have e₁ := congrArg (·.bind G) (drawAll_get A.κ' l j)
      simp only [e, Option.elim, PMF.bind_map, PMF.bind_bind, Function.comp_def] at e₁
      have e₂ : ∀ u ∈ (drawAll A.κ' l).support, get u j ≠ none := fun u hu e' => by
        have : (get u j, del u j) ∈ ((drawAll A.κ' l).map fun t => (get t j, del t j)).support :=
          (PMF.mem_support_map_iff _ _ _).2 ⟨u, hu, rfl⟩
        simp [drawAll_get, e, e'] at this
      refine Eq.trans ?_ (e₁.symm.trans (bind_congr_support _ fun u hu => ?_))
      swap
      · have := e₂ u hu
        cases e' : get u j with
        | none => exact absurd e' this
        | some y => simp only [G, Option.elim, put]
      have key : (((I₂.finish st r).run (lookF h fr F P) t).bind fun o =>
          (A.κ' o.1.2).map fun y => ((o.1.1, y), o.2)) =
          (A.κ' st).bind fun y => (A.mid.finish y r).run (lookF h fr F P) t := by
        by_cases hF : A.ok st
        · have hk := ends_run (A.keep st r hF) (lookF h fr F P) t
          rw [bind_congr_support _ fun o ho => by rw [κ', if_pos (hk o ho)], κ', if_pos hF]
          have := congrArg (PMF.map fun o => ((o.1.1, (.inl o.1.2 : I₁.St ⊕ I₂.St)), o.2))
            (A.finish st hF r _ (reads_lookF h fr F hP) t)
          simpa only [mid, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, run_map, Prod.map, id]
            using this
        · rw [show A.κ' st = _ from if_neg hF]
          simp only [mid, PMF.pure_bind, run_bind, run_map, run_coin, PMF.map_comp]; rfl
      have := congrArg (·.bind fun o => (drawAll A.κ' (del l j)).map fun u =>
        ((some o.1.1 : Option _), (j, o.1.2) :: u, P, o.2)) key
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at this
      simp only [Option.elim, put, drawAll, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, G]
      refine this.trans ?_
      congr 1; funext y
      exact PMF.bind_comm ..
  obtain ⟨μ, e⟩ := atF_other h fr F x (by simpa using hs) (by simpa using hf) P t
  simp only [e, PMF.bind_map, PMF.map_comp, Function.comp_def]
  exact PMF.bind_comm ..

theorem get_map {A B : Type} (f : A → B) (l : List (ℕ × A)) (j) :
    get (l.map (Prod.map id f)) j = (get l j).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases e : j = a.1 <;> simp [get, e, ih]

theorem put_map {A B : Type} (f : A → B) (l : List (ℕ × A)) (j v) :
    put (l.map (Prod.map id f)) j (v.map f) = (put l j v).map (Prod.map id f) := by
  have : del (l.map (Prod.map id f)) j = (del l j).map (Prod.map id f) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, del, Prod.map_fst, id]; split_ifs <;> simp [ih]
  cases v <;> simp [put, this]

theorem first {β} {c : SProg S M free β} {n} (hc : c.Cost wStart n) (t : τ) (E : β → Prop) :
    Pr (c.run (atF h fr I₁ F) ([], [], t)) (fun o => E o.1) ≤
      Pr ((c.sim note []).run (atF h fr A.mid F) ([], [], t))
        (fun o => E o.1.1 ∨ ∃ a ∈ o.1.2, ¬ Fit a) + n * ε := by
  rw [run_sim, Pr_map]
  refine (run_lift_bad (h := atF h fr I₁ F) (h' := compose note (atF h fr A.mid F)) (v := fun _ => 0)
    (fun _ a b => b.2 = (a.1.map (Prod.map id .inl), a.2) ∧ Clear fr a.2.1) (fun _ => False)
    (fun b => ∃ a ∈ b.1, ¬ Fit a) (by simp) ?_ ?_ hc (Cost.zero c) (s := ([], [], t))
    (t := ([], [], [], t)) ⟨rfl, fun _ _ => rfl⟩).pr_le ?_
  · rintro x s ⟨a, ha, hf⟩ o ho
    simp only [compose, note, op, run_map, run_ask, PMF.map_comp, PMF.mem_support_map_iff] at ho
    obtain ⟨b, -, rfl⟩ := ho
    exact ⟨a, by cases x <;> simp [ha], hf⟩
  · rintro x - ⟨l, P, t⟩ ⟨g, _⟩ ⟨rfl, hP⟩ - -
    simp only [compose, note, op, run_map, run_ask, PMF.map_comp]
    by_cases hs : ∃ j ck t xs, x = .start j ck t xs
    · obtain ⟨j, ck, t', xs, rfl⟩ := hs
      by_cases hF : Fit (ck, t', xs)
      swap
      · refine .of_forall (fun a _ b hb => ?_) _
        obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
        exact .inr (.inl ⟨_, List.mem_cons_self, hF⟩)
      simp only [atF_start, wStart, Nat.cast_one, one_mul, run_bind, run_coin, PMF.map_comp]
      have hk := ends_run (A.clear ck t' xs) (lookF h fr F P) t
      have e : (((I₂.start ck t' xs).run (lookF h fr F P) t).bind fun o => (attach A.κ' o.1).map (·, o.2)) =
          (((I₂.start ck t' xs).run (lookF h fr F P) t).bind fun o => (attach A.κ o.1).map (·, o.2)).map
            fun o => (((o.1.1.1, o.1.1.2.map (Prod.map id .inl)), o.1.2), o.2) := by
        rw [PMF.map_bind]
        refine bind_congr_support _ fun ⟨⟨⟨a, o⟩, E⟩, s⟩ ho => ?_
        cases o with
        | none => simp [attach, PMF.pure_map]
        | some r =>
          have : A.ok r.2 := A.good _ _ _ hF _ (reads_lookF h fr F hP) t _ ho r rfl
          simp [attach, κ', this, PMF.map_comp, Function.comp_def]
      rw [e, PMF.map_comp]
      refine Lift.map_left (Lift.map_right ((Lift.of_close
        (A.start ck t' xs hF _ (reads_lookF h fr F hP) t)).mono_support ?_))
      rintro a - _ hb rfl
      refine .inr (.inr ⟨by simp [Function.comp_def], by simp [← put_map, Function.comp_def], clear_append fr ?_ hP⟩)
      obtain ⟨o, ho, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      have : u.2 = o.1.2 := by
        unfold attach at hu
        cases e : o.1.1.2 <;> simp only [e, Option.elim] at hu
        · cases (PMF.mem_support_pure_iff _ _).1 hu; rfl
        · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; rfl
      exact this ▸ hk o ho
    by_cases hf : ∃ j r, x = .finish j r
    · obtain ⟨j, r, rfl⟩ := hf
      simp only [atF_finish, get_map]
      cases get l j with
      | none =>
        simp only [Option.map_none, Option.elim, PMF.pure_map]
        exact .pure (.inr (.inr ⟨rfl, rfl, hP⟩)) _
      | some y =>
        simp only [Option.map_some, Option.elim, run_map, PMF.map_comp]
        exact .of_map _ _ _ (fun o _ => .inr (.inr ⟨rfl, by simp [← put_map], hP⟩)) _
    obtain ⟨μ, e⟩ := atF_other h fr F x (by simpa using hs) (by simpa using hf) P t
    simp only [e, PMF.map_comp]
    exact .of_map _ _ _ (fun o _ => .inr (.inr ⟨rfl, rfl, hP⟩)) _
  · rintro a b (e | e | ⟨e, -⟩) hE
    exacts [e.elim, .inr e, .inl (e ▸ hE)]

end Alike

/-! ### The whole wrapper -/

theorem ends_sim {Q' σ β : Type} {R' : Q' → Type} {X : Type} {RX : X → Type}
    {k : ∀ x, σ → Comp Q' R' (RX x × σ)} {J : σ → Prop}
    (hk : ∀ x s, J s → (k x s).Ends fun o => J o.2) (c : Comp X RX β) {s} (hs : J s) :
    (c.sim k s).Ends fun o => J o.2 := by
  induction c generalizing s with
  | pure a => exact .pure _ hs
  | query q f ih => exact (hk q s hs).bind fun o ho => ih _ ho
  | sample p f ih => exact .sample _ _ fun b => ih b hs

theorem ends_map' {Q' β γ : Type} {R' : Q' → Type} {P : γ → Prop} {P' : β → Prop} {f : β → γ}
    {c : Comp Q' R' β} (hc : c.Ends P') (e : ∀ a, P' a → P (f a)) : (f <$> c).Ends P :=
  hc.bind fun a ha => .pure _ (e a ha)

theorem note_hashed {β} (c : Comp Q R β) (l) :
    (hashed (S := S) (M := M) (free := free) c).sim note l = (·, l) <$> hashed c := by
  induction c with
  | pure a => rfl
  | sample p k ih => simp only [hashed, map_def] at ih ⊢; simp [ih]
  | query q k ih => simp only [hashed, map_def, op] at ih ⊢; simp [ih, note, op, map_def]

theorem fst_note {β} (c : SProg S M free β) (l) : Prod.fst <$> c.sim note l = c := by
  induction c generalizing l with
  | pure a => rfl
  | sample p k ih => exact congrArg _ (funext fun b => ih b l)
  | query q k ih => exact congrArg _ (funext fun r => ih r _)

def Away (s : Skel S) (l : List (Ask S)) : Prop :=
  l = s.asked ∧ (∀ a ∈ s.asked, S.cref a.1 ∉ refs made) ∧
    (∀ ck, some (.inr ck) ∈ s.held → S.cref ck ∉ refs made) ∧ ∀ r ∈ s.valid, r ∉ refs made

variable (lim : ℕ∞) (hst : ∀ sh r, (S.stored sh r).Ends fun o => ∀ ck ∈ o.2, S.cref ck = r)

include hst in
theorem away_step (q : XQ (R := R) M free) (s : Skel S) (l) (a : Away made s l) :
    ((step made lim q s).sim note l).Ends fun o => Away made o.1.2 o.2 := by
  obtain ⟨rfl, a₁, a₂, a₃⟩ := a
  have same : Away made s s.asked := ⟨rfl, a₁, a₂, a₃⟩
  have out : ∀ {β} (x : XQ (R := R) M free) (f : XR (Leak := Leak) M free x → β × Skel S),
      (∀ r, Away made (f r).2 s.asked) →
      ((f <$> op (S := S) (.out x)).sim note s.asked).Ends fun o => Away made o.1.2 o.2 := fun x f e =>
    .query _ _ fun r => .pure _ (e r)
  have hp : ∀ l, ((pass (M := M) (free := free) l s).sim note s.asked).Ends
      fun o => Away made o.1.2 o.2 := fun l => out _ _ fun r => ⟨rfl, a₁, fun ck e => by
    cases r.2 <;> simp at e <;> exact a₂ _ e, a₃⟩
  have hl : ∀ i q d, ((onLive (M := M) (free := free) s i q d).sim note s.asked).Ends
      fun o => Away made o.1.2 o.2 := fun i q d => by
    unfold onLive; split_ifs
    exacts [out _ _ fun _ => same, .pure _ same]
  have no : ∀ ck, some (.inr ck) ∈ s.held ++ [none] → S.cref ck ∉ refs made := by simpa using a₂
  rcases q with ((J | q) | q) | q
  iterate 3 exact .query _ _ fun r => .pure _ same
  rcases q with _ | _ | _ | _ | _ | _ | _ | ((⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩)
  · exact out _ _ fun _ => same
  · exact .pure _ same
  · exact hl _ (.corrupt _) _
  · exact hl _ (.upkeep _) _
  · exact hl _ (.eval ..) _
  · exact hl _ (.value ..) _
  · exact hl _ (.check ..) _
  · simp only [step, answer, sim_bind, note_hashed, bind_map_left]
    refine .bind' _ fun ⟨l, o⟩ => ?_
    cases o with
    | none => exact .pure _ ⟨rfl, a₁, no, a₃⟩
    | some ck =>
      simp only [sort]
      split_ifs with e
      · exact hp _
      · exact .pure _ ⟨rfl, a₁, no, a₃⟩
      · refine .pure _ ⟨rfl, a₁, fun ck' e' => ?_, fun r e' => ?_⟩
        · simp only [List.mem_append, List.mem_singleton, Option.some.injEq, Sum.inr.injEq] at e'
          rcases e' with e' | rfl
          exacts [a₂ _ e', e]
        · rcases List.mem_cons.1 e' with rfl | e'
          exacts [e, a₃ _ e']
  · simp only [step, answer]
    split_ifs with e e'
    · exact hp _
    · simp only [sim_map, note_hashed, Functor.map_map]
      have : (hashed (S := S) (M := M) (free := free) (S.stored sh ref)).Ends
          fun o => ∀ ck ∈ o.2, S.cref ck = ref := by
        have := hst sh ref
        unfold hashed
        generalize S.stored sh ref = c at this
        induction this with
        | pure a h => exact .pure _ h
        | query q k _ ih => exact .query _ _ ih
        | sample p k _ ih => exact .sample _ _ ih
      refine ends_map' this fun ⟨l, o⟩ ho => ⟨rfl, a₁, fun ck e => ?_, a₃⟩
      cases o <;> simp at e
      · exact a₂ _ e
      · rcases e with e | rfl
        exacts [a₂ _ e, (ho _ rfl) ▸ a₃ _ e']
    · exact .pure _ ⟨rfl, a₁, no, a₃⟩
  · simp only [step, answer]
    rcases e : s.held[k]?.join with _ | k' | ck
    · exact .pure _ same
    · exact out _ _ fun _ => same
    · refine .query _ _ fun r => .pure _ ⟨rfl, fun a ha => ?_, a₂, a₃⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact a₂ _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      · exact a₁ _ ha
  · simp only [step, answer]
    rcases s.sessions[j]?.join with _ | j' | _
    · exact .pure _ same
    all_goals
      dsimp only
      split_ifs
      · exact .pure _ same
    · exact out _ _ fun _ => same
    · exact .query _ _ fun r => .pure _ (by cases r <;> exact same)

def vStart : XQ (R := R) M free → ℕ := Sum.elim (fun _ => 0) fun | .cli q => q.wStart | _ => 0

theorem cost_step (q : XQ (R := R) M free) (s : Skel S) : (step made lim q s).Cost wStart (vStart q) := by
  have o : ∀ (x : In S M free) n, wStart x ≤ n → (op x).Cost wStart n := fun x n e => (Cost.ask _).mono e
  have hh : ∀ {β} (c : Comp Q R β), (hashed (S := S) (M := M) (free := free) c).Cost wStart 0 :=
    fun c => Cost.subst (w := fun _ => 0) (fun q => o (.hash q) _ le_rfl) (Cost.zero c)
  have hl : ∀ i q d, (onLive (M := M) (free := free) s i q d).Cost wStart 0 := fun i q d => by
    unfold onLive; split_ifs
    exacts [(o _ _ le_rfl).map _, .pure _ _]
  rcases q with ((J | q) | q) | q
  iterate 3 exact (o _ _ le_rfl).map _
  rcases q with _ | _ | _ | _ | _ | _ | _ | ((⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩)
  · exact (o _ _ le_rfl).map _
  · exact .pure _ _
  · exact hl _ (.corrupt _) _
  · exact hl _ (.upkeep _) _
  · exact hl _ (.eval ..) _
  · exact hl _ (.value ..) _
  · exact hl _ (.check ..) _
  · refine (hh _).bind (m := 0) fun o' => ?_
    unfold sort; split
    · exact .pure _ _
    · split_ifs
      exacts [(o _ _ le_rfl).map _, .pure _ _, .pure _ _]
  · simp only [step, answer]; split_ifs
    exacts [(o _ _ le_rfl).map _, (hh _).map _, .pure _ _]
  · simp only [step, answer]; split
    exacts [.pure _ _, (o _ _ (Nat.zero_le _)).map _, (o _ _ le_rfl).map _]
  · simp only [step, answer]; split
    · exact .pure _ _
    · split_ifs
      · exact .pure _ _
      · split <;> exact (o _ _ le_rfl).map _

include hst in
/-- **Swapping the inside client.** -/
theorem swap {I₁ I₂ : Inside S} (hf : I₁.foreign = I₂.foreign) {Fit : (∀ q, R q) → Ask S → Prop} {ε : ℝ≥0∞}
    (A : ∀ l F, Alike I₁ I₂ (I₂.foreign l) F (fun a => S.cref a.1 ∉ l ∧ Fit F a) ε)
    {j : List (Ask S) → Comp Q R Bool}
    (hj : ∀ l F as, (∀ a ∈ as, S.cref a.1 ∉ l) → (∃ a ∈ as, ¬ Fit F a) →
      ∀ {τ : Type} (g : ∀ q, τ → PMF (R q × τ)), Reads (I₂.foreign l) F g → ∀ s,
      ∀ o ∈ ((j as).run g s).support, o.1 = true)
    {Z : Env (qrom R M) free Leak α} {qS} (hZ : Calls Z (fun | .cli q => q.wStart | _ => 0) qS) (u : ℕ)
    (t : τ) (E : α × Bool → Prop) :
    Pr (Comp.run (Q := XQ (R := R) M free) (R := XR M free) h (I₁.env u lim Z) t) (fun o => E (o.1.1, o.1.2.early)) ≤
      Pr (Comp.run (Q := XQ (R := R) M free) (R := XR M free) h (judged lim I₂ u Z j) t)
        (fun o => E o.1.1 ∨ o.1.2 = true) + qS * ε := by
  classical
  rw [env_eq, judged]
  erw [run_bind, run_bind]
  rw [pr_bind_ex, pr_bind_ex]
  refine ex_le_add _ fun ⟨made, t⟩ _ => ?_
  let c := skel (S := S) made lim Z
  let c' : SProg S M free _ := c >>= fun o => ((o.1, o.2.early), ·) <$> hashed (j o.2.asked)
  have e₁ := run_inner h I₁ made (fr := I₂.foreign (refs made)) (by rw [hf]) c t
  have e₂ := run_inner h I₂ made rfl c' t
  calc _ = Pr (Sylvanite.out (unif R) (Prod.fst <$> c.sim (innerT h _ I₁) ([], [], t)) [])
        fun o => E (o.1, o.2.early) := by rw [← e₁, Pr_map]; erw [run_map, Pr_map]; rfl
    _ ≤ Pr (Sylvanite.out (unif R) (Prod.fst <$> c'.sim (innerT h _ I₂) ([], [], t)) [])
        (fun o => E o.1 ∨ o.2 = true) + qS * ε := ?_
    _ = _ := by
      rw [← e₂, Pr_map]
      have := sim_eq made lim I₂ Z ({}, fun _ => none, [], [])
      erw [this, bind_map_left]
      simp only [c', c, skel, sim_bind, sim_map, sim_hashed, run_bind, run_map, pr_bind_ex, Pr_map]
      congr 2; funext o
      erw [run_eq made I₂ _ (o.1.1.2, o.1.2), run_map, Pr_map]; rfl
  refine (mean_pr_out _ _).le_add (mean_pr_out _ _) fun F => ?_
  rw [eval_map, eval_map, eval_sim, eval_sim, Pr_map, Pr_map]
  have B := A (refs made) F
  refine (B.first h (Cost.sim (cost_step made lim) hZ {}) t fun o => E (o.1, o.2.early)).trans
    (add_le_add_left ?_ _)
  have late := B.late h (c.sim note []) t
  refine ((Pr_map _ Prod.fst fun o => E (o.1.1, o.1.2.early) ∨ ∃ a ∈ o.2,
    ¬ (S.cref a.1 ∉ refs made ∧ Fit F a)).symm.trans
    (congrArg (Pr · _) late.symm)).le.trans ?_
  have : c' = c.sim note [] >>= fun o => ((o.1.1, o.1.2.early), ·) <$> hashed (j o.1.2.asked) := by
    simp only [c']; conv_lhs => rw [← fst_note c [], bind_map_left]
  rw [this, Pr_map]
  erw [run_bind]
  rw [pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun o ho => ?_
  have aw : Away made o.1.1.2 o.1.2 := by
    refine ends_run (P := fun o => Away made o.1.2 o.2) ?_ _ _ o ho
    simp only [c, skel, sim_sim]
    exact ends_map' (ends_sim (J := fun s : Skel S × _ => Away made s.1 s.2) (fun x s e =>
      ends_map' (away_step made lim hst x s.1 s.2 e) fun _ e => e) _ ⟨rfl, by simp, by simp, by simp⟩)
      fun _ e => e
  have cl := run_inv _ (fun n => Clear _ n.2.1) (clear_atF h _ I₂ F B.clear) _ _ (fun _ _ => rfl) o ho
  split_ifs with e
  swap; · exact zero_le
  refine (Pr_true _).ge.trans (Pr_mono _ fun b hb _ => ?_)
  rw [run_map] at hb
  obtain ⟨b, hb', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
  clear hb
  refine e.imp id fun ⟨a, ha, hn⟩ => ?_
  have : ∀ {β} (p : Comp Q R β) l P s, (hashed (S := S) (M := M) (free := free) p).run
      (atF h (I₂.foreign (refs made)) I₂ F) (l, P, s) = (p.run (lookF h (I₂.foreign (refs made)) F P) s).map fun o => (o.1, l, P, o.2) :=
    fun p l P s => by
      rw [hashed, run_subst, run_map_state' (fun s => (l, P, s))]
      intro q s; simp [op, atF, innerT, lookF]
  erw [this] at hb'
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb'
  rw [aw.1] at ha
  exact hj _ F _ aw.2.1 ⟨a, ha, fun f => hn ⟨aw.2.1 a ha, f⟩⟩ _ (reads_lookF h _ F cl) _ b hb

omit h in
include hst in
/-- The same in an ideal world. -/
theorem swap_ideal {O : Type} {W : World Q R O} (X : Simulator (qrom R M) W Leak) (v : Bool) (lim' : ℕ∞)
    {I₁ I₂ : Inside S} (hf : I₁.foreign = I₂.foreign) {Fit : (∀ q, R q) → Ask S → Prop} {ε : ℝ≥0∞}
    (A : ∀ l F, Alike I₁ I₂ (I₂.foreign l) F (fun a => S.cref a.1 ∉ l ∧ Fit F a) ε)
    {j : List (Ask S) → Comp Q R Bool}
    (hj : ∀ l F as, (∀ a ∈ as, S.cref a.1 ∉ l) → (∃ a ∈ as, ¬ Fit F a) →
      ∀ {τ : Type} (g : ∀ q, τ → PMF (R q × τ)), Reads (I₂.foreign l) F g → ∀ s,
      ∀ o ∈ ((j as).run g s).support, o.1 = true)
    {Z : Env (qrom R M) free Leak α} {qS} (hZ : Calls Z (fun | .cli q => q.wStart | _ => 0) qS) (u : ℕ)
    (E : α × Bool → Prop) :
    Pr (ideal S X v lim' (I₁.env u lim Z)) (fun o => E (o.1, o.2.early)) ≤
      Pr (ideal S X v lim' (judged lim I₂ u Z j)) (fun o => E o.1 ∨ o.2 = true) + qS * ε := by
  simp only [ideal, Model.run, pr_bind_ex, run_map, run_sim, Pr_map]
  exact ex_le_add _ fun s _ => swap _ lim hst hf A hj hZ u _ E

end Sylvanite.Final.Uc.Swap
