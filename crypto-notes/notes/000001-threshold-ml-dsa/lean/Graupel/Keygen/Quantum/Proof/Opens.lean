import Graupel.Keygen.Quantum.Statement.Tools
import Common.Hops.Proof.HiddenRelay
/-! # Secrets that open later, under any number of labels

The names are cells of the host of Hide. World false reads a name only when it is shown, so the names that are not shown stay undrawn. -/
noncomputable section
namespace Common.Hop.Key.Opening
open Classical Function Keyed
open scoped ENNReal

section
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} (μ : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ))
  (fin : α → σ → Prog Z V Bool)
/-- The law of the last test after a run under a host, from the table T. -/
def ends (p : Prog Q R α) (s : σ) (T : Tab V) : PMF Bool := lazy μ (p.serve h s >>= fun r => fin r.1 r.2) T
variable {μ h fin} {s : σ} {T : Tab V}
theorem ends_draw (q : PMF β) (k : β → Prog Q R α) : ends μ h fin (.draw q k) s T = q.bind fun b => ends μ h fin (k b) s T := rfl
theorem ends_now {x : Q} (k : R x → Prog Q R α) {r : R x × σ} (e : h x s = .ret r) :
    ends μ h fin (.ask x k) s T = ends μ h fin (k r.1) r.2 T := by unfold ends; rw [Prog.serve, e]; rfl
theorem ends_coin {x : Q} (k : R x → Prog Q R α) {q : PMF β} {g : β → R x × σ} (e : h x s = .draw q fun b => .ret (g b)) :
    ends μ h fin (.ask x k) s T = q.bind fun b => ends μ h fin (k (g b).1) (g b).2 T := by unfold ends; rw [Prog.serve, e]; rfl
theorem ends_some {x : Q} (k : R x → Prog Q R α) {c : Z} {g : V c → R x × σ} (e : h x s = .ask c fun y => .ret (g y)) {y : V c}
    (u : T c = some y) : ends μ h fin (.ask x k) s T = ends μ h fin (k (g y).1) (g y).2 T := by
  unfold ends; rw [Prog.serve, e]; exact lazy_ask_some _ u
theorem ends_none {x : Q} (k : R x → Prog Q R α) {c : Z} {g : V c → R x × σ} (e : h x s = .ask c fun y => .ret (g y)) (u : T c = none) :
    ends μ h fin (.ask x k) s T = (μ c).bind fun y => ends μ h fin (k (g y).1) (g y).2 (update T c (some y)) := by
  unfold ends; rw [Prog.serve, e]; exact lazy_ask_none _ u
/-- An answer may first read a cell that the table holds. -/
theorem ends_skip {x : Q} (k : R x → Prog Q R α) {c c' : Z} {f : V c → Prog Z V (R x × σ)} (e : h x s = .ask c f) {y : V c} (u : T c = some y)
    {g : V c' → R x × σ} (e' : f y = .ask c' fun y => .ret (g y)) : ends μ h fin (.ask x k) s T =
      lazy μ (.ask c' fun y => (k (g y).1).serve h (g y).2 >>= fun r => fin r.1 r.2) T := by
  unfold ends; rw [Prog.serve, e]
  refine (lazy_ask_some _ u).trans ?_
  beta_reduce; rw [e']; rfl
theorem ends_fill (p : Prog Q R α) {z : Z} (u : T z = none) :
    ends μ h fin p s T = (μ z).bind fun v => ends μ h fin p s (update T z (some v)) := (fill _ u).symm
end

variable {N X α : Type} {Y : X → Type}
abbrev same : X → X → Prop := (· = ·)
abbrev Shown (l : List (X × N)) (x : X) : Prop := x ∈ l.map (·.1)
theorem shownAt_none {l : List (X × N)} {x : X} (u : ¬ Shown l x) (n : N) : shownAt same l n x = none := by
  simp only [shownAt, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  exact fun p m e => u (List.mem_map.2 ⟨p, m, e.2⟩)
theorem shownAt_some {l : List (X × N)} {n : N} {x h : X} (e : shownAt same l n x = some h) : h = x ∧ (x, n) ∈ l := by
  obtain ⟨p, o, rfl⟩ := Option.map_eq_some_iff.1 e
  have m := List.find?_some o
  simp only [decide_eq_true_eq] at m
  exact ⟨m.2, by rw [← m.1, ← m.2]; exact List.mem_of_find?_eq_some o⟩
theorem not_shown {l : List (X × N)} {h : X} (o : l.find? (·.1 = h) = none) : ¬ Shown l h := by
  simp only [List.find?_eq_none, decide_eq_true_eq] at o
  simpa using fun n m => o _ m rfl
theorem shown_append {l : List (X × N)} {h x : X} {n : N} (u : ¬ Shown (l ++ [(h, n)]) x) : ¬ Shown l x ∧ x ≠ h := by
  simpa only [Shown, List.map_append, List.mem_append, not_or, List.map_cons, List.map_nil, List.mem_singleton] using u
def sending : (c : Keyed.Call N (same (X := X))) → List (X × N) → Key.Code N X Y (c.Reply Y same × List (X × N))
  | .ask n x, l => rd n x l (shownAt same l n x)
  | .eval h x _, l => .ask (.own h x) fun y => .ret (y, l)
  | .show h, l => match l.find? (·.1 = h) with
    | some p => .ret (p.2, l)
    | none => .ask (.name h) fun n => .ret (n, l ++ [(h, n)])
def reading (b : Bool) (l : List (X × N)) (p : N × X) : Key.Code N X Y (Y p.2) :=
  if b ∧ ¬ Shown l p.2 then .ask (.name p.2) fun m => Prod.fst <$> rd p.1 p.2 () (if m = p.1 then some p.2 else none)
  else Prod.fst <$> rd p.1 p.2 () (shownAt same l p.1 p.2)
def hitting (l : List (X × N)) (p : N × X) : Key.Code N X Y Bool :=
  if ¬ Shown l p.2 then .ask (.name p.2) fun m => .ret (decide (m = p.1)) else .ret false
theorem rd_map {σ : Type} (n : N) (x : X) (s : σ) (o : Option X) :
    (·, s) <$> Prod.fst <$> (rd n x () o : Key.Code N X Y _) = rd n x s o := by cases o <;> rfl
variable [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x))
@[reducible] def hider : Hide.Host (Keyed.Call.Reply (N := N) Y same) (At N Y) (Cell.Ans (N := N) (H := X) Y) :=
  ⟨List (X × N), Cell.law ν, .ret [], sending, reading, hitting⟩
theorem hider_ok : (hider (N := N) ν).Ok := by
  have plain (n : N) (x : X) (o : Option X) : NoDraw (Prod.fst <$> (rd n x () o : Key.Code N X Y _)) := by cases o <;> exact fun _ => trivial
  refine ⟨fun b s p => ?_, fun s p => ?_, fun g s p e => ?_⟩
  · show NoDraw (reading b s p)
    unfold reading; split
    exacts [fun _ => plain .., plain ..]
  · show NoDraw (hitting s p)
    unfold hitting; split
    exacts [fun _ => trivial, trivial]
  · show fixed g (reading true s p) = fixed g (reading false s p)
    by_cases u : Shown s p.2
    · simp only [reading, u, not_true, and_false]
    · have ne : g (.name p.2) ≠ p.1 := fun w => by
        have := congrArg (· true) (show fixed g (hitting s p) = .pure false from e)
        simp [hitting, u, fixed, w] at this
      simp only [reading, u, not_false_eq_true, and_true, if_true, Bool.false_eq_true, if_false, fixed, if_neg ne, shownAt_none u]
theorem false_ask (p : N × X) : (hider (N := N) ν).answer false (.ask p) = sending (.ask p.1 p.2) := funext fun l => by
  show (·, l) <$> reading false l p = _
  simp only [reading, Bool.false_eq_true, false_and, if_false]; exact rd_map ..
theorem chance_eq (b : Bool) (D : Hide.Player (Keyed.Call.Reply (N := N) Y same) (At N Y) α) (out) :
    Hide.chance (hider ν) b D out = (ends (Cell.law ν) ((hider ν).answer b) out D [] (fun _ => none) true).toReal := rfl
theorem box_ends {σ : Type} (s : σ) (h : (c : Keyed.Call N (same (X := X))) → σ → Key.Code N X Y (c.Reply Y same × σ))
    (B : Caller (Keyed.Call.Reply (N := N) Y same)) : (box (Cell.law ν) s h fun _ => True).chance B =
      (ends (Cell.law ν) h (fun a _ => .ret a) (B ()) s (fun _ => none) true).toReal := by
  rw [box, chance_on]
  simp only [decide_true, Bool.and_true]; rfl

/-! ## World false -/
/-- The names that are not shown are not drawn. -/
def Unread (l : List (X × N)) (T : Tab (Cell.Ans (N := N) (H := X) Y)) : Prop := ∀ h, ¬ Shown l h → T (.name h) = none
omit [Fintype N] [Nonempty N] in
theorem Unread.put {l : List (X × N)} {T : Tab (Cell.Ans (N := N) (H := X) Y)} (u : Unread l T) {c} (hc : ∀ h, c ≠ .name h) (y) :
    Unread l (update T c y) := fun h w => (update_of_ne (hc h).symm ..).trans (u h w)
omit [Fintype N] [Nonempty N] in
theorem Unread.show {l : List (X × N)} {T : Tab (Cell.Ans (N := N) (H := X) Y)} (u : Unread l T) (h n y) :
    Unread (l ++ [(h, n)]) (update T (.name h) y) := fun x w =>
  (update_of_ne (fun e => (shown_append w).2 (Cell.name.inj e)) ..).trans (u x (shown_append w).1)
theorem hidden_run (P : Hide.Player (Keyed.Call.Reply (N := N) Y same) (At N Y) (Option (N × X))) : ∀ l T, Unread l T →
    ends (Cell.law ν) ((hider ν).answer false) (fun o s => o.elim (pure false) ((hider ν).hit s)) P l T true ≤ (Fintype.card N : ℝ≥0∞)⁻¹ := by
  have mix {β : Type} (q : PMF β) {f : β → PMF Bool} {c : ℝ≥0∞} (u : ∀ b, f b true ≤ c) : q.bind f true ≤ c := by
    rw [PMF.bind_apply]
    exact (ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (u b)).trans_eq (by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul])
  induction P with
  | ret o =>
    intro l T u
    rcases o with _ | p
    · exact (show PMF.pure false true ≤ _ by simp)
    · show lazy _ (hitting l p) T true ≤ _
      unfold hitting; split
      · next w =>
        rw [lazy_ask_none _ (u _ w), ← avg_point p.1, PMF.bind_apply]
        refine le_of_eq (tsum_congr fun m => congrArg _ ?_)
        show PMF.pure _ true = _
        by_cases e : m = p.1 <;> simp [indB, e]
      · exact (show PMF.pure false true ≤ _ by simp)
  | draw q k ih => exact fun l T u => mix q fun b => ih b l T u
  | ask c k ih =>
    intro l T u
    have one (z : Cell N X X) (hz : ∀ h, z ≠ .name h) (g : z.Ans Y → _) (e : (hider ν).answer false c l = .ask z fun y => .ret (g y, l)) :
        ends (Cell.law ν) ((hider ν).answer false) (fun o s => o.elim (pure false) ((hider ν).hit s)) (.ask c k) l T true ≤
          (Fintype.card N : ℝ≥0∞)⁻¹ := by
      cases w : T z with
      | some y => rw [ends_some k e w]; exact ih _ l T u
      | none => rw [ends_none k e w]; exact mix _ fun y => ih _ l _ (u.put hz _)
    have two (n : N) (x : X) (g : Y x → _) (e : (hider ν).answer false c l = (fun y => (g y.1, y.2)) <$> rd n x l (shownAt same l n x)) :
        ends (Cell.law ν) ((hider ν).answer false) (fun o s => o.elim (pure false) ((hider ν).hit s)) (.ask c k) l T true ≤
          (Fintype.card N : ℝ≥0∞)⁻¹ := by
      cases o : shownAt same l n x with
      | none => exact one (.base n x) nofun g (by rw [e, o]; rfl)
      | some h => exact one (.own h x) nofun g (by rw [e, o]; rfl)
    rcases c with (⟨n, x⟩ | ⟨h, x, ok⟩ | h) | p | p
    · exact two n x id (id_map _).symm
    · exact one (.own h x) nofun id rfl
    · cases o : l.find? (·.1 = h) with
      | some p => rw [ends_now (r := (p.2, l)) k (by show sending (.show h) l = _; simp only [sending, o])]; exact ih _ l T u
      | none =>
        rw [ends_none (c := Cell.name h) (g := fun n => (n, l ++ [(h, n)])) k (by show sending (.show h) l = _; simp only [sending, o])
          (u h (not_shown o))]
        exact mix _ fun n => ih _ _ _ (u.show h n _)
    · exact two p.1 p.2 id ((congrFun (false_ask ν p) l).trans (id_map _).symm)
    · exact two p.1 p.2 id ((congrFun (false_ask ν p) l).trans (id_map _).symm)
theorem hidden : Hide.Hidden (hider (N := N) ν) (1 / Fintype.card N) := fun P => by
  rw [Hide.names, chance_eq, one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (by simp) (hidden_run ν P [] _ fun _ _ => rfl)
theorem late_run (p : Prog _ (Keyed.Call.Reply (N := N) Y same) Bool) : ∀ l T T', Unread l T' → (∀ c, (∀ h, c ≠ .name h) → T c = T' c) →
    ends (Cell.law ν) sending (fun a _ => .ret a) p l T' = ends (Cell.law ν) (lateCall same) (fun a _ => .ret a) p l T := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => rfl
  | draw q k ih => exact fun l T T' u e => congrArg q.bind (funext fun b => ih b l T T' u e)
  | ask c k ih =>
    intro l T T' u e
    have one (z : Cell N X X) (hz : ∀ h, z ≠ .name h) (g : z.Ans Y → _) (a : sending c l = .ask z fun y => .ret (g y, l))
        (b : lateCall same c l = .ask z fun y => .ret (g y, l)) : ends (Cell.law ν) sending (fun a _ => .ret a) (.ask c k) l T' =
          ends (Cell.law ν) (lateCall same) (fun a _ => .ret a) (.ask c k) l T := by
      cases w : T' z with
      | some y => rw [ends_some k a w, ends_some k b ((e z hz).trans w)]; exact ih _ l T T' u e
      | none =>
        rw [ends_none k a w, ends_none k b ((e z hz).trans w)]
        refine congrArg _ (funext fun y => ih _ l _ _ (u.put hz _) fun c hc => ?_)
        by_cases w : c = z
        · subst w; rw [update_self, update_self]
        · rw [update_of_ne w, update_of_ne w, e c hc]
    rcases c with ⟨n, x⟩ | ⟨h, x, ok⟩ | h
    · cases o : shownAt same l n x with
      | none => exact one (.base n x) nofun id (by simp only [sending, o]; rfl) (by simp only [lateCall, o]; rfl)
      | some h => exact one (.own h x) nofun id (by simp only [sending, o]; rfl) (by simp only [lateCall, o]; rfl)
    · exact one (.own h x) nofun id rfl rfl
    · cases o : l.find? (·.1 = h) with
      | some p =>
        rw [ends_now (r := (p.2, l)) k (by simp only [sending, o]), ends_now (r := (p.2, l)) k (by simp only [lateCall, o])]
        exact ih _ l T T' u e
      | none =>
        rw [ends_none (c := Cell.name h) (g := fun n => (n, l ++ [(h, n)])) k (by simp only [sending, o]) (u h (not_shown o)),
          ends_coin (q := unif N) (g := fun n => (n, l ++ [(h, n)])) k (by simp only [lateCall, o])]
        exact congrArg _ (funext fun n => ih _ _ _ _ (u.show h n _) fun c hc => (e c hc).trans (update_of_ne (hc h) ..).symm)

/-! ## World true -/
def truly : (c : Keyed.Call N (same (X := X))) → List (X × N) → Key.Code N X Y (c.Reply Y same × List (X × N))
  | .ask n x, l => (·, l) <$> reading true l (n, x)
  | c, l => sending c l
/-- The early table holds at a drawn name what the other table holds in the cell of the label. -/
structure Tied (l : List (X × N)) (T T' : Tab (Cell.Ans (N := N) (H := X) Y)) : Prop where
  names : ∀ h, T (.name h) = T' (.name h)
  fit : ∀ p ∈ l, T' (.name p.1) = some p.2
  drawn : ∀ x m n, T' (.name x) = some m → T (.base n x) = held T' n x (if m = n then some x else none)
  blank : ∀ x, T' (.name x) = none → T' (.own x x) = none ∧ ∀ n, T (.base n x) = none ∧ T' (.base n x) = none
section
omit [Fintype N] [Nonempty N]
variable {l : List (X × N)} {T T' : Tab (Cell.Ans (N := N) (H := X) Y)}
theorem Tied.name (r : Tied l T T') {x : X} (u : T' (.name x) = none) (m : N) :
    Tied l (update T (.name x) (some m)) (update T' (.name x) (some m)) := by
  have off (y : X) (ne : y ≠ x) : update T' (.name x) (some m) (.name y) = T' (.name y) := update_of_ne (fun e => ne (Cell.name.inj e)) ..
  have keep (n y o) : held (update T' (.name x) (some m)) n y o = held T' n y o := by cases o <;> rw [held, held, update_of_ne (by simp)]
  refine ⟨fun h => ?_, fun p hp => ?_, fun y m' n w => ?_, fun y w => ?_⟩
  · by_cases e : h = x
    · subst e; rw [update_self, update_self]
    · rw [off h e, update_of_ne fun w => e (Cell.name.inj w), r.names]
  · rw [off _ fun e => by have := r.fit p hp; rw [e, u] at this; cases this]; exact r.fit p hp
  · rw [update_of_ne (by simp), keep]
    by_cases e : y = x
    · subst e
      rw [((r.blank y u).2 n).1]; split
      exacts [(r.blank y u).1.symm, ((r.blank y u).2 n).2.symm]
    · exact r.drawn y m' n ((off y e).symm.trans w)
  · have e : y ≠ x := fun e => by subst e; rw [update_self] at w; cases w
    have := r.blank y ((off y e).symm.trans w)
    exact ⟨(update_of_ne (by simp) ..).trans this.1, fun n => ⟨(update_of_ne (by simp) ..).trans (this.2 n).1, (update_of_ne (by simp) ..).trans (this.2 n).2⟩⟩
theorem Tied.own (r : Tied l T T') {x : X} {m : N} (u : T' (.name x) = some m) (y : Y x) :
    Tied l (update T (.base m x) (some y)) (update T' (.own x x) (some y)) := by
  refine ⟨fun h => by rw [update_of_ne (by simp), update_of_ne (by simp), r.names], fun p hp => (update_of_ne (by simp) ..).trans (r.fit p hp),
    fun x' m' n w => ?_, fun x' w => ?_⟩ <;> rw [update_of_ne (by simp)] at w
  · by_cases e : Cell.base (H := X) n x' = .base m x
    · cases e; cases u.symm.trans w; rw [update_self, if_pos rfl, held, update_self]
    · rw [update_of_ne e, r.drawn x' m' n w]; split
      · next a => rw [held, held, update_of_ne fun b => e (by cases b; cases u.symm.trans w; rw [a])]
      · rw [held, held, update_of_ne (by simp)]
  · have e : x' ≠ x := fun e => by subst e; cases u.symm.trans w
    have := r.blank x' w
    exact ⟨(update_of_ne (fun b => e (by cases b; rfl)) ..).trans this.1, fun n =>
      ⟨(update_of_ne (fun b => e (by cases b; rfl)) ..).trans (this.2 n).1, (update_of_ne (by simp) ..).trans (this.2 n).2⟩⟩
theorem Tied.base (r : Tied l T T') {x : X} {m n : N} (u : T' (.name x) = some m) (ne : m ≠ n) (y : Y x) :
    Tied l (update T (.base n x) (some y)) (update T' (.base n x) (some y)) := by
  refine ⟨fun h => by rw [update_of_ne (by simp), update_of_ne (by simp), r.names], fun p hp => (update_of_ne (by simp) ..).trans (r.fit p hp),
    fun x' m' n' w => ?_, fun x' w => ?_⟩ <;> rw [update_of_ne (by simp)] at w
  · by_cases e : Cell.base (H := X) n' x' = .base n x
    · cases e; cases u.symm.trans w; rw [update_self, if_neg ne, held, update_self]
    · rw [update_of_ne e, r.drawn x' m' n' w]; split
      · rw [held, held, update_of_ne (by simp)]
      · rw [held, held, update_of_ne e]
  · have e : x' ≠ x := fun e => by subst e; cases u.symm.trans w
    have := r.blank x' w
    exact ⟨(update_of_ne (by simp) ..).trans this.1, fun n' => ⟨(update_of_ne (fun b => e (by cases b; rfl)) ..).trans (this.2 n').1,
      (update_of_ne (fun b => e (by cases b; rfl)) ..).trans (this.2 n').2⟩⟩
theorem Tied.shown (r : Tied l T T') {x : X} {m : N} (u : T' (.name x) = some m) (w : Shown l x) (n : N) :
    shownAt same l n x = if m = n then some x else none := by
  cases o : shownAt same l n x with
  | some h =>
    obtain ⟨rfl, a⟩ := shownAt_some o
    rw [if_pos (Option.some.inj (u.symm.trans (r.fit _ a)))]
  | none =>
    refine (if_neg fun e => ?_).symm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 w
    simp only [shownAt, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq] at o
    exact o p hp ⟨(Option.some.inj ((r.fit p hp).symm.trans u)).trans e, rfl⟩
end
theorem early_run (p : Prog _ (Keyed.Call.Reply (N := N) Y same) Bool) : ∀ l T T', Tied l T T' →
    ends (Cell.law ν) (earlyCall same) (fun a _ => .ret a) p () T = ends (Cell.law ν) truly (fun a _ => .ret a) p l T' := by
  induction p with
  | ret a => exact fun _ _ _ _ => rfl
  | draw q k ih => exact fun l T T' r => congrArg q.bind (funext fun b => ih b l T T' r)
  | ask c k ih =>
    have one (l T T') (r : Tied l T T') (x : X) (m n : N) (u : T' (.name x) = some m) (g : Y x → c.Reply Y same) :
        lazy (Cell.law ν) (.ask (.base n x) fun y => (k (g y)).serve (earlyCall same) () >>= fun r => .ret r.1) T =
          lazy (Cell.law ν) ((rd n x l (if m = n then some x else none)).bind fun y => (k (g y.1)).serve truly y.2 >>= fun r => .ret r.1) T' := by
      have w := r.drawn x m n u
      by_cases e : m = n
      · subst e
        rw [if_pos rfl] at w ⊢
        cases a : T' (.own x x) with
        | some y => exact (lazy_ask_some _ (w.trans a)).trans ((ih _ l T T' r).trans (.symm (by exact lazy_ask_some (z := Cell.own x x) _ a)))
        | none =>
          exact (lazy_ask_none _ (w.trans a)).trans (.trans (congrArg _ (funext fun y => ih _ l _ _ (r.own u y)))
            (.symm (by exact lazy_ask_none (z := Cell.own x x) _ a)))
      · rw [if_neg e] at w ⊢
        cases a : T' (.base n x) with
        | some y => exact (lazy_ask_some _ (w.trans a)).trans ((ih _ l T T' r).trans (.symm (by exact lazy_ask_some (z := Cell.base n x) _ a)))
        | none =>
          exact (lazy_ask_none _ (w.trans a)).trans (.trans (congrArg _ (funext fun y => ih _ l _ _ (r.base u e y)))
            (.symm (by exact lazy_ask_none (z := Cell.base n x) _ a)))
    have filled (x : X) (done : ∀ l T T' m, Tied l T T' → T' (.name x) = some m →
        ends (Cell.law ν) (earlyCall same) (fun a _ => .ret a) (.ask c k) () T = ends (Cell.law ν) truly (fun a _ => .ret a) (.ask c k) l T')
        (l T T') (r : Tied l T T') :
        ends (Cell.law ν) (earlyCall same) (fun a _ => .ret a) (.ask c k) () T = ends (Cell.law ν) truly (fun a _ => .ret a) (.ask c k) l T' := by
      cases u : T' (.name x) with
      | some m => exact done l T T' m r u
      | none =>
        rw [ends_fill _ u, ends_fill _ ((r.names x).trans u)]
        exact congrArg _ (funext fun m => done l _ _ m (r.name u m) (update_self ..))
    rcases c with ⟨n, x⟩ | ⟨h, x, rfl⟩ | h
    · refine filled x fun l T T' m r u => (one l T T' r x m n u id).trans ?_
      refine .symm ?_
      by_cases w : Shown l x
      · have e : truly (Y := Y) (.ask n x) l = rd n x l (if m = n then some x else none) := by
          rw [truly, reading, if_neg fun a => a.2 w]; exact (rd_map ..).trans (congrArg _ (r.shown u w n))
        unfold ends; rw [Prog.serve, e, bind_eq, Law.bind_assoc]; rfl
      · have e : truly (Y := Y) (.ask n x) l = .ask (.name x) fun m => rd n x l (if m = n then some x else none) := by
          rw [truly, reading, if_pos ⟨rfl, w⟩]
          exact congrArg (Prog.ask (Cell.name x)) (funext fun m => rd_map ..)
        unfold ends; rw [Prog.serve, e]
        refine (lazy_ask_some (z := Cell.name x) _ u).trans ?_
        beta_reduce; rw [Law.bind_assoc]; rfl
    · refine filled h fun l T T' m r u => ?_
      rw [ends_skip (c := Cell.name h) (c' := Cell.base m h) (g := fun y => (y, ())) k rfl ((r.names h).trans u) rfl]
      refine (one l T T' r h m m u id).trans ?_
      rw [if_pos rfl]; rfl
    · refine filled h fun l T T' m r u => ?_
      rw [ends_some (c := Cell.name h) (g := fun n => (n, ())) k rfl ((r.names h).trans u)]
      cases o : l.find? (·.1 = h) with
      | some p =>
        have a := List.find?_some o
        simp only [decide_eq_true_eq] at a
        have b := r.fit p (List.mem_of_find?_eq_some o)
        rw [a, u] at b
        rw [ends_now (r := (m, l)) k (by simp only [truly, sending, o, Option.some.inj b])]
        exact ih _ l T T' r
      | none =>
        rw [ends_some (c := Cell.name h) (g := fun n => (n, l ++ [(h, n)])) k (by simp only [truly, sending, o]) u]
        refine ih _ _ T T' ⟨r.names, fun p hp => ?_, r.drawn, r.blank⟩
        rcases List.mem_append.1 hp with hp | hp
        exacts [r.fit p hp, by rw [List.mem_singleton.1 hp]; exact u]
theorem _root_.Graupel.Keygen.Quantum.opens : Graupel.Keygen.Quantum.Opens := fun N X Y _ _ _ ν B v bounds => by
  intro μ
  have near := ((bounds 1 0).1 μ (by positivity)).1 _ _ _ _ (relay same)
    (relay_fits same B (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) _ _ (hider ν)
    (fun a _ => .ret a) (hider_ok ν) (Opening.hidden ν)
  have a : early same ν = box (Cell.law ν) () (earlyCall (N := N) same) fun _ => True := by
    unfold early; congr 1
  have b : late same ν = box (Cell.law ν) [] (lateCall (N := N) same) fun _ => True := by
    unfold late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [lateCall, shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [relay_run, Opening.chance_eq, Opening.chance_eq, ends, ends,
    serve_pass same (h' := truly) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl,
    serve_pass same (h' := sending) (fun n x => false_ask ν (n, x)) (fun _ _ _ => rfl) fun _ => rfl] at near
  show Near ((early same ν).chance B) ((late same ν).chance B) _ _
  rw [a, b, box_ends, box_ends, early_run ν (B ()) [] _ (fun _ => none) ⟨fun _ => rfl, nofun, nofun, fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩⟩,
    ← late_run ν (B ()) [] _ (fun _ => none) (fun _ _ => rfl) fun _ _ => rfl]
  exact near
end Common.Hop.Key.Opening
