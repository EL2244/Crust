import RobustTables.Witness.Joined.Frame

/-! # Joined accounts beside the run: moves and scripts under fixed oracles -/
noncomputable section
namespace RobustTables.Witness.Knitted.Bench
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open RobustTools (Checks Accounting)
open RobustTables.Knitting (Fns Hid Records Under more keysIn mid recordOf first boardOf inside_eq)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {P : β → State J C → Keys J.Y → Prop}
  {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y} {u : State J C}

/-! ## Moves -/
/-- A move that stays, on its trimmed form. -/
theorem mem_move {x : X.Move} (hx : ¬ Ledger.Gone x) {y} (hy : y ∈ (lawWith (bench g t) (host U w.1 w.2 Q key (.inr (.move (.inl x))) (s, K, O)) (b, ())).support) :
    ∃ r ∈ (fixed (routes g) (Knitting.below U w Q key (.inr (.inl (settled J x))) s)).support, HEq y.1.1 (some r.1) ∧ y.1.2 = (r.2, K, O) ∧ y.2 = (b, ()) := by
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
  rw [bench_port, PMF.mem_support_map_iff] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  cases x
  all_goals
    simp only [Knit.moving, if_neg hx, fixed_map, PMF.mem_support_map_iff, inside_eq, fixed_routed] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    exact ⟨r, hr, .rfl, rfl, rfl⟩
/-- A move that is gone is refused. -/
theorem mem_gone {x : X.Move} (hx : Ledger.Gone x) {y} (hy : y ∈ (lawWith (bench g t) (host U w.1 w.2 Q key (.inr (.move (.inl x))) (s, K, O)) (b, ())).support) :
    y = ((none, s, K, O), b, ()) := by
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
  rw [bench_port, PMF.mem_support_map_iff] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  cases x <;> first | exact hx.elim | (simp only [Knit.moving, if_pos hx, fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr])
/-- A step of a run, with the records after it. -/
theorem mem_turn {x : J.R.Turn C} {y} (hy : y ∈ (lawWith (bench g t) (host U w.1 w.2 Q key (.inr (.move (.inr x))) (s, K, O)) (b, ())).support) :
    ∃ r ∈ (fixed (routes g) (Knitting.below U w Q key (.inr (.inr x)) s)).support, y = ((some r.1, r.2, recordOf (routes g).links K x r.1, O), b, ()) := by
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
  rw [bench_port, PMF.mem_support_map_iff] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  rw [Knit.moving, fixed_bind, PMF.mem_support_bind_iff, inside_eq, fixed_routed] at hr
  obtain ⟨r, hr, e⟩ := hr
  rw [fixed_bind, ← boardOf, fixed_recorded, PMF.pure_bind, fixed_pure, PMF.mem_support_pure_iff] at e
  exact ⟨r, hr, by rw [e]⟩
/-- A property of the game below and the records that all its moves keep holds at each end of each program. -/
theorem ends_inv {Inv : J.Inside C → Records J → Prop}
    (move : ∀ x s K, ¬ Ledger.Gone x → Inv s K → ∀ r ∈ (fixed (routes g) (Knitting.below U w Q key (.inr (.inl (settled J x))) s)).support, Inv r.2 K)
    (turn : ∀ x s K, Inv s K → ∀ r ∈ (fixed (routes g) (Knitting.below U w Q key (.inr (.inr x)) s)).support, Inv r.2 (recordOf (routes g).links K x r.1))
    (A : J.Player C α) (h : Inv u.1 u.2.1) : Ends U w Q key g t (fun _ u _ => Inv u.1 u.2.1) A u b := fun y hy => by
  rw [run_eq] at hy
  refine lawWith_serve_inv (Inv := fun (u : State J C) _ => Inv u.1 u.2.1) (fun x u k h r hr => ?_) A h y hy
  obtain ⟨s, K, O⟩ := u
  rcases x with z | x
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact h
  cases x with
  | move x =>
    rcases x with x | x
    · by_cases hx : Ledger.Gone x
      · rw [mem_gone (b := k.1) hx hr]; exact h
      · obtain ⟨v, hv, -, e, -⟩ := mem_move (b := k.1) hx hr
        rw [e]; exact move x s K hx h v hv
    · obtain ⟨v, hv, rfl⟩ := mem_turn (b := k.1) hr
      exact turn x s K h v hv
  | _ => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact h
theorem of_below {x : J.R.Calls C} {T : x.Reply → Run.World J.R C → Prop} (h : Run.Ends {} U Q key (fixedOf w g) T (call (R := Course.Calls.Reply) x) (outOf s))
    {r} (hr : r ∈ (fixed (routes g) (Both.below (J := J.toJoint) U w Q key x s)).support) : ∃ v, r.2 = into v ∧ T r.1 v := by
  rw [fixed_below, PMF.mem_support_map_iff] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  exact ⟨v.2, rfl, h v ((lawWith_call (Run.answer {} U Q key (fixedOf w g)) x _).symm ▸ hv)⟩
/-- A move of the holders, by the rules for scripts on the run. -/
theorem on_move {x : X.Move} {P : Option x.Reply → State J C → Keys J.Y → Prop} (hx : ¬ Ledger.Gone x ∧ Ledger.trimmed x = x)
    (h : Run.Ends {} U Q key (fixedOf w g) (fun r v => ∀ r₀, seen (J := J) (C := C) (.inl x) r₀ = r → P (some r₀) (into v, K, O) b) (Run.mv x) (outOf s)) :
    Ends U w Q key g t P (play' (.inl x)) (s, K, O) b :=
  ends_call (.move (.inl x)) fun y hy => by
    obtain ⟨r, hr, e, e', e''⟩ := mem_move hx.1 hy
    obtain ⟨r₀, same, hr⟩ := bridge U w Q key _ hx.2 hr
    obtain ⟨v, k, h⟩ := of_below h hr
    have one : y.1.1 = some r₀ := eq_of_heq (e.trans (by cases x <;> (cases same; rfl)))
    rw [one, e', e'', show r.2 = into v from k]; exact h r₀ rfl
/-- A step of a run, by the same rules. -/
theorem on_turn {x : J.R.Turn C} {P : Option x.Reply → State J C → Keys J.Y → Prop}
    (h : Run.Ends {} U Q key (fixedOf w g) (fun r v => P (some r) (into v, recordOf (fixedOf w g).g K x r, O) b) (Run.turn x) (outOf s)) :
    Ends U w Q key g t P (play' (.inr x)) (s, K, O) b := ends_call (.move (.inr x)) fun y hy => by
  obtain ⟨r, hr, rfl⟩ := mem_turn hy
  obtain ⟨v, k, h⟩ := of_below h (below_turn_eq U w Q key x s ▸ hr)
  rw [k]; exact h
theorem on_ask {z : J.More C} {P : z.Val → State J C → Keys J.Y → Prop} (h : P (more g z) u b) : Ends U w Q key g t P (call' (.ask z)) u b :=
  ends_call (.ask z) fun y hy => by
    obtain ⟨v₀, hv₀, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v', hv, rfl⟩ := mem_lawWith_map.1 hv₀
    rw [bench_port, show fixed g ((truePorts w.1 w.2 key u.1).extra (.inl z)) = .pure (more g z) from rfl, PMF.pure_map, PMF.mem_support_pure_iff] at hv
    rw [hv]; exact h
theorem on_keys {P : (p.Party → J.Y.Γ.PK) → State J C → Keys J.Y → Prop} (h : P (fun j => (b.key j).1) u b) : Ends U w Q key g t P (call' .keys) u b :=
  ends_call .keys fun y hy => by
    obtain ⟨v₀, hv₀, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v', hv, rfl⟩ := mem_lawWith_map.1 hv₀
    rw [bench_keys, PMF.mem_support_pure_iff] at hv
    rw [hv]; exact h
theorem on_fix {side known} {P : Unit → State J C → Keys J.Y → Prop} (h : P () (s, K, { O with fixed := some (O.fixed.getD (side, known)) }) b) :
    Ends U w Q key g t P (call' (.fix side known)) (s, K, O) b := ends_call (.fix side known) fun y hy => by
  rw [mem_lawWith_pure.1 hy]; exact h

/-! ## Scripts on the run -/
theorem recordOf_quiet {x : J.R.Turn C} (hx : Quiet x) (c r) : recordOf c K x r = K := by cases x <;> first | rfl | exact hx.elim
/-- **The ends of a plain script are the ends of its lift,** with records, accounts and keys as they were. -/
theorem ends_lifted {A : J.R.Player C α} (hA : Plain A) {P : Option α → State J C → Keys J.Y → Prop}
    (h : Run.Ends {} U Q key (fixedOf w g) (fun a v => P (some a) (into v, K, O) b) A (outOf s)) : Ends U w Q key g t P (lifted A) (s, K, O) b := by
  induction A generalizing s with
  | ret a => exact ends_pure (h (a, outOf s) (mem_lawWith_pure.2 rfl))
  | draw l k ih =>
    intro y hy
    rw [run_eq] at hy
    obtain ⟨c, hc, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact ih c (hA c) (fun z hz => h z ((PMF.mem_support_bind_iff ..).2 ⟨c, hc, hz⟩)) y ((run_eq (lifted (k c)) _).symm ▸ hy)
  | ask z k ih =>
    have h' : Run.Ends {} U Q key (fixedOf w g) (fun r v => Ends U w Q key g t P (lifted (k r)) (into v, K, O) b) (call (R := Course.Calls.Reply) z) (outOf s) :=
      Run.ends_call fun y hy => ih y.1 (s := into y.2) (hA.2 _) fun z hz => h z ((PMF.mem_support_bind_iff ..).2 ⟨y, hy, hz⟩)
    rcases z with z | x | x
    · refine ends_seq (A := call (R := Two (fun _ => Out) Deed.Reply) (.inl z)) (f := fun r => lifted (k r)) (ends_ask (J := J) (.inl z) fun y hy => ?_)
      obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
      rw [bench_port, fixed_call, PMF.pure_map, PMF.mem_support_pure_iff] at hv
      obtain ⟨v, e, h⟩ := of_below h' (r := (g (.inl (.inl (.inl (.inl (.inl z))))), s)) ((PMF.mem_support_pure_iff ..).2 rfl)
      rw [hv, show s = into v from e]; exact h
    · exact ends_seq (A := play' (.inl x)) (on_move hA.1 (h'.mono fun _ _ e _ c => by subst c; exact e))
    · exact ends_seq (A := play' (.inr x)) (on_turn (by simp only [recordOf_quiet hA.1]; exact h'))
theorem Plain.bind {A : J.R.Player C α} {f : α → J.R.Player C β} (h : Plain A) (h' : ∀ a, Plain (f a)) : Plain (A >>= f) := by
  induction A with
  | ret a => exact h' a
  | draw l k ih => exact fun c => ih c (h c)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem plain_call {z : J.R.Calls C} (h : Mild z) : Plain (call (R := Course.Calls.Reply) z) := ⟨h, fun _ => trivial⟩
theorem plain_gather {f : p.Party → J.R.Player C β} (h : ∀ j, Plain (f j)) (L m) : Plain (Run.gather f L m) := by
  induction L generalizing m with
  | nil => trivial
  | cons j L ih => exact (h j).bind fun _ => ih _
theorem plain_mv {x : X.Move} (h : ¬ Ledger.Gone x) (e : Ledger.trimmed x = x) : Plain (Run.mv (Y := J.R) (C := C) x) := plain_call (z := .inr (.inl x)) ⟨h, e⟩
theorem plain_turn {x : J.R.Turn C} (h : Quiet x) : Plain (Run.turn x) := plain_call (z := .inr (.inr x)) h
theorem plain_name (y : Option Item) : Plain (Run.mv (Y := J.R) (C := C) (.name y {} 0)) := plain_mv id (by simp only [Ledger.trimmed]; congr 2 <;> funext <;> simp)
/-- The script up to the start of a run is plain. -/
theorem plain_prepare (n : Name) : Plain (Run.prepare (Y := J.R) (C := C) n) := by
  have stock (L : List Item) : Plain (Run.stock (Y := J.R) (C := C) L) := by
    induction L with
    | nil => trivial
    | cons y L ih => exact (plain_mv (x := .late (.call (Run.making y) _)) id rfl).bind fun _ => (plain_name _).bind fun _ => ih
  exact (plain_mv (x := .late (.call .key _)) id rfl).bind fun _ => (plain_name _).bind fun _ => (stock _).bind fun _ =>
    (plain_gather (fun j => (plain_mv (x := .lock j n) id rfl).bind fun _ => plain_mv (x := .ready j n) id rfl) _ _).bind fun _ =>
      (plain_turn (x := .fix _) trivial).bind fun _ => plain_turn (x := .offer ..) trivial

end RobustTables.Witness.Knitted.Bench
