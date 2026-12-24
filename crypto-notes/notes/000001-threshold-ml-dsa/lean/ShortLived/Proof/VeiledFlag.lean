import ShortLived.Proof.VeiledDefer
/-! # Secrets drawn when they are shown, for handles that the caller picks as it goes

Each call of the box carries a set of handles. A commitment under a handle of its call's set draws its secret when it is
shown. The box that ignores the sets is the late world with no handle deferred, and it is lost at least as often. -/
noncomputable section
namespace ShortLived.Veiled
open Common Common.Hop Classical Function Sealed
open scoped ENNReal
variable {H St Sd D W Z : Type} {Pd : St → Type} {V : Z → Type}

/-- A call with the handles whose secrets it defers. -/
abbrev Marked (H Sd D W : Type) (Pd : St → Type) := Call H Sd D W Pd × Set H
abbrev Marked.Reply (c : Marked H Sd D W Pd) : Type := c.1.Reply
variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [∀ x, Fintype (Pd x)] [∀ x, AddCommGroup (Pd x)]
variable (Sd D W Pd) in
/-- The late world in which a call defers the handles of its set that lie in `K`. -/
def marked (K : Set H) : Game Unit (Marked.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool :=
  box Cell.law ⟨[], fun _ => none, [], [], fun _ => none, False⟩ (fun c s => lateHost (c.2 ∩ K) c.1 s) fun s => ¬ s.lost
variable (g : (z : Z) → V z) (base : (p : St × Sd) → Prog Z V (D × Pd p.1)) {J : Set H} {a : H}
theorem keep_step (ha : a ∉ J) (c : Call H Sd D W Pd) (F F' : c.Reply × Late H Sd D W Pd → ℝ≥0∞)
    (h : ∀ r (t : Late H Sd D W Pd) (K : Option W → _) (L : Option W → Prop), (∀ o, ∀ e ∈ t.known, e ∈ K o) →
      (∀ o, t.lost → L o) → mean (t.secret a) (fun o => F (r, t.back a o (K o) (L o))) ≤ F' (r, t))
    (t : Late H Sd D W Pd) (K : Option W → _) (L : Option W → Prop) (hK : ∀ o, ∀ e ∈ t.known, e ∈ K o)
    (hL : ∀ o, t.lost → L o) :
    mean (t.secret a) (fun o => mean (fixed g (lateOn base J true c (t.back a o (K o) (L o)))) F) ≤
      mean (fixed g (lateOn base J true c t)) F' := by
  by_cases e : ∃ x p f, c = .commit a x p f ∧ a ∉ t.used
  swap
  · refine (defer_step g base ha c F F' h t K L hK hL).trans_eq (congrArg (fun p => mean (fixed g p) F') ?_)
    rcases c with _ | _ | _ | ⟨k, x, p, f⟩ | k
    · rfl
    · rfl
    · rfl
    · simp only [lateOn]
      by_cases hu : k ∈ t.used
      · simp only [if_pos hu]
      · have ne : k ≠ a := fun c => e ⟨x, p, f, by rw [c], c ▸ hu⟩
        simp only [if_neg hu, Set.mem_insert_iff, ne, false_or]
    · rfl
  obtain ⟨x, p, f, rfl, hu⟩ := e
  have u (o) : (t.back a o (K o) (L o)).used = t.used := rfl
  simp only [lateOn, u, if_neg hu, if_neg ha]
  show mean _ (fun o => mean (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) F) ≤
    mean (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) F'
  simp only [mean_bind, mean_pure]
  rw [mean_comm]
  refine mean_mono _ fun w _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun v _ => mean_le _ fun o _ => ?_
  let t' : Late H Sd D W Pd := ⟨a :: t.used, update t.made a (some ⟨x, v.1, f w + v.2, PMF.pure w, f⟩), ⟨x, v⟩ :: t.known,
    t.noted, t.cells, t.lost ∨ (x, v.1) ∈ t.noted⟩
  refine le_of_eq_of_le ?_ (h (some (v.1, f w + v.2)) t' (fun _ => ⟨x, v⟩ :: K o) (fun _ => L o ∨ (x, v.1) ∈ t.noted)
    (fun _ y hy => List.mem_cons.2 ((List.mem_cons.1 hy).imp id (hK o y))) fun _ => Or.imp_left (hL o))
  simp only [Late.secret, t', update_self, mean_map, mean_pure]
  refine congrArg F (congrArg _ ?_)
  simp [Late.back]
/-- The worth of a caller of marked calls, with the handles in `K` deferred where a call asks for it. -/
def worthM (K : Set H) (B : Prog _ (Marked.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool)
    (s : Late H Sd D W Pd) : ℝ≥0∞ :=
  val (fun (c : Marked H Sd D W Pd) s => fixed g (lateOn base (c.2 ∩ K) true c.1 s)) (fun b s => PMF.pure (Late.verdict b s) true) B s
theorem worthM_draw {β : Type} (K : Set H) (q : PMF β) (k) (s : Late H Sd D W Pd) :
    worthM g base K (.draw q k) s = mean q fun b => worthM g base K (k b) s := val_draw ..
theorem mark_one (ha : a ∉ J) (B : Prog _ (Marked.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool) :
    ∀ (t : Late H Sd D W Pd) (K : Option W → _) (L : Option W → Prop), (∀ o, ∀ e ∈ t.known, e ∈ K o) → (∀ o, t.lost → L o) →
    mean (t.secret a) (fun o => worthM g base J B (t.back a o (K o) (L o))) ≤ worthM g base (insert a J) B t := by
  induction B with
  | ret b =>
    intro t K L _ hL
    simp only [worthM, val_ret]
    refine mean_le _ fun o _ => ?_
    by_cases l : L o
    · simp [Late.verdict, Late.back, l]
    · simp [Late.verdict, Late.back, l, mt (hL o) l]
  | draw q k ih =>
    intro t K L hK hL
    simp only [worthM_draw]
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b t K L hK hL
  | ask c k ih =>
    intro t K L hK hL
    simp only [worthM, val_ask]
    have n : a ∉ c.2 ∩ J := fun m => ha m.2
    by_cases m : a ∈ c.2
    · rw [show c.2 ∩ insert a J = insert a (c.2 ∩ J) from Set.inter_insert_of_mem m]
      exact defer_step g base n c.1 _ _ ih t K L hK hL
    · rw [show c.2 ∩ insert a J = c.2 ∩ J from Set.inter_insert_of_notMem m]
      exact keep_step g base n c.1 _ _ ih t K L hK hL
theorem mark_all (B : Prog _ (Marked.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool) (fin : J.Finite) :
    worthM g base ∅ B Late.empty ≤ worthM g base J B Late.empty := by
  induction J, fin using Set.Finite.induction_on with
  | empty => exact le_rfl
  | @insert a J ha _ ih =>
    have := mark_one g base ha B Late.empty (fun _ => []) (fun _ => False) (fun _ _ e => e) fun _ e => e
    have e (o) : (Late.empty : Late H Sd D W Pd).back a o [] False = Late.empty := by simp [Late.back, Late.empty]
    simp only [e, mean_const] at this
    exact ih.trans this
theorem lateHost_eq (J : Set H) (c : Call H Sd D W Pd) (s : Late H Sd D W Pd) :
    lateHost J c s = lateOn (SmallRange.factored Prod.fst) J true c s := by
  rcases c with _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [lateHost, lateOn]; rcases s.made k with _ | ⟨x, d, body, p, f⟩ <;> rfl
theorem marked_eq (K : Set H) : marked Sd D W Pd K = Game.on Cell.law (pure ((), Late.empty))
    (fun (c : Marked H Sd D W Pd) s => lateOn (SmallRange.factored Prod.fst) (c.2 ∩ K) true c.1 s)
    fun b s => pure (Late.verdict b s) := by
  simp only [marked, Hop.box, lateHost_eq]
  congr 1
  funext b s; exact congrArg (fun d => pure (b && d)) (decide_eq_decide.2 Iff.rfl)
/-- **Deferring the handles that the calls pick.** -/
theorem marking [Fintype H] [Countable W] (B : Caller (Marked.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd))) :
    (marked Sd D W Pd (∅ : Set H)).chance B ≤ (marked Sd D W Pd Set.univ).chance B := by
  have : ∀ z, Countable (Cell Sd D Pd z) := fun z => by cases z <;> exact Finite.to_countable
  rw [marked_eq, marked_eq, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine le_trans (lazy_le _ _ (play (pure ((), Late.empty)) (fun (c : Marked H Sd D W Pd) s =>
    lateOn (SmallRange.factored Prod.fst) (c.2 ∩ Set.univ) true c.1 s)
    (fun b s => pure (Late.verdict b s)) B) (pure false) 1 0 fun g => ?_) (by simp [lazy_pure])
  rw [one_mul, add_zero]
  exact (fixed_run g _ (fun b s => pure (Late.verdict b s)) (B ()) _).trans_le ((mark_all g _ (B ()) (Set.toFinite _)).trans
    ((fixed_run g _ (fun b s => pure (Late.verdict b s)) (B ()) _).ge.trans le_self_add))
end ShortLived.Veiled
