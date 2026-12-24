import Ogive.Proof.Pairs.BaseVals
import Ogive.Proof.Pairs.BareBase
/-! # The code on names and the front at fixed cells: a logic for both runs -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Front (Shadow)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {α β α' β' : Type}
abbrev Cells (slots : Bool) (Γ : Setting) := (z : Cell slots Γ) → z.Ans
abbrev Written (slots : Bool) (Γ : Setting) := Tab (Ogive.Ora.Ans (f := .pairs slots) (Γ := Γ))
abbrev Shade (slots : Bool) (Γ : Setting) := Shadow (.pairs slots) Γ
instance (z : Cell slots Γ) : Countable z.Ans := by
  cases z with
  | own h => exact Terms.countable_V (𝒯 := terms slots Γ 0 0) h
  | _ => infer_instance
variable (A : Mat) (s : Pair) (c : Cells slots Γ)

/-! ## Values -/
def base : Table slots Γ := fun z => c (.base z)
/-- The public oracle, where T holds what was written. -/
def shown (T : Written slots Γ) : Table slots Γ := fun z => (T z).getD (c (.base z))
def late : Vals slots Γ := fun h => eval c (valueOf A s h)
def early : Vals slots Γ := Terms.val₀ (𝒯 := terms slots Γ A s) (base c)
/-- The values that the front holds: those of the base oracle, but for commitments and shifts. -/
def held : Vals slots Γ := fun h => if h.late then late A s c h else early A s c h
/-- The answers on a sound trace. -/
def said (T : Written slots Γ) : Answers slots Γ
  | .pub z => shown c T z | .get h | .once h => held A s c h | .look b => eval c (viewOf A s b) | .test t => decide (t.Holds (late A s c))
  | .make _ | .unlock _ | .note _ | .check _ | .mark _ => ()
theorem late_eq (h : Hd slots Γ) : late A s c h = ((mine A h).map (eval c)).getD (cast (h.same _) (base c (h.point (late A s c)))) :=
  Terms.solves_worth (𝒯 := terms slots Γ A s) c (pub := fun z => cell (.base z)) (mine := mine A) h
theorem early_eq (h : Hd slots Γ) : early A s c h = cast (h.same _) (base c (h.point (early A s c))) := Terms.val₀_eq (𝒯 := terms slots Γ A s) _ h
theorem mine_none {h : Hd slots Γ} (o : h.own = false) : mine A h = none := by
  cases h <;> first | exact Bool.noConfusion o | simp only [mine, o, Bool.false_eq_true, if_false]
theorem own_needs {h d : Hd slots Γ} (o : h.own = false) (m : d ∈ h.needs) : d.own = false := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _, _⟩ | _ | ⟨_, _, _, _ | _, _⟩ <;> (try cases o) <;>
    simp only [Hd.needs, Hd.keys, Hd.prior, Sum.elim_inl, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m <;>
    rcases m with rfl | rfl <;> rfl
theorem late_early {h : Hd slots Γ} (o : h.own = false) : late A s c h = early A s c h := by
  induction e : h.rank using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    rw [late_eq, mine_none A o, early_eq]
    exact Terms.cast_point (𝒯 := terms slots Γ A s) (base c) fun d m => ih _ (e ▸ (terms slots Γ A s).rank_lt h d m) (own_needs o m) rfl
theorem late_needs {h d : Hd slots Γ} (m : d ∈ h.needs) : ¬ d.late := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | ⟨_, _ | _, _⟩⟩ | ⟨_, _, _, _ | _, _⟩ | _ | ⟨_, _, _, _ | _, _⟩ <;>
    simp only [Hd.needs, Hd.pieces, Hd.starts, Hd.keys, Hd.prior, Sum.elim_inl, Sum.elim_inr, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false, if_true, Bool.false_eq_true, if_false] at m <;> rcases m with rfl | rfl | rfl | rfl <;> exact id
theorem held_early {h : Hd slots Γ} (n : ¬ h.late) : held A s c h = early A s c h := if_neg n
theorem held_late {h : Hd slots Γ} (n : h.late) : held A s c h = late A s c h := if_pos n
theorem late_held {h : Hd slots Γ} (o : h.own = false) : late A s c h = held A s c h := by
  by_cases n : h.late; exacts [(held_late A s c n).symm, (late_early A s c o).trans (held_early A s c n).symm]
theorem held_plain {h : Hd slots Γ} (p : h.plain) : late A s c h = held A s c h := by
  rcases h with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _, _⟩ <;>
    first | exact p.elim | exact late_held A s c rfl | exact (held_late A s c (by trivial)).symm
theorem held_point (h : Hd slots Γ) : h.point (held A s c) = h.point (early A s c) :=
  (terms slots Γ A s).point_local h _ _ fun _ m => held_early A s c (late_needs m)

/-! ## Both runs -/
def hostL (x : Op slots Γ) (σ : Trace slots Γ × Written slots Γ) : PMF (x.Reply × Trace slots Γ × Written slots Γ) :=
  fixed c ((fun r => (r.1, x :: σ.1, r.2)) <$> cellHost A s true x σ.2)
def hostR (x : Named.Low slots Γ) (κ : Named.Deep slots Γ) : PMF (x.Reply × Named.Deep slots Γ) := fixed c (Named.host A s x κ)
abbrev GainL (slots : Bool) (Γ : Setting) (α : Type) := α × Shade slots Γ → Trace slots Γ × Written slots Γ → ℝ≥0∞
/-- Each gain of the left run that is zero on unsound traces is at most a gain of the right run that is larger along P. -/
def Le (p : Below slots Γ α) (l : Trace slots Γ × Written slots Γ) (q : Named.Below slots Γ β) (κ : Named.Deep slots Γ)
    (P : α → Trace slots Γ × Written slots Γ → β → Named.Deep slots Γ → Prop) : Prop :=
  ∀ (F : α → Trace slots Γ × Written slots Γ → ℝ≥0∞) (F' : β → Named.Deep slots Γ → ℝ≥0∞), (∀ a l, ¬ Sound l.1 → F a l = 0) →
    (∀ a l b κ, Sound l.1 → P a l b κ → F a l ≤ F' b κ) → val (hostL A s c) F p l ≤ val (hostR A s c) F' q κ
theorem val_seq {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (F : β → σ → ℝ≥0∞) (s : σ) :
    val h F (p >>= f) s = val h (fun a s => val h F (f a) s) p s := by
  unfold val; rw [bind_eq, lawWith_bind, avg_bind]; rfl
theorem mem_hostL {x l r} (h : r ∈ (hostL A s c x l).support) : r.2.1 = x :: l.1 := by
  rw [hostL, fixed_map] at h
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
theorem val_zero {F : α → Trace slots Γ × Written slots Γ → ℝ≥0∞} (z : ∀ a l, ¬ Sound l.1 → F a l = 0) (p : Below slots Γ α) :
    ∀ l, ¬ Sound l.1 → val (hostL A s c) F p l = 0 := by
  induction p with
  | ret a => exact fun l h => (val_ret ..).trans (z a l h)
  | draw q k ih => exact fun l h => (val_draw ..).trans (le_antisymm ((avg_le_avg fun b _ => (ih b l h).le).trans (avg_const ..).le) zero_le)
  | ask x k ih =>
    refine fun l h => (val_ask ..).trans (le_antisymm ((avg_le_avg fun r hr => (ih _ _ fun n => ?_).le).trans (avg_const ..).le) zero_le)
    rw [mem_hostL A s c hr] at n; exact h n.2
/-- What an unlock writes. -/
def wrote (T : Written slots Γ) (l : List (Hd slots Γ)) : Written slots Γ := Terms.write (𝒯 := terms slots Γ A s) (late A s c) T l
/-- Calls that neither write nor draw. -/
def Soft : Op slots Γ → Prop | .unlock _ | .once _ => False | _ => True
theorem noDraw_cell (z : Cell slots Γ) : NoDraw (cell z) := noDraw_call _
theorem noDraw_nonceOf (pid : Hash) (S : Seats slots Γ) (j : ℕ) : NoDraw (nonceOf pid S j) :=
  noDraw_bind (noDraw_cell _) fun _ => noDraw_ite trivial (noDraw_map _ (noDraw_cell _))
theorem noDraw_valueOf (h : Hd slots Γ) : NoDraw (valueOf A s h) := by
  refine Terms.noDraw_worth (𝒯 := terms slots Γ A s) (pub := fun z => cell (.base z)) (mine := mine A) (fun _ => noDraw_cell _) (fun (h : Hd slots Γ) p m => ?_) _ _
  cases h with
  | com => cases m; exact noDraw_bind (noDraw_cell _) fun _ => noDraw_bind (noDraw_cell _) fun _ =>
      noDraw_bind (noDraw_each fun _ => noDraw_ite (noDraw_nonceOf _ _ _) trivial) fun _ => trivial
  | _ => simp only [mine] at m; split_ifs at m <;> cases m; exact noDraw_cell _
theorem noDraw_values (l : List (Hd slots Γ)) : NoDraw (Terms.values (𝒯 := terms slots Γ A s) (valueOf A s) l) :=
  Terms.noDraw_values (𝒯 := terms slots Γ A s) (r := valueOf A s) (noDraw_valueOf A s) l
theorem noDraw_viewOf (b : Look slots Γ) : NoDraw (viewOf A s b) := by
  cases b
  exacts [noDraw_map _ (noDraw_cell _), noDraw_cell _, noDraw_map _ (noDraw_nonceOf _ _ _),
    noDraw_bind (noDraw_nonceOf _ _ _) fun _ => noDraw_bind (noDraw_cell _) fun _ => trivial,
    noDraw_map _ (noDraw_nonceOf _ _ _), noDraw_map _ (noDraw_values A s _), noDraw_map _ (noDraw_values A s _)]
theorem fixed_two {γ δ : Type} {p : OnCells slots Γ α} (n : NoDraw p) (f : α → γ) (j : γ → δ) : fixed c (j <$> f <$> p) = .pure (j (f (eval c p))) :=
  (fixed_eval c (noDraw_map _ (noDraw_map _ n))).trans (by rw [eval_map, eval_map])
theorem hostL_soft {x : Op slots Γ} (m : Soft x) {ℓ T} (f : Fine ℓ x) : hostL A s c x (ℓ, T) = .pure (said A s c T x, x :: ℓ, T) := by
  cases x with
  | unlock => exact m.elim
  | once => exact m.elim
  | pub z => simp only [hostL, cellHost, said, shown]; cases T z <;> rfl
  | get h => exact (fixed_two c (noDraw_valueOf A s h) _ _).trans (congrArg (fun b => PMF.pure (b, _, T)) (held_plain A s c f))
  | look b => exact fixed_two c (noDraw_viewOf A s b) _ _
  | test t =>
    exact (fixed_two c (noDraw_values A s _) _ _).trans (congrArg (fun b => PMF.pure (b, _, T))
      (decide_eq_decide.2 (Terms.holds_iff (𝒯 := terms slots Γ A s) fun d m => Terms.eval_values c m)))
  | _ => rfl
theorem hostL_unlock (l) (ℓ T) : hostL A s c (.unlock l) (ℓ, T) = .pure ((), .unlock l :: ℓ, wrote A s c T l) := by
  refine (fixed_two c (noDraw_values A s _) _ _).trans (congrArg (fun T => PMF.pure ((), _, T))
    (Terms.write_congr (𝒯 := terms slots Γ A s) fun x m => ⟨Terms.eval_values c ?_, fun d n => Terms.eval_values c ?_⟩))
  exacts [List.mem_flatMap.2 ⟨x, m, List.mem_cons_self⟩, List.mem_flatMap.2 ⟨x, m, List.mem_cons_of_mem _ n⟩]
theorem hostL_once (h) (ℓ T) : hostL A s c (.once h) (ℓ, T) = h.law.map fun y => (y, .once h :: ℓ, T) := by
  simp only [hostL, cellHost, if_true, Functor.map_map, fixed_map]; congr 1; exact PMF.bind_pure _
/-- The right run of code with no draw. -/
def evR (q : Named.Below slots Γ β) (κ : Named.Deep slots Γ) : β × Named.Deep slots Γ := eval c (q.serve (Named.host A s) κ)
theorem noDraw_host (x : Named.Low slots Γ) (κ : Named.Deep slots Γ) : NoDraw (Named.host A s x κ) := by
  rcases κ with ⟨σ, l⟩
  cases x with
  | hash => exact noDraw_map _ (noDraw_call _)
  | cell => exact noDraw_map _ (noDraw_call _)
  | complete => simp only [Named.host]; split; exacts [noDraw_map _ (noDraw_call _), trivial]
  | place =>
    simp only [Named.host]; split
    · exact noDraw_ite (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_elim trivial fun _ => noDraw_steer (fun _ => noDraw_call _) ..) fun _ =>
        noDraw_bind (noDraw_elim trivial fun _ => noDraw_map _ (noDraw_call _)) fun _ => trivial) trivial
    · trivial
  | _ => trivial
theorem val_right {q : Named.Below slots Γ β} (n : NoDraw q) (F κ) : val (hostR A s c) F q κ = F (evR A s c q κ).1 (evR A s c q κ).2 := by
  induction q generalizing κ with
  | ret a => exact val_ret ..
  | draw => exact n.elim
  | ask x k ih =>
    rw [val_ask, hostR, fixed_eval c (noDraw_host A s x κ), avg_pure, ih _ (n _)]
    exact congrArg (fun r : β × _ => F r.1 r.2) (eval_bind c (Named.host A s x κ) fun r => (k r.1).serve (Named.host A s) r.2).symm
/-- Code with no draw and mild calls alone. -/
def Quiet : Below slots Γ α → Prop | .ret _ => True | .draw .. => False | .ask x k => Soft x ∧ ∀ r, Quiet (k r)
theorem val_left {p : Below slots Γ α} (n : Quiet p) {F : α → Trace slots Γ × Written slots Γ → ℝ≥0∞} (z : ∀ a l, ¬ Sound l.1 → F a l = 0) (ℓ T) :
    val (hostL A s c) F p (ℓ, T) ≤ F (eval (said A s c T) p) (asked (said A s c T) p ++ ℓ, T) := by
  induction p generalizing ℓ with
  | ret a => exact (val_ret ..).le
  | draw => exact n.elim
  | ask x k ih =>
    by_cases f : Fine ℓ x
    · rw [val_ask, hostL_soft A s c n.1 f, avg_pure]
      exact (ih _ (n.2 _) _).trans (le_of_eq (by simp [asked]))
    · rw [val_ask]
      exact ((avg_le_avg fun r hr => (val_zero A s c z _ _ fun e => f (by rw [mem_hostL A s c hr] at e; exact e.1)).le).trans (avg_const ..).le).trans zero_le

/-! ## Rules -/
namespace Le
variable {A s c} {p : Below slots Γ α} {q : Named.Below slots Γ β} {l κ ℓ T} {P P' : α → Trace slots Γ × Written slots Γ → β → Named.Deep slots Γ → Prop}
theorem mono (h : Le A s c p l q κ P) (i : ∀ a l b κ, Sound l.1 → P a l b κ → P' a l b κ) : Le A s c p l q κ P' :=
  fun F F' z e => h F F' z fun a l b κ n r => e a l b κ n (i a l b κ n r)
theorem of_sound (h : Sound l.1 → Le A s c p l q κ P) : Le A s c p l q κ P := fun F F' z e => by
  by_cases n : Sound l.1; exacts [h n F F' z e, (val_zero A s c z p l n).trans_le zero_le]
theorem pure {a : α} {b : β} (h : Sound l.1 → P a l b κ) : Le A s c (pure a) l (pure b) κ P := of_sound fun n _ _ _ e =>
  (val_ret ..).trans_le ((e _ _ _ _ n (h n)).trans (Eq.ge (val_ret ..)))
theorem bind {f : α → Below slots Γ α'} {j : β → Named.Below slots Γ β'} {R} (h : Le A s c p l q κ fun a l b κ => Le A s c (f a) l (j b) κ R) :
    Le A s c (p >>= f) l (q >>= j) κ R := fun F F' z e => by
  rw [val_seq, val_seq]; exact h _ _ (fun a => val_zero A s c z _) fun a l b κ _ r => r F F' z e
theorem map {f : α → α'} {j : β → β'} {R} (h : Le A s c p l q κ fun a l b κ => R (f a) l (j b) κ) : Le A s c (f <$> p) l (j <$> q) κ R :=
  bind (f := fun a => Pure.pure (f a)) (j := fun b => Pure.pure (j b)) (h.mono fun _ _ _ _ _ r => pure fun _ => r)
/-- A quiet part of the left run. -/
theorem left {p₁ : Below slots Γ α'} {f : α' → Below slots Γ α} (n : Quiet p₁) (h : Sound (asked (said A s c T) p₁ ++ ℓ) →
    Le A s c (f (eval (said A s c T) p₁)) (asked (said A s c T) p₁ ++ ℓ, T) q κ P) : Le A s c (p₁ >>= f) (ℓ, T) q κ P := fun F F' z e => by
  rw [val_seq]; exact (val_left A s c n (fun a => val_zero A s c z _) ℓ T).trans (of_sound h F F' z e)
theorem unlock {L} {f : Unit → Below slots Γ α} (h : Sound (.unlock L :: ℓ) → Le A s c (f ()) (.unlock L :: ℓ, wrote A s c T L) q κ P) :
    Le A s c (.ask (.unlock L) f) (ℓ, T) q κ P := fun F F' z e => by
  rw [val_ask, hostL_unlock, avg_pure]; exact of_sound h F F' z e
/-- A part of the right run with no draw. -/
theorem right {q₁ : Named.Below slots Γ β'} {j : β' → Named.Below slots Γ β} (n : NoDraw q₁)
    (h : Le A s c p l (j (evR A s c q₁ κ).1) (evR A s c q₁ κ).2 P) : Le A s c p l (q₁ >>= j) κ P := fun F F' z e => by
  rw [val_seq, val_right A s c n]; exact h F F' z e
theorem both (n : Quiet p) (n' : NoDraw q) (h : Sound (asked (said A s c T) p ++ ℓ) →
    P (eval (said A s c T) p) (asked (said A s c T) p ++ ℓ, T) (evR A s c q κ).1 (evR A s c q κ).2) : Le A s c p (ℓ, T) q κ P := by
  rw [← bind_pure p, ← bind_pure q]; exact left n fun _ => right n' (pure h)
theorem draw {γ : Type} (μ : PMF γ) {f : γ → Below slots Γ α} {j : γ → Named.Below slots Γ β} (h : ∀ y, Le A s c (f y) l (j y) κ P) :
    Le A s c (.draw μ f) l (.draw μ j) κ P := fun F F' z e => by
  rw [val_draw, val_draw]; exact avg_le_avg fun y _ => h y F F' z e
theorem once {x : Hd slots Γ} {f : x.V → Below slots Γ α} {j : x.V → Named.Below slots Γ β} (h : ∀ y, Le A s c (f y) (.once x :: ℓ, T) (j y) κ P) :
    Le A s c (.ask (.once x) f) (ℓ, T) (.draw x.law j) κ P := fun F F' z e => by
  rw [val_ask, val_draw, hostL_once, avg_map]; exact avg_le_avg fun y _ => h y F F' z e
end Le
end Ogive.Pairs.Sym.Fit
