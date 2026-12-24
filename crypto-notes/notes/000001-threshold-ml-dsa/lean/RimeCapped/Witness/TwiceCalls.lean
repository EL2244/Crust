import RimeCapped.Witness.ControlClaims
import RimeCapped.Witness.Steps
import Common.Tools.Calls
import Common.Tools.ChallengeLaw
/-! # Two sessions make few calls of H, so no two answers meet -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
open scoped ENNReal
set_option exponentiation.threshold 512
variable {Z α β : Type} {V : Z → Type} {o : Z → Bool} {a b n : ℕ}

/-! ## Calls of steps that may fail -/
theorem calls_obind {p : OptionT (Prog Z V) α} {f : α → OptionT (Prog Z V) β} (h : p.run.Calls o a) (h' : ∀ x, (f x).run.Calls o b) :
    (p >>= f).run.Calls o (a + b) := h.bind fun | none => trivial | some x => h' x
theorem calls_lift {p : Prog Z V α} (h : p.Calls o a) : (liftM p : OptionT (Prog Z V) α).run.Calls o a := h.bind (b := 0) fun _ => trivial
theorem calls_lbind {p : Prog Z V α} {f : α → OptionT (Prog Z V) β} (h : p.Calls o a) (h' : ∀ x, (f x).run.Calls o b) :
    (liftM p >>= f).run.Calls o (a + b) := calls_obind (calls_lift h) h'
theorem calls_ozero {p : OptionT (Prog Z V) α} {f : α → OptionT (Prog Z V) β} (h : p.run.Calls o 0) (h' : ∀ x, (f x).run.Calls o b) :
    (p >>= f).run.Calls o b := (calls_obind h h').mono (by omega)
theorem calls_lzero {p : Prog Z V α} {f : α → OptionT (Prog Z V) β} (h : p.Calls o 0) (h' : ∀ x, (f x).run.Calls o b) :
    (liftM p >>= f).run.Calls o b := calls_ozero (calls_lift h) h'
theorem calls_opure (x : α) : (pure x : OptionT (Prog Z V) α).run.Calls o a := trivial
theorem calls_discard {p : OptionT (Prog Z V) α} (h : p.run.Calls o a) : (discard p).run.Calls o a :=
  calls_obind (f := fun _ => pure ()) (b := 0) h fun _ => trivial
theorem calls_oeach {f : Fin n → OptionT (Prog Z V) α} (h : ∀ i, (f i).run.Calls o 0) : (each n f).run.Calls o 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact calls_ozero (p := f 0) (h 0) fun _ =>
      calls_ozero (p := each n fun i => f i.succ) (ih fun i => h i.succ) fun _ => trivial
theorem calls_each_zero {f : Fin n → Prog Z V α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := Prog.Calls.each h
theorem calls_need (x : Option α) : (need (M := Prog Z V) x).run.Calls o 0 := trivial

variable {ρ : Row} {D : Draws ρ} {i : Fin ρ.T}
/-! ## The party -/
abbrev isH : Bytes ⊕ Cell ρ ⊕ Dig → Bool := Sum.isLeft
theorem calls_ask (c) : (Code.ask D c).Calls isH 0 := .call_zero rfl 0
theorem calls_hash (y) : (Code.hash D y).Calls isH 1 := .call_one _
theorem calls_take {s : State ρ} {h} {step : Session ρ → Step D (β × State ρ)} (k : ∀ u, (step u).run.Calls isH a) :
    (s.take D h step).Calls isH a := (k _).map
def isHash : Move ρ → Bool | .hash _ => true | _ => false
def isLong : Move ρ → Bool | .reveal .. | .sign .. => true | _ => false
theorem calls_answer (hK : ρ.K ≤ 256) (a x m s) : (answer D i a x m s).Calls isH (1 * (isHash m).toNat + 512 * (isLong m).toNat) := by
  cases m <;> rw [answer]
  case hash => exact (calls_hash _).map
  case ask => exact (calls_ask _).map
  case deal => trivial
  case name => trivial
  case commit =>
    cases s.gid
    · trivial
    exact Prog.Calls.map (calls_lzero (.sample _ _) fun _ => calls_lzero (calls_ask _) fun _ =>
      calls_lzero (.call_zero rfl 0) fun _ => calls_lzero (calls_each_zero fun _ => (calls_ask _).map) fun _ =>
      calls_ozero (calls_need _) fun _ => calls_lzero (calls_ask _) fun _ => calls_lzero (calls_ask _) fun _ =>
      calls_lzero (calls_ask _) fun _ => calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ => trivial)
  case «open» =>
    refine calls_take fun u => ?_
    cases u <;> try trivial
    exact calls_ozero (calls_need _) fun _ => calls_obind (b := 0)
      (calls_ozero (calls_need _) fun _ => calls_lzero (calls_ask _) fun _ => trivial) fun _ => trivial
  case refine =>
    refine .mono (a := 0) (calls_take fun u => ?_) (Nat.zero_le _)
    cases u <;> try trivial
    refine calls_ozero (calls_need _) fun _ => calls_ozero ?_ fun _ => trivial
    refine calls_ozero (calls_oeach fun _ => calls_lzero (calls_ask _) fun _ => calls_ozero (calls_need _) fun _ => calls_need _) fun _ => ?_
    refine calls_lzero (calls_each_zero fun _ => ?_) fun _ => ?_
    · refine calls_ozero (calls_need _) fun e => calls_lzero (calls_ask _) fun v => ?_
      generalize places _ _ v e = z
      exact calls_ozero (calls_need _) fun _ => calls_lzero (calls_ask _) fun _ => calls_ozero (calls_need _) fun _ => trivial
    · exact calls_opure _
  case reveal =>
    refine calls_take fun u => ?_
    cases u <;> try trivial
    exact .mono (calls_ozero (calls_need _) fun _ => calls_obind (b := 0) (calls_ozero (calls_need _) fun _ =>
      calls_lbind (b := 0) (.digest calls_hash _ _) fun _ => trivial) fun _ => trivial) (by simp [isLong])
  case sign =>
    refine calls_take fun u => ?_
    cases u <;> try trivial
    refine .mono (calls_ozero (calls_need _) fun _ => calls_obind (b := 0) (calls_obind
      (calls_oeach fun _ => calls_lzero (calls_ask _) fun _ => calls_ozero (calls_need _) fun _ => calls_need _) fun _ =>
      calls_lift (.each fun _ => calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ =>
        calls_lbind (b := 0) (.challengeOf calls_hash _ _) fun _ => calls_lzero (calls_ask _) fun _ =>
          calls_ozero (calls_need _) fun _ => trivial)) fun _ => trivial) ?_
    simp only [isLong, isHash, Bool.toNat_true, Bool.toNat_false]; omega
  case respond =>
    refine calls_take fun u => ?_
    cases u <;> try trivial
    exact calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ => trivial
  case expire => exact Prog.Calls.map (calls_take fun _ => trivial)
theorem calls_rewire {r} {p : Code D α} (h : p.Calls isH a) : (rewire D r p).Calls isH a := by
  refine .mono (.via (k := 1) (fun z => ?_) h) (by omega)
  rcases z with y | c | l
  · exact .call _
  · cases c <;> first | exact .call _ | exact (calls_ask _).map | exact calls_ask _
  · exact .call _

/-! ## The caller -/
section
variable {o : Move ρ → Bool} {k k' : ℕ} (hh : ∀ y, (hash D y).Calls o k) (ha : ∀ m, ¬ isHash m → ¬ isLong m → o m = false)
  (hl : ∀ m, isLong m → (call m : Lead D _).Calls o k')
include hh ha hl
theorem calls_lone (r a t gid h msg e j) : (lone D i r a t gid h msg e j).run.Calls o ((ρ.K + 2) * k + 2 * k') := by
  have z (m : Move ρ) (h1 : ¬ isHash m) (h2 : ¬ isLong m) : (call m : Lead D _).Calls o 0 := .call_zero (ha m h1 h2) 0
  have q (c) : (ask D c).Calls o 0 := z _ nofun nofun
  have pl (A r j) : (placed D A r j).run.Calls o 0 := calls_ozero
    (calls_oeach fun _ => calls_lzero (q _) fun _ => calls_need _) fun _ =>
      calls_lzero (q _) fun _ => calls_lzero (q _) fun _ => trivial
  have am (A r j) : (aimed D A r j).run.Calls o 0 := calls_ozero (calls_need _) fun _ => calls_ozero (pl _ _ _) fun _ =>
    calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ =>
    calls_ozero (calls_oeach fun _ => calls_lzero (q _) fun _ => calls_need _) fun _ =>
    calls_ozero (calls_oeach fun _ => calls_lzero (q _) fun _ => calls_need _) fun _ => trivial
  have bg (S) : (begin D i gid h S).run.Calls o 0 := calls_ozero (z .commit nofun nofun) fun _ =>
    calls_lzero (calls_each_zero fun _ => (q _).bind (b := 0) fun _ => (q _).bind (b := 0) fun _ => trivial) fun _ =>
      calls_ozero (z (.open ..) nofun nofun) fun _ => trivial
  refine .mono (calls_obind (bg _) fun _ => calls_obind (z (.refine ..) nofun nofun) fun _ => calls_lbind (b := ρ.K * (0 + k) + (k' + (k' + 0))) (.digest hh _ _) fun _ =>
    calls_obind (calls_discard (calls_lift (.each fun _ => calls_obind (am _ _ _) fun _ => calls_discard (calls_lift (hh _))))) fun _ =>
    calls_obind (hl (.reveal ..) rfl) fun _ => calls_obind (hl (.sign ..) rfl) fun _ => z (.respond ..) nofun nofun) (le_of_eq (by ring))
theorem calls_sessions (r gid msg msg' e j inp) :
    (sessions D i r gid [msg, msg'] e j inp).Calls o (2 * ((ρ.K + 2) * k + 2 * k')) := by
  refine .bind_le (.call_zero (ha (.deal 0) nofun nofun) 0) (fun _ => .bind_le (.call_zero (ha (.name gid) nofun nofun) 0) (fun _ => ?_)
    (zero_add _).le) (zero_add _).le
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil]
  exact .bind_le (calls_lone hh ha hl ..) (fun _ => .bind (b := 0) (.bind (b := 0) (calls_lone hh ha hl ..) fun _ => trivial)
    fun _ => trivial) (by omega)
end
theorem calls_watch (hK : ρ.K ≤ 256) (gid msg msg' e j) (E : View ρ (List (Option (Vec 5 ℤ))) → Prop) :
    (onH (watch (without D i .fresh) (sessions D i .fresh gid [msg, msg'] e j) fun v => pure (E v))).Calls (fun _ => true) 4096 := by
  have w : (watch (without D i .fresh) (sessions D i .fresh gid [msg, msg'] e j) fun v => pure (E v)).Calls isH 4096 := by
    refine .sample_bind fun a => .sample_bind fun o => ?_
    rcases o with _ | ⟨x, l⟩
    · trivial
    refine Prog.Calls.bind_le (b := 0) (Prog.Calls.serve_sum (univ : Finset Bool) (fun b => if b then isHash else isLong)
      (fun b => if b then 1 else 512) (m := fun b => if b then 2 * ((ρ.K + 2) * 1 + 2 * 0) else 2 * ((ρ.K + 2) * 0 + 2 * 1)) (fun m u => ?_)
      (fun b _ => ?_) _) (fun _ => trivial) (by simp; omega)
    · refine Prog.Calls.map ?_
      rw [Fintype.sum_bool]
      exact calls_rewire (calls_answer hK ..)
    · cases b
      · exact calls_sessions (fun _ => .call_zero rfl 0) (fun _ _ h => by simpa using h) (fun _ _ => .call_one _) ..
      · exact calls_sessions (fun _ => .call_one _) (fun _ h _ => by simpa using h)
          (fun m h => .call_zero (by cases m <;> simp_all [isHash, isLong]) 0) ..
  have := Prog.Calls.serve (o' := fun _ => true) (k := 1) (h := keeps (V := fun _ => Out) (V' := Two (Cell.Ans D) fun _ => Dig)
    fun | .inl c => c.law D | .inr _ => unif Dig) (fun z T => ?_) w fun _ => none
  · exact this.map
  rcases z with y | z
  · exact (Prog.Calls.call_one _).map
  · simp only [keeps]; split
    · trivial
    · exact (Prog.Calls.sample _ _).map

/-! ## No two answers meet -/
/-- Two inputs in the table have answers with the same image under f. -/
def Meet {Y : Type} (f : Out → Y) (T : Bytes → Option Out) : Prop := ∃ z z' v v', z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ f v = f v'
theorem meet_le {Y : Type} (f : Out → Y) {γ : ℝ≥0∞} (hf : ∀ y, mean (unif Out) (fun v => ind (f v = y)) ≤ γ) {p : P α}
    (hp : p.Calls (fun _ => true) n) : mean (lawWith (ro fun _ => unif Out) p fun _ => none) (fun r => ind (Meet f r.2)) ≤ n * (n * γ) := by
  have := ro_birthday (fun _ => unif Out) (fun _ => f) (fun _ _ w _ => hf (f w)) p hp.law (fun _ => none) (s₀ := 0) (by simp [Tab.size, Tab.dom])
  simpa [Meet, ind] using this
theorem meet_small : ((4096 : ℕ) : ℝ≥0∞) * ((4096 : ℕ) * (1 / 2 ^ 384)) + (4096 : ℕ) * ((4096 : ℕ) * (1 / 2 ^ 225 + 1 / 2 ^ 400)) ≤ .ofReal (1 / 2 ^ 200) := by
  have e (n : ℕ) : (1 / 2 ^ n : ℝ≥0∞) = .ofReal (1 / 2 ^ n) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [e, e, e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- An event that holds on all answers with no two that meet fails with a chance of at most 2^-200. -/
theorem pr_near {p : Code D Prop} (hp : (onH p).Calls (fun _ => true) 4096) (h : ∀ O : Ora D, O.Fits →
    (∀ y ∈ O.dom, ∀ y' ∈ O.dom, y ≠ y' → take 48 (O.H y) ≠ take 48 (O.H y') ∧ sampleInBall (O.H y) ≠ sampleInBall (O.H y')) →
    ∀ b, Can O.rel p b → b) : 1 - 1 / 2 ^ 200 ≤ Pr (onH p) := by
  set μ := lawWith (ro fun _ => unif Out) (onH p) fun _ => none
  have h1 := meet_le (take 48) (γ := 1 / 2 ^ 384) (fun y => by simpa using mean_take_set 48 (by norm_num) {y} 1 (by simp)) hp
  have h2 := meet_le sampleInBall (fun c => (map_apply' sampleInBall _ c).symm.trans_le (ballLaw_le c)) hp
  have key : 1 ≤ law (onH p) (fun _ => none) True + (mean μ (fun r => ind (Meet (take 48) r.2)) + mean μ fun r => ind (Meet sampleInBall r.2)) := by
    rw [law_onH, ← mean_ind_eq, mean_map, ← mean_add, ← mean_add, ← mean_const μ 1]
    refine mean_mono _ fun r m => ?_
    by_cases c : Meet (take 48) r.2
    · rw [ind_pos c]; exact le_add_left le_self_add
    by_cases c' : Meet sampleInBall r.2
    · rw [ind_pos c']; exact le_add_left le_add_self
    obtain ⟨O, f, d, k⟩ := can_of_mem m
    rw [ind_pos (eq_true (h O f (fun y hy y' hy' ne => ⟨fun e => c ⟨y, y', _, _, ne, d y hy, d y' hy', e⟩,
      fun e => c' ⟨y, y', _, _, ne, d y hy, d y' hy', e⟩⟩) _ k))]
    exact le_self_add
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)
    (key.trans (add_le_add_right ((add_le_add h1 h2).trans meet_small) _))
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at this
  rw [Pr]; linarith
/-- An event that fails on all answers with no two that meet has a chance of at most 2^-200. -/
theorem pr_rare {p : Code D Prop} (hp : (onH p).Calls (fun _ => true) 4096) (h : ∀ O : Ora D, O.Fits →
    (∀ y ∈ O.dom, ∀ y' ∈ O.dom, y ≠ y' → take 48 (O.H y) ≠ take 48 (O.H y') ∧ sampleInBall (O.H y) ≠ sampleInBall (O.H y')) →
    ¬ Can O.rel p True) : Pr (onH p) ≤ 1 / 2 ^ 200 := by
  set μ := lawWith (ro fun _ => unif Out) (onH p) fun _ => none
  have h1 := meet_le (take 48) (γ := 1 / 2 ^ 384) (fun y => by simpa using mean_take_set 48 (by norm_num) {y} 1 (by simp)) hp
  have h2 := meet_le sampleInBall (fun c => (map_apply' sampleInBall _ c).symm.trans_le (ballLaw_le c)) hp
  have key : law (onH p) (fun _ => none) True ≤ mean μ (fun r => ind (Meet (take 48) r.2)) + mean μ fun r => ind (Meet sampleInBall r.2) := by
    rw [law_onH, ← mean_ind_eq, mean_map, ← mean_add]
    refine mean_mono _ fun r m => ?_
    by_cases c : Meet (take 48) r.2
    · rw [ind_pos c]; exact (ind_le_one _).trans le_self_add
    by_cases c' : Meet sampleInBall r.2
    · rw [ind_pos c']; exact (ind_le_one _).trans le_add_self
    obtain ⟨O, f, d, k⟩ := can_of_mem m
    rw [ind_neg fun e : r.1 = True => h O f (fun y hy y' hy' ne => ⟨fun e => c ⟨y, y', _, _, ne, d y hy, d y' hy', e⟩,
      fun e => c' ⟨y, y', _, _, ne, d y hy, d y' hy', e⟩⟩) (e ▸ k)]
    exact zero_le
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (key.trans ((add_le_add h1 h2).trans meet_small))
end RimeCapped.Wit
