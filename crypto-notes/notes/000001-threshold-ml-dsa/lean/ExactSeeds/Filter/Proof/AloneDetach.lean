import ExactSeeds.Filter.Proof.AloneStep
import ExactSeeds.Filter.Proof.Detach
/-! # Own nonces, fresh leaks after a lie, and a new draw at the message -/
noncomputable section
namespace ExactSeeds.Filter.Alone.Proof
open Classical Finset ExactSeeds.Proof
open Common hiding law
open Filter.Proof (Hand made lines made_short handUpTo carried)
open Online (Setting Log)
open ExactSeeds.Proof.Detach (val_ret val_draw val_ask val_le_one val_le_until Splits splits_run)
open scoped BigOperators ENNReal
variable {α : Type} (S : Setting) (ρ : Row)

def play (hs : ℕ → Hand) (ss : ℕ → See S) : (x : Empty ⊕ Ask S.f) → State → PMF (Answer S x × State)
  | .inl y => y.elim
  | .inr x => step S ρ (hs ((named x).getD 0)) (ss ((named x).getD 0)) (.inr x)
theorem play_const (hand : Hand) (see : See S) : play S ρ (fun _ => hand) (fun _ => see) = step S ρ hand see :=
  funext fun x => by rcases x with y | x; exacts [y.elim, rfl]
def score (f : α → Log → ℝ≥0∞) : α × State → ℝ≥0∞ := fun r => f r.1 r.2.log
variable {S ρ} {hs hs' : ℕ → Hand} {ss ss' : ℕ → See S} {k : ℕ} {f : α → Log → ℝ≥0∞}
theorem play_named {x : Ask S.f} (hx : named x = some k) : play S ρ hs ss (.inr x) = step S ρ (hs k) (ss k) (.inr x) := by
  simp only [play, hx, Option.getD_some]
theorem play_congr {x : Ask S.f} {st : State} (h : ∀ j, named x = some j → j < st.attempts.length → hs j = hs' j ∧ ss j = ss' j) :
    play S ρ hs ss (.inr x) st = play S ρ hs' ss' (.inr x) st := by
  rcases e : named x with _ | j
  · rcases x with (_ | a) | _ | _ | _ | _ | _ <;> cases e
    simp only [play, step_new]
  · rw [play_named e, play_named e]
    by_cases l : j < st.attempts.length
    · rw [(h j e l).1, (h j e l).2]
    · rw [step_absent S ρ _ _ e (List.getElem?_eq_none (not_lt.1 l)), step_absent S ρ _ _ e (List.getElem?_eq_none (not_lt.1 l))]
theorem act_congr (see see' : See S) (y y') (x : Ask S.f) {g : Stage} (h : g ≠ .ready) (h' : ∀ msg v, g = .topped msg v → see.fib y = see'.fib y') :
    act see y x g = act see' y' x g := by
  cases x <;> cases g <;> first | rfl | exact absurd rfl h | simp only [act, h' _ _ rfl]
/-- Past the marks or a lie. -/
def Late (g : Stage) : Prop := g ≠ .ready ∧ ∀ msg v, g ≠ .topped msg v
theorem late_closed : Late .closed := ⟨nofun, nofun⟩
theorem late_lied : Late .lied := ⟨nofun, nofun⟩
theorem late_shown {msg o n} : Late (.shown msg o n) := ⟨nofun, nofun⟩
theorem act_past (see : See S) (y) (x : Ask S.f) (g : Stage) (h : Late g) : ∀ o ∈ (act see y x g).support, Late o.2.1 := fun o ho =>
  ⟨(act_stage see y x g h.1 o ho).1, fun msg v c => h.2 msg v (((act_stage see y x g h.1 o ho).2 msg v c).symm.trans c)⟩
theorem val_past (φ : α × State → ℝ≥0∞) (h : ∀ j, j ≠ k → hs j = hs' j ∧ ss j = ss' j) {P : Stage → Prop} (hc : P .closed)
    (ha : ∀ y x g, P g → ∀ see : See S, ∀ o ∈ (act see y x g).support, P o.2.1)
    (hP : ∀ g, P g → g ≠ .ready ∧ (∀ msg v, g = .topped msg v → (ss k).fib = (ss' k).fib) ∧ (S.carry ∧ g.Free → hs k = hs' k))
    (p : Driver S α) {st : State} (hk : ∃ y g, st.attempts[k]? = some (y, g) ∧ P g) :
    Detach.val (play S ρ hs ss) φ p st ≤ Detach.val (play S ρ hs' ss') φ p st := by
  refine (val_le_until (Inv := fun st => ∃ y g, st.attempts[k]? = some (y, g) ∧ P g) (e := 0) (fun x st hst => .inl ?_) p hk).trans_eq (add_zero _)
  rcases x with y | x; · exact y.elim
  refine ⟨?_, step_keeps S ρ _ _ hc (fun y x g h => ha y x g h _) hst⟩
  by_cases hx : named x = some k
  · obtain ⟨y, g, h1, h2⟩ := hst
    rw [play_named hx, play_named hx]
    rcases ask_cases S x with rfl | ⟨a, rfl⟩ | ⟨e, -⟩
    · cases hx
    · cases hx
      by_cases c : S.carry ∧ g.Free
      · rw [step_carry S ρ _ _ h1 c, step_carry S ρ _ _ h1 c, (hP g h2).2.2 c]
      · rw [step_carry_none S ρ _ _ fun _ _ e => by cases h1.symm.trans e; exact c,
          step_carry_none S ρ _ _ fun _ _ e => by cases h1.symm.trans e; exact c]
    · rw [step_act S ρ _ _ e hx h1, step_act S ρ _ _ e hx h1, act_congr _ _ y y x (hP g h2).1 fun m v c => congrFun ((hP g h2).2.1 m v c) y]
  · exact play_congr fun j e _ => h j fun c => hx (c ▸ e)
theorem val_late (h : ∀ j, j ≠ k → ss j = ss' j) (p : Driver S α) {st : State} {y g} (e : st.attempts[k]? = some (y, g)) (hg : Late g) :
    Detach.val (play S ρ hs ss) (score f) p st ≤ Detach.val (play S ρ hs ss') (score f) p st :=
  val_past _ (fun j c => ⟨rfl, h j c⟩) (P := Late) ⟨nofun, nofun⟩ (fun y x g h see => act_past see y x g h)
    (fun _ h => ⟨h.1, fun m v c => absurd c (h.2 m v), fun _ => rfl⟩) p ⟨y, g, e, hg⟩
theorem val_blind (y y') (p : Driver S α) {st : State} (hk : k < st.attempts.length) {g : Stage} (hg : g ≠ .ready)
    (hh : g.Free → hs k y = hs k y') (hf : ∀ msg v, g = .topped msg v → (ss k).fib y = (ss k).fib y') :
    Detach.val (play S ρ hs ss) (score f) p (put st k (y, g)) = Detach.val (play S ρ hs ss) (score f) p (put st k (y', g)) := by
  induction p generalizing st g with
  | ret a => rw [val_ret, val_ret]; rfl
  | draw l n ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b hk hg hh hf)
  | ask x n ih =>
    rcases x with z | x; · exact z.elim
    rw [val_ask, val_ask]
    by_cases hx : named x = some k
    · rw [play_named hx]
      rcases ask_cases S x with rfl | ⟨a, rfl⟩ | ⟨e, -⟩
      · cases hx
      · cases hx
        by_cases c : S.carry ∧ g.Free
        · rw [step_carry S ρ _ _ (put_get _ _ hk _) c, step_carry S ρ _ _ (put_get _ _ hk _) c, hh c.2, mean_map, mean_map]
          simp only [put_put, List.nil_append, add_put _ _ _ hk]
          exact congrArg _ (funext fun z => ih _ (by simp; omega) nofun False.elim nofun)
        · rw [step_carry_none S ρ _ _ fun _ _ e => by cases (put_get _ _ hk _).symm.trans e; exact c,
            step_carry_none S ρ _ _ fun _ _ e => by cases (put_get _ _ hk _).symm.trans e; exact c, mean_pure, mean_pure]
          exact ih _ hk hg hh hf
      · rw [step_act S ρ _ _ e hx (put_get _ _ hk _), step_act S ρ _ _ e hx (put_get _ _ hk _), act_congr _ _ y y' x hg hf, mean_map, mean_map]
        simp only [put_put]
        exact mean_congr _ fun o ho => have := act_stage _ _ x g hg o ho; ih _ (st := ⟨st.attempts, o.2.2 ++ st.log⟩) hk this.1
          (fun c => hh (by_contra fun n => act_spent _ _ x g n o ho c)) fun m v c => hf m v ((this.2 m v c).symm.trans c)
    · simp only [play, step_frame S ρ _ _ hx hk, mean_map]
      exact mean_congr _ fun o ho => ih _ (hk.trans_le (step_length S ρ _ _ o ho).1) hg hh hf

/-- While an attempt is ready, two games that differ at it alone differ by what they give from its message on. -/
theorem val_ready (μ : PMF (Vec 5 ℤ)) (h : ∀ j, j ≠ k → ss j = ss' j) {e : ℝ≥0∞}
    (top : ∀ msg n (p : Option Tops → Driver S α) (st : State), k < st.attempts.length →
      mean μ (fun y => mean ((ss k).view y msg n) fun v => Detach.val (play S ρ hs ss) (score f) (p (some v.1.1)) (put st k (y, .topped msg v))) ≤
        mean μ (fun y => mean ((ss' k).view y msg n) fun v => Detach.val (play S ρ hs ss') (score f) (p (some v.1.1)) (put st k (y, .topped msg v))) + e)
    (p : Driver S α) {st : State} (hk : k < st.attempts.length) : mean μ (fun y => Detach.val (play S ρ hs ss) (score f) p (put st k (y, .ready))) ≤
      mean μ (fun y => Detach.val (play S ρ hs ss') (score f) p (put st k (y, .ready))) + e := by
  induction p generalizing st with
  | ret a => simp only [val_ret]; exact le_self_add
  | draw l n ih => simp only [val_draw]; rw [mean_comm, mean_comm μ, ← mean_add_const]; exact mean_mono _ fun b _ => ih b hk
  | ask x n ih =>
    rcases x with z | x; · exact z.elim
    simp only [val_ask]
    by_cases hx : named x = some k
    · simp only [play_named hx]
      rcases x with (_ | a) | a | ⟨a, msg, nm⟩ | a | ⟨a, c, d⟩ | a <;> cases hx
      · by_cases c : S.carry ∧ Stage.ready.Free
        · simp only [step_carry S ρ _ _ (put_get _ _ hk _) c, mean_map, put_put, List.nil_append, add_put _ _ _ hk]
          exact le_add_right (mean_mono _ fun y _ => mean_mono _ fun z _ => val_late h _ (put_get _ _ (by simp; omega) _) ⟨nofun, nofun⟩)
        · have e (see y) := step_carry_none S ρ (hs k) see (st := put st k (y, .ready)) (a := k) fun _ _ e => by
            cases (put_get _ _ hk _).symm.trans e; exact c
          simp only [e, mean_pure]
          exact ih _ hk
      · simp only [step_act S ρ _ _ (x := .spoil k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact le_add_right (mean_mono _ fun y _ => val_late h _ (put_get _ _ hk _) ⟨nofun, nofun⟩)
      · simp only [step_act S ρ _ _ (x := .top k msg nm) rfl rfl (put_get _ _ hk _), act, mean_map, put_put]
        exact top msg nm n ⟨st.attempts, [(msg, none)] ++ st.log⟩ hk
      · simp only [step_act S ρ _ _ (x := .low k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk
      · simp only [step_act S ρ _ _ (x := .lie k c d) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk
      · simp only [step_act S ρ _ _ (x := .next k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk
    · have e : ∀ st, play S ρ hs ss' (.inr x) st = play S ρ hs ss (.inr x) st := fun _ =>
        play_congr fun j e _ => ⟨rfl, (h j fun c => hx (c ▸ e)).symm⟩
      simp only [e]
      simp only [play, step_frame S ρ _ _ hx hk, mean_map]
      rw [mean_comm, mean_comm μ, ← mean_add_const]
      exact mean_mono _ fun o ho => ih _ (hk.trans_le (step_length S ρ _ _ o ho).1)

/-! ## A lie -/

theorem sum_iSup_le {β ι : Type} [Fintype β] [Nonempty ι] (F : β → ι → ℝ≥0∞) {c : ℝ≥0∞} (h : ∀ I : β → ι, ∑ b, F b (I b) ≤ c) : ∑ b, ⨆ i, F b i ≤ c := by
  refine le_trans (sum_le_sum fun b _ => iSup_le fun i => le_iSup (fun I : β → ι => F b (I b)) fun _ => i) ?_
  rw [ENNReal.finsetSum_iSup fun I J => ⟨fun b => if F b (I b) ≤ F b (J b) then J b else I b, fun b => by
    dsimp only; split_ifs with l
    exacts [⟨l, le_rfl⟩, ⟨le_rfl, (not_le.1 l).le⟩]⟩]
  exact iSup_le h
/-- A lie and a test on its answer. -/
abbrev Probe := Chal × Vec 6 ℤ × {C : Leak 6 → ℝ≥0∞ // ∀ l, C l ≤ 1}
instance : Nonempty Probe := ⟨(0, 0, ⟨0, fun _ => zero_le⟩)⟩
/-- After the message, over the draws `z` of one value of `w₁`, of mass `wt`: the games differ only at a lie. -/
theorem lie_mid {Z : Type} (ν : PMF Z) (wt : Z → ℝ≥0∞) (y : Z → Vec 5 ℤ) (v : Z → Sight) (a : Tops) (ha : ∀ z, wt z ≠ 0 → (v z).1.1 = a)
    (h : ∀ j, j ≠ k → ss j = ss' j) (hh : ∀ y y', hs k y = hs k y') (msg : Bytes) (p : Driver S α) (h1 : ∀ r, score f r ≤ 1) {st : State}
    (hk : k < st.attempts.length) : mean ν (fun z => wt z * Detach.val (play S ρ hs ss) (score f) p (put st k (y z, .topped msg (v z)))) ≤
      mean ν (fun z => wt z * Detach.val (play S ρ hs ss') (score f) p (put st k (y z, .topped msg (v z)))) + ⨆ i : Probe,
        (mean ν (fun z => wt z * mean ((ss k).fib (y z) a i.1 i.2.1) i.2.2.1) - mean ν fun z => wt z * mean ((ss' k).fib (y z) a i.1 i.2.1) i.2.2.1) := by
  have swap {β : Type} (l : PMF β) (F : Z → β → ℝ≥0∞) : mean ν (fun z => wt z * mean l (F z)) = mean l fun b => mean ν fun z => wt z * F z b := by
    simp only [← mean_mul]; exact mean_comm _ _ _
  induction p generalizing st with
  | ret a => simp only [val_ret]; exact le_self_add
  | draw l n ih => simp only [val_draw]; rw [swap, swap, ← mean_add_const]; exact mean_mono _ fun b _ => ih b hk
  | ask x n ih =>
    rcases x with z | x; · exact z.elim
    simp only [val_ask]
    by_cases hx : named x = some k
    · simp only [play_named hx]
      rcases x with (_ | b) | b | ⟨b, m, nm⟩ | b | ⟨b, c, d⟩ | b <;> cases hx
      · by_cases c : S.carry
        · have e (see z) := step_carry S ρ (hs k) see (put_get st (y z, .topped msg (v z)) hk []) ⟨c, trivial⟩
          simp only [e, mean_map, put_put, List.nil_append, add_put _ _ _ hk]
          exact le_add_right (mean_mono _ fun z _ => mul_le_mul_right (mean_mono _ fun u _ =>
            val_late h _ (put_get _ _ (by simp; omega) _) late_closed) _)
        · have e (see st) := step_carry_none S ρ (hs k) see (st := st) (a := k) fun _ _ _ e => c e.1
          simp only [e, mean_pure]
          exact ih _ hk
      · simp only [step_act S ρ _ _ (x := .spoil k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk
      · simp only [step_act S ρ _ _ (x := .top k m nm) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk
      · simp only [step_act S ρ _ _ (x := .low k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact le_add_right (mean_mono _ fun z _ => mul_le_mul_right (val_late h _ (put_get _ _ hk _) late_shown) _)
      · simp only [step_act S ρ _ _ (x := .lie k c d) rfl rfl (put_get _ _ hk _), act, mean_map, put_put, List.nil_append]
        let C (l : Leak 6) := Detach.val (play S ρ hs ss') (score f) (n (some l)) (put st k (0, .lied))
        have e (see : See S) : (fun z => wt z * mean (see.fib (y z) (v z).1.1 c d) fun l => Detach.val (play S ρ hs ss') (score f) (n (some l))
            (put st k (y z, .lied))) = fun z => wt z * mean (see.fib (y z) a c d) C := funext fun z => by
          by_cases w : wt z = 0
          · rw [w, zero_mul, zero_mul]
          · rw [ha z w]; exact congrArg _ (congrArg _ (funext fun l => val_blind _ _ _ hk nofun (fun _ => hh _ _) nofun))
        refine (mean_mono _ fun z _ => mul_le_mul_right (mean_mono _ fun l _ => val_late h _ (put_get st _ hk _) late_lied) _).trans ?_
        rw [e, e]
        exact le_add_tsub.trans (add_le_add_right (le_iSup (fun i : Probe => mean ν (fun z => wt z * mean ((ss k).fib (y z) a i.1 i.2.1) i.2.2.1) -
          mean ν fun z => wt z * mean ((ss' k).fib (y z) a i.1 i.2.1) i.2.2.1) (c, d, ⟨C, fun _ => val_le_one _ _ h1 _ _⟩)) _)
      · simp only [step_act S ρ _ _ (x := .next k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk
    · have e : ∀ st, play S ρ hs ss' (.inr x) st = play S ρ hs ss (.inr x) st := fun _ =>
        play_congr fun j e _ => ⟨rfl, (h j fun c => hx (c ▸ e)).symm⟩
      simp only [e]
      simp only [play, step_frame S ρ _ _ hx hk, mean_map]
      rw [swap, swap, ← mean_add_const]
      exact mean_mono _ fun o ho => ih _ (hk.trans_le (step_length S ρ _ _ o ho).1)

/-! ## The kept part -/

inductive Mould (f : ℕ) | still (g : Stage) | seen (msg : Bytes) (n : Named f) (m : Gate) | passed (msg : Bytes) (n : Named f) (m : Gate)
variable (view : Vec 5 ℤ → Bytes → Named S.f → Gate → Sight)
def Mould.fill (y : Vec 5 ℤ) : Mould S.f → Stage
  | .still g => g
  | .seen msg n m => .topped msg (view y msg n m)
  | .passed msg n m => .shown msg (if (view y msg n m).1.2 = .refusedW then .refusedY else (view y msg n m).1.2) 1
def Mould.Free : Mould S.f → Prop | .still g => g.Free | _ => True
theorem Mould.free {t : Mould S.f} (h : t.Free) (y) : (t.fill view y).Free := by
  cases t
  exacts [h, trivial, le_rfl]
def plug (k : ℕ) (y : Vec 5 ℤ) (t : State × Mould S.f) : State := put t.1 k (y, t.2.fill view y)
variable {view} {V : Type} {vw : Vec 5 ℤ → V} {top : V → Tops} {mark : V → Bytes → Option (Leak 6)} {lk : V → Tops → Chal → Vec 6 ℤ → PMF (Leak 6)}
theorem splits_open (h1 : ∀ r, score f r ≤ 1) (hsee : ∀ y msg n, (ss k).view y msg n = (unif Gate).map (view y msg n)) (hfib : ∀ y, (ss k).fib y = lk (vw y))
    (htop : ∀ y msg n m, (view y msg n m).1.1 = top (vw y))
    (hmark : ∀ y msg n m, (view y msg n m).2 = mark (vw y) msg ∧ ((view y msg n m).1.2 = .refusedW ↔ mark (vw y) msg ≠ none))
    (p : Driver S α) {t : State × Mould S.f} (ht : k < t.1.attempts.length ∧ t.2.Free) :
    Splits vw fun τ y => Detach.val (play S ρ (Function.update hs k τ) ss) (score f) p (plug view k y t) := by
  refine splits_run (h := fun τ => play S ρ (Function.update hs k τ) ss) (Open := fun t => k < t.1.attempts.length ∧ t.2.Free)
    (fun x ⟨st, t⟩ ⟨hk, ht⟩ => ?_) p ht
  rcases x with z | x; · exact z.elim
  replace hk : k < st.attempts.length := hk
  have spent (p : Driver S α) (τ) {st : State} {y g} (e : st.attempts[k]? = some (y, g)) (hg : ¬ g.Free) :
      Detach.val (play S ρ (Function.update hs k τ) ss) (score f) p st = Detach.val (play S ρ hs ss) (score f) p st := by
    have one (hs hs' : ℕ → Hand) (h : ∀ j, j ≠ k → hs j = hs' j) := val_past (ρ := ρ) (ss := ss) (score f) (fun j c => ⟨h j c, rfl⟩) (P := (¬ ·.Free))
      id (fun y x g h see => act_spent see y x g h) (fun g h => ⟨fun c => h (c ▸ trivial), fun _ _ _ => rfl, fun c => absurd c.2 h⟩) p ⟨y, g, e, hg⟩
    exact (one _ _ fun j c => Function.update_of_ne c ..).antisymm (one _ _ fun j c => (Function.update_of_ne c ..).symm)
  by_cases hx : named x = some k
  swap
  · refine .inl ⟨fun _ => (play S ρ hs ss (.inr x) st).map fun o => (o.1, o.2, t), fun _ r hr => ?_, fun τ y => ?_⟩
    · obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨hk.trans_le (step_length S ρ _ _ o ho).1, ht⟩
    · rw [play_congr (hs' := hs) (ss' := ss) fun j e _ => ⟨Function.update_of_ne (fun c : j = k => hx (c ▸ e)) .., rfl⟩, PMF.map_comp]
      exact step_frame S ρ _ _ hx hk _
  have get (y) : (plug view k y (st, t)).attempts[k]? = some (y, t.fill view y) := put_get _ _ hk _
  have same (u : V → PMF (x.Reply × Mould S.f × Log)) (h' : ∀ v, ∀ o ∈ (u v).support, o.2.1.Free) (e : isAttempt (.inr x) = false)
      (h : ∀ y, act (ss k) y x (t.fill view y) = (u (vw y)).map fun o => (o.1, o.2.1.fill view y, o.2.2)) :
      ∃ u : V → PMF (Answer S (.inr x) × State × Mould S.f), (∀ v, ∀ r ∈ (u v).support, k < r.2.1.attempts.length ∧ r.2.2.Free) ∧
        ∀ τ y, play S ρ (Function.update hs k τ) ss (.inr x) (plug view k y (st, t)) = (u (vw y)).map fun r => (r.1, plug view k y r.2) :=
    ⟨fun v => (u v).map fun o => (o.1, ⟨st.attempts, o.2.2 ++ st.log⟩, o.2.1), fun v r hr => by
      obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨hk, h' v o ho⟩, fun τ y => by
      rw [play_named hx, step_act S ρ _ _ e hx (get y), h, PMF.map_comp, PMF.map_comp]
      simp only [plug, put_put, Function.comp_def]⟩
  have one (c : x.Reply) (t' : Mould S.f) (h' : t'.Free) (l : Log) (e : isAttempt (.inr x) = false)
      (h : ∀ y, act (ss k) y x (t.fill view y) = .pure (c, t'.fill view y, l)) := same (fun _ => .pure (c, t', l))
    (fun _ o ho => by rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact h') e fun y => by rw [h, PMF.pure_map]
  have gone (e : isAttempt (.inr x) = false) (h : ∀ y, ∀ o ∈ (act (ss k) y x (t.fill view y)).support, ¬ o.2.1.Free) (n) :
      Splits vw fun τ y => Detach.val (play S ρ (Function.update hs k τ) ss) (score f) (.ask (.inr x) n) (plug view k y (st, t)) :=
    .left (fun y => Detach.val (play S ρ hs ss) (score f) (.ask (.inr x) n) (plug view k y (st, t))) fun τ y => by
      rw [val_ask, val_ask, play_named hx, play_named hx, step_act S ρ _ _ e hx (get y), step_act S ρ _ _ e hx (get y), mean_map, mean_map]
      exact mean_congr _ fun o ho => spent _ τ (put_get _ _ (by simpa [plug] using hk) _) (h y o ho)
  have free {β : Type} (q : V → PMF β) (g : V → β → x.Reply × Mould S.f × Log) (hg : ∀ v b, (g v b).2.1.Free) (v) :
      ∀ o ∈ ((q v).map (g v)).support, o.2.1.Free := fun o ho => by
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact hg v b
  rcases x with (_ | a) | a | ⟨a, msg, nm⟩ | a | ⟨a, c, d⟩ | a <;> cases hx
  · by_cases c : S.carry
    · refine .inr fun n => .right (fun κ => mean ((short ρ.r 2).map (join κ)) fun z =>
        Detach.val (play S ρ hs ss) (score f) (n (some ())) (put (add st (z, .ready)) k (0, .closed)))
        (fun κ => mean_le_one _ fun _ => val_le_one _ _ h1 _ _) fun τ y => ?_
      rw [val_ask, play_named rfl, step_carry S ρ _ _ (get y) ⟨c, Mould.free view ht y⟩, Function.update_self, mean_map, made, mean_bind]
      refine congrArg _ (funext fun κ => congrArg _ (funext fun z => ?_))
      have hk' : k < (add st (z, .ready)).attempts.length := by simp; omega
      simp only [plug, put_put, List.nil_append, add_put _ _ _ hk]
      exact (spent _ τ (put_get _ _ hk' _) id).trans (val_blind y 0 _ hk' nofun False.elim nofun)
    · exact .inl ⟨fun _ => .pure (none, st, t), fun _ r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨hk, ht⟩, fun τ y => by
        rw [play_named rfl, step_carry_none S ρ _ _ fun _ _ _ h => c h.1, PMF.pure_map]⟩
  · rcases t with (_ | _ | _ | _ | _) | _ | _
    · exact .inr (gone rfl fun y o ho => by rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact id)
    all_goals exact .inl (one none _ ht [] rfl fun _ => rfl)
  · rcases t with (_ | _ | _ | _ | _) | _ | _
    · exact .inl (same _ (free (fun _ => unif Gate) (fun v m => (some (top v), .seen msg nm m, [(msg, none)])) fun _ _ => trivial) rfl fun y => by
        simp only [Mould.fill, act, hsee, PMF.map_comp, Function.comp_def, htop])
    all_goals exact .inl (one none _ ht [] rfl fun _ => rfl)
  · rcases t with (_ | ⟨msg, v⟩ | _ | _ | _) | ⟨msg, nm, m⟩ | _
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
    · exact .inl (one (some v.2) (.still (.shown msg v.1.2 1)) le_rfl [] rfl fun _ => rfl)
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
    · exact ht.elim
    · refine .inl (same _ (free (fun _ => .pure ()) (fun v _ => (some (mark v msg), if mark v msg ≠ none then .still (.shown msg .refusedW 1) else .passed msg nm m, []))
        fun _ _ => by dsimp only; split_ifs; exacts [le_rfl, trivial]) rfl fun y => ?_)
      simp only [Mould.fill, act, PMF.pure_map, (hmark y msg nm m).1, ← (hmark y msg nm m).2]
      split_ifs with e <;> simp only [Mould.fill, e, if_false]
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
  · rcases t with (_ | ⟨msg, v⟩ | _ | _ | _) | ⟨msg, nm, m⟩ | _
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
    · exact .inl (same _ (free (fun u => lk u v.1.1 c d) (fun _ l => (some l, .still .lied, [])) fun _ _ => trivial) rfl fun y => by
        simp only [Mould.fill, act, hfib, PMF.map_comp, Function.comp_def])
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
    · exact ht.elim
    · exact .inl (same _ (free (fun u => lk u (top u) c d) (fun _ l => (some l, .still .lied, [])) fun _ _ => trivial) rfl fun y => by
        simp only [Mould.fill, act, hfib, htop, PMF.map_comp, Function.comp_def])
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
  · rcases t with (_ | _ | ⟨msg, o, n⟩ | _ | _) | _ | ⟨msg, nm, m⟩
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
    · rcases e : o.piece n with _ | c
      · exact .inl (one none _ ht [] rfl fun _ => by simp only [Mould.fill, act, e, Option.elim])
      · by_cases l : n + 1 ≤ 1
        · exact .inl (one (some c) (.still (.shown msg o (n + 1))) l (lines msg c) rfl fun _ => by simp only [Mould.fill, act, e, Option.elim])
        · exact .inr (gone rfl fun y o' ho => by
            simp only [Mould.fill, act, e, Option.elim, PMF.mem_support_pure_iff] at ho
            rw [ho]; exact l)
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
    · exact ht.elim
    · exact .inl (one none _ ht [] rfl fun _ => rfl)
    · refine .inr (gone rfl fun y o ho => ?_)
      simp only [Mould.fill, act, PMF.mem_support_pure_iff] at ho
      rw [ho]
      rcases (view y msg nm m).1.2 with _ | _ | _ <;> simp [Outcome.piece, Stage.Free]

/-! ## The hops -/

theorem play_flat (h : ¬ S.carry) : play S ρ hs ss = play S ρ hs' ss := by
  funext x st
  rcases x with y | x; · exact y.elim
  rcases ask_cases S x with rfl | ⟨a, rfl⟩ | ⟨h1, a, h2⟩
  · simp only [play, step_new]
  · simp only [play]
    rw [step_carry_none S ρ _ _ fun _ _ _ c => h c.1, step_carry_none S ρ _ _ fun _ _ _ c => h c.1]
  · rw [play_named h2, play_named h2]
    rcases e : st.attempts[a]? with _ | ⟨y, g⟩
    · rw [step_absent S ρ _ _ h2 e, step_absent S ρ _ _ h2 e]
    · rw [step_act S ρ _ _ h1 h2 e, step_act S ρ _ _ h1 h2 e]
variable (S ρ view) (A : Mat) (fib : Vec 5 ℤ → Tops → Chal → Vec 6 ℤ → PMF (Leak 6))
def seeTrue : See S := ⟨fun y msg n => (unif Gate).map (view y msg n), fib⟩
def seeAgain : See S := ⟨fun _ msg n => (short ρ.r 5).bind fun y => (unif Gate).map (view y msg n), fun _ a _ _ => afresh a⟩
def seeUpTo (m j : ℕ) : See S := if j < m then seeAgain S ρ view else seeTrue S view fib
variable {S ρ view A fib} {top : Vec 6 (ZMod 16 × Option Fq) → Tops} {mark : Vec 6 (ZMod 16 × Option Fq) → Bytes → Option (Leak 6)}
  {lk : Vec 6 (ZMod 16 × Option Fq) → Tops → Chal → Vec 6 ℤ → PMF (Leak 6)} {e : ℝ≥0∞}
  (h1 : ∀ r, score f r ≤ 1) (hfib : ∀ y, fib y = lk (lowView (A.app (modq y)))) (htop : ∀ y msg n m, (view y msg n m).1.1 = top (lowView (A.app (modq y))))
  (hmark : ∀ y msg n m, (view y msg n m).2 = mark (lowView (A.app (modq y))) msg ∧
    ((view y msg n m).1.2 = .refusedW ↔ mark (lowView (A.app (modq y))) msg ≠ none))
  (hlie : ∀ I : Tops → Probe, ∑ a, (mean (short ρ.r 5) (fun y => ind (top (lowView (A.app (modq y))) = a) * mean (fib y a (I a).1 (I a).2.1) (I a).2.2.1) -
    mean (short ρ.r 5) fun y => ind (top (lowView (A.app (modq y))) = a) * mean (afresh a) (I a).2.2.1) ≤ e)
include h1 hfib htop hmark hlie
theorem hop_new (st : State) (p : Driver S α) :
    mean (short ρ.r 5) (fun y => Detach.val (play S ρ (handUpTo ρ st.attempts.length) (seeUpTo S ρ view fib st.attempts.length)) (score f) p
      (add st (y, .ready))) ≤ mean (short ρ.r 5) (fun y => Detach.val (play S ρ (handUpTo ρ (st.attempts.length + 1))
        (seeUpTo S ρ view fib (st.attempts.length + 1))) (score f) p (add st (y, .ready))) + (e + carried S ρ A) := by
  generalize hk : st.attempts.length = k
  have lt : k < (add st (0, .closed)).attempts.length := by simp; omega
  have ad (y) : add st (y, .ready) = put (add st (0, .closed)) k (y, .ready) := hk ▸ add_eq_put st _ _
  have u1 : Function.update (handUpTo ρ k) k (fun y => .pure (keptOf y)) = handUpTo ρ k := by
    rw [Function.update_eq_self_iff, handUpTo, if_neg (lt_irrefl k)]; rfl
  have u2 : Function.update (handUpTo ρ k) k (fun _ => short ρ.r 3) = handUpTo ρ (k + 1) := funext fun j => by
    by_cases h : j = k
    · rw [h, Function.update_self, handUpTo, if_pos (Nat.lt_succ_self k)]
    · rw [Function.update_of_ne h, handUpTo, handUpTo]; exact if_congr (by omega) rfl rfl
  have at0 : seeUpTo S ρ view fib k k = seeTrue S view fib := if_neg (lt_irrefl k)
  have at1 : seeUpTo S ρ view fib (k + 1) k = seeAgain S ρ view := if_pos (Nat.lt_succ_self k)
  have hh (y y') : handUpTo ρ (k + 1) k y = handUpTo ρ (k + 1) k y' := by rw [handUpTo, if_pos (Nat.lt_succ_self k)]
  let mid := Function.update (seeUpTo S ρ view fib k) k (seeTrue S view fun _ a _ _ => afresh a)
  have atm : mid k = seeTrue S view fun _ a _ _ => afresh a := Function.update_self ..
  have off (j) (h : j ≠ k) : seeUpTo S ρ view fib k j = mid j := (Function.update_of_ne h ..).symm
  have off' (j) (h : j ≠ k) : mid j = seeUpTo S ρ view fib (k + 1) j := (off j h).symm.trans (if_congr (by omega) rfl rfl)
  simp only [ad]
  rw [← add_assoc]
  refine le_trans (b := mean (short ρ.r 5) (fun y => Detach.val (play S ρ (handUpTo ρ (k + 1)) (seeUpTo S ρ view fib k)) (score f) p
    (put (add st (0, .closed)) k (y, .ready))) + carried S ρ A) ?_ (add_le_add_left ((val_ready _ off (fun msg n p st hk => ?_) p lt).trans
      (add_le_add_left ((val_ready _ off' (e := 0) (fun msg n p st hk => ?_) p lt).trans_eq (add_zero _)) _)) _)
  · by_cases c : S.carry
    · have := (splits_open (ρ := ρ) (hs := handUpTo ρ k) (ss := seeUpTo S ρ view fib k) (k := k) h1 (fun y msg n => by rw [at0]; rfl)
        (fun y => by rw [at0]; exact hfib y) htop hmark p (t := (add st (0, .closed), .still .ready)) ⟨lt, trivial⟩).le
          (short ρ.r 5) keptOf (short ρ.r 3) ((unif (Vec 6 Fq)).map lowView)
      rw [u1, u2] at this
      refine this.trans (add_le_add_right (le_of_eq ?_) _)
      rw [carried, if_pos c, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, keptShort, ofReal_statDist]
      refine congrArg (2 * excess _ ·) (ext_mean fun g => ?_)
      simp only [mean_bind, mean_map, mean_bind', mean_pure']
    · rw [play_flat c]; exact le_self_add
  · have cells (ss : ℕ → See S) : (mean (short ρ.r 5) fun y => mean ((unif Gate).map (view y msg n)) fun v =>
        Detach.val (play S ρ (handUpTo ρ (k + 1)) ss) (score f) (p (some v.1.1)) (put st k (y, .topped msg v))) =
        ∑ a, mean ((short ρ.r 5).bind fun y => (unif Gate).map (y, ·)) fun z => ind (top (lowView (A.app (modq z.1))) = a) *
          Detach.val (play S ρ (handUpTo ρ (k + 1)) ss) (score f) (p (some a)) (put st k (z.1, .topped msg (view z.1 msg n z.2))) := by
      rw [← mean_sum, mean_bind]
      simp only [mean_map, htop]
      refine congrArg _ (funext fun y => congrArg _ (funext fun m => ?_))
      rw [sum_eq_single _ (fun a _ c => by rw [ind_neg (Ne.symm c), zero_mul]) (fun c => absurd (mem_univ _) c), ind_pos rfl, one_mul]
    rw [at0, atm]
    simp only [seeTrue]
    rw [cells, cells]
    refine (sum_le_sum fun a _ => lie_mid _ _ Prod.fst (fun z => view z.1 msg n z.2) a (fun z c => (htop ..).trans (by_contra fun n => c (ind_neg n)))
      off hh msg _ h1 hk).trans (sum_add_distrib.trans_le (add_le_add_right (sum_iSup_le _ fun I => ?_) _))
    simpa only [at0, atm, seeTrue, mean_bind, mean_map, mean_const] using hlie I
  · rw [add_zero, atm, at1]
    simp only [seeTrue, seeAgain, mean_bind]
    refine le_mean _ fun y' _ => mean_mono _ fun y _ => mean_mono _ fun v _ => ?_
    exact (val_past _ (fun j c => ⟨rfl, off' j c⟩) (P := (· ≠ .ready)) nofun (fun y x g h see o ho => (act_stage see y x g h o ho).1)
      (fun _ h => ⟨h, fun _ _ _ => by rw [atm, at1]; rfl, fun _ => rfl⟩) _ ⟨y, .topped msg v, put_get _ _ hk _, nofun⟩).trans_eq
        (val_blind y y' _ hk (g := .topped msg v) nofun (fun _ => hh _ _) fun _ _ _ => by rw [at1]; rfl)
theorem hop (p : Driver S α) : Detach.val (play S ρ (handUpTo ρ k) (seeUpTo S ρ view fib k)) (score f) p ⟨[], []⟩ ≤
    Detach.val (play S ρ (handUpTo ρ (k + 1)) (seeUpTo S ρ view fib (k + 1))) (score f) p ⟨[], []⟩ + (e + carried S ρ A) := by
  refine val_le_until (Inv := fun st => st.attempts.length ≤ k) (fun x st hst => ?_) p (Nat.zero_le _)
  rcases x with y | x; · exact y.elim
  have same : play S ρ (handUpTo ρ k) (seeUpTo S ρ view fib k) (.inr x) st = play S ρ (handUpTo ρ (k + 1)) (seeUpTo S ρ view fib (k + 1)) (.inr x) st :=
    play_congr fun j _ l => ⟨if_congr (by omega) rfl rfl, if_congr (by omega) rfl rfl⟩
  by_cases c : st.attempts.length = k ∧ isAttempt (.inr x) = true
  swap
  · refine .inl ⟨same, fun o ho => (step_length S ρ _ _ o ho).2.1.trans ?_⟩
    rcases e : isAttempt (.inr x) with _ | _
    · simpa using hst
    · exact Nat.succ_le_of_lt (lt_of_le_of_ne hst fun l => c ⟨l, e⟩)
  obtain ⟨rfl, c⟩ := c
  rcases x with (_ | a) | _ | _ | _ | _ | _ <;> cases c
  · refine .inr fun n => ?_
    simp only [val_ask, play, step_new, made_short, mean_map]
    exact hop_new h1 hfib htop hmark hlie st _
  · by_cases hf : ∃ y g, st.attempts[a]? = some (y, g) ∧ S.carry ∧ g.Free
    · obtain ⟨y, g, e1, e2⟩ := hf
      have l := lt_of_get _ _ e1
      refine .inr fun n => ?_
      rw [val_ask, val_ask, ← same, play_named rfl, step_carry S ρ _ _ e1 e2, handUpTo, if_pos l, made_short, mean_map, mean_map]
      simpa only [put_length] using hop_new h1 hfib htop hmark hlie (put st a (y, .closed)) _
    · refine .inl ⟨same, fun o ho => ?_⟩
      rw [play_named rfl, step_carry_none S ρ _ _ fun y g h1 h2 => hf ⟨y, g, h1, h2⟩, PMF.mem_support_pure_iff] at ho
      exact ho ▸ hst
theorem detach {N : ℕ} (p : Driver S α) (hp : p.Calls isAttempt N) : Detach.val (step S ρ (fun y => pure (keptOf y)) (seeTrue S view fib)) (score f) p ⟨[], []⟩ ≤
    Detach.val (step S ρ (fun _ => short ρ.r 3) (seeAgain S ρ view)) (score f) p ⟨[], []⟩ + N * (e + carried S ρ A) := by
  have chain (m : ℕ) : Detach.val (play S ρ (handUpTo ρ 0) (seeUpTo S ρ view fib 0)) (score f) p ⟨[], []⟩ ≤
      Detach.val (play S ρ (handUpTo ρ m) (seeUpTo S ρ view fib m)) (score f) p ⟨[], []⟩ + m * (e + carried S ρ A) := by
    induction m with
    | zero => exact le_self_add
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc]; exact ih.trans (add_le_add_left (hop h1 hfib htop hmark hlie p) _)
  have last (p : Driver S α) {n : ℕ} (hp : p.Calls isAttempt n) {st : State} (h : st.attempts.length + n ≤ N) :
      Detach.val (play S ρ (handUpTo ρ N) (seeUpTo S ρ view fib N)) (score f) p st ≤
        Detach.val (play S ρ (fun _ _ => short ρ.r 3) fun _ => seeAgain S ρ view) (score f) p st := by
    induction p generalizing n st with
    | ret a => exact le_rfl
    | draw l k ih => rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b (hp b) h
    | ask x k ih =>
      rcases x with y | x; · exact y.elim
      rw [val_ask, val_ask, play_congr (hs := handUpTo ρ N) (ss := seeUpTo S ρ view fib N) (hs' := fun _ _ => short ρ.r 3) (ss' := fun _ => seeAgain S ρ view)
        fun j _ l => ⟨if_pos (by omega), if_pos (by omega)⟩]
      refine mean_mono _ fun o ho => ih _ (hp.2 _) ?_
      have := (step_length S ρ _ _ o ho).2.1
      have := hp.1
      omega
  rw [← play_const, ← play_const]
  exact (chain N).trans (add_le_add_left (last p hp (by simp)) _)
end ExactSeeds.Filter.Alone.Proof
