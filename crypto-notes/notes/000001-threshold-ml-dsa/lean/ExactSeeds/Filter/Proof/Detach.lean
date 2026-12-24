import ExactSeeds.Filter.Proof.Views
import ExactSeeds.Filter.Proof.Step
import ExactSeeds.Proof.Detach
/-! # Each attempt gets a nonce of its own, and draws it again at its message -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical ExactSeeds.Proof
open Common hiding law
open Online (Setting Log)
open ExactSeeds.Proof.Detach (val val_ret val_draw val_ask val_le_one val_le_until Splits splits_run)
open scoped ENNReal
attribute [local irreducible] Banded doubt tops sampleInBall scale leakW leakY
variable {α : Type} (S : Setting) (ρ : Row) (A : Mat)

/-- The game in which attempt `j` hands on by `hs j` and shows by `ss j`. -/
def play (hs : ℕ → Hand) (ss : ℕ → See S) : (x : Empty ⊕ Ask S.f) → State → PMF (Answer S x × State)
  | .inl y => y.elim
  | .inr x => step S ρ A (hs ((named x).getD 0)) (ss ((named x).getD 0)) (.inr x)
theorem play_const (hand : Hand) (see : See S) : play S ρ A (fun _ => hand) (fun _ => see) = step S ρ A hand see :=
  funext fun x => by rcases x with y | x; exacts [y.elim, rfl]
/-- A test that reads the result and the log. -/
def score (f : α → Log → ℝ≥0∞) : α × State → ℝ≥0∞ := fun r => f r.1 r.2.log
variable {S ρ A} {hs hs' : ℕ → Hand} {ss ss' : ℕ → See S} {k : ℕ} {f : α → Log → ℝ≥0∞}
theorem play_named {x : Ask S.f} (hx : named x = some k) : play S ρ A hs ss (.inr x) = step S ρ A (hs k) (ss k) (.inr x) := by
  simp only [play, hx, Option.getD_some]
theorem play_congr {x : Ask S.f} {st : State} (h : ∀ j, named x = some j → j < st.attempts.length → hs j = hs' j ∧ ss j = ss' j) :
    play S ρ A hs ss (.inr x) st = play S ρ A hs' ss' (.inr x) st := by
  rcases e : named x with _ | j
  · rcases x with (_ | a) | _ | _ | _ <;> cases e
    simp only [play, step_new]
  · rw [play_named e, play_named e]
    by_cases l : j < st.attempts.length
    · rw [(h j e l).1, (h j e l).2]
    · rw [step_absent S ρ A _ _ e (List.getElem?_eq_none (not_lt.1 l)), step_absent S ρ A _ _ e (List.getElem?_eq_none (not_lt.1 l))]
theorem act_congr (see see' : See S) (y y') (x : Ask S.f) {g : Stage} (h : g ≠ .ready) (h' : g = .dropped → y = y') : act see y x g = act see' y' x g := by
  cases x <;> cases g <;> first | rfl | exact absurd rfl h | (cases h' rfl; rfl)
/-- Games that differ at the attempt `k` alone agree once its record is spent, or past its message if they hand on alike. -/
theorem val_past (φ : α × State → ℝ≥0∞) (h : ∀ j, j ≠ k → hs j = hs' j ∧ ss j = ss' j) {P : Stage → Prop} (hc : P .closed)
    (ha : ∀ y x g, P g → ∀ see : See S, ∀ o ∈ (act see y x g).support, P o.2.1) (hP : ∀ g, P g → g ≠ .ready ∧ (S.carry ∧ g.Free → hs k = hs' k))
    (p : Driver S α) {st : State} (hk : ∃ y g, st.attempts[k]? = some (y, g) ∧ P g) : val (play S ρ A hs ss) φ p st ≤ val (play S ρ A hs' ss') φ p st := by
  refine (val_le_until (Inv := fun st => ∃ y g, st.attempts[k]? = some (y, g) ∧ P g) (e := 0) (fun x st hst => .inl ?_) p hk).trans_eq (add_zero _)
  rcases x with y | x; · exact y.elim
  refine ⟨?_, step_keeps S ρ A _ _ hc (fun y x g h => ha y x g h _) hst⟩
  by_cases hx : named x = some k
  · obtain ⟨y, g, h1, h2⟩ := hst
    rw [play_named hx, play_named hx]
    rcases ask_cases S x with rfl | ⟨a, rfl⟩ | ⟨e, -⟩
    · cases hx
    · cases hx
      by_cases c : S.carry ∧ g.Free
      · rw [step_carry S ρ A _ _ h1 c, step_carry S ρ A _ _ h1 c, (hP g h2).2 c]
      · rw [step_carry_none S ρ A _ _ fun _ _ e => by cases h1.symm.trans e; exact c,
          step_carry_none S ρ A _ _ fun _ _ e => by cases h1.symm.trans e; exact c]
    · rw [step_act S ρ A _ _ e hx h1, step_act S ρ A _ _ e hx h1, act_congr _ _ y y x (hP g h2).1 fun _ => rfl]
  · exact play_congr fun j e _ => h j fun c => hx (c ▸ e)
theorem act_shown (see : See S) (y) (x : Ask S.f) (g : Stage) (h : g ≠ .ready ∧ g ≠ .dropped) :
    ∀ o ∈ (act see y x g).support, o.2.1 ≠ .ready ∧ o.2.1 ≠ .dropped ∧ (o.2.1.Free → g.Free) := by
  intro o ho
  refine ⟨act_late see y x g h.1 o ho, ?_, fun c => by_contra fun n => act_spent see y x g n o ho c⟩
  cases x <;> cases g <;> (try exact absurd rfl h.1) <;> (try exact absurd rfl h.2) <;> simp only [act, PMF.mem_support_pure_iff] at ho <;>
    subst ho <;> try exact Stage.noConfusion
  rename_i o n
  cases o.piece n <;> exact Stage.noConfusion
/-- Past its message, a record whose kept part is not handed on hides its nonce. -/
theorem val_blind (y y') (p : Driver S α) {st : State} (hk : k < st.attempts.length) {g : Stage} (hg : g ≠ .ready ∧ g ≠ .dropped)
    (hh : g.Free → hs k y = hs k y') :
    val (play S ρ A hs ss) (score f) p (put st k (y, g)) = val (play S ρ A hs ss) (score f) p (put st k (y', g)) := by
  induction p generalizing st g with
  | ret a => rw [val_ret, val_ret]; rfl
  | draw l n ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b hk hg hh)
  | ask x n ih =>
    rcases x with z | x; · exact z.elim
    rw [val_ask, val_ask]
    by_cases hx : named x = some k
    · rw [play_named hx]
      rcases ask_cases S x with rfl | ⟨a, rfl⟩ | ⟨e, -⟩
      · cases hx
      · cases hx
        by_cases c : S.carry ∧ g.Free
        · rw [step_carry S ρ A _ _ (put_get _ _ hk _) c, step_carry S ρ A _ _ (put_get _ _ hk _) c, hh c.2, mean_map, mean_map]
          simp only [put_put, List.nil_append, add_put _ _ _ hk]
          exact congrArg _ (funext fun z => ih _ (by simp; omega) ⟨nofun, nofun⟩ False.elim)
        · rw [step_carry_none S ρ A _ _ fun _ _ e => by cases (put_get _ _ hk _).symm.trans e; exact c,
            step_carry_none S ρ A _ _ fun _ _ e => by cases (put_get _ _ hk _).symm.trans e; exact c, mean_pure, mean_pure]
          exact ih _ hk hg hh
      · rw [step_act S ρ A _ _ e hx (put_get _ _ hk _), step_act S ρ A _ _ e hx (put_get _ _ hk _), act_congr _ _ y y' x hg.1 fun c => absurd c hg.2,
          mean_map, mean_map]
        simp only [put_put]
        exact mean_congr _ fun o ho => have := act_shown _ _ x g hg o ho; ih _ (st := ⟨st.attempts, o.2.2 ++ st.log⟩) hk ⟨this.1, this.2.1⟩ fun c => hh (this.2.2 c)
    · simp only [play, step_frame S ρ A _ _ hx hk, mean_map]
      exact mean_congr _ fun o ho => ih _ (hk.trans_le (step_length S ρ A _ _ o ho).1) hg hh

/-! ## A new draw at the message -/

/-- A ready attempt whose nonce has the distribution `μ` may draw it again at its message. -/
theorem redraw (μ : PMF (Vec 5 ℤ)) (h : ∀ j, j ≠ k → ss j = ss' j) (hh : ∀ y y', hs k y = hs k y') (hs' : ∀ y m n, ss' k y m n = μ.bind fun z => ss k z m n)
    (p : Driver S α) {st : State} (hk : k < st.attempts.length) : mean μ (fun y => val (play S ρ A hs ss) (score f) p (put st k (y, .ready))) ≤
      mean μ fun y => val (play S ρ A hs ss') (score f) p (put st k (y, .ready)) := by
  have past (p : Driver S α) {st : State} {y g} (e : st.attempts[k]? = some (y, g)) (hg : g ≠ .ready) := val_past (ρ := ρ) (A := A) (hs := hs) (score f)
    (fun j c => ⟨rfl, h j c⟩) (P := (· ≠ .ready)) nofun (fun y x g h see => act_late see y x g h) (fun _ h => ⟨h, fun _ => rfl⟩) p ⟨y, g, e, hg⟩
  induction p generalizing st with
  | ret a => simp only [val_ret]; exact le_rfl
  | draw l n ih => simp only [val_draw]; rw [mean_comm, mean_comm μ]; exact mean_mono _ fun b _ => ih b hk
  | ask x n ih =>
    rcases x with z | x; · exact z.elim
    simp only [val_ask]
    by_cases hx : named x = some k
    · simp only [play_named hx]
      rcases x with (_ | a) | a | ⟨a, msg, nm⟩ | a <;> cases hx
      · by_cases c : S.carry ∧ Stage.ready.Free
        · simp only [step_carry S ρ A _ _ (put_get _ _ hk _) c, mean_map, put_put, List.nil_append, add_put _ _ _ hk]
          exact mean_mono _ fun y _ => mean_mono _ fun z _ => past _ (put_get _ _ (by simp; omega) _) nofun
        · have e (see y) := step_carry_none S ρ A (hs k) see (st := put st k (y, .ready)) (a := k) fun _ _ e => by
            cases (put_get _ _ hk _).symm.trans e; exact c
          simp only [e, mean_pure]
          exact ih _ hk
      · simp only [step_act S ρ A _ _ (x := .spoil k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact mean_mono _ fun y _ => past _ (put_get _ _ hk _) nofun
      · simp only [step_act S ρ A _ _ (x := .top k msg nm) rfl rfl (put_get _ _ hk _), act, mean_map, put_put, hs', mean_bind]
        refine le_mean _ fun y' _ => mean_mono _ fun y _ => mean_mono _ fun v _ => ?_
        exact (past _ (put_get ⟨st.attempts, [(msg, none)] ++ st.log⟩ _ hk []) Stage.noConfusion).trans_eq
          (val_blind y y' _ (st := ⟨st.attempts, [(msg, none)] ++ st.log⟩) hk ⟨Stage.noConfusion, Stage.noConfusion⟩ fun _ => hh _ _)
      · simp only [step_act S ρ A _ _ (x := .next k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk
    · have e : ∀ st, play S ρ A hs ss' (.inr x) st = play S ρ A hs ss (.inr x) st := fun _ =>
        play_congr fun j e _ => ⟨rfl, (h j fun c => hx (c ▸ e)).symm⟩
      simp only [e]
      simp only [play, step_frame S ρ A _ _ hx hk, mean_map]
      rw [mean_comm, mean_comm μ]
      exact mean_mono _ fun o ho => ih _ (hk.trans_le (step_length S ρ A _ _ o ho).1)

/-! ## The kept part -/

/-- A record as a function of its nonce: a fixed stage, a view under a mask of which nothing has opened, or such a view whose low part passed. -/
inductive Mould (f : ℕ) | still (g : Stage) | seen (msg : Bytes) (n : Named f) (m : Gate) | passed (msg : Bytes) (n : Named f) (m : Gate)
variable (view : Vec 5 ℤ → Bytes → Named S.f → Gate → View)
def Mould.fill (y : Vec 5 ℤ) : Mould S.f → Stage
  | .still g => g
  | .seen msg n m => .shown msg (view y msg n m).2 0
  | .passed msg n m => .shown msg (if (view y msg n m).2 = .refusedW then .refusedY else (view y msg n m).2) 1
def Mould.Free : Mould S.f → Prop | .still g => g.Free | _ => True
theorem Mould.free {t : Mould S.f} (h : t.Free) (y) : (t.fill view y).Free := by
  cases t
  exacts [h, Nat.zero_le 1, le_rfl]
def plug (k : ℕ) (y : Vec 5 ℤ) (t : State × Mould S.f) : State := put t.1 k (y, t.2.fill view y)
variable {view} {V : Type} {vw : Vec 5 ℤ → V} {top : V → Tops} {bit : V → Bytes → Prop}
/-- While the kept part may be carried, a run reads the nonce through `vw` alone. -/
theorem splits_open (h1 : ∀ r, score f r ≤ 1) (hsee : ∀ y msg n, ss k y msg n = (unif Gate).map (view y msg n))
    (htop : ∀ y msg n m, (view y msg n m).1 = top (vw y)) (hbit : ∀ y msg n m, (view y msg n m).2 = .refusedW ↔ bit (vw y) msg)
    (p : Driver S α) {t : State × Mould S.f} (ht : k < t.1.attempts.length ∧ t.2.Free) :
    Splits vw fun τ y => val (play S ρ A (Function.update hs k τ) ss) (score f) p (plug view k y t) := by
  refine splits_run (h := fun τ => play S ρ A (Function.update hs k τ) ss) (Open := fun t => k < t.1.attempts.length ∧ t.2.Free)
    (fun x ⟨st, t⟩ ⟨hk, ht⟩ => ?_) p ht
  rcases x with z | x; · exact z.elim
  replace hk : k < st.attempts.length := hk
  have spent (p : Driver S α) (τ) {st : State} {y g} (e : st.attempts[k]? = some (y, g)) (hg : ¬ g.Free) :
      val (play S ρ A (Function.update hs k τ) ss) (score f) p st = val (play S ρ A hs ss) (score f) p st := by
    have one (hs hs' : ℕ → Hand) (h : ∀ j, j ≠ k → hs j = hs' j) := val_past (ρ := ρ) (A := A) (ss := ss) (score f) (fun j c => ⟨h j c, rfl⟩) (P := (¬ ·.Free))
      id (fun y x g h see => act_spent see y x g h) (fun g h => ⟨fun c => h (c ▸ trivial), fun c => absurd c.2 h⟩) p ⟨y, g, e, hg⟩
    exact (one _ _ fun j c => Function.update_of_ne c ..).antisymm (one _ _ fun j c => (Function.update_of_ne c ..).symm)
  by_cases hx : named x = some k
  swap
  · refine .inl ⟨fun _ => (play S ρ A hs ss (.inr x) st).map fun o => (o.1, o.2, t), fun _ r hr => ?_, fun τ y => ?_⟩
    · obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨hk.trans_le (step_length S ρ A _ _ o ho).1, ht⟩
    · rw [play_congr (hs' := hs) (ss' := ss) fun j e _ => ⟨Function.update_of_ne (fun c : j = k => hx (c ▸ e)) .., rfl⟩, PMF.map_comp]
      exact step_frame S ρ A _ _ hx hk _
  have get (y) : (plug view k y (st, t)).attempts[k]? = some (y, t.fill view y) := put_get _ _ hk _
  have same (c : x.Reply) (t' : Mould S.f) (h' : t'.Free) (l : Log) (e : isAttempt (.inr x) = false)
      (h : ∀ y, act (ss k) y x (t.fill view y) = .pure (c, t'.fill view y, l)) : ∃ u : V → PMF (Answer S (.inr x) × State × Mould S.f),
      (∀ v, ∀ r ∈ (u v).support, k < r.2.1.attempts.length ∧ r.2.2.Free) ∧ ∀ τ y, play S ρ A (Function.update hs k τ) ss (.inr x) (plug view k y (st, t)) =
        (u (vw y)).map fun r => (r.1, plug view k y r.2) :=
    ⟨fun _ => .pure (c, ⟨st.attempts, l ++ st.log⟩, t'), fun _ r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨hk, h'⟩, fun τ y => by
      rw [play_named hx, step_act S ρ A _ _ e hx (get y), h, PMF.pure_map, PMF.pure_map, plug, put_put]; rfl⟩
  have gone (e : isAttempt (.inr x) = false) (h : ∀ y, ∀ o ∈ (act (ss k) y x (t.fill view y)).support, ¬ o.2.1.Free) (n) :
      Splits vw fun τ y => val (play S ρ A (Function.update hs k τ) ss) (score f) (.ask (.inr x) n) (plug view k y (st, t)) :=
    .left (fun y => val (play S ρ A hs ss) (score f) (.ask (.inr x) n) (plug view k y (st, t))) fun τ y => by
      rw [val_ask, val_ask, play_named hx, play_named hx, step_act S ρ A _ _ e hx (get y), step_act S ρ A _ _ e hx (get y), mean_map, mean_map]
      exact mean_congr _ fun o ho => spent _ τ (put_get _ _ (by simpa [plug] using hk) _) (h y o ho)
  rcases x with (_ | a) | a | ⟨a, msg, nm⟩ | a <;> cases hx
  · by_cases c : S.carry
    · refine .inr fun n => .right (fun κ => mean ((short ρ.r 2).map (join κ)) fun z =>
        val (play S ρ A hs ss) (score f) (n (some (drop S ρ A z))) (put (add st (first S ρ A z)) k (0, .closed)))
        (fun κ => mean_le_one _ fun _ => val_le_one _ _ h1 _ _) fun τ y => ?_
      rw [val_ask, play_named rfl, step_carry S ρ A _ _ (get y) ⟨c, Mould.free view ht y⟩, Function.update_self, mean_map, made, mean_bind]
      refine congrArg _ (funext fun κ => congrArg _ (funext fun z => ?_))
      have hk' : k < (add st (first S ρ A z)).attempts.length := by simp; omega
      simp only [plug, put_put, List.nil_append, add_put _ _ _ hk]
      exact (spent _ τ (put_get _ _ hk' _) id).trans (val_blind y 0 _ hk' ⟨nofun, nofun⟩ False.elim)
    · exact .inl ⟨fun _ => .pure (none, st, t), fun _ r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨hk, ht⟩, fun τ y => by
        rw [play_named rfl, step_carry_none S ρ A _ _ fun _ _ _ h => c h.1, PMF.pure_map]⟩
  · rcases t with (_ | _ | _ | _) | _ | _
    · exact .inr (gone rfl fun y o ho => by rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact id)
    · exact .inr (gone rfl fun y o ho => by rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact id)
    all_goals exact .inl (same none _ ht [] rfl fun _ => rfl)
  · rcases t with (_ | _ | _ | _) | _ | _
    · refine .inl ⟨fun v => (unif Gate).map fun m => (some (top v), ⟨st.attempts, [(msg, none)] ++ st.log⟩, .seen msg nm m), fun _ r hr => ?_, fun τ y => ?_⟩
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact ⟨hk, trivial⟩
      · rw [play_named rfl, step_act S ρ A _ _ rfl rfl (get y)]
        simp only [Mould.fill, act, hsee, PMF.map_comp, plug, put_put, Function.comp_def, htop]
    all_goals exact .inl (same none _ ht [] rfl fun _ => rfl)
  · rcases t with (_ | _ | ⟨msg, o, n⟩ | _) | ⟨msg, nm, m⟩ | ⟨msg, nm, m⟩
    · exact .inl (same none _ ht [] rfl fun _ => rfl)
    · exact .inl (same none _ ht [] rfl fun _ => rfl)
    · rcases e : o.piece n with _ | c
      · exact .inl (same none _ ht [] rfl fun _ => by simp only [Mould.fill, act, e, Option.elim])
      · by_cases l : n + 1 ≤ 1
        · exact .inl (same (some c) (.still (.shown msg o (n + 1))) l (lines msg c) rfl fun _ => by simp only [Mould.fill, act, e, Option.elim])
        · exact .inr (gone rfl fun y o' ho => by
            simp only [Mould.fill, act, e, Option.elim, PMF.mem_support_pure_iff] at ho
            rw [ho]; exact l)
    · exact ht.elim
    · refine .inl ⟨fun v => .pure (some (.bit (bit v msg)), st, if bit v msg then .still (.shown msg .refusedW 1) else .passed msg nm m),
        fun v r hr => ?_, fun τ y => ?_⟩
      · rw [(PMF.mem_support_pure_iff _ _).1 hr]
        refine ⟨hk, ?_⟩
        dsimp only; split_ifs
        exacts [le_rfl, trivial]
      · rw [play_named rfl, step_act S ρ A _ _ rfl rfl (get y)]
        simp only [Mould.fill, act, PMF.pure_map, plug, put_put, ← hbit y msg nm m]
        rcases e : (view y msg nm m).2 with _ | _ | _ <;> simp [Outcome.piece, lines, Mould.fill, e]
    · refine .inr (gone rfl fun y o ho => ?_)
      simp only [Mould.fill, act, PMF.mem_support_pure_iff] at ho
      rw [ho]
      rcases (view y msg nm m).2 with _ | _ | _ <;> simp [Outcome.piece, Stage.Free]

/-! ## The hops -/

theorem made_short : made ρ (short ρ.r 3) = short ρ.r 5 := by
  refine ext_mean fun g => ?_
  rw [made, mean_bind]
  simp only [short, boxInt, mean_map, mean_map']
  rw [← mean_unif_congr (One.joinEquiv (Fin (1048575 - 2 * ρ.r + 1))), mean_unif_prod]
  refine congrArg _ (funext fun k => congrArg _ (funext fun f => congrArg g (funext fun i => ?_)))
  simp only [One.joinEquiv, join, Equiv.coe_fn_mk]
  split <;> rfl
theorem play_flat (h : ¬ S.carry) : play S ρ A hs ss = play S ρ A hs' ss := by
  funext x st
  rcases x with y | x; · exact y.elim
  rcases ask_cases S x with rfl | ⟨a, rfl⟩ | ⟨h1, a, h2⟩
  · simp only [play, step_new]
  · simp only [play]
    rw [step_carry_none S ρ A _ _ fun _ _ _ c => h c.1, step_carry_none S ρ A _ _ fun _ _ _ c => h c.1]
  · rw [play_named h2, play_named h2]
    rcases e : st.attempts[a]? with _ | ⟨y, g⟩
    · rw [step_absent S ρ A _ _ h2 e, step_absent S ρ A _ _ h2 e]
    · rw [step_act S ρ A _ _ h1 h2 e, step_act S ρ A _ _ h1 h2 e]
variable (S ρ A) (view)
def handUpTo (m j : ℕ) : Hand := if j < m then fun _ => short ρ.r 3 else fun y => pure (keptOf y)
def seeTrue : See S := fun y msg n => (unif Gate).map (view y msg n)
def seeAgain : See S := fun _ msg n => (given (short ρ.r 5) fun y => Kept S.σ.low ρ.r (A.app (modq y))).bind fun y => seeTrue S view y msg n
def seeUpTo (m j : ℕ) : See S := if j < m then seeAgain S ρ A view else seeTrue S view
/-- The cost of one attempt. -/
def carried : ℝ≥0∞ := .ofReal (if S.carry then 2 * keptShort ρ.r A else 0)
variable {S ρ A view} {top : Vec 6 (ZMod 16 × Option Fq) → Tops} {bit : Vec 6 (ZMod 16 × Option Fq) → Bytes → Prop} {gone : Vec 6 (ZMod 16 × Option Fq) → Bool}
  (h1 : ∀ r, score f r ≤ 1) (htop : ∀ y msg n m, (view y msg n m).1 = top (lowView (A.app (modq y))))
  (hbit : ∀ y msg n m, (view y msg n m).2 = .refusedW ↔ bit (lowView (A.app (modq y))) msg) (hgone : ∀ y, drop S ρ A y = gone (lowView (A.app (modq y))))
include h1 htop hbit hgone
theorem hop_new (st : State) (n : Option Bool → Driver S α) :
    mean (short ρ.r 5) (fun y => val (play S ρ A (handUpTo ρ st.attempts.length) (seeUpTo S ρ A view st.attempts.length)) (score f) (n (some (drop S ρ A y)))
      (add st (first S ρ A y))) ≤ mean (short ρ.r 5) (fun y => val (play S ρ A (handUpTo ρ (st.attempts.length + 1))
        (seeUpTo S ρ A view (st.attempts.length + 1))) (score f) (n (some (drop S ρ A y))) (add st (first S ρ A y))) + carried S ρ A := by
  generalize hk : st.attempts.length = k
  have lt : k < (add st (0, .closed)).attempts.length := by simp; omega
  have e (r) : add st r = put (add st (0, .closed)) k r := hk ▸ add_eq_put st r _
  have u1 : Function.update (handUpTo ρ k) k (fun y => .pure (keptOf y)) = handUpTo ρ k := by
    rw [Function.update_eq_self_iff, handUpTo, if_neg (lt_irrefl k)]; rfl
  have u2 : Function.update (handUpTo ρ k) k (fun _ => short ρ.r 3) = handUpTo ρ (k + 1) := funext fun j => by
    by_cases h : j = k
    · rw [h, Function.update_self, handUpTo, if_pos (Nat.lt_succ_self k)]
    · rw [Function.update_of_ne h, handUpTo, handUpTo]; exact if_congr (by omega) rfl rfl
  have off (j) (h : j ≠ k) : seeUpTo S ρ A view k j = seeUpTo S ρ A view (k + 1) j := if_congr (by omega) rfl rfl
  refine le_trans (b := mean (short ρ.r 5) (fun y => val (play S ρ A (handUpTo ρ (k + 1)) (seeUpTo S ρ A view k)) (score f) (n (some (drop S ρ A y)))
    (add st (first S ρ A y))) + carried S ρ A) ?_ (add_le_add_left ?_ _)
  · by_cases c : S.carry
    · have := (Splits.bind (vw := fun y => lowView (A.app (modq y))) (fun v => PMF.pure (gone v)) (P := fun _ => True) (fun _ _ _ => trivial) fun b _ =>
        splits_open (ρ := ρ) (A := A) (hs := handUpTo ρ k) (ss := seeUpTo S ρ A view k) (k := k) h1 (fun y msg n => by rw [seeUpTo, if_neg (lt_irrefl k)]; rfl) htop hbit
          (n (some b)) (t := (add st (0, .closed), .still (if b then .dropped else .ready))) ⟨lt, by cases b <;> trivial⟩).le
            (short ρ.r 5) keptOf (short ρ.r 3) ((unif (Vec 6 Fq)).map lowView)
      simp only [mean_pure, u1, u2, ← hgone] at this
      simp only [show ∀ y, add st (first S ρ A y) = _ from fun y => e _]
      refine this.trans (add_le_add_right (le_of_eq ?_) _)
      rw [carried, if_pos c, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, keptShort, ofReal_statDist]
      refine congrArg (2 * excess _ ·) (ext_mean fun g => ?_)
      simp only [mean_bind, mean_map, mean_bind', mean_pure']
    · rw [play_flat c]; exact le_self_add
  · have split (F : Vec 5 ℤ → ℝ≥0∞) : mean (short ρ.r 5) F = mean (short ρ.r 5) (fun y => ind (Kept S.σ.low ρ.r (A.app (modq y))) * F y) +
        mean (short ρ.r 5) fun y => ind (¬ Kept S.σ.low ρ.r (A.app (modq y))) * F y := by
      rw [← mean_add]; exact congrArg _ (funext fun y => by rw [← add_mul, ind_add_ind_not, one_mul])
    rw [split, split fun y => val (play S ρ A _ (seeUpTo S ρ A view (k + 1))) _ _ _]
    refine add_le_add ?_ (mean_mono _ fun y _ => ?_)
    · have on (ss : ℕ → See S) : (fun y => ind (Kept S.σ.low ρ.r (A.app (modq y))) * val (play S ρ A (handUpTo ρ (k + 1)) ss) (score f)
          (n (some (drop S ρ A y))) (add st (first S ρ A y))) = fun y => ind (Kept S.σ.low ρ.r (A.app (modq y))) *
            val (play S ρ A (handUpTo ρ (k + 1)) ss) (score f) (n (some false)) (put (add st (0, .closed)) k (y, .ready)) := funext fun y => by
        by_cases c : Kept S.σ.low ρ.r (A.app (modq y))
        · rw [e, first, show drop S ρ A y = false by simp [drop, c]]; rfl
        · rw [ind_neg c, zero_mul, zero_mul]
      rw [on, on, ← given_scaled, ← given_scaled]
      refine mul_le_mul_right (redraw _ off (fun _ _ => by rw [handUpTo, if_pos (Nat.lt_succ_self k)]) (fun y m n => ?_) _ lt) _
      rw [seeUpTo, seeUpTo, if_pos (Nat.lt_succ_self k), if_neg (lt_irrefl k)]; rfl
    · by_cases c : Kept S.σ.low ρ.r (A.app (modq y))
      · rw [ind_neg (not_not.2 c), zero_mul]; exact zero_le
      · refine mul_le_mul_right (val_past _ (fun j h => ⟨rfl, off j h⟩) (P := (· ≠ .ready)) nofun (fun y x g h see => act_late see y x g h)
          (fun _ h => ⟨h, fun _ => rfl⟩) _ ⟨y, .dropped, ?_, nofun⟩) _
        rw [e, first, show drop S ρ A y = true by simp [drop, c]]; exact put_get _ _ lt _
theorem hop (p : Driver S α) : val (play S ρ A (handUpTo ρ k) (seeUpTo S ρ A view k)) (score f) p ⟨[], []⟩ ≤
    val (play S ρ A (handUpTo ρ (k + 1)) (seeUpTo S ρ A view (k + 1))) (score f) p ⟨[], []⟩ + carried S ρ A := by
  refine val_le_until (Inv := fun st => st.attempts.length ≤ k) (fun x st hst => ?_) p (Nat.zero_le _)
  rcases x with y | x; · exact y.elim
  have same : play S ρ A (handUpTo ρ k) (seeUpTo S ρ A view k) (.inr x) st = play S ρ A (handUpTo ρ (k + 1)) (seeUpTo S ρ A view (k + 1)) (.inr x) st :=
    play_congr fun j _ l => ⟨if_congr (by omega) rfl rfl, if_congr (by omega) rfl rfl⟩
  by_cases c : st.attempts.length = k ∧ isAttempt (.inr x) = true
  swap
  · refine .inl ⟨same, fun o ho => (step_length S ρ A _ _ o ho).2.1.trans ?_⟩
    rcases e : isAttempt (.inr x) with _ | _
    · simpa using hst
    · exact Nat.succ_le_of_lt (lt_of_le_of_ne hst fun l => c ⟨l, e⟩)
  obtain ⟨rfl, c⟩ := c
  rcases x with (_ | a) | _ | _ | _ <;> cases c
  · refine .inr fun n => ?_
    simp only [val_ask, play, step_new, made_short, mean_map]
    exact hop_new h1 htop hbit hgone st n
  · by_cases hf : ∃ y g, st.attempts[a]? = some (y, g) ∧ S.carry ∧ g.Free
    · obtain ⟨y, g, e1, e2⟩ := hf
      have l := lt_of_get _ _ e1
      refine .inr fun n => ?_
      rw [val_ask, val_ask, ← same, play_named rfl, step_carry S ρ A _ _ e1 e2, handUpTo, if_pos l, made_short, mean_map, mean_map]
      simpa only [put_length] using hop_new h1 htop hbit hgone (put st a (y, .closed)) n
    · refine .inl ⟨same, fun o ho => ?_⟩
      rw [play_named rfl, step_carry_none S ρ A _ _ fun y g h1 h2 => hf ⟨y, g, h1, h2⟩, PMF.mem_support_pure_iff] at ho
      exact ho ▸ hst
/-- **All attempts get nonces of their own,** which they draw again at the message. -/
theorem detach {N : ℕ} (p : Driver S α) (hp : p.Calls isAttempt N) : val (step S ρ A (fun y => pure (keptOf y)) (seeTrue S view)) (score f) p ⟨[], []⟩ ≤
    val (step S ρ A (fun _ => short ρ.r 3) (seeAgain S ρ A view)) (score f) p ⟨[], []⟩ + N * carried S ρ A := by
  have chain (m : ℕ) : val (play S ρ A (handUpTo ρ 0) (seeUpTo S ρ A view 0)) (score f) p ⟨[], []⟩ ≤
      val (play S ρ A (handUpTo ρ m) (seeUpTo S ρ A view m)) (score f) p ⟨[], []⟩ + m * carried S ρ A := by
    induction m with
    | zero => exact le_self_add
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc]; exact ih.trans (add_le_add_left (hop h1 htop hbit hgone p) _)
  have last (p : Driver S α) {n : ℕ} (hp : p.Calls isAttempt n) {st : State} (h : st.attempts.length + n ≤ N) :
      val (play S ρ A (handUpTo ρ N) (seeUpTo S ρ A view N)) (score f) p st ≤
        val (play S ρ A (fun _ _ => short ρ.r 3) fun _ => seeAgain S ρ A view) (score f) p st := by
    induction p generalizing n st with
    | ret a => exact le_rfl
    | draw l k ih => rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b (hp b) h
    | ask x k ih =>
      rcases x with y | x; · exact y.elim
      rw [val_ask, val_ask, play_congr (hs := handUpTo ρ N) (ss := seeUpTo S ρ A view N) (hs' := fun _ _ => short ρ.r 3) (ss' := fun _ => seeAgain S ρ A view) fun j _ l =>
        ⟨if_pos (by omega), if_pos (by omega)⟩]
      refine mean_mono _ fun o ho => ih _ (hp.2 _) ?_
      have := (step_length S ρ A _ _ o ho).2.1
      have := hp.1
      omega
  rw [← play_const, ← play_const]
  exact (chain N).trans (add_le_add_left (last p hp (by simp)) _)
end ExactSeeds.Filter.Proof
