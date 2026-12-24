import DealtWrap.Statement.Game
import Gyre.Online.Proof.Hybrid
import Gyre.Online.Proof.Inside
/-! # A run of the game with two queries as a recursion, and changes of the answer to one query -/
noncomputable section
namespace DealtWrap.Form
open Classical
open Finset hiding image
open Common hiding law
open Gyre.Online (Log Closed law_ret law_pure law_draw law_bind law_bind' law_map law_sample wins valid muOf tsum_mean)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {F : Form}

/-- A forger, once it has its key. -/
abbrev Run (F : Form) := Prog (Empty ⊕ F.Ask) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig)
/-- The distributions of the answers to one query. -/
structure Law (F : Form) where
  sign : F.Kind → Bytes → PMF (F.Shown × Option Sig)
  spoil : F.Kind → PMF (F.Early × (F.Named → F.Late))
/-- The mean of `last` at the end of the run. -/
def val (f : ℕ → F.Law) (last : Bytes × Sig → Log → ℝ≥0∞) : F.Run → F.State → ℝ≥0∞
  | .ret o, st => last o st.log
  | .draw p k, st => mean p fun b => val f last (k b) st
  | .ask (.inl y) _, _ => y.elim
  | .ask (.inr (.sign kd m)) k, st => mean ((f st.count).sign kd m) fun r => val f last (k r.1) ⟨(m, r.2) :: st.log, st.held⟩
  | .ask (.inr (.spoil kd)) k, st => mean ((f st.count).spoil kd) fun r => val f last (k r.1) ⟨st.log, st.held ++ [some r.2]⟩
  | .ask (.inr (.name i c)) k, st => val f last (k ((st.held[i]?.join).map (· c))) ⟨st.log, st.held.set i none⟩
variable {f f' : ℕ → F.Law} {last : Bytes × Sig → Log → ℝ≥0∞}

theorem count_sign (st : F.State) (x) : State.count (F := F) ⟨x :: st.log, st.held⟩ = st.count + 1 := by
  simp [State.count]; omega
theorem count_spoil (st : F.State) (x) : State.count (F := F) ⟨st.log, st.held ++ [x]⟩ = st.count + 1 := by
  simp [State.count]; omega
theorem count_set (st : F.State) (i x) : State.count (F := F) ⟨st.log, st.held.set i x⟩ = st.count := by
  simp [State.count]

theorem val_le_one (h : ∀ o l, last o l ≤ 1) (p : F.Run) (st : F.State) : val f last p st ≤ 1 := by
  induction p generalizing st with
  | ret o => exact h o _
  | draw p k ih => exact mean_le_one p fun b => ih b st
  | ask x k ih =>
    rcases x with y | (⟨kd, m⟩ | kd | ⟨i, c⟩)
    exacts [y.elim, mean_le_one _ fun r => ih r.1 _, mean_le_one _ fun r => ih r.1 _, ih _ _]

/-- A run reads only the answers to queries that are still to come. -/
theorem val_later (p : F.Run) (st : F.State) (h : ∀ j, st.count ≤ j → f j = f' j) : val f last p st = val f' last p st := by
  induction p generalizing st with
  | ret o => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b st h)
  | ask x k ih =>
    rcases x with y | (⟨kd, m⟩ | kd | ⟨i, c⟩)
    · exact y.elim
    · simp only [val, h _ le_rfl]
      exact congrArg _ (funext fun r => ih r.1 _ fun j hj => h j (by rw [count_sign] at hj; omega))
    · simp only [val, h _ le_rfl]
      exact congrArg _ (funext fun r => ih r.1 _ fun j hj => h j (by rw [count_spoil] at hj; omega))
    · exact ih _ _ fun j hj => h j (by rwa [count_set] at hj)

theorem val_capped (p : F.Run) (st : F.State) (n : ℕ) (hp : p.Calls (Sum.elim (fun _ => false) Ask.draws) n)
    (h : ∀ j, j < st.count + n → f j = f' j) : val f last p st = val f' last p st := by
  induction p generalizing st n with
  | ret o => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b st n (hp b) h)
  | ask x k ih =>
    rcases x with y | (⟨kd, m⟩ | kd | ⟨i, c⟩)
    · exact y.elim
    · have h1 : 1 ≤ n := hp.1
      simp only [val, h _ (show st.count < st.count + n by omega)]
      exact congrArg _ (funext fun r => ih r.1 _ (n - 1) (hp.2 r.1) fun j hj => h j (by rw [count_sign] at hj; omega))
    · have h1 : 1 ≤ n := hp.1
      simp only [val, h _ (show st.count < st.count + n by omega)]
      exact congrArg _ (funext fun r => ih r.1 _ (n - 1) (hp.2 r.1) fun j hj => h j (by rw [count_spoil] at hj; omega))
    · exact ih _ _ n (hp.2 _) fun j hj => h j (by rwa [count_set] at hj)

/-- A value that only query `τ` reads may be drawn there. -/
theorem val_linear {γ : Type} (ν : PMF γ) (g : γ → ℕ → F.Law) (τ : ℕ) (h1 : ∀ b j, j ≠ τ → g b j = f j)
    (h2 : ∀ k m, (f τ).sign k m = ν.bind fun b => (g b τ).sign k m) (h3 : ∀ k, (f τ).spoil k = ν.bind fun b => (g b τ).spoil k)
    (p : F.Run) (st : F.State) : mean ν (fun b => val (g b) last p st) = val f last p st := by
  induction p generalizing st with
  | ret o => exact mean_const _ _
  | draw p k ih => exact (mean_comm _ _ _).trans (congrArg _ (funext fun b => ih b st))
  | ask x k ih =>
    rcases x with y | (⟨kd, m⟩ | kd | ⟨i, c⟩)
    · exact y.elim
    · by_cases e : st.count = τ
      · simp only [val, e, h2, mean_bind]
        refine congrArg _ (funext fun b => congrArg _ (funext fun r => val_later _ _ fun j hj => h1 b j ?_))
        rw [count_sign] at hj; omega
      · simp only [val, h1 _ _ e]
        exact (mean_comm _ _ _).trans (congrArg _ (funext fun r => ih r.1 _))
    · by_cases e : st.count = τ
      · simp only [val, e, h3, mean_bind]
        refine congrArg _ (funext fun b => congrArg _ (funext fun r => val_later _ _ fun j hj => h1 b j ?_))
        rw [count_spoil] at hj; omega
      · simp only [val, h1 _ _ e]
        exact (mean_comm _ _ _).trans (congrArg _ (funext fun r => ih r.1 _))
    · exact ih _ _

/-- A further signature in the log costs at most the chance that the run ends with it. -/
theorem val_entry {m : Bytes} {σ : Sig} {log : Log} {out : Bytes × Sig → ℝ≥0∞}
    (h : ∀ pre o, last o (pre ++ (m, none) :: log) ≤ last o (pre ++ (m, some σ) :: log) + out o) (p : F.Run) (pre : Log) (held) :
    val f last p ⟨pre ++ (m, none) :: log, held⟩ ≤ val f last p ⟨pre ++ (m, some σ) :: log, held⟩ +
      val f (fun o _ => out o) p ⟨pre ++ (m, none) :: log, held⟩ := by
  induction p generalizing pre held with
  | ret o => exact h pre o
  | draw p k ih => exact (mean_mono p fun b _ => ih b pre held).trans_eq (mean_add _ _ _)
  | ask x k ih =>
    rcases x with y | (⟨kd, m'⟩ | kd | ⟨i, c⟩)
    · exact y.elim
    · simp only [val, State.count, List.length_append, List.length_cons]
      exact (mean_mono _ fun r _ => ih r.1 ((m', r.2) :: pre) held).trans_eq (mean_add _ _ _)
    · simp only [val, State.count, List.length_append, List.length_cons]
      exact (mean_mono _ fun r _ => ih r.1 pre _).trans_eq (mean_add _ _ _)
    · exact ih _ pre _

theorem tsum_val_out (G : ℝ≥0∞) (m : Bytes) (p : F.Run) (st : F.State) :
    ∑' σ : Sig, val f (fun o _ => G * ind (o = (m, σ))) p st ≤ G := by
  induction p generalizing st with
  | ret o =>
    simp only [val]
    rw [tsum_eq_single o.2 fun σ h => by rw [ind_neg fun e => h (by rw [e]), mul_zero]]
    exact mul_le_of_le_one_right' (ind_le_one _)
  | draw p k ih => simp only [val]; rw [tsum_mean]; exact mean_le p fun b _ => ih b st
  | ask x k ih =>
    rcases x with y | (⟨kd, m'⟩ | kd | ⟨i, c⟩)
    · exact y.elim
    · simp only [val]; rw [tsum_mean]; exact mean_le _ fun r _ => ih r.1 _
    · simp only [val]; rw [tsum_mean]; exact mean_le _ fun r _ => ih r.1 _
    · exact ih _ _

/-! ## A spoiled attempt is read at one challenge -/
theorem tsum_mul_mean {α β : Type} (w : α → ℝ≥0∞) (p : PMF β) (g : α → β → ℝ≥0∞) :
    ∑' a, w a * mean p (g a) = mean p fun b => ∑' a, w a * g a b := by
  simp only [← mean_mul]; exact tsum_mean p _

/-- Two weights on hidden functions that agree at each single point give a run the same value. -/
theorem val_once (c₀ : F.Named) {w w' : (F.Named → F.Late) → ℝ≥0∞}
    (h : ∀ c (g : F.Late → ℝ≥0∞), ∑' x, w x * g (x c) = ∑' x, w' x * g (x c)) (n : ℕ) (p : F.Run) (st : F.State)
    (hn : n < st.held.length) : ∑' x, w x * val f last p ⟨st.log, st.held.set n (some x)⟩ =
      ∑' x, w' x * val f last p ⟨st.log, st.held.set n (some x)⟩ := by
  induction p generalizing st with
  | ret o => exact h c₀ fun _ => last o st.log
  | draw p k ih => simp only [val, tsum_mul_mean]; exact congrArg _ (funext fun b => ih b st hn)
  | ask x k ih =>
    rcases x with y | (⟨kd, m⟩ | kd | ⟨i, c⟩)
    · exact y.elim
    · simp only [val, count_set, tsum_mul_mean]
      exact congrArg _ (funext fun r => ih r.1 ⟨(m, r.2) :: st.log, st.held⟩ hn)
    · simp only [val, count_set, tsum_mul_mean, ← List.set_append_left _ _ hn]
      exact congrArg _ (funext fun r => ih r.1 ⟨st.log, st.held ++ [some r.2]⟩ (by simp; omega))
    · by_cases e : i = n
      · subst e
        simp only [val, List.set_set, List.getElem?_set_self hn, Option.join_some, Option.map_some]
        exact h c fun l => val f last (k (some l)) ⟨st.log, st.held.set i none⟩
      · simp only [val, List.getElem?_set_ne (Ne.symm e), List.set_comm _ _ (Ne.symm e)]
        exact ih _ ⟨st.log, st.held.set i none⟩ (by simpa using hn)

/-- A value of what Spoil gives that reads the hidden function at one point at most. -/
def Once (φ : F.Early × (F.Named → F.Late) → ℝ≥0∞) : Prop := ∀ D D' : PMF (F.Early × (F.Named → F.Late)),
  (∀ c, D.map (fun r => (r.1, r.2 c)) = D'.map fun r => (r.1, r.2 c)) → mean D φ = mean D' φ

theorem once_val (c₀ : F.Named) (k : F.Early → F.Run) (st : F.State) :
    Once fun r => val f last (k r.1) ⟨st.log, st.held ++ [some r.2]⟩ := by
  intro D D' h
  have e (x : F.Named → F.Late) : st.held ++ [some x] = (st.held ++ [none]).set st.held.length (some x) := by simp
  unfold Common.mean
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  simp only [e]
  refine val_once (w := fun x => D (a, x)) (w' := fun x => D' (a, x)) c₀ (fun c g => ?_) _ (k a) ⟨st.log, st.held ++ [none]⟩
    (by simp)
  have one (D : PMF (F.Early × (F.Named → F.Late))) :
      ∑' x, D (a, x) * g (x c) = mean (D.map fun r => (r.1, r.2 c)) fun y => ind (y.1 = a) * g y.2 := by
    rw [mean_map]; unfold Common.mean
    rw [ENNReal.tsum_prod', tsum_eq_single a fun b hb => by simp [ind_neg hb]]
    simp [ind_pos]
  rw [one, one, h]

/-- An inequality between four weighted answers to query `τ` carries over to the four runs. -/
theorem hop (c₀ : F.Named) {f1 f2 f3 f4 : ℕ → F.Law} {τ : ℕ} {a b δ G : ℝ≥0∞} (ha : 1 ≤ a) (hl : ∀ o l, last o l ≤ 1)
    (he : ∀ m σ log pre o, last o (pre ++ (m, none) :: log) ≤ last o (pre ++ (m, some σ) :: log) + G * ind (o = (m, σ)))
    (h : ∀ j, j ≠ τ → f2 j = f1 j ∧ f3 j = f1 j ∧ f4 j = f1 j)
    (hs : ∀ k m (φ : F.Shown × Option Sig → ℝ≥0∞) (g : F.Shown → Sig → ℝ≥0∞), (∀ r, φ r ≤ 1) →
      (∀ y σ, φ (y, none) ≤ φ (y, some σ) + g y σ) → (∀ y, ∑' σ, g y σ ≤ G) →
      mean ((f1 τ).sign k m) φ + b * mean ((f2 τ).sign k m) φ ≤ a * mean ((f3 τ).sign k m) φ + b * mean ((f4 τ).sign k m) φ + δ)
    (hp : ∀ k (φ : F.Early × (F.Named → F.Late) → ℝ≥0∞), (∀ r, φ r ≤ 1) → Once φ →
      mean ((f1 τ).spoil k) φ + b * mean ((f2 τ).spoil k) φ ≤ a * mean ((f3 τ).spoil k) φ + b * mean ((f4 τ).spoil k) φ + δ)
    (p : F.Run) (st : F.State) :
    val f1 last p st + b * val f2 last p st ≤ a * val f3 last p st + b * val f4 last p st + δ := by
  have lift {β : Type} (ν : PMF β) {g1 g2 g3 g4 : β → ℝ≥0∞} (h : ∀ x, g1 x + b * g2 x ≤ a * g3 x + b * g4 x + δ) :
      mean ν g1 + b * mean ν g2 ≤ a * mean ν g3 + b * mean ν g4 + δ := by
    simp only [← mean_mul, ← mean_add]
    exact (mean_mono ν fun x _ => h x).trans_eq (mean_add_const _ _ _)
  induction p generalizing st with
  | ret o => exact le_add_right (add_le_add (le_mul_of_one_le_left' ha) le_rfl)
  | draw p k ih => exact lift p fun b => ih b st
  | ask x k ih =>
    rcases x with y | (⟨kd, m⟩ | kd | ⟨i, c⟩)
    · exact y.elim
    · by_cases e : st.count = τ
      · have later (r : F.Shown × Option Sig) (f : ℕ → F.Law) (hf : ∀ j, j ≠ τ → f j = f1 j) :
            val f last (k r.1) ⟨(m, r.2) :: st.log, st.held⟩ = val f1 last (k r.1) ⟨(m, r.2) :: st.log, st.held⟩ :=
          val_later _ _ fun j hj => hf j (by rw [count_sign] at hj; omega)
        simp only [val, e, later _ f2 fun j hj => (h j hj).1, later _ f3 fun j hj => (h j hj).2.1,
          later _ f4 fun j hj => (h j hj).2.2]
        exact hs kd m _ (fun y σ => val f1 (fun o _ => G * ind (o = (m, σ))) (k y) ⟨(m, none) :: st.log, st.held⟩)
          (fun r => val_le_one hl _ _) (fun y σ => val_entry (he m σ st.log) (k y) [] _) fun y => tsum_val_out G _ _ _
      · simp only [val, (h _ e).1, (h _ e).2.1, (h _ e).2.2]
        exact lift _ fun r => ih r.1 _
    · by_cases e : st.count = τ
      · have later (r : F.Early × (F.Named → F.Late)) (f : ℕ → F.Law) (hf : ∀ j, j ≠ τ → f j = f1 j) :
            val f last (k r.1) ⟨st.log, st.held ++ [some r.2]⟩ = val f1 last (k r.1) ⟨st.log, st.held ++ [some r.2]⟩ :=
          val_later _ _ fun j hj => hf j (by rw [count_spoil] at hj; omega)
        simp only [val, e, later _ f2 fun j hj => (h j hj).1, later _ f3 fun j hj => (h j hj).2.1,
          later _ f4 fun j hj => (h j hj).2.2]
        exact hp kd _ (fun r => val_le_one hl _ _) (once_val c₀ k st)
      · simp only [val, (h _ e).1, (h _ e).2.1, (h _ e).2.2]
        exact lift _ fun r => ih r.1 _
    · exact ih _ _

/-! ## The game is this recursion -/
/-- The distributions of written answers under a fixed hash. -/
def Answers.law (H : Bytes → Out) (pk : PK) (ans : F.Answers Empty fun _ => Unit) (j : ℕ) : F.Law :=
  ⟨fun k m => LowerBounds.Exact.law (ans.sign j k m (muOf H pk m)), fun k => LowerBounds.Exact.law (ans.spoil j k)⟩

theorem serve_val (H : Bytes → Out) (pk : PK) (ans : F.Answers Empty fun _ => Unit) (up)
    (fin : (Bytes × Sig) × F.State → Closed Prop) (hfin : ∀ o st, mean (law (fin (o, st))) ind = last o st.log)
    (p : F.Run) (st : F.State) : mean (law ((p.serve (F.host up (fixedHash H) pk ans) st).bind fin)) ind =
      val (ans.law H pk) last p st := by
  induction p generalizing st with
  | ret o => exact hfin o st
  | draw p k ih =>
    refine (congrArg (mean · ind) (law_draw p _)).trans ?_
    rw [mean_bind]; exact congrArg _ (funext fun b => ih b st)
  | ask x k ih =>
    rcases x with y | (⟨kd, m⟩ | kd | ⟨i, c⟩)
    · exact y.elim
    · have e : F.host up (fixedHash H) pk ans (.inr (.sign kd m)) st =
          (ans.sign st.count kd m (muOf H pk m)).bind fun r => .ret (r.1, ⟨(m, r.2) :: st.log, st.held⟩) := rfl
      simp only [val, ← ih, Prog.serve, e, Law.bind_assoc]
      rw [law_bind', mean_bind]; rfl
    · have e : F.host up (fixedHash H) pk ans (.inr (.spoil kd)) st =
          (ans.spoil st.count kd).bind fun r => .ret (r.1, ⟨st.log, st.held ++ [some r.2]⟩) := rfl
      simp only [val, ← ih, Prog.serve, e, Law.bind_assoc]
      rw [law_bind', mean_bind]; rfl
    · exact ih _ _

theorem play_eq (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (B : F.Forger (.plain H expandA)) (a : Rho × Mat)
    (s : Pair) (ans : F.Answers Empty fun _ => Unit) :
    law (F.play (.plain H expandA) strong B a s ans) True =
      val (ans.law H (.of a (image a.2 s))) (wins H (.of a (image a.2 s)) strong) (B (a, image a.2 s)) ⟨[], []⟩ := by
  rw [← mean_ind_true]
  refine serve_val H _ ans _ _ (fun o st => ?_) _ _
  refine (congrArg (mean · ind) (law_bind' (accepts (fixedHash H) 55 (.of a (image a.2 s)) o.1 o.2) _)).trans ?_
  rw [mean_bind, wins, valid, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by rw [← ind_and]; exact (congrArg (mean · ind) (law_ret _)).trans (mean_pure _ _))
end DealtWrap.Form
