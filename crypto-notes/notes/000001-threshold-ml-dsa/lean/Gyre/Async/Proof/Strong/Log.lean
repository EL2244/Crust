import Gyre.Async.Proof.Keys.ReduceRest
import Gyre.Async.Proof.Keys.Rel
import Gyre.Async.Statement.Game.Strong
import Gyre.Async.Witness.Keys.SignVal
open Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling.Tell Classical
open Gyre.Async.Strong (noted)
open Common (mean mean_congr)
open scoped ENNReal

abbrev Sent := Strong.Log

section Generic
variable {α β σ : Type}
def add : Ask → Sent → Sent
  | .message κ i m, l => (κ, i, m) :: l
  | _, l => l
def logH (h : (x : Ask) → σ → x.Reply × σ) (x : Ask) (z : Sent × σ) : x.Reply × Sent × σ :=
  ((h x z.2).1, add x z.1, (h x z.2).2)
def logOf (h : (x : Ask) → σ → x.Reply × σ) : Game.Sim α → Sent → σ → Sent
  | .ask x k, l, s => logOf h (k (h x s).1) (add x l) (h x s).2
  | _, l, _ => l
variable (h : (x : Ask) → σ → x.Reply × σ)
theorem evalQ_log (d : α) : ∀ (q : Game.Sim α) l s,
    evalQ (logH h) d q (l, s) = ((evalQ h d q s).1, logOf h q l s, (evalQ h d q s).2)
  | .ret _, _, _ => rfl
  | .coin .., _, _ => rfl
  | .ask _ k, _, _ => evalQ_log d (k _) _ _
theorem noted_eq (x : Ask) (l : Sent) : noted x l = .ask x fun r => .ret (r, add x l) := by cases x <;> rfl
theorem worth_noted (G : β → σ → ℝ≥0∞) (φ : α × Sent → β) (q : Game.Sim α) : ∀ l s,
    worth h G (φ <$> q.serve noted l) s = worth (logH h) (fun a z => G (φ (a, z.1)) z.2) q (l, s) := by
  induction q with
  | ret a => exact fun _ _ => rfl
  | coin n k ih => exact fun l s => mean_congr _ fun i _ => ih i l s
  | ask x k ih =>
    intro l s
    show worth h G (φ <$> (noted x l >>= fun r => (k r.1).serve noted r.2)) s = _
    rw [noted_eq]
    exact ih _ _ _
theorem worth_served {Qu Qu' σ' : Type} {Re : Qu → Type} {Re' : Qu' → Type} (h : (x : Qu') → σ' → Re' x × σ')
    (g : α × σ → σ' → ℝ≥0∞) (an : (x : Qu) → σ → Coin.Prog Qu' Re' (Re x × σ)) (hp : ∀ x m, Base.Plain (an x m))
    (d : (x : Qu) → Re x) (p : Coin.Prog Qu Re α) : ∀ m s, worth h g (p.serve an m) s =
      worth (fun x (z : σ × σ') => let r := evalQ h (d x, z.1) (an x z.1) z.2; (r.1.1, r.1.2, r.2))
        (fun a z => g (a, z.1) z.2) p (m, s) := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | coin n k ih => exact fun m s => mean_congr _ fun i _ => ih i m s
  | ask x k ih =>
    intro m s
    show worth h g (an x m >>= fun r => (k r.1).serve an r.2) s = _
    rw [worth_bind h g _ (d x, m) _ _ (hp x m)]
    exact ih _ _ _
def Mute : Game.Sim α → Prop
  | .ret _ => True
  | .coin _ k => ∀ i, Mute (k i)
  | .ask x k => (∀ l, add x l = l) ∧ ∀ r, Mute (k r)
theorem Mute.bind {q : Game.Sim α} {f : α → Game.Sim β} (hq : Mute q) (hf : ∀ a, Mute (f a)) : Mute (q.bind f) := by
  induction q with
  | ret a => exact hf a
  | coin n k ih => exact fun i => ih i (hq i)
  | ask x k ih => exact ⟨hq.1, fun r => ih r (hq.2 r)⟩
theorem Mute.log : ∀ {q : Game.Sim α}, Mute q → ∀ l s, logOf h q l s = l
  | .ret _, _, _, _ => rfl
  | .coin .., _, _, _ => rfl
  | .ask x k, hq, l, s => by rw [logOf, hq.1]; exact Mute.log (hq.2 _) _ _
theorem logOf_map (f : α → β) : ∀ (q : Game.Sim α) l s, logOf h (q.bind fun a => .ret (f a)) l s = logOf h q l s
  | .ret _, _, _ => rfl
  | .coin .., _, _ => rfl
  | .ask _ k, _, _ => logOf_map f (k _) _ _
theorem mute_steps (κ i : ℕ) : ∀ n, Mute (steps κ i n)
  | 0 => trivial
  | n + 1 => ⟨fun _ => rfl, fun _ => (mute_steps κ i n).bind fun _ => trivial⟩
theorem mute_fold {γ : Type} {f : α → γ → Game.Sim α} (hf : ∀ a x, Mute (f a x)) : ∀ (l : List γ) (a : α), Mute (l.foldlM f a)
  | [], _ => trivial
  | x :: l, a => by
    rw [List.foldlM_cons]
    exact (hf a x).bind fun b => mute_fold hf l b
end Generic

variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I} {a : Foe L} {n : ℕ}
variable {σ σ' σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}
theorem mute_join (κ i : ℕ) (m : Rec L) : Mute (Tell.joinStep κ i m) := by
  unfold Tell.joinStep
  split
  · exact (mute_steps κ i 28).bind fun _ => trivial
  · trivial
theorem mute_com (s : Sd L) (N κ l x) (m : Rec L) (z) : Mute (comStep s N κ l x m z) := by
  unfold comStep
  split
  · exact ⟨fun _ => rfl, fun _ => trivial⟩
  · trivial
theorem mute_key (κ : ℕ) (m : Rec L) : Mute (keyStep κ m) := ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => trivial⟩⟩
theorem log_fin {τ : Type} (h : (x : Ask) → τ → x.Reply × τ) (κ i msg mu) (m : Rec L) (l s) :
    logOf h (finStep κ i msg mu m) l s = (κ, i, msg) :: l :=
  Mute.log h (q := (steps κ i 3).bind fun w => Coin.Prog.ret
    { m with fin := Function.update m.fin i ((h (.message κ i msg) s).1 :: w ++ [mu]), sent := m.sent + 1 })
    ((mute_steps κ i 3).bind fun _ => trivial) _ (h (.message κ i msg) s).2

def Began (E : Env L) (σ : State ℕ (V L)) (e : ℕ × ℕ × Bytes) : Prop :=
  ∃ s r pub, σ.Had (.used s (.w r) 1 pub) ∧ e = (Game.origin s, attemptNo s r, E.p.enc (pub.msg.getD 0))

theorem ahead_log (h : OnRun E ω ω' σ σf msf Δ) {a : Act ℕ (V L)} (hσ : σ' = (E.go ω a σ).getD σ)
    (hf : Follows E ω ω' σ ms m g) (hs : m.σ = (E.move ω Δ).state σ) (l : Sent) :
    ∀ e ∈ logOf (plain E ω') (E.p.ahead E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.ς ω'.π m a) l g, e ∈ l ∨ Began E σ' e := by
  have mute {q : Game.Sim (Rec L)} (hq : Mute q) : ∀ e ∈ logOf (plain E ω') q l g, e ∈ l ∨ Began E σ' e :=
    fun e he => .inl (by rwa [hq.log] at he)
  have gone : (∃ pid s, a = .loc pid (.join s)) ∨ (∃ pid s st, Starts a pid s st) →
      (E.p.move ω'.τ (E.p.open ω'.ς) (E.p.play E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.π m) a m.σ).isNone = (E.go ω a σ).isNone :=
    fun k => hs ▸ go_none h hf k
  by_cases k : (∃ pid s, a = .loc pid (.join s)) ∨ ∃ pid s st, Starts a pid s st
  swap
  · rw [ahead_other _ _ _ _ _ _ _ _ (fun pid s e => k (.inl ⟨pid, s, e⟩)) fun pid s st e => k (.inr ⟨pid, s, st, e⟩)]
    exact mute trivial
  have gone := gone k
  cases hv : E.go ω a σ with
  | none =>
    rw [hv] at gone
    rw [ahead_refused _ _ _ _ _ _ _ _ gone]
    exact mute trivial
  | some σ₁ =>
    rw [hv] at hσ gone
    obtain rfl : σ' = σ₁ := hσ
    rcases k with ⟨pid, s, rfl⟩ | ⟨pid, s, st, ha⟩
    · rw [ahead_join _ _ _ _ _ _ _ _ (by rw [gone]; simp)]
      exact mute (mute_fold (fun _ _ => mute_join _ _ _) _ _)
    · obtain ⟨x, j, sh, pub, z, tl, hx, hl, hg, he, ez, ht⟩ := go_start ha hv
      have hnew : σ'.Had (.used s st 1 pub) := by
        rw [he]
        exact ⟨_, List.mem_of_getElem? (Basic.add_self z hx), by simp [ez]⟩
      rw [ahead_start _ _ _ _ _ _ _ _ ha (by rw [gone]; simp) (by rw [hs, running_move, hx]; rfl)
        (gate_own h hf ha hv hx hg)]
      by_cases hst : (∃ r, st = .w r) ∨ st = .coms ∨ st = .rho
      · rcases hst with ⟨r, rfl⟩ | rfl | rfl
        · rw [before_w]
          split
          · rw [log_fin]
            intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact .inr ⟨s, r, pub, hnew, rfl⟩
            · exact .inl he
          · exact mute trivial
        · rw [before_coms]
          exact mute (mute_fold (fun _ _ => mute_com _ _ _ _ _ _ _) _ _)
        · rw [before_rho]
          split
          · exact mute (mute_key _ _)
          · exact mute trivial
      · rw [before_other _ _ _ _ _ _ _ _ _ _ hst]
        exact mute trivial

variable (E) in
def simL (ω : Ω I) (x : Call₂ (V L)) (z : Rec L × Sent × ISt) : x.Reply × Rec L × Sent × ISt :=
  let r := evalQ (logH (plain E ω)) (Fallback.blankOf x, z.1) (E.p.answer E.u ω.H ω.τ ω.τ' ω.υ ω.ς ω.π x z.1) z.2
  (r.1.1, r.1.2, r.2)
variable (E) in
def simLAt (ω : Ω I) (a : Foe L) (n : ℕ) := stage (simL E ω) a (rec0, [], ist0) n
theorem simL_eq (x : Call₂ (V L)) (m : Rec L) (l : Sent) (g : ISt) : simL E ω x (m, l, g) =
    ((simH E ω x (m, g)).1, (simH E ω x (m, g)).2.1,
      logOf (plain E ω) (E.p.answer E.u ω.H ω.τ ω.τ' ω.υ ω.ς ω.π x m) l g, (simH E ω x (m, g)).2.2) := by
  simp only [simL, simH, evalQ_log]
theorem simL_proj (n : ℕ) : ∃ l, simLAt E ω a n =
    ⟨(simAt E ω a n).prog, (simAt E ω a n).st.1, l, (simAt E ω a n).st.2⟩ := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨l, e⟩ := ih
    have e1 : simLAt E ω a (n + 1) = (simLAt E ω a n).next (simL E ω) := stage_succ _ _ _ n
    have e2 : simAt E ω a (n + 1) = (simAt E ω a n).next (simH E ω) := stage_succ _ _ _ n
    rw [e1, e2, e]
    generalize simAt E ω a n = v
    obtain ⟨pv, m, g⟩ := v
    cases pv with
    | ret f => exact ⟨l, rfl⟩
    | coin k q => exact ⟨l, rfl⟩
    | ask x k => exact ⟨_, by simp only [Cfg.next, simL_eq]; rfl⟩

theorem log_began (hE : E.Fit) (hp : Base.Plain a) (hF : Fine E ω a n)
    (hL : Linked E ω ω' (realAt E ω a n).st (made E ω a n) Δ) :
    ∀ j ≤ n, ∀ e ∈ (simLAt E ω' a j).st.2.1, Began E (realAt E ω a j).st e := by
  intro j
  induction j with
  | zero => exact fun _ e he => nomatch he
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := rel_all hE hp hF hL j (by omega)
    have hB : OnRun E ω ω' (realAt E ω a j).st (realAt E ω a n).st (made E ω a n) Δ :=
      ⟨hE, inside hE j, inside hE n, below (by omega), hF.luck, hL⟩
    have hb : Below (realAt E ω a j).st (realAt E ω a (j + 1)).st := below (by omega)
    obtain ⟨l, e⟩ := simL_proj (E := E) (ω := ω') (a := a) j
    have e0 : simLAt E ω' a (j + 1) = (simLAt E ω' a j).next (simL E ω') := stage_succ _ _ _ j
    have e1 : realAt E ω a (j + 1) = (realAt E ω a j).next (realH E ω) := stage_succ _ _ _ j
    have up : ∀ e ∈ l, Began E (realAt E ω a (j + 1)).st e := fun y hy => by
      obtain ⟨s, r, pub, k, z⟩ := ih y (by rw [e]; exact hy)
      exact ⟨s, r, pub, hb.had k, z⟩
    rw [e0, e]
    rw [e1] at up ⊢
    clear ih hb e e0 e1
    generalize made E ω a j = ms at r3
    generalize realAt E ω a j = u at r1 r2 r3 hB up ⊢
    generalize simAt E ω' a j = v at r1 r2 r3 ⊢
    obtain ⟨pu, su⟩ := u
    obtain ⟨pv, m, g⟩ := v
    dsimp only at r1 r2 r3 hB
    subst r1
    cases pv with
    | ret f => exact up
    | coin k q => exact up
    | ask x k =>
      simp only [Cfg.next, simL_eq] at up ⊢
      rcases x with (y | ⟨s, b, i, l', j', y⟩ | y | b) | y | ⟨y, v⟩
      · exact up
      · exact up
      · exact up
      · rw [answer_act, logOf_map]
        intro y hy
        exact (ahead_log hB (σ' := (realH E ω (.old (.act b)) su).2) (by rw [realH_act]) r3 r2 l y hy).elim (up y) id
      · exact up
      · exact up
end Gyre.Async.Coupling.Strong
