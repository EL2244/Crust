import Flurry.Proof.Plan
import Common.Oracle
import Common.Prog
import Common.OracleGames.Proof.CountLaw
import Common.MLDSA
import Common.Dist
import Common.Tools.Mean
import Common.Basic
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.Move
import Common.Laws
import Common.Coin
import Common.OracleGames.Statement.Base
/-! # Shared tools for the proofs of the plan: runs of acts, fixed oracles, a relational logic and the chance of a game

The lemmas here change no statement. Acts unfold into plain programs, a game at fixed oracles is a run against a kernel,
and two acts at fixed oracles can be compared by a relation on their states. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Z' σ τ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Programs at fixed oracles -/
section Fixed
variable (g : (z : Z) → V z)
@[simp] theorem fx_pure (a : α) : Common.fixed g (pure a : Prog Z V α) = PMF.pure a := rfl
@[simp] theorem fx_ret (a : α) : Common.fixed g (.ret a : Prog Z V α) = PMF.pure a := rfl
@[simp] theorem fx_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    Common.fixed g (p >>= f) = (Common.fixed g p).bind fun a => Common.fixed g (f a) := fixed_bind' g p f
@[simp] theorem fx_map (f : α → β) (p : Prog Z V α) : Common.fixed g (f <$> p) = (Common.fixed g p).map f := by
  rw [map_eq_pure_bind, fx_bind]; rfl
@[simp] theorem fx_sample (p : PMF α) : Common.fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
@[simp] theorem fx_call (z : Z) : Common.fixed g (call z) = PMF.pure (g z) := rfl
@[simp] theorem fx_draw (p : PMF β) (k : β → Prog Z V α) :
    Common.fixed g (.draw p k) = p.bind fun b => Common.fixed g (k b) := rfl
@[simp] theorem fx_ask (z : Z) (k : V z → Prog Z V α) : Common.fixed g (.ask z k) = Common.fixed g (k (g z)) := rfl
theorem fx_leaves {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (Common.fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
end Fixed

/-! ## Leaves -/
theorem leaves_bind' {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact fun v => ih v (hp v)
theorem leaves_true' (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_pure' {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_map' {P : β → Prop} (p : Prog Q R α) {f : α → β} (hf : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_bind' (leaves_true' p) fun a _ => hf a
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem leaves_each {n : ℕ} {P : α → Prop} (f : Fin n → Prog Q R α) (h : ∀ i, Leaves P (f i)) :
    Leaves (fun v => ∀ i, P (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    refine leaves_bind' (h 0) fun a ha => leaves_bind' (ih (fun i => f i.succ) fun i => h i.succ) fun v hv => ?_
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa using hv j

/-! ## Acts as plain programs -/
section Run
variable (s : σ)
@[simp] theorem act_run_pure (a : α) : (pure a : Act σ R α).run s = pure (some a, s) := rfl
theorem act_run_bind (p : Act σ R α) (f : α → Act σ R β) : (p >>= f).run s =
    p.run s >>= fun r => match r.1 with | some a => (f a).run r.2 | none => pure (none, r.2) := by
  show (OptionT.run (p >>= f)) s = _
  rw [OptionT.run_bind]
  show (StateT.run (_ >>= _) s) = _
  rw [StateT.run_bind]
  congr 1; funext r; rcases r with ⟨_ | a, s'⟩ <;> rfl
@[simp] theorem act_run_map (f : α → β) (p : Act σ R α) : (f <$> p).run s = (fun r => (r.1.map f, r.2)) <$> p.run s := by
  rw [map_eq_pure_bind, act_run_bind, map_eq_pure_bind]
  congr 1; funext r; rcases r with ⟨_ | a, s'⟩ <;> rfl
@[simp] theorem need_run (o : Option α) : (need o : Act σ R α).run s = pure (o, s) := rfl
@[simp] theorem test_run (p : Prop) : (test p : Act σ R Unit).run s = pure (if p then some () else none, s) := rfl
@[simp] theorem up_run (p : Prog Q R α) : (up p : Act σ R α).run s = (fun a => (some a, s)) <$> p := rfl
@[simp] theorem act_act_run (p : σ → Prog Q R (α × σ)) : (act p : Act σ R α).run s = (fun r => (some r.1, r.2)) <$> p s := rfl
@[simp] theorem get_run : (get : Act σ R σ).run s = pure (some s, s) := rfl
@[simp] theorem set_run (s' : σ) : (set s' : Act σ R PUnit).run s = pure (some PUnit.unit, s') := rfl
@[simp] theorem modify_run (f : σ → σ) : (modify f : Act σ R PUnit).run s = pure (some PUnit.unit, f s) := rfl
@[simp] theorem lift_run (p : StateT σ (Prog Q R) α) : (liftM p : Act σ R α).run s = (fun r => (some r.1, r.2)) <$> p s := by
  show (OptionT.lift p).run s = _
  show (p >>= fun a => pure (some a)) s = _
  show (p s >>= fun r => pure (some r.1, r.2)) = _
  rfl
end Run
section Mem
variable (s : Mem G × σ)
@[simp] theorem sec_run (p : Act σ R α) : (sec p).run s = (fun r => (r.1, s.1, r.2)) <$> p.run s.2 := rfl
@[simp] theorem mem_run : (mem : Act (Mem G × σ) R (Mem G)).run s = pure (some s.1, s) := rfl
@[simp] theorem put_run (m : Mem G) : (put m : Act (Mem G × σ) R Unit).run s = pure (some (), m, s.2) := rfl
end Mem
theorem each_succ_run {n : ℕ} (f : Fin (n + 1) → Act σ R α) :
    each (n + 1) f = f 0 >>= fun a => each n (fun i => f i.succ) >>= fun v => pure (Fin.cons a v) := rfl
theorem act_run_ite (c : Prop) [Decidable c] (p p' : Act σ R α) (s : σ) :
    (if c then p else p').run s = if c then p.run s else p'.run s := by split_ifs <;> rfl

/-! ## What an act leaves, on every path -/
/-- From each state that meets Pre, each result on each path meets Post. -/
def ALeaves (Pre : σ → Prop) (p : Act σ R α) (Post : Option α → σ → Prop) : Prop :=
  ∀ s, Pre s → Leaves (fun r => Post r.1 r.2) (p.run s)
theorem ALeaves.bind {Pre : σ → Prop} {Mid : Option α → σ → Prop} {Post : Option β → σ → Prop} {p : Act σ R α}
    {f : α → Act σ R β} (hp : ALeaves Pre p Mid) (hf : ∀ a, ALeaves (Mid (some a)) (f a) Post)
    (hn : ∀ s, Mid none s → Post none s) : ALeaves Pre (p >>= f) Post := fun s hs => by
  rw [act_run_bind]
  refine leaves_bind' (hp s hs) ?_
  rintro ⟨_ | a, s'⟩ h
  · exact hn s' h
  · exact hf a s' h
theorem ALeaves.conseq {Pre Pre' : σ → Prop} {Post Post' : Option α → σ → Prop} {p : Act σ R α} (h : ALeaves Pre p Post)
    (i : ∀ s, Pre' s → Pre s) (j : ∀ a s, Post a s → Post' a s) : ALeaves Pre' p Post' :=
  fun s hs => leaves_mono (h s (i s hs)) fun _ => j _ _
theorem ALeaves.pure {Pre : σ → Prop} {Post : Option α → σ → Prop} (a : α) (h : ∀ s, Pre s → Post (some a) s) :
    ALeaves (R := R) Pre (pure a) Post := h
theorem ALeaves.need {Pre : σ → Prop} {Post : Option α → σ → Prop} (o : Option α) (h : ∀ s, Pre s → Post o s) :
    ALeaves (R := R) Pre (need o) Post := h
theorem ALeaves.up {Pre : σ → Prop} {Post : Option α → σ → Prop} (p : Prog Q R α) (h : ∀ a s, Pre s → Post (some a) s) :
    ALeaves Pre (up p) Post := fun s hs => leaves_map' p fun a => h a s hs
theorem ALeaves.modify {Pre : σ → Prop} {Post : Option PUnit → σ → Prop} (f : σ → σ)
    (h : ∀ s, Pre s → Post (some ⟨⟩) (f s)) : ALeaves (R := R) Pre (modify f) Post := h
theorem ALeaves.get {Pre : σ → Prop} {Post : Option σ → σ → Prop} (h : ∀ s, Pre s → Post (some s) s) :
    ALeaves (R := R) Pre get Post := h
theorem ALeaves.any (p : Act σ R α) : ALeaves (fun _ => True) p fun _ _ => True := fun _ _ => leaves_true' _
theorem ALeaves.ite {Pre : σ → Prop} {Post : Option α → σ → Prop} (c : Prop) [Decidable c] {p p' : Act σ R α}
    (h : c → ALeaves Pre p Post) (h' : ¬ c → ALeaves Pre p' Post) : ALeaves Pre (if c then p else p') Post := by
  split_ifs with hc; exacts [h hc, h' hc]
/-- A property I of the state that each part keeps, with a property of each part's value. -/
theorem ALeaves.each {n : ℕ} {I : σ → Prop} {P : Fin n → α → Prop} {f : Fin n → Act σ R α}
    (h : ∀ i, ALeaves I (f i) fun a s => I s ∧ ∀ v ∈ a, P i v) :
    ALeaves I (each n f) fun a s => I s ∧ ∀ v ∈ a, ∀ i, P i (v i) := by
  induction n with
  | zero => exact ALeaves.pure _ fun _ h => ⟨h, fun _ _ i => i.elim0⟩
  | succ n ih =>
    refine (h 0).bind (fun a s hs => ?_) fun _ h => ⟨h.1, fun _ h => by cases h⟩
    refine ALeaves.bind (Post := fun (a : Option (Fin (n + 1) → α)) s => I s ∧ ∀ v ∈ a, ∀ i, P i (v i)) (ih fun i => h i.succ)
      (fun v => ALeaves.pure _ fun s' h' => ⟨h'.1, ?_⟩) (fun _ h => ⟨h.1, fun _ h => by cases h⟩) s hs.1
    rintro _ ⟨⟩ i
    exact Fin.cases (hs.2 a rfl) (fun j => h'.2 v rfl j) i
theorem ALeaves.sec {Pre : σ → Prop} {Post : Option α → σ → Prop} {p : Act σ R α} (h : ALeaves Pre p Post) (m : Mem G) :
    ALeaves (fun x => x.1 = m ∧ Pre x.2) (sec p) fun a x => x.1 = m ∧ Post a x.2 := by
  rintro ⟨_, s⟩ ⟨rfl, hs⟩
  exact leaves_bind' (h s hs) fun _ h => ⟨rfl, h⟩
theorem ALeaves.fixed {Pre : σ → Prop} {Post : Option α → σ → Prop} {p : Act σ V α} (h : ALeaves Pre p Post)
    (g : (z : Z) → V z) (s : σ) (hs : Pre s) : ∀ r ∈ (Common.fixed g (p.run s)).support, Post r.1 r.2 := fx_leaves g (h s hs)

/-! ## Counts of calls -/
/-- From each state the act makes at most n calls that o marks. -/
def ACalls (o : Q → Bool) (p : Act σ R α) (n : ℕ) : Prop := ∀ s, Law.Calls o (p.run s) n
section Calls
variable {o : Q → Bool}
theorem calls_add {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : Law.Calls o p a) (hf : ∀ x, Law.Calls o (f x) b) :
    Law.Calls o (p >>= f) (a + b) :=
  Law.calls_bind.2 (Law.spends_of_calls hp (Nat.le_add_right ..) fun x _ h => Law.calls_mono (hf x) (by omega))
theorem ACalls.bind {p : Act σ R α} {f : α → Act σ R β} {a b : ℕ} (hp : ACalls o p a) (hf : ∀ x, ACalls o (f x) b) :
    ACalls o (p >>= f) (a + b) := fun s => by
  rw [act_run_bind]
  refine calls_add (hp s) ?_
  rintro ⟨_ | x, s'⟩; exacts [trivial, hf x s']
theorem ACalls.mono {p : Act σ R α} {a b : ℕ} (h : ACalls o p a) (l : a ≤ b) : ACalls o p b := fun s => Law.calls_mono (h s) l
theorem ACalls.pure (a : α) : ACalls (σ := σ) (R := R) o (pure a) 0 := fun _ => trivial
theorem ACalls.need (a : Option α) : ACalls (σ := σ) (R := R) o (need a) 0 := fun _ => trivial
theorem ACalls.test (p : Prop) : ACalls (σ := σ) (R := R) o (test p) 0 := fun _ => trivial
theorem ACalls.get : ACalls (σ := σ) (R := R) o get 0 := fun _ => trivial
theorem ACalls.set (s : σ) : ACalls (R := R) o (set s : Act σ R PUnit) 0 := fun _ => trivial
theorem ACalls.modify (f : σ → σ) : ACalls (R := R) o (modify f : Act σ R PUnit) 0 := fun _ => trivial
theorem ACalls.mem : ACalls (R := R) o (mem : Act (Mem G × σ) R _) 0 := fun _ => trivial
theorem ACalls.put (m : Mem G) : ACalls (R := R) o (put m : Act (Mem G × σ) R _) 0 := fun _ => trivial
theorem ACalls.up {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) : ACalls (σ := σ) o (up p) n := fun _ => Law.calls_map.2 h
theorem calls_sample (p : PMF α) : Law.Calls (R := R) o (sample p) 0 := fun _ _ => trivial
theorem ACalls.sample (p : PMF α) : ACalls (σ := σ) (R := R) o (Flurry.up (sample p)) 0 := .up (calls_sample p)
theorem ACalls.act {p : σ → Prog Q R (α × σ)} {n : ℕ} (h : ∀ s, Law.Calls o (p s) n) : ACalls o (act p) n :=
  fun s => Law.calls_map.2 (h s)
theorem ACalls.lift {p : StateT σ (Prog Q R) α} {n : ℕ} (h : ∀ s, Law.Calls o (p s) n) :
    ACalls o (liftM p : Act σ R α) n := fun s => by rw [lift_run]; exact Law.calls_map.2 (h s)
theorem ACalls.map {p : Act σ R α} {n : ℕ} (h : ACalls o p n) (f : α → β) : ACalls o (f <$> p) n :=
  fun s => by rw [act_run_map]; exact Law.calls_map.2 (h s)
theorem ACalls.sec {p : Act σ R α} {n : ℕ} (h : ACalls o p n) : ACalls o (sec (G := G) p) n := fun s => Law.calls_map.2 (h s.2)
theorem ACalls.ite (c : Prop) [Decidable c] {p p' : Act σ R α} {n : ℕ} (h : ACalls o p n) (h' : ACalls o p' n) :
    ACalls o (if c then p else p') n := by split_ifs <;> assumption
theorem ACalls.each {n k : ℕ} {f : Fin n → Act σ R α} (h : ∀ i, ACalls o (f i) k) : ACalls o (each n f) (n * k) := by
  induction n with
  | zero => exact (ACalls.pure _).mono (Nat.zero_le _)
  | succ n ih => exact ((h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _).mono (by rw [Nat.succ_mul]; omega)
end Calls

/-! ## The chance of a game at fixed oracles -/
/-- The game at fixed oracles: each call of the adversary is a run of step. -/
def atFixed (g : (z : Z) → V z) (c : Code G σ V) (rho : Rho) (A : Mat) : Kernel (Call.Reply (G := G)) (Mem G × σ) :=
  fun x s => Common.fixed g ((step c rho A x).run s)
/-- The chance at fixed oracles that W holds after the last check, from the history and state s. -/
def ends (g : (z : Z) → V z) (c : Code G σ V) (A : Mat) (W : Forgery G → Prop → Read → Mem G → σ → Prop) (rho : Rho)
    (f : Forgery G) (s : Mem G × σ) : ℝ≥0∞ :=
  mean (Common.fixed g ((reading c A W rho f) s.2)) fun r => ind (r.1 s.1 r.2)
theorem fixed_serve (g : (z : Z) → V z) (h : (x : Q) → τ → Prog Z V (R x × τ)) (p : Prog Q R α) (s : τ) :
    Common.fixed g (p.serve h s) = run (fun x s => Common.fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask x k ih => rw [Prog.serve, fixed_bind', run_ask]; exact congrArg _ (funext fun r => ih r.1 r.2)
/-- The chance of a game at fixed oracles is a mean over A, the first state and rho of a run of the adversary. -/
theorem mean_game (g : (z : Z) → V z) (c : Mat → Code G σ V) (start : PMF σ)
    (W : Forgery G → Prop → Read → Mem G → σ → Prop) (𝒜 : Attacker G) :
    mean (Common.fixed g (game c start W 𝒜)) ind = mean (unif Mat) fun A => mean start fun s0 => mean (unif Rho) fun rho =>
      worth (atFixed g (c A) rho A) (ends g (c A) A W rho) (𝒜 rho A) (.empty, s0) := by
  simp only [game, play, fx_bind, fx_sample, mean_bind, worth, ends, fixed_serve, fx_pure, mean_pure]
  rfl

/-! ## Chances -/
instance (x : GIn G) : Countable x.Ans := by
  cases x with
  | pair p x => cases x <;> infer_instance
  | _ => infer_instance
instance (x : Own G) : Countable x.Ans := by
  cases x with
  | g x => exact inferInstanceAs (Countable x.Ans)
  | pad _ _ => infer_instance
  | hidden _ _ x => cases x <;> infer_instance
instance (z : Bytes ⊕ Own G) : Countable (Plain G z) := by
  rcases z with _ | x
  · exact inferInstanceAs (Countable Out)
  · exact inferInstanceAs (Countable x.Ans)
/-- A bound with a factor and a term that holds at each fixed oracle holds for the chances. -/
theorem chance_le {p p' : Prog (Bytes ⊕ Own G) (Plain G) Prop} (c d : ℝ≥0∞)
    (h : ∀ g, mean (Common.fixed g p) ind ≤ c * mean (Common.fixed g p') ind + d) : chance p ≤ c * chance p' + d := by
  have := averaged _ _ _ _ plainLaw p p' ind (fun b => c * ind b + d) fun g =>
    (h g).trans (le_of_eq (show _ = mean _ _ by rw [mean_add, mean_mul, mean_const]))
  rw [chance, chance, ← mean_ind_true, ← mean_ind_true]
  exact le_trans this (le_of_eq (show mean _ _ = _ by rw [mean_add, mean_mul, mean_const]))
theorem chance_le_one (p : Prog (Bytes ⊕ Own G) (Plain G) Prop) : chance p ≤ 1 := PMF.coe_le_one _ _
theorem chance_ne_top (p : Prog (Bytes ⊕ Own G) (Plain G) Prop) : chance p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (chance_le_one p)
/-- A reduction's distribution is a distribution on the oracles of Plain. -/
theorem law_aside (p : Prog (Bytes ⊕ Own G) (Plain G) α) :
    law (aside Own.law p) (fun _ => none) = lazy plainLaw p fun _ => none := by
  rw [older.1]
  refine (Common.moved _ _ _ _ _ _ _ p _ _).trans ?_
  congr 1 <;> funext z <;> cases z <;> rfl
theorem Pr_aside (p : Prog (Bytes ⊕ Own G) (Plain G) Prop) : Pr (aside Own.law p) = (chance p).toReal := by
  rw [Pr, law_aside, chance]
theorem take_head (o : Out) : take 64 o = List.ofFn (head o) := by
  refine List.ext_getElem (by rw [take, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i h1 h2 => ?_
  simp only [take, head, List.getElem_take, List.getElem_ofFn]; rfl
end Flurry
