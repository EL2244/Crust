import Seed.Statement.KeysOpen
import Seed.Proof.EpochGo
import Seed.Proof.EpochGone
import Common.Tools.Calls
/-! # Means over the part of the game before the call begin -/
noncomputable section
namespace Seed.Go
open Classical Common
open scoped ENNReal
variable {D Q Q' Q'' α β St St' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {h : (x : Q) → St → R x × St}
theorem go_map (g : β → St → ℝ≥0∞) (t : α → β) (p : Prog Q R α) (s : St) :
    go h g (t <$> p) s = go h (fun a => g (t a)) p s := go_bind g p (fun a => .ret (t a)) s
/-- The result and the last state of a program that draws nothing. -/
def run (h : (x : Q) → St → R x × St) : Prog Q R α → St → α × St
  | .ret a, s => (a, s)
  | .draw p k, s => run h (k p.support_nonempty.some) s
  | .ask x k, s => run h (k (h x s).1) (h x s).2
theorem go_run (g : α → St → ℝ≥0∞) {p : Prog Q R α} (hp : NoDraw p) (s : St) :
    go h g p s = g (run h p s).1 (run h p s).2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact hp.elim
  | ask x k ih => exact ih _ (hp _) _
theorem go_via {H : (y : Q') → St' → R' y × St'} {t : (x : Q) → Prog Q' R' (R x)} (ht : ∀ x, NoDraw (t x))
    (g : α → St' → ℝ≥0∞) (p : Prog Q R α) (s : St') :
    go H g (p.via t) s = go (fun x s => run H (t x) s) g p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => simp only [Prog.via, go, ih]
  | ask x k ih => rw [Prog.via, go_bind, go_run _ (ht x), ih, go]
theorem go_served {H : (y : Q') → St' → R' y × St'} {hd : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (ht : ∀ x u, NoDraw (hd x u)) (G : α → ℝ≥0∞) (p : Prog Q R α) (u : σ) (s : St') :
    go H (fun r _ => G r.1) (p.serve hd u) s = go (fun x (a : σ × St') =>
      ((run H (hd x a.1) a.2).1.1, (run H (hd x a.1) a.2).1.2, (run H (hd x a.1) a.2).2)) (fun a _ => G a) p (u, s) :=
  go_serve H hd (fun a u t => a = (u, t)) (fun x a u t e => by
    subst e; exact ⟨_, _, fun g => go_run g (ht x u) t, rfl⟩) G p _ u s rfl
theorem go_serve_all (H : (y : Q') → St' → R' y × St') (hd : (x : Q) → σ → Prog Q' R' (R x × σ))
    (Rel : St → σ → St' → Prop)
    (hstep : ∀ x s u t, Rel s u t → ∃ u' t', (∀ g, go H g (hd x u) t = g ((h x s).1, u') t') ∧ Rel (h x s).2 u' t')
    {G : α → St → ℝ≥0∞} {G' : α → St' → ℝ≥0∞} (hG : ∀ a s u t, Rel s u t → G' a t = G a s) (q : Prog Q R α) (s : St)
    (u : σ) (t : St') (hr : Rel s u t) : go H (fun r t => G' r.1 t) (q.serve hd u) t = go h G q s := by
  induction q generalizing s u t with
  | ret a => exact hG a s u t hr
  | draw q k ih => simp only [Prog.serve, go, ih _ s u t hr]
  | ask x k ih =>
    obtain ⟨u', t', e, hr'⟩ := hstep x s u t hr
    rw [Prog.serve, go_bind, e, go]
    exact ih _ _ u' t' hr'
/-- Two ways to serve one program, which answer alike along a relation. -/
theorem go_two (H : (y : Q') → St → R' y × St) (hd : (x : Q) → σ → Prog Q' R' (R x × σ))
    (H' : (y : Q'') → St' → R'' y × St') (hd' : (x : Q) → σ' → Prog Q'' R'' (R x × σ'))
    (Rel : σ → St → σ' → St' → Prop) (hstep : ∀ x u t u' t', Rel u t u' t' → ∃ r v s v' s',
      (∀ g, go H g (hd x u) t = g (r, v) s) ∧ (∀ g, go H' g (hd' x u') t' = g (r, v') s') ∧ Rel v s v' s')
    (G : α → ℝ≥0∞) (q : Prog Q R α) {u t u' t'} (hr : Rel u t u' t') :
    go H (fun r _ => G r.1) (q.serve hd u) t = go H' (fun r _ => G r.1) (q.serve hd' u') t' := by
  induction q generalizing u t u' t' with
  | ret a => rfl
  | draw q k ih => simp only [Prog.serve, go, ih _ hr]
  | ask x k ih =>
    obtain ⟨r, v, s, v', s', e, e', hr'⟩ := hstep x u t u' t' hr
    rw [Prog.serve, Prog.serve, go_bind, go_bind, e, e']
    exact ih _ hr'
theorem odds_go [Fintype D] [Nonempty D] (O : D → (x : Q) → R x) (B : D → Prog Q R α) (E : α → D → Prop) :
    odds O B E = (mean D fun d => go (fun x (_ : Unit) => (O d x, ())) (fun a _ => ind (E a d)) (B d) ()).toReal := by
  unfold odds mean
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  exact law_go (h := fun x (_ : Unit) => (O d x, ())) (fun a _ => E a d) (B d) ()
theorem go_unif {T : Type} [Fintype T] [Nonempty T] (g : α → St → ℝ≥0∞) (t : T → Prog Q R α) (s : St) :
    go h g (sample (unif T) >>= t) s = mean T fun a => go h g (t a) s := by
  change ∑' a, unif T a * go h g (t a) s = _
  simp only [PMF.uniformOfFintype_apply, mean, tsum_fintype, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]
theorem mean_comm {T T' : Type} [Fintype T] [Fintype T'] (g : T → T' → ℝ≥0∞) :
    (mean T fun a => mean T' (g a)) = mean T' fun b => mean T (g · b) := by
  simp only [mean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]
theorem mean_inst {T : Type} (i j : Fintype T) (g : T → ℝ≥0∞) : @mean T i g = @mean T j g := by
  rw [Subsingleton.elim i j]
end Seed.Go
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.KeysOpen
open Classical Finset Common Seed.Keys Seed.Phase Seed.Phase.Real Seed.KeysSim Seed.Go
open scoped ENNReal
variable {K G Col I Root R C Lb Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ} [Fintype Bs] [Fintype EK] [Fintype Ct]
  {w : Frame (kinds Zp Bs EK Ct f) K G Col I Root R k f C} {kem : Kem Sd Cn EK DK Ct K} [Fintype R] [Fintype Col]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb] [Nonempty Bs] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Hs] [Nonempty Hs]

abbrev Branch (w : Frame (kinds Zp Bs EK Ct f) K G Col I Root R k f C) (Hs Sd Cn Lb α : Type) :=
  Left R → R → Adversary w Hs Sd Cn Lb α → Timelock.Held Lb → ℝ≥0∞
/-- The mean of g at the call begin, and of b if this call does not come. -/
def pre (s : Sealed Lb C) (b : α → ℝ≥0∞) (g : Branch w Hs Sd Cn Lb α) :
    Adversary w Hs Sd Cn Lb α → Timelock.Held Lb → ℝ≥0∞
  | .ret a, _ => b a
  | .draw q t, h => ∑' a, q a * pre s b g (t a) h
  | .ask (.begin θ v) t, h => g θ v (t ()) h
  | .ask (.play _) t, h => pre s b g (t none) h
  | .ask (.seal u) t, h => pre s b g (t (sealAt w.kem s none h u).1) (sealAt w.kem s none h u).2
variable {s : Sealed Lb C} {b b' : α → ℝ≥0∞} {g g' : Branch w Hs Sd Cn Lb α}
theorem pre_add (𝒜 : Adversary w Hs Sd Cn Lb α) (h) : pre s (fun a => b a + b' a)
    (fun θ v t h => g θ v t h + g' θ v t h) 𝒜 h = pre s b g 𝒜 h + pre s b' g' 𝒜 h := by
  induction 𝒜 generalizing h with
  | ret a => rfl
  | draw q t ih => simp only [pre, ih, mul_add, ENNReal.tsum_add]
  | ask x t ih => cases x <;> simp only [pre, ih]
theorem pre_sum {ι : Type} (A : Finset ι) (b : ι → α → ℝ≥0∞) (g : ι → Branch w Hs Sd Cn Lb α)
    (𝒜 : Adversary w Hs Sd Cn Lb α) (h) : pre s (fun a => ∑ i ∈ A, b i a) (fun θ v t h => ∑ i ∈ A, g i θ v t h) 𝒜 h =
      ∑ i ∈ A, pre s (b i) (g i) 𝒜 h := by
  induction 𝒜 generalizing h with
  | ret a => rfl
  | draw q t ih => simp only [pre, ih, Finset.mul_sum, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  | ask x t ih => cases x <;> simp only [pre, ih]
theorem pre_mean {T : Type} [Fintype T] (b : T → α → ℝ≥0∞) (g : T → Branch w Hs Sd Cn Lb α)
    (𝒜 : Adversary w Hs Sd Cn Lb α) (h) : mean T (fun i => pre s (b i) (g i) 𝒜 h) =
      pre s (fun a => mean T (b · a)) (fun θ v t h => mean T (g · θ v t h)) 𝒜 h := by
  induction 𝒜 generalizing h with
  | ret a => rfl
  | draw q t ih => simp only [pre, mean_draw, ih]
  | ask x t ih => cases x <;> simp only [pre, ih]
theorem pre_le (P : Adversary w Hs Sd Cn Lb α → Prop) (h1 : ∀ {X : Type} (q : PMF X) t, P (.draw q t) → ∀ a, P (t a))
    (h2 : ∀ x t, P (.ask x t) → ∀ a, P (t a)) {c : ℝ≥0∞} (hb : ∀ a, b a ≤ b' a + c)
    (hg : ∀ θ v t h, P t → g θ v t h ≤ g' θ v t h + c) (𝒜 : Adversary w Hs Sd Cn Lb α) (hp : P 𝒜) (h) :
    pre s b g 𝒜 h ≤ pre s b' g' 𝒜 h + c := by
  induction 𝒜 generalizing h with
  | ret a => exact hb a
  | draw q t ih =>
    refine (ENNReal.tsum_le_tsum fun a => mul_le_mul_right (ih a (h1 q t hp a) h) _).trans_eq ?_
    simp only [pre, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x t ih =>
    cases x with
    | begin θ v => exact hg _ _ _ _ (h2 _ _ hp _)
    | play u => exact ih _ (h2 _ _ hp _) _
    | «seal» u => exact ih _ (h2 _ _ hp _) _
theorem go_upTo {Q St : Type} {Rp : Q → Type} (H : (x : Q) → St → Rp x × St) (G : β → St → ℝ≥0∞) (σ : St) (c : β)
    (t : Left R → R → Adversary w Hs Sd Cn Lb α → Timelock.Held Lb → Prog Q Rp β) (𝒜 : Adversary w Hs Sd Cn Lb α) (h) :
    go H G (upTo s c t 𝒜 h) σ = pre s (fun _ => G c σ) (fun θ v 𝒜 h => go H G (t θ v 𝒜 h) σ) 𝒜 h := by
  induction 𝒜 generalizing h with
  | ret a => rfl
  | draw q t ih => simp only [upTo, go, pre, ih]
  | ask x t ih => cases x <;> simp only [upTo, pre, ih]

/-! ## The game itself -/
theorem go_real (d : Tables Sd Cn w Hs) (G : α → State Lb w Hs → ℝ≥0∞) (hG : ∀ a σ, σ.named = none → G a σ = b a)
    (𝒜 : Adversary w Hs Sd Cn Lb α) (h) : go (serve kem (d, s)) G 𝒜 ⟨none, .start ∅, h⟩ =
      pre s b (fun θ v 𝒜 h => go (serve kem (d, s)) G 𝒜 ⟨some (θ, v), .start θ.1, h⟩) 𝒜 h := by
  induction 𝒜 generalizing h with
  | ret a => exact hG _ _ rfl
  | draw q t ih => simp only [go, pre, ih]
  | ask x t ih =>
    cases x with
    | begin θ v => rfl
    | play u => exact ih _ _
    | «seal» u => exact ih _ _
/-- No party has gone on while the secret is not set. -/
def Idle {τ : Types} (σ : Scene Zp τ) : Prop := σ.secret = none → ∀ j, ¬ (σ.mem j).went
theorem host_round {τ : Types} (u : Host Zp τ) {σ : Scene Zp τ} (h : Idle σ) (j y) : Idle (u.step σ (.round j y)) ∧
    (u.step σ (.round j y)).secret = if σ.secret = none ∧ ∃ o ∈ (u.reply σ (.round j y)).join, o.2.1.step = .digits then
      some (u.step σ (.round j y)).secret.join else σ.secret := by
  rw [Host.step, Host.reply]
  rcases ho : u.out σ j y with _ | ⟨m, o⟩
  · exact ⟨h, by simp⟩
  have rd := Game.round_digits (Option.ite_none_right_eq_some.1 ho).2
  dsimp only
  by_cases hs : σ.secret = none
  · have e : m.went ↔ ∃ a ∈ o, a.2.1.step = .digits :=
      ⟨fun a => rd.1.1 (rd.2.2 (h hs j) a).2, fun a => rd.2.1 (rd.1.2 a)⟩
    by_cases hm : m.went
    · rw [if_pos ⟨hm, hs⟩]
      exact ⟨nofun, (if_pos ⟨hs, e.1 hm⟩).symm⟩
    · rw [if_neg fun a => hm a.1]
      refine ⟨fun _ i => ?_, (if_neg fun a => hm (e.2 a.2)).symm⟩
      by_cases c : i = j
      · subst c; simpa using hm
      · simpa [c] using h hs i
  · rw [if_neg fun a => hs a.2]
    exact ⟨fun a => absurd a hs, (if_neg fun a => hs a.1).symm⟩
theorem host_other {τ : Types} (u : Host Zp τ) (σ : Scene Zp τ) {a : Act Zp τ} (ha : ∀ j y, a ≠ .round j y) :
    (u.step σ a).secret = σ.secret ∧ (u.step σ a).mem = σ.mem := by
  cases a <;> first | exact absurd rfl (ha _ _) | (rw [Host.step]; (try split_ifs) <;> exact ⟨rfl, rfl⟩)
theorem real_rest (d : Tables Sd Cn w Hs) (θ : Left R) (v : R) {G : α → State Lb w Hs → ℝ≥0∞}
    {G' : α → Scene Zp (τ w.keys Hs) → ℝ≥0∞} (hG : ∀ a σ h, G' a σ = G a ⟨some (θ, v), σ, h⟩)
    (𝒜 : Adversary w Hs Sd Cn Lb α) (h) : go (serve kem (d, s)) G 𝒜 ⟨some (θ, v), .start θ.1, h⟩ =
      go (serveD (w := w.game θ) kem d.1 d.2.1 d.2.2) G' (rest s v 𝒜 h) (.start θ.1) := by
  rw [rest, go_map]
  refine (go_serve_all _ _ (fun σ t τ => σ = ⟨some (θ, v), τ, t.1⟩ ∧ t.2 = τ.secret ∧ Idle τ) ?_
    (fun a σ t τ e => e.1 ▸ hG _ _ _) 𝒜 _ _ _ ⟨rfl, rfl, fun _ _ => Bool.false_ne_true⟩).symm
  rintro x _ ⟨h, _⟩ τ ⟨rfl, rfl, hi⟩
  have other : ∀ a : Act Zp (Real.τ w.keys Hs), (∀ j y, a ≠ .round j y) →
      τ.secret = ((hostAt kem d θ).step τ a).secret ∧ Idle ((hostAt kem d θ).step τ a) := fun a ha => by
    have := host_other (hostAt kem d θ) τ ha
    exact ⟨this.1.symm, fun e j => this.2 ▸ hi (this.1 ▸ e) j⟩
  rcases x with _ | ((j | j | ⟨j, y⟩ | r) | (_ | _ | _ | _ | _) | _ | _ | _) | u
  · exact ⟨_, _, fun _ => rfl, rfl, rfl, hi⟩
  · exact ⟨_, _, fun _ => rfl, rfl, other _ nofun⟩
  · exact ⟨_, _, fun _ => rfl, rfl, other _ nofun⟩
  · by_cases c : τ.secret = some none
    · refine ⟨(h, τ.secret), τ, fun g => ?_, ?_, rfl, hi⟩
      · simp only [restAt, serve, act, if_pos c]; rfl
      · simp only [serve, act, if_pos c]
    obtain ⟨r1, r2⟩ := host_round (hostAt kem d θ) hi j y
    refine ⟨(h, ((hostAt kem d θ).step τ (.round j y)).secret), (hostAt kem d θ).step τ (.round j y), fun g => ?_, ?_,
      rfl, r1⟩
    · simp only [restAt, serve, act, if_neg c]
      change go _ g (ite (τ.secret = none ∧ ∃ o ∈ ((hostAt kem d θ).reply τ (.round j y)).join, o.2.1.step = .digits)
        _ _) _ = _
      rw [r2]
      split_ifs <;> rfl
    · simp only [serve, act, if_neg c]
  · exact ⟨_, _, fun _ => rfl, rfl, other _ nofun⟩
  all_goals exact ⟨_, _, fun _ => rfl, rfl, rfl, hi⟩
end Seed.KeysOpen
