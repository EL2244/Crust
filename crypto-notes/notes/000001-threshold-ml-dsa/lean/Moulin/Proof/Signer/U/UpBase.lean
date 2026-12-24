import Moulin.Proof.Chain.OneHold
import Moulin.Proof.Signer.U.Spec
open Common.Hop
noncomputable section
namespace Moulin.Proof.Firm.Above
open Classical Function Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.OneKey
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key)
open scoped ENNReal
variable {Q Q' Z Z₀ α β σ τ L L' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type}

def wrap (add : (x : Q) → R x → L → L) : Prog Q R α → L → Prog Q R (α × L)
  | .ret a, b => .ret (a, b)
  | .draw p k, b => .draw p fun c => wrap add (k c) b
  | .ask x k, b => .ask x fun v => wrap add (k v) (add x v b)
theorem val_listing (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (add : (x : Q) → R x → L → L)
    (fin : α → σ × L → ℝ≥0∞) (p : Prog Q R α) (s : σ) (b : L) :
    val (fun x t => fixed g (listing h (fun x v _ => add x v) x t)) fin p (s, b) =
      val (fun x s => fixed g (h x s)) (fun a s => fin a.1 (s, a.2)) (wrap add p b) s := by
  induction p generalizing s b with
  | ret a => rw [wrap, val_ret, val_ret]
  | draw q k ih => rw [wrap, val_draw, val_draw]; exact congrArg _ (funext fun c => ih c s b)
  | ask x k ih => rw [wrap, val_ask, val_ask, listing, fixed_map, avg_map]; exact congrArg _ (funext fun r => ih r.1 r.2 _)
theorem serve_quiet (h : (x : Q') → σ → Prog Z V (R' x × σ)) (add : (x : Q') → R' x → σ → L → L) (loud : Q' ⊕ Z₀ → Bool)
    (quiet : ∀ x, loud (.inl x) = false → ∀ v s b, add x v s b = b) (p : Prog (Q' ⊕ Z₀) (Two R' V₀) β)
    (hp : p.Calls loud 0) (m : σ) (b : L) :
    p.serve (under V₀ (listing h add)) (m, b) = (fun r => (r.1, r.2, b)) <$> p.serve (under V₀ h) m := by
  induction p generalizing m with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun c => ih c (hp c) m)
  | ask y k ih =>
    have n : loud y = false := by have := hp.1; cases e : loud y <;> simp_all
    have hk (r) : (k r).Calls loud 0 := by have := hp.2 r; rwa [Nat.zero_sub] at this
    rcases y with x | z
    · change second (listing h add x (m, b)) >>= _ = _ <$> (second (h x m) >>= _)
      simp only [listing, second, Hop.via_map, quiet x n]
      rw [bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih r.1 (hk _) r.2)
    · exact congrArg (Prog.ask (.inl z)) (funext fun v => ih v (hk v) m)
def adds (κ : ℕ) : (x : Call) → x.Reply → Log → Log
  | .under j (.use u), some v, l => if j = κ then ⟨u, v⟩ :: l else l
  | _, _, l => l
theorem logged_at (κ : ℕ) (x : Call) (v : x.Reply) (b : ℕ → Log) : logged x v b κ = adds κ x v (b κ) := by
  rcases x with z | cls | ⟨j, y⟩
  · rfl
  · rfl
  cases y <;> cases v <;> try rfl
  simp only [logged, adds]
  split_ifs with e
  · subst e; exact update_self ..
  · exact update_of_ne (Ne.symm e) ..

def won (o : Plea) (l : List KeyState) (b : ℕ → Log) : X Bool := match o.pair with
  | some (κ, f) => match l[κ]? with
    | some { cls := cls, live := some (pk, _), .. } => wins (fun y => call (Ora.h y)) cls.row pk (b κ) f
    | _ => pure false
  | none => pure false
def Found (o : Plea) (l : List KeyState) : Prop := ∃ g ∈ o.guesses, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2
theorem verdict_eq (o : Plea) (l : List KeyState) (b : ℕ → Log) :
    verdict o l b = won o l b >>= fun w => pure (w || decide (Found o l)) := by
  obtain ⟨_ | ⟨κ, f⟩, gs⟩ := o
  · simp only [verdict, won, Found]; congr!; exact decide_eq_decide.2 Iff.rfl
  rcases hk : l[κ]? with _ | ⟨cls, s, runs, shown, _ | ⟨pk, T⟩, t⟩ <;> simp only [verdict, won, Found, hk] <;> congr! <;>
    exact decide_eq_decide.2 Iff.rfl
variable (g : (z : Ora) → z.Ans) (o : Plea) (b : ℕ → Log)
theorem fixed_verdict (l : List KeyState) :
    fixed g (verdict o l b) true = if Found o l then 1 else fixed g (won o l b) true := by rw [verdict_eq, fixed_or]
theorem verdict_dead {k : KeyState} (h : k.live = none) : fixed g (verdict o [k] b) true = 0 := by
  obtain ⟨cls, s, runs, shown, _, t⟩ := k
  subst h
  rw [fixed_verdict, if_neg]
  · obtain ⟨_ | ⟨_ | κ, f⟩, gs⟩ := o <;> simp [won, fixed_pure]
  · rintro ⟨⟨_ | j, _⟩, -, k, hk, x, hx, -⟩
    · obtain rfl : _ = k := by simpa using hk
      exact Option.not_mem_none _ hx
    · simp at hk
theorem verdict_nil : fixed g (verdict o [] b) true = 0 := by
  rw [fixed_verdict, if_neg (by simp [Found])]
  obtain ⟨_ | ⟨κ, f⟩, gs⟩ := o <;> simp [won, fixed_pure]
theorem verdict_shown (k : KeyState) (sh : Option (Quotient × Vec 6 Fp)) :
    verdict o [{ k with shown := sh }] b = verdict o [k] b := by
  have e : Found o [{ k with shown := sh }] ↔ Found o [k] :=
    exists_congr fun ⟨j, _⟩ => and_congr_right fun _ => by cases j <;> simp
  obtain ⟨cls, s, runs, shown, live, t⟩ := k
  rw [verdict_eq, verdict_eq, decide_eq_decide.2 e]
  refine congrArg (· >>= _) ?_
  clear e
  obtain ⟨_ | ⟨_ | κ, f⟩, gs⟩ := o <;> rcases live with _ | ⟨pk, T⟩ <;> rfl
theorem fixed_listed (h : (x : Call) → List KeyState → X (x.Reply × List KeyState)) (f : List KeyState → List KeyState) (B : Caller) :
    fixed g (play (pure ((), [], fun _ => [])) (listing h fun x v _ => logged x v) (fun o s => verdict o (f s.1) s.2) B) true =
      val (fun x l => fixed g (h x l)) (fun a l => fixed g (verdict a.1 (f l) a.2) true) (wrap logged (B ()) fun _ => []) [] := by
  rw [fixed_play, fixed_pure, avg_pure]; exact val_listing ..
end Moulin.Proof.Firm.Above
