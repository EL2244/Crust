import Cost.Proof.Join
import Rime.Counted.Proof.Library.Limit
import Rime.Counted.Proof.Library.Programs.Plan
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Library.Programs
open Classical Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)
open Common (Layer)
open Cost.Chain (onto)
open scoped ENNReal
variable {I Q α β γ I' Q' α' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {E : Library} {δ : ℝ≥0∞}

def keeping (E : Library) (e : Z → ℕ × Val) (n : (z : Z) → Val → V z) : Port Z V :=
  ⟨fun z u => u = .inr (e z), fun z a u => a = n z u ∧ u ∈ (E.law (e z).1 (e z).2).support, fun z => E.toll (.inr (e z))⟩
def Routes (E : Library) (W : Port Z V) (route : (z : Z) → Prog Z' V' (V z)) (e : Z' → ℕ × Val) (n : (z : Z') → Val → V' z) (c : Code) : Prop :=
  ∀ z v, W.call z (.inl v) → Sim 0 (keeping E e n) (fun a (y : Val × ℕ) g => W.reply z a y.1 ∧ y.2 + g + 16 ≤ W.fee z) (route z) (run E c v)
def Resends (E : Library) (U' U : Port Q R) (c : Code) : Prop := ∀ x v, U'.call x (.inl v) → ∃ w m, run E c v = pure (w, m) ∧
  U.call x (.inl w) ∧ (∀ r u, U.reply x r u → U'.reply x r u) ∧ m + w.size + U.fee x + 90 ≤ U'.fee x
def fork (c c' : Code) : Code := .pair (.ite (.comp .fst .fst) (.comp c' (.comp .snd .fst)) (.comp .ask (.comp c (.comp .snd .fst)))) .snd
def under (c c' p : Code) : Code := .comp .fst (.comp (.serve p (fork c c')) (.pair .id (.num 0)))
def pieces (M : Reduction) (c c' : Code) : Reduction := ⟨under c c' M.first, under c c' M.ans, under c c' M.host, under c c' M.last⟩
theorem size_pieces (M : Reduction) (c c' : Code) : (pieces M c c').size = M.size + 4 * (c.size + c'.size) + 92 := by
  simp only [pieces, under, fork, Reduction.size, Code.size, Nat.size_zero]; omega
variable {U U' : Port Q' R'} {W : Port Z V} {route : (z : Z) → Prog Z' V' (V z)} {e : Z' → ℕ × Val} {n : (z : Z') → Val → V' z}
  {c c' : Code}
def through (route : (z : Z) → Prog Z' V' (V z)) : (x : Q' ⊕ Z) → Prog (Q' ⊕ Z') (Two R' V') (Two R' V x)
  | .inl x => call (R := Two R' V') (Sum.inl x) | .inr z => (route z).via fun y => call (R := Two R' V') (Sum.inr y)
theorem Sim.own {P : β → γ → ℕ → Prop} {p : Prog Z' V' β} {m : Run γ} (h : Sim δ (keeping E e n) P p m) :
    Sim δ (onto E U 64 e n) P (p.via fun y => call (R := Two R' V') (Sum.inr y)) m := by
  induction h with
  | ret h => exact .ret h
  | ask hc _ ih => exact .ask hc ih
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem fork_hosts (h : Resends E U' U c) (h' : Routes E W route e n c') : Hosts E δ (asking U' W) (onto E U 64 e n)
    (fun k (_ : Unit) _ => k = 0) (fun x s => (·, s) <$> through route x) (fork c c') where
  call
    | .inl x, _, s, t, k, ⟨v, e₁, hc⟩, hk => by
      cases e₁
      obtain ⟨w, m, h1, h2, h3, h4⟩ := h x v hc
      change Sim _ _ _ _ (Prog.bind (Prog.bind (if num 0 = num 0 then _ else _) _) _)
      rw [if_pos rfl]
      change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E c v) _) _) _) _)
      rw [h1]
      exact .ask h2 fun r u hr => .ret ⟨h3 _ _ hr, 0, rfl, by
        simp only [asking, onto, Val.fst, Val.snd]; omega⟩
    | .inr z, _, s, t, k, ⟨v, e₁, hc⟩, hk => by
      cases e₁
      have := Sim.own (U := U) (Sim.port (J₂ := keeping E e n) (δ' := δ) zero_le (fun _ _ h => ⟨h, rfl, fun _ _ => id⟩) (h' z v hc))
      change Sim _ _ _ _ (Prog.bind (Prog.bind (if num 1 = num 0 then _ else _) _) _)
      rw [if_neg (by simp)]
      refine (((this.maps (·, s) _).right' _).right _ ?_)
      rintro _ _ g ⟨_, ⟨a, y, ⟨h1, h2⟩, rfl, rfl⟩, rfl⟩
      exact ⟨h1, 0, rfl, by simp only [asking]; omega⟩
  pass
    | .inl x, _, _, ⟨_, e₁, _⟩ => nomatch e₁
    | .inr x, _, _, ⟨_, e₁, _⟩ => nomatch e₁
theorem serve_unit (g : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β) :
    p.serve (fun x (s : Unit) => (·, s) <$> g x) () = (·, ()) <$> p.via g := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (bind_bind _ _ _).trans ((congrArg _ (funext ih)).trans (bind_bind _ _ _).symm)
theorem Sim.under (h : Resends E U' U c) (h' : Routes E W route e n c') {P : β → Val → ℕ → Prop} {p : Prog (Q' ⊕ Z) (Two R' V) β}
    {b : Code} {v : Val} (H : Sim δ (asking U' W) (fun a (y : Val × ℕ) g => P a y.1 (y.2 + g)) p (run E b v)) :
    Sim δ (onto E U 64 e n) (fun a (y : Val × ℕ) g => ∃ m, P a y.1 m ∧ y.2 + g ≤ m + 8) (p.via (through route)) (run E (Programs.under c c' b) v) := by
  have k := Sim.serve (fork_hosts (δ := δ) h h') H () (num 0) 0 0 rfl
  rw [serve_unit] at k
  have k' := k.left (P' := fun a (z : (Val × ℕ) × Val × ℕ) g => ∃ m, P a z.1.1 m ∧ z.1.2 + z.2.2 + g ≤ m) Prod.fst (by
    rintro a z g ⟨g₁, k', h1, rfl, h2⟩
    exact ⟨_, h1, by omega⟩)
  have e₀ : Prog.bind ((·, ()) <$> p.via (through route)) (fun a => .ret a.1) = p.via (through route) :=
    (bind_bind _ _ _).trans (Sim.bind_ret _)
  rw [e₀] at k'
  change Sim _ _ _ _ (Prog.bind (Prog.bind (run E (.serve b _) (pair v (num 0))) _) _)
  rw [run_serve]
  refine ((k'.right' _).right' _).right _ ?_
  rintro a _ g ⟨_, ⟨y, ⟨m, h1, h2⟩, rfl⟩, rfl⟩
  exact ⟨m, h1, by simp only [Nat.size_zero]; omega⟩
variable {L : Layer I R α I' R' α'} {W : Port L.Z L.V} {route : (z : L.Z) → Prog Z' V' (L.V z)} {ν : (z : Z') → PMF (V' z)}
  {M : Reduction} {o : Q → Bool} {U₀ : Port Q R} {rI : _root_.Cost.Rep I} {rα : _root_.Cost.Rep α} {rI' : _root_.Cost.Rep I'} {rα' : _root_.Cost.Rep α'} {start N : ℕ} {out : α → ℕ} {next : α' → ℕ}
theorem split_first (i) : (split L ν route).first i = (L.first i).via (through route) :=
  congrArg (Prog.via · _) (funext fun x => by cases x <;> rfl)
theorem split_host (x s) : (split L ν route).host x s = (L.host x s).via (through route) :=
  congrArg (Prog.via · _) (funext fun x => by cases x <;> rfl)
theorem split_last (a s) : (split L ν route).last a s = (L.last a s).via (through route) :=
  congrArg (Prog.via · _) (funext fun x => by cases x <;> rfl)
theorem CertTo.split {S : ℕ → ℕ → _root_.Cost.Rep L.σ} (C : CertTo E δ M o N L U₀ (asking U' W) S rI rα rI' rα' start out next)
    (h : Resends E U' U c) (h' : Routes E W route e n c') :
    CertTo E δ (pieces M c c') o N (Programs.split L ν route) { U₀ with fee := fun x => U₀.fee x + 8 } (onto E U 64 e n) S rI rα rI' rα'
      (start + 8) (fun a => out a + 8) next where
  first i w hw := by
    rw [split_first]
    exact (Sim.under h h' (P := fun (y : I × L.σ) w m => rI y.1 w.fst ∧ ∃ k, S 0 k y.2 w.snd ∧ m + k ≤ start) (C.first i w hw)).mono
      fun _ _ _ ⟨_, ⟨a, k, b, d⟩, l⟩ => ⟨a, k, b, by omega⟩
  ans j hj x v s t k hx hc hS := by
    rw [split_host]
    exact (Sim.under h h' (P := fun (y : R x × L.σ) w m => U₀.reply x y.1 w ∧ y.2 = s ∧ m ≤ U₀.fee x)
      (C.ans j hj x v s t k hx hc hS)).mono fun _ _ _ ⟨_, ⟨a, b, d⟩, l⟩ => ⟨a, b, by simp only; omega⟩
  host j hj x v s t k hx hc hS := by
    rw [split_host]
    exact (Sim.under h h'
      (P := fun (y : R x × L.σ) w m => U₀.reply x y.1 w.fst ∧ ∃ k', S (j + 1) k' y.2 w.snd ∧ m + k' ≤ U₀.fee x + k)
      (C.host j hj x v s t k hx hc hS)).mono fun _ _ _ ⟨_, ⟨a, k, b, d⟩, l⟩ => ⟨a, k, b, by simp only; omega⟩
  last j hj a w s t k hw hS := by
    rw [split_last]
    exact (Sim.under h h' (P := fun b w m => rα' b w ∧ m + next b ≤ out a + k) (C.last j hj a w s t k hw hS)).mono
      fun _ _ _ ⟨_, ⟨a, d⟩, l⟩ => ⟨a, by omega⟩
theorem Cert.split {S : ℕ → _root_.Cost.Rep L.σ} (C : Cert E δ M o L U₀ (asking U' W) S rI rα rI' rα' start out next)
    (h : Resends E U' U c) (h' : Routes E W route e n c') :
    Cert E δ (pieces M c c') o (Programs.split L ν route) { U₀ with fee := fun x => U₀.fee x + 8 } (onto E U 64 e n) S rI rα rI' rα'
      (start + 8) (fun a => out a + 8) next :=
  have T : CertTo E δ M o 1 L U₀ (asking U' W) (fun _ => S) rI rα rI' rα' start out next :=
    ⟨C.first, fun _ _ => C.ans, fun _ _ => C.host, fun _ _ => C.last⟩
  have T' := CertTo.split (ν := ν) T h h'
  ⟨T'.first, T'.ans 0 zero_le_one, T'.host 0 zero_lt_one, T'.last 0 zero_le_one⟩
end Rime.Counted.Library.Programs
