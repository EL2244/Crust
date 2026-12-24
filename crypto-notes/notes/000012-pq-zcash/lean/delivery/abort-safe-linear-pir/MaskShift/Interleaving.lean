import MaskShift.Main
import MaskShift.AnyRoot
/-! n sessions with one server, interleaved by any fixed schedule. -/
set_option linter.unusedSectionVars false
open Finset Function
noncomputable section
namespace MaskShift
open Law
/-- the three moves of client i: upload, shift, verdict -/
inductive Ev (n : ℕ) | start (i : Fin n) | shift (i : Fin n) | fin (i : Fin n)
def Ev.who {n} : Ev n → Fin n | start i => i | shift i => i | fin i => i
/-- in the schedule l, client i moves three times, in order -/
structure Split {n} (l : List (Ev n)) (i : Fin n) where
  (l0 l1 l2 l3 : List (Ev n))
  eq : l = l0 ++ .start i :: (l1 ++ .shift i :: (l2 ++ .fin i :: l3))
  free : (∀ e ∈ l0, e.who ≠ i) ∧ (∀ e ∈ l1, e.who ≠ i) ∧ (∀ e ∈ l2, e.who ≠ i) ∧ ∀ e ∈ l3, e.who ≠ i
variable (n : ℕ) (F : Type) [Field F] (G G' M Y Y' Pp Mg S C A Vw Tr O : Type) [AddCommGroup G] [Module F G] [AddCommGroup M] [Module F M] [AddCommGroup Y] [Module F Y]
  [Fintype G] [Fintype G'] [Fintype M] [Fintype Y] [DecidableEq Y] [Fintype Y'] [Fintype Pp] [Fintype Mg] [Fintype S] [Fintype A]
/-- Public parameters are drawn once, from pp, for the server and all clients. The clients share gen, dec, rho, Lm, Lam and acc. The server has one state in A for all sessions. It moves after each message of a client (up, mid, told),
    and what it sends, the needs and the advice are read from its state. -/
structure Many where
  pp : Law Pp
  gen : Pp → Law (Mg × S × G)
  dec : S → C → Y
  ρ : Law G'
  Lm : G' → M →ₗ[F] G
  Λ : M → Y' → Y
  acc : Vw → Tr → G × Y → G' × Y' → Bool
  init : Pp → Law A
  up : Fin n → A → Mg → Law A
  mid : Fin n → A → G' × G → Law A
  told : Fin n → A → Option O → Law A
  bit : A → Bool
  vw : Fin n → A → Vw
  y : Fin n → A → C
  need : Fin n → A → Need F G
  out : Fin n → A → Y → O
  reply : Fin n → A → Y × Y'
  tr : Fin n → A → Tr
  has : Fin n → A → Prop
  tab : Fin n → A → G →ₗ[F] Y
  tab' : Fin n → A → G' → Y'
  pred : Fin n → A → G' × G → Y × Y' × A → Bool
/-- a client's memory: what Gen gave, the server's state at the shift, and (r', delta, mu) -/
abbrev Mem (G G' M Mg S A : Type) := (Mg × S × G) × A × (G' × G) × M
variable {n F G G' M Y Y' Pp Mg S C A Vw Tr O}
namespace Many
variable (X : Many n F G G' M Y Y' Pp Mg S C A Vw Tr O) (c : Fin n → Bool)
def shift (i : Fin n) (b : Bool) (σ : A) (r : G) : Law ((G' × G) × M) := if b then X.ρ.bind fun r' => (unif (X.need i σ).G0).bind fun f => (unif M).map fun μ =>
  ((r', (X.need i σ).f0 + f - r - X.Lm r' μ), μ) else (ideal X.ρ G).map (·, 0)
def verdict (i : Fin n) (b : Bool) (k : Mem G G' M Mg S A) (a : A) : Option O :=
  let R := (X.reply i a).1 + X.dec k.1.2.1 (X.y i k.2.1)
  if X.acc (X.vw i k.2.1) (X.tr i a) (k.1.2.2 + k.2.2.1.2, R) (k.2.2.1.1, (X.reply i a).2) then
    some (if b then X.out i k.2.1 (R + X.Λ k.2.2.2 (X.reply i a).2) else X.out i k.2.1 (X.tab i k.2.1 (X.need i k.2.1).f0)) else none
/-- one move; client i is real if c i, and ideal otherwise -/
def ev (p : Pp) : Ev n → A × (Fin n → Mem G G' M Mg S A) → Law (A × (Fin n → Mem G G' M Mg S A))
  | .start i, w => (X.gen p).bind fun x => (X.up i w.1 x.1).map (·, update w.2 i (x, (w.2 i).2))
  | .shift i, w => (X.shift i (c i) w.1 (w.2 i).1.2.2).bind fun v => (X.mid i w.1 v.1).map (·, update w.2 i ((w.2 i).1, w.1, v))
  | .fin i, w => (X.told i w.1 (X.verdict i (c i) (w.2 i) w.1)).map (·, w.2)
def run (p : Pp) : List (Ev n) → A × (Fin n → Mem G G' M Mg S A) → Law (A × (Fin n → Mem G G' M Mg S A))
  | [], w => .pure w
  | e :: l, w => (X.ev c p e w).bind (run p l)
variable (k0 : Fin n → Mem G G' M Mg S A)
/-- the server's output after the schedule l; k0 is what the clients' memories hold at first -/
def game (l : List (Ev n)) : Law Bool := X.pp.bind fun p => (X.init p).bind fun a => (X.run c p l (a, k0)).map fun w => X.bit w.1
/-- session i, with all other clients inside the adversary; the parameters are part of what its box makes public -/
def sess {l : List (Ev n)} {i : Fin n} (s : Split l i) :
    Sess F G G' M Y Y' (Pp × Mg) S C (Pp × A × (Fin n → Mem G G' M Mg S A)) (Pp × A × (Fin n → Mem G G' M Mg S A)) Vw Tr O where
  gen := X.pp.bind fun p => (X.gen p).map fun x => ((p, x.1), x.2)
  dec := X.dec
  ρ := X.ρ
  Lm := X.Lm
  Λ := X.Λ
  acc := X.acc
  a1 m := (X.init m.1).bind fun a => (X.run c m.1 s.l0 (a, k0)).bind fun w => (X.up i w.1 m.2).bind fun a => (X.run c m.1 s.l1 (a, w.2)).map (m.1, ·)
  vw σ := X.vw i σ.2.1
  y σ := X.y i σ.2.1
  need σ := X.need i σ.2.1
  out σ := X.out i σ.2.1
  a2 σ v := (X.mid i σ.2.1 v).bind fun a => (X.run c σ.1 s.l2 (a, σ.2.2)).map fun w => ((X.reply i w.1).1, (X.reply i w.1).2, σ.1, w)
  tr w := X.tr i w.2.1
  a3 w o := (X.told i w.2.1 o).bind fun a => (X.run c w.1 s.l3 (a, w.2.2)).map fun w => X.bit w.1
  has σ := X.has i σ.2.1
  tab σ := X.tab i σ.2.1
  tab' σ := X.tab' i σ.2.1
  pred σ v z := X.pred i σ.2.1 v (z.1, z.2.1, z.2.2.2.1)
theorem run_append (p l l') (w f) : (X.run c p (l ++ l') w).E f = (X.run c p l w).E fun w => (X.run c p l' w).E f := by
  induction l generalizing w with
  | nil => simp [run]
  | cons e l ih => simp only [List.cons_append, run, E_bind, ih]
/-- moves of other clients neither read nor write the memory and the mode of client i -/
theorem frame {i l} (h : ∀ e ∈ l, e.who ≠ i) (b p a k x f) : (X.run (update c i b) p l (a, update k i x)).E f = (X.run c p l (a, k)).E fun w => f (w.1, update w.2 i x) := by
  induction l generalizing a k with
  | nil => simp [run]
  | cons e l ih =>
    have n := h e (.head _); have ih := ih fun e m => h e (.tail _ m)
    cases e <;> simp only [Ev.who] at n <;> simp only [run, ev, E_bind, E_map, update_of_ne n, update_comm n.symm, ih]
theorem link {l i} (s : Split l i) (b) : ((X.sess c k0 s).view b).p = (X.game (update c i b) k0 l).p := by
  have f0 := fun p a f => X.frame c s.free.1 b p a k0 (k0 i) f
  simp only [update_eq_self] at f0
  conv_rhs => rw [s.eq]
  simp only [game, Law.p, E_bind, E_map, run_append, run, ev, f0, update_idem, update_self]
  simp only [X.frame c s.free.2.1, update_idem, update_self]
  simp only [X.frame c s.free.2.2.1, update_idem, update_self]
  simp only [X.frame c s.free.2.2.2]
  simp only [Sess.view, Sess.run, E_bind, E_map, sess]
  congr 1; funext p; rw [E_comm]; congr 1; funext a; rw [E_comm]; rfl
/-- Theorem 1 for n sessions: all clients real against all clients ideal -/
theorem safe {l ε lam ν} (s : ∀ i, Split l i) (h : ∀ i, (X.sess (i < ·) k0 (s i)).Ok ε lam ν) :
    |(X.game (fun _ => true) k0 l).p - (X.game (fun _ => false) k0 l).p| ≤ n * (2 * ε + √(lam ^ 2 + 8 * ε) + 2 * ν) ∧
    |(X.game (fun _ => true) k0 l).p - (X.game (fun _ => false) k0 l).p| ≤
      n * (2 * ε + 2 * ν) + √(2 * n * (∑ i, (X.sess (i < ·) k0 (s i)).abort false + n * ν) * (lam ^ 2 + 8 * ε)) := by
  have := hybrids (H := fun k => (X.game (fun j => decide (k ≤ j.1)) k0 l).p) h fun i => by
    rw [link, link]
    constructor <;> congr 2 <;> funext j <;> by_cases e : j = i
    · subst e; simp
    · have := Fin.val_ne_of_ne e; rw [update_of_ne e, decide_eq_decide, Fin.lt_def]; omega
    · subst e; simp
    · rw [update_of_ne e, decide_eq_decide, Fin.lt_def]; omega
  simpa [fun j : Fin n => not_le.2 j.2] using this
end Many
/-- a schedule in which two sessions overlap -/
example : ∀ i, Split [.start 0, .start 1, .shift 1, .shift 0, .fin 0, .fin (1 : Fin 2)] i := fun
  | 0 => ⟨[], [.start 1, .shift 1], [], [.fin 1], rfl, by simp [Ev.who]⟩
  | 1 => ⟨[.start 0], [], [.shift 0, .fin 0], [], rfl, by simp [Ev.who]⟩
open Classical in
set_option synthInstance.maxSize 512 in
/-- The hypotheses hold together: an ideal box, family (a), and clients that compare with the table tau itself,
read from the server's state at the shift, so that it may depend on the parameters. Any server, needs and schedule. -/
theorem Many.ideal_safe {F I J V Y : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup Y] [Module F Y] [Fintype Y] (τ : A → V →ₗ[F] Y) (X : Many n F (I → V) (J → V) (I → J → F) (I → Y) (J → Y) Pp Unit (I → V) C A A Tr O)
    (box : X.gen = fun _ => idealBox _) (fam : X.ρ = unif _ ∧ X.Lm = mixA F I ∧ X.Λ = fun μ R => mixA F I R μ)
    (vw : X.vw = fun _ σ => σ) (acc : X.acc = fun σ _ a b => decide (a.2 = (τ σ).compLeft I a.1 ∧ b.2 = (τ σ).compLeft J b.1))
    (adv : X.has = (fun _ _ => True) ∧ X.tab = (fun _ σ => (τ σ).compLeft I) ∧ X.tab' = (fun _ σ r => (τ σ).compLeft J r) ∧ X.pred = fun _ σ v z => decide (z.2.1 = (τ σ).compLeft J v.1))
    (fits : ∀ i a, ∀ f ∈ (X.need i a).G0, X.out i a ((τ a).compLeft I ((X.need i a).f0 + f)) = X.out i a ((τ a).compLeft I (X.need i a).f0)) (k0) {l} (s : ∀ i, Split l i) :
    |(X.game (fun _ => true) k0 l).p - (X.game (fun _ => false) k0 l).p| ≤ n * √((Fintype.card F : ℝ)⁻¹ ^ Fintype.card J) := by
  have hd : ∀ c i B, Hides (X.sess c k0 (s i)).gen 0 B := fun c i B => by simp [Hides, Many.sess, box, idealBox]
  have := (X.safe k0 (ε := 0) (ν := 0) (lam := √((Fintype.card F : ℝ)⁻¹ ^ Fintype.card J)) s fun i =>
    ⟨⟨fun c => E_le _ fun ω => (ind_neg (by simp [Many.sess, Sess.pass, Sess.good, vw, acc, adv])).le, by simp [Many.sess, adv], fun _ _ r μ => by simp only [Many.sess, adv, fam, commA],
      fun σ _ f m => by simpa only [Many.sess, Sess.want, adv] using fits i σ.2.1 f m⟩,
      fun σ => by rw [Real.sq_sqrt (by positivity)]; simp only [Many.sess, fam]; exact biasA _, fun _ => hd .., hd .., fun _ => hd ..⟩).1
  rw [Real.sq_sqrt (by positivity)] at this; simpa using this
end MaskShift
#print axioms MaskShift.Many.link
#print axioms MaskShift.Many.safe
#print axioms MaskShift.Many.ideal_safe
