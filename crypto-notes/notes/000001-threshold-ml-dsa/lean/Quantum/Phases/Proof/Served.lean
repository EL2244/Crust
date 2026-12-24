import Quantum.Phases.Proof.Tell
import Quantum.Phases.Proof.Points
/-! # A tree served by a host is a tree under a handler that holds the host's state

The handler-level form is what the induction of Squared reads. -/
noncomputable section
namespace Quantum.Phases
open Classical Common Matrix Puncture
open Textbook (M)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V) (h : (x : Q) → σ → Prog G RG (R x × σ))
/-- The handler that runs the host on the environment, with the state of both. -/
def han (x : Q) (se : σ × ε) : PMF (R x × (σ × ε)) := (lawWith E (h x se.1) se.2).map fun r => (r.1.1, (r.1.2, r.2))
/-- The values of routines under the host and the environment. -/
def valH (se : σ × ε) (f : Prog Q R S.V) : S.V := val se.2 (Prod.fst <$> f.serve h se.1)
theorem tsum_map_mul {γ δ : Type} (p : PMF γ) (g : γ → δ) (F : δ → ℝ≥0∞) : ∑' y, p.map g y * F y = ∑' x, p x * F (g x) := by
  rw [PMF.map, tsum_bind_mul']; exact tsum_congr fun x => congrArg _ (tsum_pure_mul' _ _)
theorem form_served (t : Tree S Q R β) (φ : β → ℝ≥0∞) (ψ) (s : σ) (e : ε) :
    t.form (han E h) (valH val h) (fun y => φ y.1) ψ (s, e) = fm E val (t.serve h (fun a _ => .ret a) s) φ ψ e := by
  induction t generalizing ψ s e with
  | ret a => rfl
  | draw p k ih => simp only [Tree.form, Tree.serve, fm_draw, ih]
  | ask x k ih =>
    simp only [Tree.form, Tree.serve, fm_after, han, tsum_map_mul]
    exact tsum_congr fun r => by rw [ih]
  | act m op k ih => simp only [Tree.form, Tree.serve, fm_act, ih]
  | layer l f k ih => simp only [Tree.form, Tree.serve, fm_layer, ih]; rfl

section
variable (ans : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)) (halt : ℕ → σ → Q → Prop) (cut touch quit : Q → Prop) (P : ℕ)
/-- A call of the phased run with its phase, its bit, and whether it is classical. -/
abbrev Tagged (Q : Type) := ℕ × Bool × Bool × Q
/-- Its reply, or none when a classical call is in halt. -/
abbrev Tagged.Reply (R : Q → Type) (c : Tagged Q) := Option (R c.2.2.2)
/-- A routine whose calls carry a phase and a bit. -/
def tagRoutine (n : ℕ) (b : Bool) : Prog Q R S.V → Prog (Tagged Q) (Tagged.Reply R) S.V
  | .ret v => .ret v
  | .draw p k => .draw p fun a => tagRoutine n b (k a)
  | .ask x k => .ask (n, b, false, x) fun r => r.elim (.ret 0) fun r => tagRoutine n b (k r)
/-- The phased run before its host: it calls a host that knows the phase, and the bit of each slot. A classical call
whose reply is none reads the bit. -/
def phasedH : Tree S Q R α → ℕ → Bool → Tree (twin S) (Tagged Q) (Tagged.Reply R) Bool
  | .ret _, _, _ => .act 1 readBit fun o => .ret (o = 1)
  | .draw p k, n, fr => .draw p fun b => phasedH (k b) n fr
  | .ask x k, n, fr =>
      if cut x ∧ fr = true ∧ n = P then .act 1 readBit fun o => .ret (o = 1)
      else if quit x then .ret false
      else .ask (n, false, true, x) fun r => r.elim (.act 1 readBit fun o => .ret (o = 1)) fun r =>
        phasedH (k r) (if cut x ∧ fr = true then n + 1 else n) (if cut x ∧ fr = true then false else fr || decide (touch x))
  | .act m op k, n, fr => .act m (fun o => Unrolled.widen apart (op o)) fun o => phasedH (k o) n fr
  | .layer l f k, n, _ => .layer l (fun xb => tagRoutine n xb.2 (f xb.1)) (phasedH k n true)
/-- The host of the tagged calls. -/
def hostOf (c : Tagged Q) (s : σ) : Prog G RG (Tagged.Reply R c × σ) :=
  if c.2.2.1 = true ∧ halt c.1 s c.2.2.2 then .ret (none, s) else (fun r => (some r.1, r.2)) <$> ans c.1 c.2.1 c.2.2.2 s
theorem tag_serve (n : ℕ) (b : Bool) (f : Prog Q R S.V) (s : σ) :
    Prod.fst <$> (tagRoutine n b f).serve (hostOf ans halt) s = Prod.fst <$> f.serve (ans n b) s := by
  induction f generalizing s with
  | ret v => rfl
  | draw p k ih => simp only [tagRoutine, Prog.serve]; exact congrArg (Prog.draw p) (funext fun a => ih a s)
  | ask x k ih =>
    simp only [tagRoutine, Prog.serve, hostOf, Bool.false_eq_true, false_and, if_false]
    rw [Law.map_eq, Law.map_eq, Prog.bind_assoc, Prog.bind_assoc, Law.map_eq, Prog.bind_assoc]
    congr 1; funext r
    simp only [Prog.bind, Option.elim]
    rw [← Law.map_eq, ← Law.map_eq]; exact ih r.1 r.2
/-- Serving the tagged run gives the phased run. -/
theorem phasedH_serve (t : Tree S Q R α) :
    ∀ n fr s, (phasedH cut touch quit P t n fr).serve (hostOf ans halt) (fun a _ => .ret a) s =
      phased ans halt cut touch quit P t s n fr := by
  induction t with
  | ret a => intro n fr s; rfl
  | draw p k ih => intro n fr s; simp only [phasedH, phased, Tree.serve]; exact congrArg (Tree.draw p) (funext fun b => ih b n fr s)
  | ask x k ih =>
    intro n fr s
    rw [phasedH, phased]
    by_cases c1 : cut x ∧ fr = true ∧ n = P
    · rw [if_pos c1, if_pos c1]; rfl
    rw [if_neg c1, if_neg c1]
    by_cases c2 : quit x
    · rw [if_pos c2, if_pos c2]; rfl
    rw [if_neg c2, if_neg c2]
    by_cases hh : halt n s x
    · rw [if_pos hh]
      show after (hostOf ans halt (n, false, true, x) s) _ = _
      simp only [hostOf]
      rw [if_pos ⟨trivial, hh⟩]; rfl
    · rw [if_neg hh]
      show after (hostOf ans halt (n, false, true, x) s) _ = _
      simp only [hostOf]
      rw [if_neg (fun w => hh w.2), after_map]
      congr 1; funext r; exact ih r.1 _ _ r.2
  | act m op k ih => intro n fr s; simp only [phasedH, phased, Tree.serve]; exact congrArg (Tree.act m _) (funext fun o => ih o n fr s)
  | layer l f k ih =>
    intro n fr s
    simp only [phasedH, phased, Tree.serve, ih]
    congr 1; funext xb; exact tag_serve (S := twin S) ans halt n xb.2 (f xb.1) s
end

section
variable (ans : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)) (halt : ℕ → σ → Q → Prop) (cut touch quit : Q → Prop) (P : ℕ)
theorem calls_phased (hh : ∀ m x s, Law.Calls (fun _ => true) (ans m false x s) 1) (t : Tree S Q R α) (s m fr) {N}
    (c : Law.Calls (fun _ => true) t.skel N) : Law.Calls (fun _ => true) (phased ans halt cut touch quit P t s m fr).skel N := by
  induction t generalizing s m fr N with
  | ret a => exact fun _ _ => trivial
  | draw p k ih => exact fun b hb => ih b s m fr (c b hb)
  | ask x k ih =>
    rw [phased]
    by_cases c1 : cut x ∧ fr = true ∧ m = P
    · rw [if_pos c1]; exact fun _ _ => trivial
    by_cases c2 : quit x
    · rw [if_neg c1, if_pos c2]; trivial
    by_cases c3 : halt m s x
    · rw [if_neg c1, if_neg c2, if_pos c3]; exact fun _ _ => trivial
    rw [if_neg c1, if_neg c2, if_neg c3, skel_after]
    exact Law.calls_bind.2 (Law.spends_of_calls (hh m x s) c.1 fun r n u => Law.calls_mono (ih r.1 r.2 _ _ (c.2 _)) u)
  | act m' op k ih => exact fun o ho => ih o s m fr (c o ho)
  | layer l f k ih => exact ih s m true c
theorem caps_phased {t : Tree S Q R α} {c ok ok' q d n} (ht : t.Caps c ok q d n)
    (hok : ∀ f s m b, ok f → ok' (Prod.fst <$> f.serve (ans m b) s)) (s m fr) :
    (phased ans halt cut touch quit P t s m fr).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n m fr with
  | ret a => exact ⟨by convert read_keeps, fun _ => trivial⟩
  | draw p k ih => exact fun b hb => ih b (ht b hb) s m fr
  | ask x k ih =>
    rw [phased]; split_ifs
    · exact ⟨by convert read_keeps, fun _ => trivial⟩
    · trivial
    · exact ⟨by convert read_keeps, fun _ => trivial⟩
    · exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2 _ _
    · exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2 _ _
  | act m' op k ih => exact ⟨Unrolled.widen_keeps apart ht.1, fun i => ih i (ht.2 i) s m fr⟩
  | layer l f k ih => exact ⟨fun xb => hok _ s m xb.2 (ht.1 xb.1), ht.2.1, ht.2.2.1, ih ht.2.2.2 s m true⟩
end

section
variable (cut touch quit : Q → Prop) (P : ℕ)
theorem caps_phasedH {t : Tree S Q R α} {c ok q d n} (ht : t.Caps c ok q d n) (m fr) :
    (phasedH cut touch quit P t m fr).Caps (fun y => c y.2.2.2) (fun f₂ => ∃ n' b f, f₂ = tagRoutine (S := twin S) n' b f ∧ ok f) q d n := by
  induction t generalizing q d n m fr with
  | ret a => exact ⟨by convert read_keeps, fun _ => trivial⟩
  | draw p k ih => exact fun b hb => ih b (ht b hb) m fr
  | ask x k ih =>
    rw [phasedH]; split_ifs
    · exact ⟨by convert read_keeps, fun _ => trivial⟩
    · trivial
    all_goals
      refine ⟨ht.1, fun r => ?_⟩
      cases r with
      | none => exact ⟨by convert read_keeps, fun _ => trivial⟩
      | some r => exact ih r (ht.2 r) _ _
  | act m' op k ih => exact ⟨Unrolled.widen_keeps apart ht.1, fun i => ih i (ht.2 i) m fr⟩
  | layer l f k ih => exact ⟨fun xb => ⟨m, xb.2, f xb.1, rfl, ht.1 xb.1⟩, ht.2.1, ht.2.2.1, ih ht.2.2.2 m true⟩
end
end Quantum.Phases
