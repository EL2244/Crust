import Graupel.Proof.Release.Plan
import Graupel.Proof.SignCoreSwap
open Common.Hop
/-! # Graupel: runs of the ideal signer with the record of released messages -/
noncomputable section
namespace Graupel.Release
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign
open Common (Game)
open scoped ENNReal
variable {Q Z Z' I α β β' γ γ' δ ρ σ κ : Type} {R : Q → Type} {V : Z → Type}

theorem alike_refl (a : Lock.Stage (Vec 5 Fq)) : Sign.Alike a a := by
  cases a
  exacts [trivial, ⟨rfl, rfl, fun _ => rfl⟩, trivial]
/-- The record reads the stage of the attempt up to Alike, and the list of values μ after the call. -/
theorem Freed.next_alike (n : Freed) {t u : Tries β} {t' u' : Tries β'} (h : ∀ τ, Sign.Alike (t.stage τ) (t'.stage τ))
    (m : u.mus = u'.mus) (x : Sign.Call Z γ) : n.next t u x = n.next t' u' x := by
  rcases x with _ | _ | x | x
  · rfl
  · rfl
  all_goals
    have al := h x.τ
    simp only [Freed.next, m]
    cases e : t.stage x.τ <;> cases e' : t'.stage x.τ <;> rw [e, e'] at al <;> first | rfl | exact al.elim | skip
  exact if_congr (by rw [released_iff, released_iff]; dsimp only; rw [← al.1, al.2.1]) rfl rfl
theorem Freed.next_congr (n : Freed) {t u : Tries β} {t' u' : Tries β'} (h : t.stage = t'.stage) (m : u.mus = u'.mus)
    (x : Sign.Call Z γ) : n.next t u x = n.next t' u' x := n.next_alike (fun _ => h ▸ alike_refl _) m x

/-- The rules of the signer for one code, with the record. -/
def serving (c : Sign.Code R V β γ ρ σ) (C : Caps) (pk : PK) (x : Sign.Call Z γ) (s : (Tries β × σ) × Freed) :
    Prog Q R (x.Reply V ρ × (Tries β × σ) × Freed) := (fun r => (r.1, r.2, s.2.next s.1.1 r.2.1 x)) <$> c.serve C pk x s.1
/-- The state with the released values μ as its list. -/
abbrev listed (s : (Tries β × σ) × Freed) : Tries β × σ := ({ s.1.1 with mus := s.2.freed }, s.1.2)
variable (C : Caps) (code : κ → Sign.Code R V β γ ρ σ) (key : κ → PK)
theorem noting_eq (x : Sign.Call Z γ) (s : (κ × Tries β × σ) × Freed) : noting C code key x s =
    (fun r => (r.1, (s.1.1, r.2), s.2.next s.1.2.1 r.2.1 x)) <$> (code s.1.1).serve C (key s.1.1) x s.1.2 := Functor.map_map ..
theorem serve_noting (k : κ) (p : Prog (Sign.Call Z γ) (Sign.Call.Reply V ρ) α) (s : (Tries β × σ) × Freed) :
    p.serve (noting C code key) ((k, s.1), s.2) =
      (fun r => (r.1, (k, r.2.1), r.2.2)) <$> p.serve (serving (code k) C (key k)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (congrArg (· >>= _) (noting_eq ..)).trans ((bind_map_left (m := Prog Q R) ..).trans (Eq.trans ?_
      ((_root_.map_bind (m := Prog Q R) ..).trans (bind_map_left (m := Prog Q R) ..)).symm))
    exact congrArg _ (funext fun r => ih r.1 (r.2, _))
/-- The run of a caller against one code, with the record. -/
def running (c : Sign.Code R V β γ ρ σ) (C : Caps) (pk : PK) (last : α → (Tries β × σ) × Freed → Prog Q R δ)
    (p : Prog (Sign.Call Z γ) (Sign.Call.Reply V ρ) α) (s : Tries β × σ) : Prog Q R δ :=
  p.serve (serving c C pk) (s, .start) >>= fun r => last r.1 r.2
theorem run_noting (last : α → (κ × Tries β × σ) × Freed → Prog Q R δ) (k : κ) (p) (s : Tries β × σ) :
    (Prog.serve (noting C code key) p ((k, s), .start) >>= fun r => last r.1 r.2) =
      running (code k) C (key k) (fun o s => last o ((k, s.1), s.2)) p s :=
  (congrArg (· >>= _) (serve_noting C code key k p (s, .start))).trans (bind_map_left ..)
theorem chance_mean (ν : (z : Q) → PMF (R z)) (law : PMF κ) (i : κ → I) (s : Tries β × σ)
    (last : α → (κ × Tries β × σ) × Freed → Prog Q R Bool) (B) :
    (Game.on ν ((fun k => (i k, (k, s), Freed.start)) <$> sample law) (noting C code key) last).chance B = (avg law fun k =>
      lazy ν (running (code k) C (key k) (fun o s => last o ((k, s.1), s.2)) (B (i k)) s) (fun _ => none) true).toReal := by
  rw [chance_on]
  exact congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => congrArg (lazy ν · _ true) (run_noting ..))))
theorem fixed_serving (g : (z : Q) → R z) (c : Sign.Code R V β γ ρ σ) (pk : PK) (x) (s : (Tries β × σ) × Freed) :
    fixed g (serving c C pk x s) = (fixed g (c.serve C pk x s.1)).map fun r => (r.1, r.2, s.2.next s.1.1 r.2.1 x) := fixed_map ..
theorem fixed_noted (g : (z : Q) → R z) (last : α → (κ × Tries β × σ) × Freed → Prog Q R Bool) (k : κ) (p)
    (s : (Tries β × σ) × Freed) : fixed g (Prog.serve (noting C code key) p ((k, s.1), s.2) >>= fun r => last r.1 r.2) true =
      val (fun x s => fixed g (serving (code k) C (key k) x s)) (fun o s => fixed g (last o ((k, s.1), s.2)) true) p s :=
  (congrArg (fixed g · true) ((congrArg (· >>= _) (serve_noting ..)).trans (bind_map_left ..))).trans
    (fixed_run g _ (fun o s => last o ((k, s.1), s.2)) p s)
end Graupel.Release
