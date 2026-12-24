import Common.Hops.Proof.LawComp
import Common.Hops.Proof.LawVal
import Rime.Proof.Claims
open Common Common.Hop
noncomputable section
namespace Rime.Model
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop (via_bind via_map raise_lower chance_eq chance_on)

namespace Small
variable {I Q Q' Q'' α β σ Z : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
theorem via_call (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem map_same (p : Prog Q R (α × β)) : (fun r => (r.1, r.2)) <$> p = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem via_via (p : Prog Q R α) (g : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → Prog Q'' R'' (R' x)) :
    (p.via g).via h = p.via fun x => (g x).via h := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind h (g x) _).trans (congrArg _ (funext ih))
theorem rename_run (e : Q → Q') (back : (x : Q) → R' (e x) → R x) (A : I → Prog Q R α) (i : I) :
    (rename R' e back).run A i = (A i).via fun x => .ask (e x) fun r => .ret (back x r) := by
  rw [Layer.run, aside_down]
  show (Common.down _ (((A i).serve (rename (I := I) (α := α) R' e back).host ()).bind fun r => .ret r.1) _).bind _ = _
  generalize (fun _ => none : Side Nothing) = T
  induction A i with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext fun r => ih _)
theorem serve_renamed (e : Q → Q') (back : (x : Q) → R' (e x) → R x) (h : (x : Q') → σ → Prog Z V (R' x × σ))
    (p : Prog Q R α) (s : σ) : (p.via fun x => .ask (e x) fun r => .ret (back x r)).serve h s =
    p.serve (fun x s => (fun r => (back x r.1, r.2)) <$> h (e x) s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    refine Eq.trans (congrArg (h (e x) s).bind (funext fun r => ih (back x r.1) r.2)) ?_
    exact (Law.map_bind (fun r => (back x r.1, r.2)) (h (e x) s) fun r => (k r.1).serve _ r.2).symm
theorem chance_rename (Γ : Game I R' α) (e : Q → Q') (back : (x : Q) → R' (e x) → R x) {f h l} (hf : f = raise (Γ.first ()))
    (hh : ∀ x s, h x s = (fun r => (back x r.1, r.2)) <$> raise (Γ.host (e x) s)) (hl : ∀ a s, l a s = raise (Γ.last a s))
    (A : I → Prog Q R α) : (Game.on Γ.ν f h l).chance A = Γ.chance ((rename R' e back).run A) := by
  rw [chance_on, chance_eq, hf, funext₂ hh, funext₂ hl]
  simp only [Game.play, play, rename_run, serve_renamed]
theorem drawless_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Drawless p) (h' : ∀ a, Drawless (f a)) : Drawless (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem drawless_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Drawless (f i)) : Drawless (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact drawless_bind (h 0) fun _ => drawless_bind (ih fun _ => h _) fun _ => trivial
theorem drawless_via {p : Prog Q R α} {g : (x : Q) → Prog Z V (R x)} (h : Drawless p) (h' : ∀ x, Drawless (g x)) :
    Drawless (p.via g) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact drawless_bind (h' x) fun r => ih r (h r)
end Small
open Rime.Model.Small Small

variable {ρ : Row} {W : World ρ.n}
theorem renamed : Renamed := by
  intro ρ W c
  refine ⟨fun B => ?_, fun C => ⟨fun whole B => ?_, fun B => ?_⟩⟩
  · unfold below toTyped
    refine chance_rename (Rime.game (signer ρ W) c) _ _ ?_ ?_ ?_ B
    · exact Small.via_call _
    · rintro (z | y) s
      · rfl
      · exact (Small.via_call _).trans ((map_same _).trans (raise_lower _)).symm
    · exact fun _ _ => Small.via_call _
  · unfold below toBytes
    refine chance_rename (Whole.game C whole (Rime.game (signer ρ W) c).last) _ _ ?_ ?_ ?_ B
    · exact (raise_lower _).symm
    · rintro ((z | z) | y) s
      · rfl
      · rfl
      · exact ((map_same _).trans (raise_lower _)).symm
    · exact fun _ _ => (raise_lower _).symm
  · have twice {β : Type} (p : X (signer ρ W) β) :
        p.via (both C).text = raise (lower ((raise (lower (p.via C.text))).via (Wide.bytes C))) := by
      rw [raise_lower, raise_lower, Small.via_via]; rfl
    unfold below toBoth
    refine chance_rename (Wide.both C (Rime.game (signer ρ W) c).last) _ _ ?_ ?_ ?_ B
    · exact twice _
    · rintro ((z | z) | y) s
      · rfl
      · rfl
      · exact (twice _).trans (map_same _).symm
    · exact fun _ _ => twice _

theorem hosts : Host := by
  refine fun ρ W => ⟨fun x k least weak o => ⟨o, id, fun _ => rfl⟩, fun w _ => ⟨fun whole x k least weak o => ?_, fun x k least weak o => ?_⟩⟩
  · rcases o with y | rho
    · exact ⟨.o y, Whole.shown _ whole y, fun _ => rfl⟩
    · exact ⟨.a rho, id, fun _ => rfl⟩
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ => rfl⟩
    · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩

theorem Small.text_drawless (C : Whole.Coding (signer ρ W)) (z) : Drawless (C.text z) := by cases z <;> exact fun _ => trivial
theorem Small.bytes_drawless (C : Whole.Coding (signer ρ W)) (z) : Drawless (Wide.bytes C z) := by
  cases z
  · exact fun _ => trivial
  · exact drawless_each fun _ => drawless_each fun _ _ => trivial
theorem Small.hash_countable (L : ℕ) (z : Whole.Hash) : Countable (z.Ans L) := by cases z <;> infer_instance
theorem Small.ora_countable (z : Ora (signer ρ W)) : Countable z.Ans := by
  rcases z with x | _ | x | _
  · cases x
    case draw x => cases x <;> infer_instance
    case dealDraw x => cases x <;> infer_instance
    all_goals infer_instance
  · infer_instance
  · show Countable (Masked.Point.Ans x)
    cases x <;> infer_instance
  · infer_instance
theorem steadies : Steadies := by
  refine fun ρ W => ⟨⟨ora_countable, fun _ _ => trivial, fun _ _ => trivial⟩, fun w _ => ⟨fun whole =>
    ⟨hash_countable _, ?_, text_drawless _⟩, ?_, ?_, fun z => drawless_via (text_drawless _ z) (bytes_drawless _)⟩⟩
  · rintro (_ | _) <;> exact fun _ => trivial
  · rintro (_ | z)
    · exact inferInstanceAs (Countable Wide.Stream)
    · exact hash_countable _ z
  · rintro (_ | _) <;> exact fun _ => trivial
end Rime.Model
