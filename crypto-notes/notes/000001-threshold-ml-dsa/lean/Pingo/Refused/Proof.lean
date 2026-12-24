import Pingo.Refused.Statement
import Pingo.Main
import Pingo.Rate.Main
import Common.Threshold.Refused.Proof.Swapped
/-! # Pingo does not read the old committee of a command to reshare -/
noncomputable section
namespace Pingo.Refused.Proof
open Common Common.Threshold Common.Threshold.Refused Common.Threshold.Refused.Proof Function
section
variable {τ : Types} {O α σ : Type} {RO : O → Type} {S : Scheme τ O RO}
/-- The move that the swap makes. -/
def moved : Move S → Move S | .step i run x => .step i run (voided x) | x => x
theorem weighs_swap {w : Move S → ℕ} (k : ∀ x, w (moved x) = w x) {p : Common.Prog (Move S) Move.Reply α} {n} (u : Weighs w p n) :
    Weighs w (Prod.fst <$> p.serve swapHost ()) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (u b hb)
  | ask x f ih =>
    have := k x
    rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
    case step => exact ⟨(le_of_eq this).trans u.1, fun r => by have := ih r (u.2 r); rwa [← k] at this⟩
    all_goals exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem tallies_swap {w : Move S → σ → ℕ × σ} (φ : σ → σ) (k : ∀ x s, w (moved x) (φ s) = ((w x s).1, φ (w x s).2))
    {p : Common.Prog (Move S) Move.Reply α} {s n} (u : Tallies w p s n) : Tallies w (Prod.fst <$> p.serve swapHost ()) (φ s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (u b hb)
  | ask x f ih =>
    have e := k x s
    have key : (w (moved x) (φ s)).1 ≤ n ∧ ∀ r, Tallies w (Prod.fst <$> (f r).serve swapHost ()) (w (moved x) (φ s)).2
        (n - (w (moved x) (φ s)).1) := by rw [e]; exact ⟨u.1, fun r => ih r (u.2 r)⟩
    rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> exact key
end
variable {Γ : Family}
/-- The record of first commands, with void holdings. -/
def blank (s : Named Γ) : Named Γ := (fun i n => (s.1 i n).map fun
  | .reshare h new aux => .reshare ⟨h.key, 1, ∅, h.com.label⟩ new aux | t => t, s.2)
theorem naming_moved (x : Move (scheme Γ)) (s) : naming (moved x) (blank s) = ((naming x s).1, blank (naming x s).2) := by
  rcases x with z | ⟨i, n, t | y⟩ | i | ⟨c, x⟩
  case step.inl =>
    have (t' : Command (types Γ)) (e : voided (S := scheme Γ) (.inl t) = .inl t') (e' : (blank (update s.1 i (update (s.1 i) n (some t)), s.2)).1 =
        update (blank s).1 i (update ((blank s).1 i) n (some t'))) :
        naming (moved (.step i n (.inl t))) (blank s) = ((naming (.step i n (.inl t)) s).1, blank (naming (.step i n (.inl t)) s).2) := by
      simp only [moved, e, naming]
      by_cases c : s.1 i n = none
      · rw [if_pos c, if_pos (by simp [blank, c]), ← e']; rfl
      · rw [if_neg c, if_neg (by simpa [blank] using c)]
    cases t <;> refine this _ rfl (funext fun j => funext fun m => ?_) <;> by_cases a : j = i <;> by_cases b : m = n <;>
      simp [blank, a, b]
  case step.inr =>
    cases y
    case coins list =>
      simp only [moved, voided, naming, blank]
      rcases e : s.1 i n with _ | (_ | _ | _ | _ | (_ | L)) <;> simp
    all_goals rfl
  all_goals rfl
theorem deaf : (Model.static (S := scheme Γ) fun _ => Γ.row.f).Deaf :=
  static_deaf fun _ _ x => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem deafWhole (κ : Arith Γ) : (Model.static (S := whole κ) fun _ => Γ.row.f).Deaf :=
  static_deaf fun _ _ x => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem holds {N : Budget} {A : Adversary (scheme Γ) (Forgery (types Γ))} (u : N.Holds A) : N.Holds ((scheme Γ).swap.run A) := fun v => by
  obtain ⟨a, b, c, d, e, f, g⟩ := u v
  refine ⟨swap_law (fun _ _ _ => rfl) a, swap_law (fun _ _ _ => rfl) b, swap_law (fun _ _ x => ?_) c, weighs_swap (fun x => ?_) d,
    tallies_swap blank naming_moved e, swap_law (fun _ _ x => ?_) f, swap_law (fun _ _ x => ?_) g⟩
  case refine_2 => rcases x with _ | ⟨_, _, (_ | _ | _ | _ | _) | _⟩ | _ | _ <;> rfl
  all_goals rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem covers {κ : Arith Γ} {N : Budget} {A : Adversary (whole κ) (Forgery (types Γ))} (u : N.Covers A) :
    N.Covers ((whole κ).swap.run A) := fun v => by
  obtain ⟨a, b, c, d, e, f, g⟩ := u v
  refine ⟨swap_law (fun _ _ _ => rfl) a, swap_law (fun _ _ _ => rfl) b, swap_law (fun _ _ x => ?_) c, weighs_swap (fun x => ?_) d,
    tallies_swap blank (fun x s => ?_) e, swap_law (fun _ _ x => ?_) f, swap_law (fun _ _ x => ?_) g⟩
  case refine_2 => rcases x with _ | ⟨_, _, (_ | _ | _ | _ | _) | _⟩ | _ | _ <;> rfl
  case refine_3 =>
    rcases x with _ | ⟨i, n, x⟩ | _ | _
    case step =>
      have := naming_moved (.step i n (x.map id (·.plain))) s
      rcases x with (_ | _ | _ | _ | _) | _ <;> exact this
    all_goals rfl
  all_goals rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
section
variable {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} {plain : S.In → In Γ} {desk : S.State → Desk Γ} {M : Model S} {α : Type}
theorem bindings_moved (d) (i run x r) : Contents.bindings S plain d (.step i run (voided x)) r = Contents.bindings S plain d (.step i run x) r := by
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem noting_answer (ok : M.Deaf) (x) (g : Config S) (B) :
    (swapHost x ()).serve (noting M.answer fun x a g => Contents.bindings S plain (fun i => desk (g.state i)) x a) ({ g with log := g.log.voided }, B) =
    (fun r => ((r.1, ()), { r.2.1 with log := r.2.1.log.voided }, r.2.2)) <$>
      noting M.answer (fun x a g => Contents.bindings S plain (fun i => desk (g.state i)) x a) x (g, B) := by
  have := swap_answer ok x g
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> simp only [swapHost, Scheme.swap, serve_map, serve_call] at this ⊢ <;>
    have := congrArg (fun p => (fun r => (r.1.1, r.2)) <$> p) this <;> simp only [Functor.map_map, id_map'] at this <;>
    simp only [noting, this, Functor.map_map, bindings_moved]
theorem noting_serve (ok : M.Deaf) (p : Common.Prog (Move S) Move.Reply α) (g : Config S) (B) :
    (p.serve swapHost ()).serve (noting M.answer fun x a g => Contents.bindings S plain (fun i => desk (g.state i)) x a) ({ g with log := g.log.voided }, B) =
    (fun r => ((r.1, ()), { r.2.1 with log := r.2.1.log.voided }, r.2.2)) <$>
      p.serve (noting M.answer fun x a g => Contents.bindings S plain (fun i => desk (g.state i)) x a) (g, B) := by
  induction p using Prog.induction_do generalizing g B with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, noting_answer ok, bind_map_left, _root_.map_bind, ih]
theorem game_eq (ok : (Model.static (S := S) fun _ => Γ.row.f).Deaf) (C A) :
    game S plain desk C A = Contents.game S plain desk C (S.swap.run A) := by
  unfold game Contents.game
  refine congrArg (S.setup >>= ·) (funext fun d => ?_)
  have := noting_serve (plain := plain) (desk := desk) ok (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none))
    ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ ∅
  rw [voided_start] at this
  dsimp only
  rw [swap_run, serve_map, this, bind_map_left, bind_map_left]
end
theorem strict_eq (C A) : strict Γ C A = Pingo.forgery Γ C ((scheme Γ).swap.run A) := swap_exact _ _ _ _ _ _ deaf ..
theorem whole_eq (κ : Arith Γ) (C A) : strictWhole κ C A = Contents.wholeForgery Γ κ C ((whole κ).swap.run A) :=
  congrArg κ.rom.Pr (game_eq (deafWhole κ) C A)
theorem meets : Meets := fun _ C _ =>
  ⟨⟨deaf, fun A => ⟨strict_eq C A, congrArg (rom _).Pr (game_eq deaf C A), holds⟩⟩,
    fun κ => ⟨deafWhole κ, fun A => ⟨swap_exact _ _ _ _ _ _ (deafWhole κ) .., whole_eq κ C A, covers⟩⟩⟩
theorem stricter : Stricter := fun Γ C => by
  refine ⟨fun A => ?_, fun κ A => ?_⟩ <;> refine Prog.Le.pr _ (Prog.Le.bind fun d => Prog.Le.bind fun r => ?_) <;>
    simp only [Model.valid, LawfulMonad.bind_assoc, pure_bind] <;>
    exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_voided b⟩, c⟩
theorem toKeyOnly : ToKeyOnly := fun Γ C h s deal pass R Z t α α' A N L a b u c d e f g i j k l x m =>
  (strict_eq C A).trans_le (Pingo.toKeyOnly Γ C h s deal pass R Z t α α' _ N L a b (holds u) c d e f g i j k l x m)
theorem rampRated : RampRated := fun ρ h C U s N k n a b c d κ A f u =>
  (congrArg (fun x => N.relayed.Figures ρ _ (x - 1 / 2 ^ 122) _) (whole_eq κ C A)).mpr
    (Rate.rampRated ρ h C U s N k n a b c d κ _ f (covers u))
theorem stockRated : StockRated := fun ρ h C x s N k n a b c κ A f u =>
  (congrArg (fun x => N.relayed.Figures ρ _ (x - 1 / 2 ^ 122) _) (whole_eq κ C A)).mpr
    (Rate.stockRated ρ h C x s N k n a b c κ _ f (covers u))
end Pingo.Refused.Proof
