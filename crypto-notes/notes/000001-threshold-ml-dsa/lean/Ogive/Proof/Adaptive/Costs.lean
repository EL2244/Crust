import Ogive.Statement.Adaptive
import Ogive.Proof.Shared.CallsThree
import Ogive.Proof.Shared.CallsPairs
/-! # The calls and moves of the reductions -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop Logic
variable {f : Form} {slots : Bool} {Γ : Setting}

namespace Adaptive
section
variable {Q Q' α σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
/-- A marked call costs nothing and each other call at most 1. -/
theorem sends_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (step : ∀ x s, (h x s).Calls o' (!o x).toNat) {p : Prog Q R α} {n : ℕ}
    (hn : Law.Calls (!o ·) p n) (s : σ) : Law.Calls o' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (hn b hb) s
  | ask x k ih => exact calls_le (p := h x s) (step x s).law (fun r => ih r.1 (hn.2 _) r.2) (by have := hn.1; dsimp only at this ⊢; omega)
theorem leaves_through {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (r : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_bind (p := r z) (leaves_true _) fun v _ => ih v (h v)
theorem calls_after {q : PMF σ} {p : σ → Prog Q R (α × σ')} {n : ℕ} (h : ∀ x, Law.Calls o (p x) n) :
    Law.Calls o (sample q >>= fun x => Prod.fst <$> p x) n := fun x _ =>
  calls_le (p := p x) (f := fun r => pure r.1) (m := 0) (h x) (fun _ => trivial) le_rfl
end
variable {Q α : Type} {R : Q → Type} {P : α → Prop} {m : ℕ}
/-- Code of the party u makes calls of oracles alone. -/
theorem uses_here {p : Code f Γ α} (h : (onCode fun _ => true).T p m P) : (prog (R := Two Ora.Reply R) Sum.isLeft).T (here p) m P :=
  ⟨(Prog.Calls.via (k := 1) (fun z => (Prog.Calls.call_one _).map) h.1).mono (one_mul m).le, leaves_through h.2 _⟩
theorem quiet_here (p : Code f Γ α) : (here p : Prog _ (Two Ora.Reply R) α).Calls (!·.isLeft) m :=
  (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => (Prog.Calls.call_zero rfl _).map) (Prog.Calls.none p 0)).mono (Nat.zero_le _)
theorem uses_passed (u : Γ.Party) (gone : Bool) (z : Ora f Γ) : (passed u gone z : Prog _ (Two Ora.Reply R) _).Calls Sum.isLeft 1 := by
  rcases z with y | x | x
  exacts [(Prog.Calls.call_one _).map, (Prog.Calls.call_one _).map, Prog.Calls.ite (Prog.Calls.call_one _).map trivial]
theorem quiet_passed (u : Γ.Party) (gone : Bool) (z : Ora f Γ) : (passed u gone z : Prog _ (Two Ora.Reply R) _).Calls (!·.isLeft) 0 := by
  rcases z with y | x | x
  exacts [(Prog.Calls.call_zero rfl _).map, (Prog.Calls.call_zero rfl _).map, Prog.Calls.ite (Prog.Calls.call_zero rfl _).map trivial]
end Adaptive
open Adaptive

namespace Three.Adaptive
variable (u : Γ.Party)
theorem uses_down (m : Move Γ) (n : ℕ) : (prog Sum.isLeft).U (down u m) n := of_calls (Prog.Calls.call_zero rfl _).map
theorem sends_down (m : Move Γ) : (down u m).Calls (!·.isLeft) 1 := (Prog.Calls.call_one _).map
theorem uses_alone (a key) {k : Keeper Γ} (h : k.Short) (m : Move Γ) : (onCode fun _ => true).T (alone a key k m) (2 ^ 13) (·.2.1.Short) :=
  onMap ((uses_move_all _ a none m (σ := ⟨true, key, fun _ => none, 0, fun _ => k, []⟩) fun _ => h).imp fun _ e => e _)
theorem short_keep (pid) {k : Keeper (Γ.beside u)} (h : k.Short) (P) : (keep u pid k P).Short := by
  unfold keep; split
  · split_ifs; exacts [h.keep _ _, h]
  · exact h
theorem uses_reach (a x) (c : Act Γ) {k : Kept u} (h : k.keeper.Short) : (prog Sum.isLeft).T (reach u a x c k) (2 ^ 13) (·.2.keeper.Short) := by
  have ask (m : Move Γ) : (prog Sum.isLeft).T (if party m = u ∧ ¬ k.gone then
      (fun r => (m.back u r.1, { k with keeper := r.2.1 })) <$> here (alone (Γ := Γ.beside u) a k.key k.keeper (m.recast u)) else (·, k) <$> down u m)
      (2 ^ 13) (·.2.keeper.Short) := onIte (fun _ => onMap (uses_here (uses_alone a _ h _))) fun _ => onto (uses_down u m _) fun _ => h
  rcases c with rest | m | i
  · exact onto (uses_down u _ _) fun _ => h
  · cases m with
    | deal => exact gives h
    | pool => exact onto (uses_down u _ _) fun r => by cases r <;> dsimp only [Option.elim] <;> exact h
    | toss =>
      refine onIte (fun _ => free (P := fun _ => True) ret fun _ _ => onto (uses_down u _ _) fun r => ?_)
        fun _ => free (umap (onSample _)) fun _ _ => onto (uses_down u _ _) fun r => ?_
      all_goals cases r <;> dsimp only [Option.elim] <;> exact h
    | keep => exact onIte (fun _ => gives (short_keep u _ h _)) fun _ => onto (uses_down u _ _) fun _ => h
    | _ => exact ask _
  · refine gives ?_; split_ifs <;> exact h
theorem sends_reach (a x) (c : Act Γ) (k : Kept u) : (reach u a x c k).Calls (!·.isLeft) 1 := by
  have ask (m : Move Γ) : (if party m = u ∧ ¬ k.gone then
      (fun r => (m.back u r.1, { k with keeper := r.2.1 })) <$> here (alone (Γ := Γ.beside u) a k.key k.keeper (m.recast u)) else (·, k) <$> down u m :
      Below u (m.Reply × Kept u)).Calls (!·.isLeft) 1 := Prog.Calls.ite (quiet_here _).map (sends_down u m).map
  rcases c with rest | m | i
  · exact (sends_down u _).map
  · cases m with
    | deal => trivial
    | pool => exact (sends_down u _).map
    | toss => exact Prog.Calls.ite (sends_down u _).map fun _ => (sends_down u _).map
    | keep => exact Prog.Calls.ite trivial (sends_down u _).map
    | _ => exact ask _
  · trivial
theorem costs : Costs := fun Γ 𝒜 q n u c => by
  refine ⟨fun a => calls_after fun x => calls_serve (fun k : Kept u => k.keeper.Short) (2 ^ 13) ?_ (c.1 a) (c.2 a) Keeper.short_empty,
    fun a => calls_after fun x => sends_serve ?_ (c.2 a) _⟩
  · rintro (z | y) k h
    exacts [onto (of_calls (uses_passed u _ z)) fun _ => h, uses_reach u a x y h]
  · rintro (z | y) k
    exacts [(quiet_passed u _ z).map, sends_reach u a x y k]
end Three.Adaptive

namespace Pairs.Adaptive
variable (u : Γ.Party)
theorem uses_down (m : Move slots Γ) (n : ℕ) : (prog Sum.isLeft).U (down u m) n := of_calls (Prog.Calls.call_zero rfl _).map
theorem sends_down (m : Move slots Γ) : (down u m).Calls (!·.isLeft) 1 := (Prog.Calls.call_one _).map
theorem uses_alone (a key count) {k : Keeper slots Γ} (h : k.Short) (m : Move slots Γ) :
    (onCode fun _ => true).T (alone a key count k m) (2 ^ 13) (·.2.1.Short) :=
  onMap ((uses_move_all _ a none m (σ := ⟨true, key, [], count, fun _ => k, []⟩) fun _ => h).imp fun _ e => e _)
theorem uses_passOn {k : Kept u slots} (h : k.keeper.Short) (m : Move slots Γ) (n : ℕ) : (prog Sum.isLeft).T (passOn u k m) n (·.2.keeper.Short) := by
  cases m with
  | «open» => exact onIte (fun _ => onto (uses_down u _ _) fun _ => by dsimp only; split_ifs <;> exact h) fun _ => gives h
  | _ => exact onto (uses_down u _ _) fun _ => h
theorem sends_passOn (k : Kept u slots) (m : Move slots Γ) : (passOn u k m).Calls (!·.isLeft) 1 := by
  cases m with
  | «open» => exact Prog.Calls.ite (sends_down u _).map trivial
  | _ => exact (sends_down u _).map
theorem uses_reach (a x) (c : Act slots Γ) {k : Kept u slots} (h : k.keeper.Short) :
    (prog Sum.isLeft).T (reach u a x c k) (2 ^ 13) (·.2.keeper.Short) := by
  have ask (m : Move slots Γ) : (prog Sum.isLeft).T (if party m = u ∧ ¬ k.gone then (fun r => (m.back u r.1, { k with keeper := r.2.1, attempts := r.2.2.2 })) <$>
      here (alone (Γ := Γ.beside u) a k.key k.attempts k.keeper (m.recast u)) else passOn u k m) (2 ^ 13) (·.2.keeper.Short) :=
    onIte (fun _ => onMap (uses_here (uses_alone a _ _ h _))) fun _ => uses_passOn u h m _
  rcases c with rest | m | i
  · exact onto (uses_down u _ _) fun _ => h
  · cases m with
    | deal => exact gives h
    | toss =>
      simp only [reach]; split_ifs
      all_goals first | exact gives h | exact onto (uses_down u _ _) fun _ => h
    | keep =>
      exact onElim (gives h) fun _ _ => onIte (fun _ => onto (uses_down u _ _) fun _ => h) fun _ => onIte (fun _ => gives h) fun _ =>
        onto (uses_here ((uses_H (weighs_one _) _).le (by norm_num))) fun _ => h.keep _ _
    | _ => exact ask _
  · refine gives ?_; split_ifs <;> exact h
theorem sends_reach (a x) (c : Act slots Γ) (k : Kept u slots) : (reach u a x c k).Calls (!·.isLeft) 1 := by
  have ask (m : Move slots Γ) : (if party m = u ∧ ¬ k.gone then (fun r => (m.back u r.1, { k with keeper := r.2.1, attempts := r.2.2.2 })) <$>
      here (alone (Γ := Γ.beside u) a k.key k.attempts k.keeper (m.recast u)) else passOn u k m : Below u slots (m.Reply × Kept u slots)).Calls (!·.isLeft) 1 :=
    Prog.Calls.ite (quiet_here _).map (sends_passOn u k m)
  rcases c with rest | m | i
  · exact (sends_down u _).map
  · cases m with
    | deal => trivial
    | toss =>
      simp only [reach]; split_ifs
      all_goals first | exact (sends_down u _).map | trivial
    | keep n r =>
      simp only [reach]
      cases k.runs[n]?.join
      exacts [trivial, Prog.Calls.ite (sends_down u _).map (Prog.Calls.ite trivial (quiet_here _).map)]
    | _ => exact ask _
  · trivial
theorem costs : Costs := fun slots Γ 𝒜 q n u c => by
  refine ⟨fun a => calls_after fun x => calls_serve (fun k : Kept u slots => k.keeper.Short) (2 ^ 13) ?_ (c.1 a) (c.2 a) Keeper.short_empty,
    fun a => calls_after fun x => sends_serve ?_ (c.2 a) _⟩
  · rintro (z | y) k h
    exacts [onto (of_calls (uses_passed u _ z)) fun _ => h, uses_reach u a x y h]
  · rintro (z | y) k
    exacts [(quiet_passed u _ z).map, sends_reach u a x y k]
end Pairs.Adaptive
end Ogive
