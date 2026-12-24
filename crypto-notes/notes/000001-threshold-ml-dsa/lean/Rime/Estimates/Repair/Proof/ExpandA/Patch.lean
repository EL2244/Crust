import Rime.Estimates.Proof.ExpandA.Patch
import Rime.Estimates.Repair.Proof.ExpandA.Plant
open Common.Hop Rime.Estimates.Wide.Swap
noncomputable section
namespace Rime.Estimates.Repair.Wide.Patched
open Rime.Estimates.Wide Rime.Estimates.Wide.Patched
variable [Caps]
open Classical Function Shared.Games Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Wide.Swap
section
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
export Rime.Estimates.Wide.Patched (Over pin)
theorem over_update {T₀ T : Tab V} (h : Over T₀ T) {z : Z} (e : T z = none) (v : V z) : Over T₀ (update T z (some v)) := fun y u hu => by
  have : y ≠ z := fun x => by subst x; rw [h y u hu] at e; cases e
  rw [update_of_ne this]; exact h y u hu
theorem pinned {T₀ : Tab V} (p : Prog Z V α) (T : Tab V) (h : Over T₀ T) : lazy ν (p.via (pin T₀)) T = lazy ν p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T h)
  | ask z k ih =>
    show lazy ν ((pin T₀ z).bind _) T = _
    unfold pin
    cases e : T₀ z with
    | some v => exact (ih v T h).trans (lazy_ask_some k (h z v e)).symm
    | none =>
      cases e' : T z with
      | some v => exact (lazy_ask_some (fun v => (k v).via (pin T₀)) e').trans ((ih v T h).trans (lazy_ask_some k e').symm)
      | none =>
        exact (lazy_ask_none (fun v => (k v).via (pin T₀)) e').trans
          ((congrArg (ν z).bind (funext fun v => ih v _ (over_update h e' v))).trans (lazy_ask_none k e').symm)
export Rime.Estimates.Wide.Patched (After)
variable {ν}
theorem after_ask (z : Z) (f : V z → α) : After ν (.ask z fun v => .ret (f v)) fun a T => ∃ v, T z = some v ∧ a = f v := fun _ k k' T h => by
  cases e : T z with
  | some v =>
    exact (lazy_ask_some (fun v => k (f v)) e).trans ((h _ T (fun _ _ => id) ⟨v, e, rfl⟩).trans (lazy_ask_some (fun v => k' (f v)) e).symm)
  | none =>
    exact (lazy_ask_none (fun v => k (f v)) e).trans ((congrArg (ν z).bind (funext fun v =>
      h _ _ (over_update (fun _ _ => id) e v) ⟨v, update_self .., rfl⟩)).trans (lazy_ask_none (fun v => k' (f v)) e).symm)
theorem after_each : ∀ {n} {f : Fin n → Prog Z V α} {Q : Fin n → α → Tab V → Prop}, (∀ i, After ν (f i) (Q i)) →
    (∀ i a T T', Over T T' → Q i a T → Q i a T') → After ν (each n f) fun a T => ∀ i, Q i (a i) T
  | 0, _, _, _, _ => fun _ _ _ T h => h _ T (fun _ _ => id) fun i => i.elim0
  | n + 1, f, Q, h, m => fun β k k' T g => by
    simp only [each, LawfulMonad.bind_assoc]
    refine h 0 β _ _ T fun a T₁ o₁ q₁ => after_each (fun i => h i.succ) (fun i => m i.succ) β _ _ T₁ fun v T₂ o₂ q₂ => ?_
    exact g (Fin.cons a v) T₂ (fun z u e => o₂ z u (o₁ z u e)) (Fin.cases (m 0 a T₁ T₂ o₂ q₁) q₂)
theorem early {Y : Type} {RY : Y → Type} {t : Prog Z V β} {Q : β → Tab V → Prop} (ht : After ν t Q) (q : Prog (Y ⊕ Z) (Two RY V) α)
    (k : β → Prog (Y ⊕ Z) (Two RY V) α) (h : ∀ b U, Q b U → (k b).via (beneath (pin U)) = q.via (beneath (pin U))) :
    Quantum.Same (aside ν q) (aside ν ((t.via (R' := Two RY V) fun z => .ask (.inr z) .ret) >>= k)) := fun σ H s => by
  unfold aside
  rw [aside_law, aside_law, serve_seq, outer_lift, ← extra t (q.serve _ s)]
  refine Eq.trans (ht _ _ (fun b => (k b).serve (outer H) s) _ fun b U _ e => ?_) ?_
  · rw [← pinned ν (q.serve _ s) U fun _ _ => id, ← pinned ν ((k b).serve _ s) U fun _ _ => id, ← Swap.outer_beneath, ← Swap.outer_beneath, h b U e]
  · rw [bind_map_left]
end
section
variable {Y Z : Type} {V : Z → Type}
export Rime.Estimates.Wide.Patched (patch' Made)
theorem after_patch (ν) (rho : Key) (M : Mat) : After ν (patch' (V := V) rho M) (Made rho M) :=
  after_each (Q := fun a (x : Fin 5 → Stream) (U : Tab (Side V)) =>
      ∀ b, ∃ u : Full, U (.inl (rho, a, b)) = some u ∧ x b = fill (ntt (M a b)) u.1)
    (fun a => after_each (Q := fun b (x : Stream) (U : Tab (Side V)) => ∃ u : Full, U (.inl (rho, a, b)) = some u ∧ x = fill (ntt (M a b)) u.1)
      (fun b => after_ask (V := Side V) (.inl (rho, a, b)) fun u => fill (ntt (M a b)) u.1)
      fun _ _ _ _ o ⟨u, e, x⟩ => ⟨u, o _ _ e, x⟩) fun _ _ _ _ o h b => let ⟨u, e, x⟩ := h b; ⟨u, o _ _ e, x⟩
end
variable {G : Setting} {T : Signer G} (p : Route) (C' : PieceSet G) (ld : Party G) (r : ℕ) (A : Attacker T) (i : Dealt.Input G)
def rest (P : Patch) := play ((fun y => (y.1, y.2, i.1, P)) <$> ((p.S.toDealt T C' ld r).first i).via (streamed (p.homes T C' ld r) i.1))
  (planted p T C' ld r).host (planted p T C' ld r).last A
theorem rest_eq {P : Patch} {U} (h : Made i.1 i.2.1 P U) : (rest p C' ld r A i P).via (beneath (pin U)) =
    (refilled _ (p.homes T C' ld r) A i).via (beneath (pin U)) := by
  refine (via_play ..).trans (Eq.trans ?_ (via_play ..).symm)
  refine play_sim (·, i.1, P) (fun _ => True) (Common.via_map ..) (leaves_all _) (fun x s _ => ?_) (fun _ _ _ => leaves_all _)
    (fun a s _ => rfl) A
  cases x with
  | send c _ => exact Common.via_map ..
  | x a =>
    show Prog.via _ (if a.1 = i.1 then _ else _) = _ <$> ((pin U (.inl a)).via _ >>= fun u : Full =>
      .ret (if a.1 = i.1 then fill (ntt (i.2.1 a.2.1 a.2.2)) u.1 else u.1, s))
    by_cases c : a.1 = i.1
    · obtain ⟨u, e, b⟩ := h a.2.1 a.2.2
      have a' : U (.inl a) = some u := by rw [← e, ← c]
      simp only [if_pos c, pin, a', b]; rfl
    · simp only [if_neg c]
      show (Prog.via _ (pin U (.inl a))).bind _ = _
      generalize pin U (.inl a) = t
      induction t with
      | ret a => rfl
      | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
      | ask z k ih => exact congrArg (Prog.ask _) (funext ih)
theorem plants (Tl : Tools) {p : Route} (hp : p.Holds) : Plants p := fun G T c C' ld r A => by
  obtain ⟨home, put, get, h, keep, k₀, k₁, k₂⟩ := hp.home G T C' ld r
  rw [← Tl.composes]
  have e (i : Dealt.Input G) : (planted p T C' ld r).run A i = aside (planted p T C' ld r).ν
      (((patch' i.1 i.2.1).via fun z => .ask (.inr z) .ret) >>= rest p C' ld r A i) := congrArg (aside _) (LawfulMonad.bind_assoc ..)
  refine chance_same Tl _ fun i σ H s => (refills A i h (k₀ i) (k₁ i) (k₂ i) Tl σ H s).trans ?_
  exact (early (after_patch _ i.1 i.2.1) _ _ (fun _ _ h => rest_eq p C' ld r A i h) σ H s).trans
    (congrArg (fun p => lawWith H p s) (e i).symm)
end Rime.Estimates.Repair.Wide.Patched
