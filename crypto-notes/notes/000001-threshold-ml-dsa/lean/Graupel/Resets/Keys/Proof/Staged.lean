import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Resets.Keys.Proof.Plan
import Graupel.Resets.Proof.Natural
/-! # Graupel under copies, after influenced keys: tools for the layer vault in three stages -/
noncomputable section
namespace Graupel.Resets.After
export Graupel.Adaptive.After (drop val_after val_le_rest lawWith_widen serve_after rest rest_under rest_kept under_after rest_lost
  staged_val pays_staged costs_widen pays_through spent_map)
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Resets.Wide (Setting Memory Dealt Top Rates View Follows Moves setting still_dealing)
open Graupel.Proof.Up (Fix beside)
open Graupel.Proof.Whole (sided costs_map)
variable {Q Q' Z Z' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {E : Evaluator}

/-! ## The rules before the change -/
section
variable (j : Judge R R') (c : Wide.Code R E σ) (c' : Wide.Code R' E σ') (Rel : ℕ → σ → σ' → j.W → Prop) (o : ℕ)
/-- On the empty memory the oracles of two codes keep the relation, for the price o of a call. -/
structure Before : Prop where
  less : ∀ k k' s s' w, k ≤ k' → Rel k' s s' w → Rel k s s' w
  oracle : ∀ z k s s' w, Rel (k + o) s s' w →
    j.J w (c.oracle .start s z) (c'.oracle .start s' z) fun a a' w => a.1 = a'.1 ∧ Rel k a.2 a'.2 w
variable {j c c' Rel o}
theorem Before.of {Rel ρ} (h : Follows j c c' Rel ρ) : Before j c c' (Rel · []) ρ.o :=
  ⟨fun _ _ _ _ _ => h.less _ _ _ _ _ _, fun z => h.oracle .start z⟩
/-- It is enough that the four parts that answer oracle calls keep it. -/
theorem Before.parts (less : ∀ k k' s s' w, k ≤ k' → Rel k' s s' w → Rel k s s' w)
    (up : ∀ s s' z, j.Still (Rel · s s') o (c.up z) (c'.up z))
    (commit : ∀ s s' st x, j.Still (Rel · s s') o (c.commit st x s) (c'.commit st x s'))
    (coin : ∀ tid L pieces k s s' w, Rel (k + o) s s' w →
      j.J w (c.coin .start tid L pieces s) (c'.coin .start tid L pieces s') fun a a' w => a.1 = a'.1 ∧ Rel k a.2 a'.2 w)
    (gate : ∀ s s' d i κ a, j.Still (Rel · s s') o (c.gate d i κ a s) (c'.gate d i κ a s')) : Before j c c' Rel o := by
  refine ⟨less, fun z k s s' w r => ?_⟩
  have still {α β : Type} {p : Prog Q R α} {p'} (f : α → β) (u : j.Still (Rel · s s') o p p') :
      j.J w ((fun y => (f y, s)) <$> p) ((fun y => (f y, s')) <$> p') fun a b w' => a.1 = b.1 ∧ Rel k a.2 b.2 w' :=
    j.map (u k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
  rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  any_goals first | exact still id (up _ _ _) | exact still id (gate _ _ _ _ _ _) | skip
  · exact still (fun y : _ × _ × _ => (y.1, y.2.1)) (commit _ _ _ _)
  · exact coin _ _ _ k s s' w r
  · exact still (fun y : _ × _ × _ => (y.1, y.2.2)) (commit _ _ _ _)
/-- The rules before the change keep it too, and the memory stays empty. -/
theorem Before.serve (h : Before j c c' Rel o) (P P' : Setting E) (x : Wide.Call E) {k s s' w}
    (r : Rel (k + if x.isOra then o else 0) s s' w) :
    j.J w (beforeChange P c x (.start, s)) (beforeChange P' c' x (.start, s')) fun a a' w => a.1 = a'.1 ∧
      a.2.1 = .start ∧ a'.2.1 = .start ∧ Rel k a.2.2 a'.2.2 w := by
  cases x
  case ora z => exact j.map (h.oracle z k s s' w r) fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
  all_goals exact j.ret ⟨rfl, rfl, rfl, r⟩
end

/-! ## Whole layers -/
variable (S : Source) (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)}
  {code : Setting E → Dealt → Wide.Code (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)}
  {code' : Setting E → Dealt → Wide.Code (Two R' V') E σ'} {s₀' : σ'} {ok' : σ' → Prop}
/-- The last stage is the layer on single attempts at the handle h. -/
theorem rest_vault (M : Fix Unit R Bool) (g : (z : Z) → V z) (h : Digest) (p) (s : Dealt × Memory E × σ) (t) :
    let L (h : Digest) := Wide.vault (named F h) n N C rel ν up code s₀ ok
    rest (σ := Digest × Dealt × Memory E × σ) (beside g M.host) M.fin (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2)
      (fun o s => (L s.1).last o s.2) p (h, s) t = val (M.under (L h) g).host (M.under (L h) g).fin p (s, t) :=
  rest_kept (σ := Dealt × Memory E × σ) _ _ (fun h : Digest => (Wide.vault (named F h) n N C rel ν up code s₀ ok).host)
    (fun h : Digest => (Wide.vault (named F h) n N C rel ν up code s₀ ok).last) h p s t
section
variable (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) {t₀ : M.σ} {t₀' : M'.σ}
  (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (zero : ∀ t, M.fin false t = 0)
include e e' zero
attribute [local irreducible] Tamper.Change.passes in
/-- Two layers over two boxes at fixed tables. They keep Rel before the change, and from related states on the empty
memory the layers on single attempts are in order, for each handle and all keys. -/
theorem vault_le (Rel : σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel s₀ s₀') 0 (up z) (up' z))
    (before : ∀ κ, Before (simJudge (beside g M.host) (beside g' M'.host)) (code (setting F n N C κ) κ) (code' (setting F n N C κ) κ)
      (fun _ => Rel) 0)
    (start : Rel s₀ s₀' (t₀, t₀'))
    (after : ∀ h κ p s s' w, Rel s s' w →
      let L := M.under (Wide.vault (named F h) n N C rel ν up code s₀ ok) g
      let L' := M'.under (Wide.vault (named F h) n N C rel ν' up' code' s₀' ok') g'
      val L.host L.fin p ((κ, .start, s), w.1) ≤ val L'.host L'.fin p ((κ, .start, s'), w.2)) (B) :
    (M.under (vault S F n N C rel ν up code s₀ ok) g).worth B ≤ (M'.under (vault S F n N C rel ν' up' code' s₀' ok') g').worth B := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault S F n N C rel ν up code s₀ ok; let L' := vault S F n N C rel ν' up' code' s₀' ok'
  have first : j.J (t₀, t₀') (L.first ()) (L'.first ()) fun a b w =>
      ∃ κ, a = (b.1, .inl (false, κ, .start, s₀)) ∧ b.2 = .inl (false, κ, .start, s₀') ∧ Rel s₀ s₀' w := by
    have s := still_dealing (j := j) (T := fun _ => Rel s₀ s₀') (fun _ _ _ _ r => r) n ups 0 (t₀, t₀') start
    refine j.map (j.map (j.map s (post := fun a b w => ∃ κ, a = (b.1, κ, .start, s₀) ∧ b.2 = (κ, .start, s₀') ∧ Rel s₀ s₀' w) ?_)
      (post := fun a b w => ∃ κ, a = (b.1, κ, .start, s₀) ∧ b.2 = (κ, .start, s₀') ∧ Rel s₀ s₀' w) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact ⟨_, rfl, rfl, r⟩
    all_goals rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨κ, rfl, rfl, r⟩
  refine (Up.first_under M L g _).trans_le (le_of_le_of_eq ?_ (Up.first_under M' L' g' _).symm)
  rw [e, e', avg_pure, avg_pure]
  refine first _ _ ?_
  rintro ⟨_, t⟩ ⟨⟨i, _⟩, t'⟩ ⟨κ, rfl, rfl, r⟩
  refine staged_val M g M' g' (fun _ a b w => ∃ κ s s', a = (κ, .start, s) ∧ b = (κ, .start, s') ∧ Rel s s' w) zero
    ?_ ?_ ?_ _ _ _ _ _ _ ⟨κ, _, _, rfl, rfl, r⟩
  · rintro _ x _ _ w ⟨κ, s, s', rfl, rfl, r⟩
    refine j.map ((before κ).serve _ _ x (k := 0) r) ?_
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ w ⟨u, rfl, rfl, r⟩
    exact ⟨u, κ, _, _, rfl, rfl, r⟩
  · rintro c _ _ w ⟨κ, s, s', rfl, rfl, r⟩
    exact j.draw _ fun y _ => j.ret ⟨rfl, _, s, s', rfl, rfl, r⟩
  · rintro d _ _ w ⟨κ, s, s', rfl, rfl, r⟩
    refine j.ret fun u => ⟨u, fun p => ?_⟩
    let h := handle F n N d (d.table (.above κ.keys.table))
    exact (rest_vault F n N C rel M g h p (moved C d κ, .start, s) w.1).trans_le ((after h _ p s s' w r).trans_eq
      (rest_vault F n N C rel M' g' h p (moved C d κ, .start, s') w.2).symm)
/-- The same for two codes that follow each other in each setting. -/
theorem vault_follows (Rel : View → σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ v s s' z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel v s s') 0 (up z) (up' z))
    (fin : ∀ v s s' t t' (b : Bool) (p : Prop), Rel v s s' (t, t') → M.fin (b && decide (p ∧ ok s)) t ≤ M'.fin (b && decide (p ∧ ok' s')) t')
    (follows : ∀ P κ, Follows (simJudge (beside g M.host) (beside g' M'.host)) (code P κ) (code' P κ) (fun _ => Rel) .zero)
    (start : Rel [] s₀ s₀' (t₀, t₀')) (B) :
    (M.under (vault S F n N C rel ν up code s₀ ok) g).worth B ≤ (M'.under (vault S F n N C rel ν' up' code' s₀' ok') g').worth B :=
  vault_le S F n N C rel M M' g g' e e' zero (Rel []) (ups _ _ _) (fun κ => .of (follows _ κ)) start
    (fun _ κ p s s' w r => Wide.vault_val _ n N C rel M M' g g' Rel ups fin κ (follows _ κ) p .start s s' w.1 w.2 r) B
end

/-! ## Counts -/
/-- The price of a call in three stages. The choice and the change are free. -/
abbrev priced (ρ : Rates) : (Wide.Call E ⊕ Change) ⊕ S.Choice → ℕ := rate ρ.of 0
/-- The weight of the calls below such a layer. Rel k v s s' m says that m pays for k more. -/
theorem vault_costs {w : Q → ℕ} (ρ : Rates) (Rel : ℕ → View → σ → σ → ℕ → Prop)
    (ups : ∀ v s s' z, (countJudge (sided w 0)).Still (Rel · v s s') ρ.u (up z) (up z))
    (follows : ∀ P κ, Follows (countJudge (sided w 0)) (code P κ) (code P κ) Rel ρ) (start : ∀ k, Rel k [] s₀ s₀ k)
    {B : Asker S E} {K : ℕ} (hB : ∀ i, Whole.Costs (priced S ρ) (B i) K) :
    Whole.Costs w ((vault S F n N C rel ν up code s₀ ok).run B ()) (11 * ρ.u + K) := by
  have less (v s s') : ∀ k k' n : ℕ, k ≤ k' → Rel k' v s s' n → Rel k v s s' n :=
    fun _ _ _ => (follows (setting F n N C .some) .some).less _ _ _ _ _ _
  refine costs_run (vault S F n N C rel ν up code s₀ ok) (fun k s m => match s with
      | .inl t => ∃ s', t.2.2.1 = .start ∧ Rel k [] t.2.2.2 s' m
      | .inr t => ∃ s', Rel k t.2.2.2.1.view t.2.2.2.2 s' m) (b := 8 * ρ.u) ?_ ?_ ?_ hB () ?_
  · rintro _ _ (_ | _) _ u
    exacts [fun ⟨s', a, r⟩ => ⟨s', a, less _ _ _ _ _ _ u r⟩, fun ⟨s', r⟩ => ⟨s', less _ _ _ _ _ _ u r⟩]
  · rintro ((x | d) | c) k (⟨b, κ, _, s⟩ | ⟨b, h, κ, m, s⟩) left
    · rintro ⟨s', rfl, r⟩
      refine spent_map (spent_map ((Before.of (follows _ κ)).serve _ (setting F n N C κ) x (k := k) (s' := s') (less _ _ _ _ _ _ ?_ r))
        (P' := fun (a : _ × Dealt × Memory E × σ) m => ∃ s', a.2.2.1 = .start ∧ Rel k [] a.2.2.2 s' m) ?_) fun _ _ u => u
      · simp only [priced, rate, Rates.of]; split_ifs <;> omega
      · exact fun _ _ ⟨b, _, u, _, r⟩ => ⟨_, u, r⟩
    · rintro ⟨s', r⟩
      exact spent_map (spent_map (spent_map ((follows _ κ).serve x m k s s' left r)
        (P' := fun (a : _ × Dealt × Memory E × σ) m => ∃ s', Rel k a.2.2.1.view a.2.2.2 s' m) fun _ _ ⟨b, v⟩ => ⟨b.2.2, v.2.2⟩)
        (P' := fun (a : _ × Digest × Dealt × Memory E × σ) m => ∃ s', Rel k a.2.2.2.1.view a.2.2.2.2 s' m)
        fun _ _ u => u) fun _ _ u => u
    · rintro ⟨s', rfl, r⟩
      cases b
      exacts [⟨s', rfl, r⟩, ⟨s', r⟩]
    · exact fun u => u
    · rintro ⟨s', rfl, r⟩
      cases b
      exacts [fun _ _ => ⟨s', rfl, r⟩, ⟨s', rfl, r⟩]
    · exact fun u => u
  · rintro o (_ | ⟨_ | _, h, κ, m, s⟩) left u
    exacts [trivial, trivial, u.elim fun s' r => costs_map (Spent.costs (Judge.Still.forges (j := countJudge (sided w 0))
      (T := (Rel · m.view s s')) (less _ _ _) (ups _ _ _) _ o _ 0 left (by simpa using r)))]
  · have := start (8 * ρ.u + K + 3 * ρ.u)
    rw [show 11 * ρ.u + K = 8 * ρ.u + K + 3 * ρ.u by omega]
    exact spent_map (spent_map (spent_map (still_dealing (j := countJudge (sided w 0)) (less _ _ _) n (ups _ _ _) (8 * ρ.u + K) _ this)
      (P' := fun (a : _ × Dealt × Memory E × σ) m => a.2.2 = (.start, s₀) ∧ Rel (8 * ρ.u + K) [] s₀ s₀ m) fun _ _ ⟨_, v⟩ => ⟨rfl, v.2⟩)
      (P' := fun (a : _ × Dealt × Memory E × σ) m => a.2.2 = (.start, s₀) ∧ Rel (8 * ρ.u + K) [] s₀ s₀ m) fun _ _ u => u)
      fun ⟨_, _, _⟩ _ ⟨u, v⟩ => by cases u; exact ⟨s₀, rfl, v⟩
/-- The weight of a caller in three stages, from its two counts. -/
theorem priced_le {S : Source} {B : Asker S E} {q m a b : ℕ} {ρ : Rates} (h : ∀ i, Law.Calls (isOra S) (B i) q) (h' : Sends (isOra S) B m)
    (o : ρ.o ≤ a) (l : 128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g + 56 * ρ.a ≤ b) (i) : Whole.Costs (priced S ρ) (B i) (a * q + b * m) :=
  (costs_of_two (h i) (h' i)).weaken (by
    rintro ((x | _) | _)
    · show ρ.of x ≤ if x.isOra then a else b
      unfold Rates.of; split_ifs; exacts [o, l]
    all_goals exact Nat.zero_le _) le_rfl
end Graupel.Resets.After
