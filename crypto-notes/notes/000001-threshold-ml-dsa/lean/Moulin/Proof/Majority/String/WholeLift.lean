import Moulin.Proof.Engine.WholeLift
open Common.ExpandA Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts.Wide
open Classical Shared.Games Common
open Shared.Gauss (Key)
open Common (Game Layer Gains Sends onBelow onSide)
open Common.Hop (Weigh tools raise lower)
open Shared.Gauss.Top (Owed Credit)
open Common.ExpandA (With Apart Slots narrow)
open Quantum (Yields yields_bind yields_all)
variable {I Q Z α β γ D : Type} {R : Q → Type}

structure Spots (Γ : Game I R α) (o : Q → Bool) (ok : Q → Prop)
    (τ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z)) (ask : Key → Q) (read : (rho : Key) → R (ask rho) → Mat)
    (σ : (z : Γ.Z) → Prog (Key ⊕ Γ.Z) (ExpandA.Apart Γ.V) (Γ.V z)) (data : Γ.σ → D) (fits : D → Prop) : Prop where
  count : ∀ z, Countable (Γ.V z)
  through : ∀ z, τ z = (σ z).via expands
  one : ∀ z, Law.Calls (fun _ => true) (σ z) 1
  law : ∀ (β : Type) (p : Prog Γ.Z Γ.V β),
    lazy (laws (fun _ => unif Mat) Γ.ν) (p.via σ) (fun _ => none) = lazy Γ.ν p fun _ => none
  marked : ∀ rho, o (ask rho)
  asks : ∀ rho s, ∃ back : Mat → R (ask rho),
    (raise (Γ.host (ask rho) s)).via σ = .ask (.inl rho) (fun A => .ret (back A, s)) ∧ ∀ A, read rho (back A) = A
  plain : ∀ c, ok c → o c → ∃ (z : Γ.Z) (m : Γ.V z → R c) (set : D → Option (R c)), (∀ d, fits d → set d = none) ∧ ∀ s,
    (raise (Γ.host c s)).via σ = (set (data s)).elim (.ask (.inr z) fun r => .ret (m r, s)) fun v => .ret (v, s)
theorem some_yield (h : ∀ x, Nonempty (R x)) {p : Prog Q R β} {P : β → Prop} (y : Yields p P) : ∃ b, P b := by
  induction p with
  | ret b => exact ⟨b, y⟩
  | draw q f ih => exact ih _ (y _ q.support_nonempty.some_mem)
  | ask x f ih => exact ih _ (y.2 (h x).some)
theorem Spots.lift {Γ : Game I R α} {o ok τ ask read σ} {data : Γ.σ → D} {fits c w e} (p : Spots Γ o ok τ ask read σ data fits)
    (h : Owed Γ o (fun _ => false) data fits c w e) {A} {v : Gains} {M : ℕ} (b : v.Bounds (Ask.isOra o) A)
    (n : Sends (Ask.isOra o) A M) : let B := (narrow I R α ok ask read).run A
    ((v.under (· + 1) 0).Bounds o B ∧ Sends o B M) ∧
      ∀ x, Γ.chance B ≤ x → (widen Γ ok τ).chance A ≤ plusShort v (30 * ((w + e * (M + 1)) * (M + 2))) x := by
  obtain ⟨ans, Inv, φ, r, u, fit⟩ := h
  have ne (z : Empty ⊕ Γ.Z) : Nonempty (Two Nothing Γ.V z) := by
    rcases z with z | z
    exacts [z.elim, ⟨(Γ.ν z).support_nonempty.some⟩]
  obtain ⟨⟨_, s₀⟩, h₀, -⟩ := some_yield ne (Made.yields_of_spends (u.first ()))
  let host (x : Q) (s : Γ.σ) := if o x ∧ ¬ fits (data s) then (fun y => (y.1, s)) <$> Γ.host x s₀ else Γ.host x s
  let Γ' : Game I R α := { Γ with host := host }
  have moved (x) (s : Γ.σ) : (raise ((fun y => (y.1, s)) <$> Γ.host x s₀)).via σ = (fun y => (y.1, s)) <$> (raise (Γ.host x s₀)).via σ := by
    rw [raise_map, Hop.via_map]
  have P : Points Γ' o ok τ ask read σ := by
    refine ⟨p.count, p.through, p.one, p.law, p.marked, fun rho s => ?_, fun c k m => ?_⟩
    · simp only [Γ', host]
      split_ifs
      · obtain ⟨back, e, f⟩ := p.asks rho s₀
        exact ⟨back, (moved ..).trans (by rw [e]; rfl), f⟩
      · exact p.asks rho s
    · obtain ⟨z, f, set, none, e⟩ := p.plain c k m
      refine ⟨z, f, fun s => ?_⟩
      simp only [Γ', host]
      split_ifs with g
      · rw [moved, e, none _ (fit _ h₀)]; rfl
      · rw [e, none _ (by simpa [m] using g)]; rfl
  have O : Owed Γ' o (fun _ => false) data fits c w e := by
    refine ⟨fun d => if fits d then ans d else ans (data s₀), Inv, φ, ⟨fun s x hx => ?_, fun d x k hx => ?_⟩,
      ⟨u.first, fun x s hx hs => ?_, u.last⟩, fit⟩
    · show host x s = _
      by_cases g : fits (data s)
      · simp only [host, g, not_true, and_false, if_false, if_true]; exact r.host s x hx
      · simp only [host, g, hx, not_false_iff, and_true, if_false, if_true]
        rw [r.host s₀ x hx, Functor.map_map]
    · split_ifs
      exacts [r.weigh _ x k hx, r.weigh _ x k hx]
    · show Law.Spends _ (host x s) _ _
      simp only [host, if_neg fun g : o x ∧ _ => hx g.1]
      exact u.host x s hx hs
  obtain ⟨q, lift⟩ := lift_owed P O b n
  refine ⟨q, fun x hx => ?_⟩
  have same (x s) (hs : Inv s) : Γ.host x s = host x s := (if_neg fun g => g.2 (fit s hs)).symm
  have step (x s) (hs : Inv s) : Yields (Γ.host x s) fun r => Inv r.2 ∧ 0 ≤ 0 + 0 * (!o x).toNat := by
    cases m : o x
    · exact (Made.yields_of_spends (u.host x s (by simp [m]) hs)).imp fun _ h => ⟨h.1, Nat.zero_le _⟩
    · rw [r.host s x m]
      exact yields_bind.2 (yields_all _ fun _ => ⟨hs, Nat.zero_le _⟩)
  have first : Yields (Γ.first ()) fun y => Inv y.2 ∧ 0 ≤ 0 := (Made.yields_of_spends (u.first ())).imp fun _ h => ⟨h.1, le_rfl⟩
  have e1 : (widen Γ ok τ).chance A = (widen Γ' ok τ).chance A :=
    chance_tame (widen Γ ok τ) (widen Γ' ok τ).host (widen Γ' ok τ).last (Ask.isOra o) Inv
      (fun _ => 0) 0 M (yields_via (yields_via (yields_via first _) _) _) (fun
        | .x _, _, hs => ⟨rfl, le_rfl, fun _ => ⟨hs, Nat.le_add_right _ _⟩⟩
        | .send c _, s, hs => ⟨congrArg (fun p => lower ((raise p).via τ)) (same c s hs),
          yields_via (yields_via (yields_via (step c s hs) _) _) _⟩) (fun _ _ _ _ => rfl) n
  have e2 : Γ.chance _ = Γ'.chance _ := chance_tame Γ Γ'.host Γ'.last o Inv (fun _ => 0) 0 M first
    (fun x s hs => ⟨same x s hs, step x s hs⟩) (fun _ _ _ _ => rfl) q.2
  exact e1.trans_le (lift x (e2 ▸ hx))

end MoulinUnaided.Whole.Parts.Layouts.Wide
