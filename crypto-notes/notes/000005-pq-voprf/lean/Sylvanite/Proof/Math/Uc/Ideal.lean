import Sylvanite.Proof.Math.Uc.IdealStep
import Sylvanite.Proof.Math.Uc.Fixed
/-! The hybrid with renamed outputs is the ideal world until a flag is raised. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Idl
open Model
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F}
  {U : Aux P} {bytes : O → Bytes} {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α : Type} {s : Hyb C}

theorem hybHash_any (h : s.flags.Any) (q : Q) : Leaves (·.2.flags.Any) (hybHash P q s) := by
  unfold hybHash
  split
  · refine .bind _ fun ⟨i, k⟩ => ?_
    dsimp only; split
    · refine .bind _ fun c => ?_
      split
      · split
        · refine .map _ fun _ => ?_
          dsimp only; split_ifs; · exact h
          split; · exact h
          simp [Flags.Any]
        · exact .map _ fun _ => h
      · exact .map _ fun _ => h
    · exact .map _ fun _ => h
  · exact .map _ fun _ => h

theorem hybValue_any (h : s.flags.Any) (sk i t x) :
    Leaves (·.2.flags.Any) (hybValue (P := P) bytes sk i t x s) :=
  .bind _ fun _ => .bind _ fun _ => .pure (by simp only [Flags.Any] at h ⊢; tauto)

theorem Leaves_bind' {Q R β γ} {p : β → Prop} {p' : γ → Prop} {c : Comp Q R β} (hc : Leaves p c)
    {k : β → Comp Q R γ} (h : ∀ b, p b → Leaves p' (k b)) : Leaves p' (c >>= k) := by
  induction hc with
  | pure a => exact h _ a
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih

theorem hybCall_any (h : s.flags.Any) (q : Call free) :
    Leaves (·.2.flags.Any) (hybCall U bytes v lim q s) := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [hybCall]
  · exact .map _ fun _ => h
  · exact .map _ fun _ => by simp only [Flags.Any] at h ⊢; tauto
  · exact .map _ fun _ => by dsimp only; split_ifs <;> exact h
  · exact .map _ fun _ => h
  · exact .map _ fun r => by dsimp only; cases r.2 <;> exact h
  · refine .bind _ fun _ => ?_
    split
    · exact .map' (hybValue_any h ..) fun _ => id
    · exact .pure h
  · refine .bind _ fun _ => ?_
    split
    · exact Leaves_bind' (hybValue_any h ..) fun _ h => .map _ fun _ => h
    · exact .pure h
  · exact .map _ fun _ => by simp only [Flags.Any] at h ⊢; tauto
  · split
    · exact .pure h
    · exact .map _ fun _ => by simp only [Flags.Any] at h ⊢; tauto
  · split
    · split_ifs; · exact .pure h
      refine .bind _ fun ⟨⟨l, d⟩, st⟩ => ?_
      cases d
      · exact .pure (by simp only [Flags.Any] at h ⊢; tauto)
      · exact .bind _ fun _ => .pure (by simp only [Flags.Any] at h ⊢; tauto)
    · exact .pure h

theorem two_run {X σ τ : Type} {RX : X → Type} {h₁ : ∀ q, σ → PMF (RX q × σ)}
    {h₂ : ∀ q, τ → PMF (RX q × τ)} (Φ : σ → τ → Prop) (bad : σ → Prop) (c : Comp X RX α) {s t}
    (r₀ : Φ s t) (keep : ∀ q x, bad x → ∀ o ∈ (h₁ q x).support, bad o.2)
    (step : ∀ q x y, Φ x y → Two (fun o o' => bad o.2 ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) (h₁ q x) (h₂ q y)) :
    Two (fun x y => bad x.2 ∨ x.1 = y.1) (c.run h₁ s) (c.run h₂ t) :=
  ⟨(run_until_bad Φ bad (fun _ => False) keep (by simp)
      (fun q x y a _ _ => (step q x y a).1.mono (fun _ _ => Or.imp_right .inr) le_rfl) c r₀).mono
      (fun _ _ => by rintro (a | a | a); exacts [.inl a, a.elim, .inr a.1]) le_rfl,
    (run_until_bad (fun y x => Φ x y) (fun _ => False) bad (by simp) keep
      (fun q y x a _ _ => (step q x y a).2.mono
        (fun _ _ a => .inr (a.imp_right fun a => ⟨a.1.symm, a.2⟩)) le_rfl) c r₀).mono
      (fun _ _ => by rintro (a | a | a); exacts [a.elim, .inl a, .inr a.1.symm]) le_rfl⟩

theorem Two.map_left {β γ : Type} {Φ : α → β → Prop} {u : γ → α} {μ p}
    (h : Two (fun a b => Φ (u a) b) μ p) : Two Φ (μ.map u) p := ⟨.map_left h.1, .map_right h.2⟩

variable {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}

theorem ideal_fixed (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
    (Z : Env (Rom Q A) free Leak α) (H : Q → A) (G : Point → O) {g}
    (g₁ : ∀ q s, g (.inl q) s = sim (P.simulator bytes) (.inl q) s)
    (g₂ : ∀ q s, g (.inr q) s = functionality S (P.simulator bytes) v lim q s) :
    Two (fun x y => x.1.2.flags.Any ∨ x.1.1 = y.1)
      ((hden U G (hyb U bytes v lim Z) ({}, [])).eval H)
      ((den bytes G (Z.sim g ((P.simulator bytes).init, {}))).eval H) := by
  rw [hden, hyb, sim_sim, eval_map, eval_sim, den, subst_sim, eval_sim]
  refine .map_left (two_run (fun (x : Hyb C × Keys P × P.L) (y : (P.State × P.L) × Fn) =>
    y.2 = x.1.f ∧ y.1.2 = x.2.2 ∧ Rel H G x.1 x.2.1 y.1.1) (·.1.flags.Any) Z
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, by simp, fun _ => rfl⟩ ?_ ?_)
  · intro q x hx o ho
    rw [eval_map] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    rw [eval_sim] at ho'
    rcases q with (e | q) | q
    · exact e.elim
    · exact (hybHash_any hx q).run _ _ o ho'
    · exact (hybCall_any hx q).run _ _ o ho'
  · rintro q ⟨s, k, L⟩ ⟨⟨st, _⟩, _⟩ ⟨rfl, e, r⟩
    cases e
    rw [eval_map]
    rcases q with (e | q) | q
    · exact e.elim
    · have e := (congrArg (eval H) (den_hashCall bytes G q (st, L) s.f)).trans (eval_map ..)
      erw [g₁, e]; exact .map_iff (step_hash h.static h.apart r q)
    · have e := congrArg (eval H) (den_functionality bytes G v lim q st L s.f)
      erw [g₂, e]; exact .map_left (step_call h.static h.apart (h.laws H) r q)

theorem _root_.Sylvanite.Final.Uc.hybB_ideal (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
    (Z : Env (Rom Q A) free Leak α) :
    Lift (fun x y => x.Bad ∨ x.1.1.1 = y) 0 (hybB U bytes v lim Z)
      (ideal S (P.simulator bytes) v lim Z) ∧
    Lift (fun y x => x.Bad ∨ x.1.1.1 = y) 0 (ideal S (P.simulator bytes) v lim Z)
      (hybB U bytes v lim Z) := by
  have key := fun (H' : ∀ q : Q ⊕ Point, SumR (fun _ => A) (fun _ => O) q) g g₁ g₂ =>
    ideal_fixed (v := v) (lim := lim) h Z (fun q => H' (.inl q)) (fun p => H' (.inr p)) (g := g) g₁ g₂
  simp only [← eval_closedB] at key
  have un : ∀ {β γ δ : Type} {Ψ : γ → δ → Prop} {u : β → γ} {p : PMF β} {p'},
      Two Ψ (p.map u) p' → Two (fun a b => Ψ (u a) b) p p' := fun {β γ δ Ψ u p p'} t =>
    ⟨((Lift.of_map_eq (ε := 0) rfl).trans t.1).mono (fun _ _ ⟨_, a, b⟩ => by subst a; exact b) (by simp),
      (t.2.trans (Lift.of_eq_map (ε := 0) rfl)).mono (fun _ _ ⟨_, b, a⟩ => by subst a; exact b) (by simp)⟩
  rw [ideal, run_map']
  refine ⟨.map_right (@lift_rom _ _ _ _ _ (_) (_) _ _ _ fun H' => ?_), .map_left (@lift_rom _ _ _ _ _ (_) (_) _ _ _ fun H' => ?_)⟩ <;>
    erw [@strip_hon _ _ _ _ (_) (_), @strip.eq_1 _ _ _ _ (_) (_), eval_den bytes H' _ fun _ => rfl]
  · exact (un (key H' _ (fun _ _ => rfl) fun _ _ => rfl)).1.mono (fun _ _ => Or.imp_left Or.inl) le_rfl
  · exact (un (key H' _ (fun _ _ => rfl) fun _ _ => rfl)).2.mono (fun _ _ => Or.imp_left Or.inl) le_rfl

end Sylvanite.Final.Uc.Idl
