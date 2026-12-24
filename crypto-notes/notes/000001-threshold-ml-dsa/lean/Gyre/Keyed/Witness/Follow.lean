import Gyre.Keyed.Witness.Events
import Gyre.Engine.Witness.Drive
/-! # The honest members follow a true path of the engine's plan -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {z : Seeds p.N π} {g : (x : In p π) → x.Out}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The places of the members are one plan over polynomials, at their points. -/
structure Plans (L : List (Party p)) (plc : Party p → List (Event p) → Plan Fq × Bool) (sh : List (Event p) → Plan Fq[X] × Bool) :
    Prop where
  at_ : ∀ j ∈ L, ∀ U, plc j U = ((sh U).1.map (eval (point j)), (sh U).2)
  snoc : ∀ U e, sh (U ++ [e]) = (((sh U).1.after e).1, (sh U).2 || ((sh U).1.after e).2)
  low : ∀ U, (sh U).1.Low p.f
/-- The events that the members' moves make here. -/
def Simple (γ : Ext Fq) : Event p → Prop
  | .sums _ | .echoed | .shown _ => True
  | .coin r => r = γ
  | _ => False
def polysOf : Plan Fq[X] → List (Engine.Poly p) | .show v _ _ => v.map fun x i => x.coeff i | _ => []
variable (L : List (Party p)) (n : Party p → ℕ) (M : Members p) (σ : π.sig.Sig) (sh : List (Event p) → Plan Fq[X] × Bool)
/-- The moves of an honest coordinator for one event. -/
def movesOf (U : List (Event p)) : Event p → List (Move p π)
  | .sums o => L.map fun j => .sums (n j) o
  | .coin _ => L.map fun j => .coin (n j)
  | .echoed => (L.map fun j => .vouch (n j)) ++ L.map fun j => .pass (n j) (sigs M σ)
  | .shown _ => (L.map fun j => .release (n j)) ++ L.map fun j => .take (n j) (polysOf (sh U).1) (sigs M σ)
  | _ => []
def movesAlong : List (Event p) → List (Event p) → List (Move p π)
  | _, [] => []
  | U, e :: V => movesOf L n M σ sh U e ++ movesAlong (U ++ [e]) V
variable {L n M σ sh} {base : Party p → Proc p π} {D : Finset (Party p)} {h : Party p → Option (Head p π)}
  {spares : Party p → π.kem.EK} {job : Job p π} {plc : Party p → List (Event p) → Plan Fq × Bool}
theorem follow (F : Frame (Γ := Γ) (H := H) (E := E) L n base D h (M, spares) job plc) (Pl : Plans L plc sh) {γ : Ext Fq}
    (hg : ∀ V', g (.coin (job, M) V') = γ) (hT : p.T ≤ #(univ.filter fun i => (M i).isSome))
    (hf : 2 * p.f + 1 ≤ #(univ.filter fun i => (M i).isSome)) {key : Prop} :
    ∀ (V U : List (Event p)) {S s}, Engine.Witness.Path key ((sh U).1.map (eval 0)) (sh U).2 V → (∀ e ∈ V, Simple γ e) →
      Sh L n base D h U S s → Ends z g (fun s' => ∃ S', Sh L n base D h (U ++ V) S' s' ∧ ∃ w, s'.disk = s.disk ++ w)
        (run enc Γ H E (movesAlong L n M σ sh U V) s) := by
  intro V
  induction V with
  | nil => intro U S s _ _ hs; exact ⟨S, by simpa using hs, [], by simp⟩
  | cons e V ih =>
    intro U S s hP hV hs
    have next : Engine.Witness.Path key ((sh (U ++ [e])).1.map (eval 0)) (sh (U ++ [e])).2 V := by
      simpa only [Pl.snoc, Plan.after_map] using hP.2
    have tail : ∀ S₁ s₁, Sh L n base D h (U ++ [e]) S₁ s₁ → (∃ w, s₁.disk = s.disk ++ w) →
        Ends z g (fun s' => ∃ S', Sh L n base D h (U ++ e :: V) S' s' ∧ ∃ w, s'.disk = s.disk ++ w)
          (run enc Γ H E (movesAlong L n M σ sh (U ++ [e]) V) s₁) := fun S₁ s₁ h₁ ⟨w, hw⟩ =>
      Path.imp (ih (U ++ [e]) next (fun x hx => hV x (.tail _ hx)) h₁) fun s' ⟨S', a, w', b⟩ =>
        ⟨S', by simpa using a, w ++ w', by rw [b, hw, List.append_assoc]⟩
    have fit := hP.1
    have he := hV e (.head _)
    generalize hc : (sh U).1 = c at fit
    show Ends z g _ (run enc Γ H E (movesOf L n M σ sh U e ++ movesAlong L n M σ sh (U ++ [e]) V) s)
    cases e with
    | sums o =>
      obtain ⟨k, e1⟩ := fit
      cases c <;> simp only [Plan.map, reduceCtorEq] at e1
      rename_i v k'
      obtain ⟨rfl, -⟩ := Plan.sum.inj e1
      refine ends_run_append (ev_sums F hs _ fun j hj => ⟨_, _, _, by rw [Pl.at_ j hj, hc]; rfl, by simp⟩) fun s₁ ⟨a, b⟩ =>
        tail _ s₁ a ⟨[], by simp [b]⟩
    | coin r =>
      obtain rfl : r = γ := he
      refine ends_run_append (ev_coin F hs fun j hj => ?_) fun s₁ ⟨a, b⟩ => tail _ s₁ (by rw [hg] at a; exact a) ⟨[], by simp [b]⟩
      obtain ⟨k, e1⟩ := fit
      cases c <;> simp only [Plan.map, reduceCtorEq] at e1
      exact ⟨_, _, by rw [Pl.at_ j hj, hc]; rfl⟩
    | echoed =>
      refine ends_run_append (ev_echo F hs σ hT fun j hj => ?_) fun s₁ ⟨a, b⟩ => tail _ s₁ a ⟨[], by simp [b]⟩
      obtain ⟨k, e1⟩ := fit
      cases c <;> simp only [Plan.map, reduceCtorEq] at e1
      exact ⟨_, _, by rw [Pl.at_ j hj, hc]; rfl⟩
    | shown o =>
      obtain ⟨nt, k, e1, -⟩ := fit
      cases c <;> simp only [Plan.map, reduceCtorEq] at e1
      rename_i v note k'
      obtain ⟨rfl, -, -⟩ := Plan.show.inj e1
      have low : ∀ x ∈ v, x.natDegree ≤ p.f := by have := Pl.low U; rw [hc] at this; exact this.1
      have hP (j : Party p) : (polysOf (p := p) (.show v note k' : Plan Fq[X])).map (·.at j) = v.map (eval (point j)) := by
        simp only [polysOf, List.map_map]; exact List.map_congr_left fun x hx => Engine.Witness.coef_at (low x hx) j
      have h0 : (polysOf (p := p) (.show v note k' : Plan Fq[X])).map (· 0) = v.map (eval 0) := by
        simp only [polysOf, List.map_map]; exact List.map_congr_left fun x _ => coeff_zero_eq_eval_zero x
      simp only [movesOf, hc]
      refine ends_run_append (ev_show F hs σ hf _ (fun j o => (k' o).map (eval (point j))) fun j hj =>
        ⟨note, (sh U).2, by rw [Pl.at_ j hj, hc, hP]; rfl⟩) fun s₁ ⟨a, b⟩ => tail _ s₁ (by rw [h0] at a; exact a) ⟨_, b⟩
    | _ => exact he.elim
theorem movesAlong_append (U V W : List (Event p)) :
    movesAlong (π := π) L n M σ sh U (V ++ W) = movesAlong L n M σ sh U V ++ movesAlong L n M σ sh (U ++ V) W := by
  induction V generalizing U with
  | nil => simp [movesAlong]
  | cons e V ih => simp [movesAlong, ih, List.append_assoc]
/-- A program that leads to its lock has a true path there, with every challenge 1, made of simple events. -/
theorem lead_path {key} {c : Plan Fq} {P} (h : Engine.Witness.Leads c P) (hc : ∀ k, c ≠ .lock k) :
    ∃ V : List (Event p), Engine.Witness.Path key c false V ∧ (c.run V).2 = true ∧ P (c.run V).1 ∧ ∀ e ∈ V, Simple (.of 1) e := by
  have go {c k : Plan Fq} {e : Event p} (f : Engine.Witness.Fit key c false e) (se : Simple (.of 1) e) (hk : c.pre e = k)
      (h : Engine.Witness.Leads k P)
      (ih : (∀ x, k ≠ .lock x) → ∃ V : List (Event p), Engine.Witness.Path key k false V ∧ (k.run V).2 = true ∧ P (k.run V).1 ∧
        ∀ e ∈ V, Simple (.of 1) e) :
      ∃ V : List (Event p), Engine.Witness.Path key c false V ∧ (c.run V).2 = true ∧ P (c.run V).1 ∧ ∀ e ∈ V, Simple (.of 1) e := by
    by_cases hl : ∃ x, k = .lock x
    · obtain ⟨x, rfl⟩ := hl
      refine ⟨[e], ⟨f, trivial⟩, ?_⟩
      simpa [Plan.run_cons, Plan.run_nil, Plan.after_eq, hk, Plan.settle] using (⟨h, se⟩ : P x ∧ Simple (.of 1) e)
    · obtain ⟨V, h1, h2, h3, h4⟩ := ih fun x e => hl ⟨x, e⟩
      have e' : c.after e = (k, false) := by rw [Plan.after_eq, hk]; cases k <;> first | rfl | exact (hl ⟨_, rfl⟩).elim
      exact ⟨e :: V, ⟨f, by simpa [e'] using h1⟩, by simpa [Plan.run_cons, e'] using h2, by simpa [Plan.run_cons, e'] using h3,
        fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ se) (h4 x)⟩
  have one : Ext.of (1 : Fq) ≠ 0 := fun x => by simpa [Ext.of] using congrFun x 0
  induction c with
  | sum v k ih => exact go (e := .sums v) ⟨_, rfl⟩ trivial rfl h (ih v h)
  | coin k ih => exact go (e := .coin (.of 1)) ⟨_, rfl⟩ rfl rfl (h _ one) (ih _ (h _ one))
  | echo k ih => exact go (e := .echoed) ⟨_, rfl⟩ trivial rfl h (ih h)
  | «show» v n k ih =>
    refine go (e := .shown v) ⟨_, _, rfl, .inr fun rho t s1 e => ?_⟩ trivial rfl h (ih v h)
    have : Engine.Witness.Leads (k v) P := h
    rw [e] at this; exact this
  | lock k => exact (hc k rfl).elim
  | _ => exact h.elim
end Gyre.Keyed.Witness

