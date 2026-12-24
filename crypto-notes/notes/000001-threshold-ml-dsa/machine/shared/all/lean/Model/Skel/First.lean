import Model.Skel.Vec
namespace Skel
open Dist Prog

variable {Q A α : Type}

structure KSim (S S' : Sys Q A) (cmp : S.σ → Dist S'.σ) : Prop where
  mass : ∀ s, (cmp s).mass = 1
  init : ∀ G, S.init.E (fun s => (cmp s).E G) = S'.init.E G
  step : ∀ s q (G : A × S'.σ → Rat),
    (S.step s q).E (fun r => (cmp r.2).E (fun s' => G (r.1, s')))
      = (cmp s).E (fun s' => (S'.step s' q).E G)

theorem KSim.out {S S' : Sys Q A} {cmp} (H : KSim S S' cmp) (T : Prog Q A α) :
    Eqv (T.out S) (T.out S') := by
  have : ∀ (T : Prog Q A α) s (g : α → Rat), (T.run S.step s).E (fun r => g r.1)
      = (cmp s).E (fun s' => (T.run S'.step s').E (fun r => g r.1)) := by
    intro T
    induction T with
    | ret x => intro s g; simp only [run, E_pure]; rw [E_const, H.mass]; simp
    | ask q k ih =>
      intro s g
      simp only [run, E_bind]
      rw [← H.step s q (fun r => ((k r.1).run S'.step r.2).E (fun r => g r.1))]
      exact E_congr _ (fun r => ih r.1 r.2 g)
    | coin d k ih =>
      intro s g; simp only [run, E_bind]; rw [E_comm]; exact E_congr _ (fun b => ih b s g)
  intro g
  simp only [Prog.out, E_map, E_bind]
  rw [← H.init]; exact E_congr _ (fun s => this T s g)

/-- A system that draws its whole state at one first call with input i₀, from the law `D i₀`.
Before that call and after it, it acts by rules that do not depend on D. -/
@[reducible] def firstSys {I₀ Ev : Type} (D : I₀ → Dist (A × Ev)) (first : Q → Option I₀)
    (pre : Q → Dist A) (st : Step Ev Q A) : Sys Q A where
  σ := Option Ev
  init := Dist.pure none
  step := fun s q => match s with
    | none => (match first q with
      | some i₀ => (D i₀).map (fun r => (r.1, some r.2))
      | none => (pre q).map (fun a => (a, none)))
    | some e => (st e q).map (fun r => (r.1, some r.2))

section first
variable {I₀ Ev : Type} {D D' : I₀ → Dist (A × Ev)} {first : Q → Option I₀} {pre : Q → Dist A}
  {st : Step Ev Q A}

theorem first_after (T : Prog Q A α) (e : Ev) :
    Eqv (T.run (firstSys D first pre st).step (some e))
      (T.run (firstSys D' first pre st).step (some e)) := by
  intro g
  induction T generalizing e with
  | ret x => rfl
  | ask q k ih => simp only [run, E_bind, E_map]; exact E_congr _ (fun r => ih r.1 r.2)
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ (fun b => ih b e)

theorem first_renyi {b : Nat} {R : Rat} (hR : 1 ≤ R) (h : ∀ i₀, RenyiLe b (D i₀) (D' i₀) R) :
    SysRenyi b (firstSys D first pre st) (firstSys D' first pre st) R := by
  have hR0 : (0 : Rat) ≤ R := by grind
  have : ∀ {α : Type} (T : Prog Q A α), RenyiLe b (T.run (firstSys D first pre st).step none)
      (T.run (firstSys D' first pre st).step none) R := by
    intro α T
    induction T with
    | ret x => exact (RenyiLe.refl b _).mono hR
    | ask q k ih =>
      simp only [run]
      cases first q with
      | some i₀ =>
        have := (h i₀).kernel (fun r => (k r.1).run (firstSys D first pre st).step (some r.2))
        refine this.congr (fun g => by simp) (fun g => ?_)
        simp only [E_bind, E_map]; exact E_congr _ (fun r => first_after (k r.1) r.2 g)
      | none =>
        exact (RenyiLe.mix (pre q) hR0 (fun a => ih a)).congr (fun g => by simp) (fun g => by simp)
    | coin d k ih => exact RenyiLe.mix d hR0 ih
  intro α T
  exact ((this T).map Prod.fst).congr (fun g => by simp [Prog.out]) (fun g => by simp [Prog.out])

theorem first_close {δ : Rat} (hδ : 0 ≤ δ) (h : ∀ i₀, Close δ (D i₀) (D' i₀)) :
    SysClose δ (firstSys D first pre st) (firstSys D' first pre st) := by
  have : ∀ {α : Type} (T : Prog Q A α), Close δ (T.run (firstSys D first pre st).step none)
      (T.run (firstSys D' first pre st).step none) := by
    intro α T
    induction T with
    | ret x => exact (Close.refl _).mono hδ
    | ask q k ih =>
      simp only [run]
      cases first q with
      | some i₀ =>
        have := (h i₀).kernel (fun r => (k r.1).run (firstSys D first pre st).step (some r.2))
        refine this.congr (fun g => by simp) (fun g => ?_)
        simp only [E_bind, E_map]; exact E_congr _ (fun r => first_after (k r.1) r.2 g)
      | none =>
        exact (Close.mix (pre q) hδ (fun a _ => ih a)).congr (fun g => by simp) (fun g => by simp)
    | coin d k ih => exact Close.mix d hδ (fun b _ => ih b)
  intro α T
  exact ((this T).kernel (fun r => Dist.pure r.1)).congr
    (fun g => by simp [Prog.out]) (fun g => by simp [Prog.out])

end first

section prod
variable {J Ev Cv : Type} [DecidableEq J]

theorem prodF_dom {k k' : J → Dist Ev} (e₀ : J → Ev) {F : Rat} (hF : 0 ≤ F)
    (h : ∀ j, Dom F (k j) (k' j)) (u : List J) :
    Dom (F ^ u.length) (prodF k e₀ u) (prodF k' e₀ u) := by
  induction u with
  | nil => rw [List.length_nil, Rat.pow_zero]; exact Dom.refl _
  | cons j u ih =>
    rw [List.length_cons, Rat.pow_succ, Rat.mul_comm]
    exact (h j).bind (Rat.pow_nonneg hF) (fun x _ => ih.map _)

theorem prodF_bind (k : J → Dist Cv) (p : J → Cv → Dist Ev) (c₀ : J → Cv) (e₀ : J → Ev)
    {u : List J} (hn : u.Nodup) :
    Eqv (prodF (fun j => (k j).bind (p j)) e₀ u)
      ((prodF k c₀ u).bind (fun c => prodF (fun j => p j (c j)) e₀ u)) := by
  induction u with
  | nil => intro G; simp [prodF]
  | cons j u ih =>
    have hn' := List.nodup_cons.mp hn
    intro G
    simp only [prodF, E_bind, E_map, setAt_self]
    apply E_congr; intro x
    rw [E_congr _ (fun y => ih hn'.2 _)]
    simp only [E_bind]
    rw [E_comm]
    apply E_congr; intro c
    apply E_congr; intro y
    exact prodF_congr e₀ (fun i hi => by
      rw [setAt_ne _ _ (fun e : i = j => hn'.1 (e ▸ hi))]; exact Eqv.refl _) _

end prod
end Skel
