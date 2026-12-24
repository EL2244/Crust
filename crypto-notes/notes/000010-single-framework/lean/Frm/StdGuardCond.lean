import Frm.StdGuardDef
import Frm.EvLin
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O Out HX HY : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : X → Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} {ε : Rat} {V : X → In → Prop}

theorem except_in {ev : Prog HX HY Out} {bad : Out → Prop} {τ tr} {s : Out → Prog HX HY (List O)} (hb : ∀ o, ¬ bad o)
    (h : Close ε tr ((ev.bind s).run (lazy uY) τ)) : CloseBut uY ev bad τ ε tr s := by
  unfold CloseBut
  rw [show (fun o => if bad o then Prog.fail else s o) = s from funext fun o => if_neg (hb o)]
  exact h.mono (ar1 Rat.le_refl (E_nonneg _ fun _ => ind_nonneg _))
theorem ar_out {a b ε : Rat} (h : a ≤ 1) (hb : 0 ≤ b) (hε : 0 ≤ ε) : a ≤ b + (ε + 1) := by grind
theorem except_out {ev : Prog HX HY Out} {bad : Out → Prop} {τ tr} (hF : (ev.run (lazy uY) τ).mass = 1) (hε : 0 ≤ ε)
    {s : Out → Prog HX HY (List O)} (hb : ∀ o, bad o) : CloseBut uY ev bad τ ε tr s := fun g hg => by
  have : ((ev.run (lazy uY) τ).Pr fun r => decide (bad r.1)) = 1 :=
    (E_congr _ fun r => by simp [hb, ind]).trans hF
  rw [this]
  exact ar_out (E_test_le_one _ hg) (E_nonneg _ fun _ => (hg _).1) hε
/-- The condition on V k is the condition except on the outputs for inputs outside V k. -/
theorem OutSimOn.but (hF : Total F uY) (hε : 0 ≤ ε) (h : OutSimOn Γ F V D mk idx d uY sim ε) :
    OutSimBut Γ F (fun k m _ => ¬ V k m) D mk idx d uY sim ε where
  key k a m τ s i := (em (V k m)).elim (fun v => except_in (fun _ z => z v) (h.key k a m τ s v i))
    fun v => except_out (hF k s m τ) Rat.le_refl fun _ => v
  slot k a g W m τ s i := (em (V k m)).elim (fun v => except_in (fun _ z => z v) (h.slot k a g W m τ s v i))
    fun v => except_out (hF k s m τ) hε fun _ => v

variable (t : Pb → In → HP HX HY Bool)
theorem guard_shape (h : Shape Γ idx (d + 1)) : Shape (guardPrg t Γ) idx (d + 1) where
  groups := h.groups
  fresh := h.fresh
  depth a p m vs l := by
    cases vs with
    | nil => cases l
    | cons v vs => exact h.depth a p m _ l
  reads a p m vs := by
    rcases vs with _ | ⟨v, vs⟩
    · rcases p with _ | ⟨q, p⟩
      · exact h.reads a [] m []
      · refine Ev.all_bind (Ev.all_true _) fun b _ => ?_
        cases b
        · exact fun _ e => nomatch e
        · exact h.reads a _ m []
    · exact h.reads a p m _
theorem guard_later (a p m v) : ∀ (j : Nat) (x : O) (vs : List O), trace (guardPrg t Γ) a p m v j (x :: vs) = trace Γ a p m v j (x :: vs)
  | 0, _, _ => rfl
  | j + 1, x, vs => congrArg (hbind (Γ.next a p m (x :: vs))) (funext fun o => by
      cases o with | none => rfl | some φ => exact guard_later a p m v j x _)
theorem guard_trace (a q p m v τ G) : ((trace (guardPrg t Γ) a (q :: p) m v (d + 1) []).prog.run (lazy uY) τ).E G =
    ((t q m).prog.run (lazy uY) τ).E fun r =>
      if r.1 then ((trace Γ a (q :: p) m v (d + 1) []).prog.run (lazy uY) r.2).E G else G ([], r.2) := by
  simp only [trace, guardPrg, prog_hbind, E_run_bind]
  refine E_congr _ fun r => ?_
  rcases r with ⟨_ | _, τ'⟩
  · simp [HP.prog, E_ret]
  · simp only [if_true]
    refine E_congr _ fun r => ?_
    rcases r with ⟨_ | φ, τ'⟩
    · rfl
    · exact congrArg (fun z : HP HX HY (List O) => (z.prog.run (lazy uY) τ').E G) (guard_later t a _ m v d _ [])

theorem ar_g {a b c ε : Rat} (h : a ≤ b + c + ε) : a ≤ b + (ε + c) := by grind
theorem guard_except {ev : Prog HX HY Out} (hF : ∀ τ, (ev.run (lazy uY) τ).mass = 1) (hε : 0 ≤ ε) {k : X} {q m τ tr} {tr0 : Table HX HY → Dist (List O × Table HX HY)}
    {s : Out → Prog HX HY (List O)} {s' : Option Out → Prog HX HY (List O)} (s1 : ∀ o, s' (some o) = s o) (s0 : s' none = .ret [])
    (h : V k m → ∀ τ, Close ε (tr0 τ) ((ev.bind s).run (lazy uY) τ))
    (e : ∀ G, Test G → tr.E G ≤ ((t q m).prog.run (lazy uY) τ).E fun r => if r.1 then (tr0 r.2).E G else G ([], r.2)) :
    CloseBut uY ((t q m).prog.bind fun b => if b then ev.map some else .ret none) (Passes V k m) τ ε tr s' := fun G hG => by
  refine ar_g (Rat.le_trans (e G hG) ?_)
  simp only [Pr, E_run_bind]
  rw [← E_add]
  refine Rat.le_trans (E_mono _ (g := fun r => _ + ε) fun r => ?_) (Rat.le_trans (le_of_eq' (E_add _ _ _))
    (ar2 (E_le_const _ (f := fun _ => ε) hε fun _ _ => Rat.le_refl)))
  rcases r with ⟨_ | _, τ'⟩
  · simp [E_ret, Passes, s0, ind]
    exact ar1 Rat.le_refl hε
  · simp only [if_true, E_run_map, Passes, Option.isSome_some, true_and, s1]
    by_cases v : V k m
    · have := h v τ' G hG
      rw [E_run_bind] at this
      simp only [v, not_true, if_false, decide_false, ind_false, E_zero, Rat.add_zero]
      exact this
    · simp only [v, not_false_eq_true, if_true, decide_true, ind_true, E_run_fail, E_zero, Rat.zero_add]
      exact Rat.le_trans (E_test_le_one _ hG) (ar1 (le_of_eq' (hF τ').symm) hε)
/-- **Guards.** If the condition holds on the inputs V k, it holds for the guarded program and the guarded algorithm except when an
input outside V k passes the guard. -/
theorem OutSimOn.guard (hF : Total F uY) (hε : 0 ≤ ε) (h : OutSimOn Γ F V D mk idx (d + 1) uY sim ε) :
    OutSimBut (guardPrg t Γ) (guardAlg t F) (Passes V) D mk idx (d + 1) uY (guardSim sim) ε where
  key k a m τ s i := guard_except t (hF k s m) Rat.le_refl (fun _ => rfl) rfl (fun v τ => h.key k a m τ s v i)
    fun G _ => le_of_eq' (guard_trace t a _ _ m _ τ G)
  slot k a g W m τ s i := guard_except t (hF k s m) hε (fun _ => rfl) rfl (fun v τ => h.slot k a g W m τ s v i) fun G hG => by
    rw [E_bind]
    refine Rat.le_trans (le_of_eq' ((E_congr _ fun x => guard_trace t a _ _ m _ τ G).trans (E_comm _ _ _))) (E_mono _ fun r => ?_)
    split
    · exact le_of_eq' (E_bind _ _ _).symm
    · exact E_le_const _ (hG _).1 fun _ _ => Rat.le_refl

end Frm.Std
