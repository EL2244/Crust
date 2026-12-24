import Frm.InvPlain
namespace Frm.Inv
open Skel Skel.Dist Comp Classical
variable {Pt Ky Pk In X O HX HY Ω Z : Type}

structure Round (D : Cls Ky Pk Unit In X O HX HY) (Ω Z : Type) where
  draw : Dist Ω
  w0 : Ω
  z0 : Z
  /-- the true values of the relations, on the key and ω -/
  sh : Ky → Ω → Z
  test : Z → Prop
  out : Ω → Z → X
  /-- the simulator's distribution of the opened values -/
  sim : Dist Z
variable {D : Cls Ky Pk Unit In X O HX HY} (B : Round D Ω Z) (n : Nat)
def Round.Rel (k : Ky) (w : Ω) (z : Z) (x : Unit × X) : Prop := z = B.sh k w ∧ (B.test z → x.2 = B.out w z)
/-- The opened values have the distribution sim, and given values that pass the test, the outputs have the distribution of a slot. -/
def Round.Couples : Prop := ∀ k (f : Ω → Rat) (f' : Z → Unit × X → Rat), (∀ z x, 0 ≤ f' z x) →
  (∀ w z x, B.Rel k w z x → f w ≤ f' z x) → B.draw.E f ≤ B.sim.E fun z => (D.slot k).E (f' z)

inductive BA (Pt Z : Type) | src (q : SA Pt) | reveal (a : Nat) | fix (a : Nat) (z : Z)
inductive BC (Pk Z : Type) | src (c : SC Pk Unit) | vals (z : Z) | bit (b : Bool)
abbrev Fx (Z : Type) := Nat → Option Z
/-- The calls that are not passed on: true values tv, fixed values fx. .inr passes the call to the source. -/
noncomputable def Round.own (tv : Nat → Z) (fx : Fx Z) : BA Pt Z → (BC Pk Z × Fx Z) ⊕ SA Pt
  | .reveal a => .inl (if a < n then .vals (tv a) else .bit false, fx)
  | .fix a z => .inl (if fx a = none then (.bit true, put fx a (some z)) else (.bit false, fx))
  | .src (.hand a i) => if a < n ∧ fx a = some (tv a) ∧ B.test (tv a) then .inr (.hand a i) else .inl (.bit false, fx)
  | .src q => .inr q
/-- A source with a table tv of true values beside it. -/
@[reducible] noncomputable def Round.wrapSrc (init : Dist ((Nat → Z) × SSt Pt Ky Unit X)) :
    Src Pt (Pub Pt Pk Unit) X (BA Pt Z) (BC Pk Z) where
  σ := Fx Z × (Nat → Z) × SSt Pt Ky Unit X
  init := init.map fun s => (fun _ => none, s)
  hon s q := .pure (ans D s.2.2 q.1 q.2, s)
  adv s q := match B.own n s.2.1 s.1 q with
    | .inl r => .pure (r.1, (r.2, s.2))
    | .inr q => ((D.src n).adv s.2.2 q).map fun r => (.src r.1, (s.1, s.2.1, r.2))
/-- **The key and n runs on the arithmetic black box**: slot a holds the outputs of run a. -/
noncomputable def Round.box : Src Pt (Pub Pt Pk Unit) X (BA Pt Z) (BC Pk Z) :=
  B.wrapSrc n (D.gen.bind fun k => (prodF (fun _ => B.draw) (fun _ => B.w0) (List.range n)).map fun w =>
    (fun a => B.sh k (w a), { k := k, xs := fun a => ((), B.out (w a) (B.sh k (w a))) }))
noncomputable def Round.zs : Dist (Nat → Z) := prodF (fun _ => B.sim) (fun _ => B.z0) (List.range n)
noncomputable def Round.mid : Src Pt (Pub Pt Pk Unit) X (BA Pt Z) (BC Pk Z) :=
  B.wrapSrc n ((D.src n).init.bind fun s => (B.zs n).map fun z => (z, s))
noncomputable def Round.act (tv : Nat → Z) (fx : Fx Z) (q : BA Pt Z) : Prog (SA Pt) (SC Pk Unit) (BC Pk Z × Option ((Nat → Z) × Fx Z)) :=
  match B.own n tv fx q with
  | .inl r => .ret (r.1, some (tv, r.2))
  | .inr q => .ask q fun c => .ret (.src c, some (tv, fx))
/-- The simulator draws the opened values of all runs at its first call. -/
@[reducible] noncomputable def Round.simu : Simu (BA Pt Z) (BC Pk Z) (SA Pt) (SC Pk Unit) where
  τ := Option ((Nat → Z) × Fx Z)
  t0 := none
  step t q := match t with
    | none => .coin (B.zs n) fun tv => B.act n tv (fun _ => none) q
    | some t => B.act n t.1 t.2 q

theorem prod_couple (h : B.Couples) (k : Ky) (u : List Nat) : ∀ (f : (Nat → Ω) → Rat) (f' : (Nat → Z) → (Nat → Unit × X) → Rat),
    (∀ z x, 0 ≤ f' z x) → (∀ w z x, (∀ j ∈ u, B.Rel k (w j) (z j) (x j)) → (∀ j, j ∉ u → w j = B.w0) → f w ≤ f' z x) →
    u.Nodup → (prodF (fun _ => B.draw) (fun _ => B.w0) u).E f ≤
      (prodF (fun _ => B.sim) (fun _ => B.z0) u).E fun z => (prodF (fun _ => D.slot k) (fun _ => (D.s0, D.x0)) u).E (f' z) := by
  induction u with
  | nil => intro f f' _ hf _; simp only [prodF, E_pure]; exact hf _ _ _ (by simp) fun _ _ => rfl
  | cons j u ih =>
    intro f f' h0 hf hn
    simp only [prodF, E_bind, E_map]
    refine Rat.le_trans (h k _ (fun z x => (prodF (fun _ => B.sim) (fun _ => B.z0) u).E fun zs =>
      (prodF (fun _ => D.slot k) (fun _ => (D.s0, D.x0)) u).E fun xs => f' (setAt zs j z) (setAt xs j x))
      (fun _ _ => E_nonneg _ fun _ => E_nonneg _ fun _ => h0 _ _) fun w z x r => ?_) (le_of_eq' (E_congr _ fun z => E_comm _ _ _))
    refine ih _ (fun zs xs => f' (setAt zs j z) (setAt xs j x)) (fun _ _ => h0 _ _) (fun ws zs xs a b => hf _ _ _ (fun i hi => ?_) fun i hi => ?_)
      (List.nodup_cons.1 hn).2
    · by_cases c : i = j
      · subst c; simpa using r
      · simp only [setAt_ne _ _ c]; exact a i ((List.mem_cons.1 hi).resolve_left c)
    · rw [setAt_ne _ _ fun c => hi (by simp [c])]; exact b i fun c => hi (List.mem_cons_of_mem _ c)

end Frm.Inv
