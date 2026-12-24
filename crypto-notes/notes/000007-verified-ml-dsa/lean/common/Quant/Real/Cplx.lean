import Quant.Real.Near
namespace Skel.QL
open Skel Skel.Q Sig Sig.Real Lean.Grind
variable {X Y : Type} {R : Reg X Y} {Q A α β σ : Type}

abbrev VC (R : Reg X Y) := VR R × VR R
noncomputable def nrmC (v : VC R) : ℝ := nrmR R v.1 + nrmR R v.2
noncomputable def appC (P S : R.B → R.B → ℝ) (v : VC R) : VC R :=
  (fun b => appR R P v.1 b - appR R S v.2 b, fun b => appR R S v.1 b + appR R P v.2 b)
structure InsC (R : Reg X Y) (β : Type) where
  l : List β
  P : β → R.B → R.B → ℝ
  S : β → R.B → R.B → ℝ
  le : ∀ v, rsum l (fun o => nrmC (appC (P o) (S o) v)) ≤ nrmC v
inductive CP (R : Reg X Y) (Q A : Type) (α : Type) : Type 1
  | ret (x : α)
  | ask (q : Q) (k : A → CP R Q A α)
  | coin {β : Type} (d : Dist β) (k : β → CP R Q A α)
  | meas {β : Type} (I : InsC R β) (k : β → CP R Q A α)
  | qry (ov : Table X Y) (k : CP R Q A α)
noncomputable def CP.run [DecidableEq X] (h : X → Y) (st : Step σ Q A) (g : α × σ → Rat) : CP R Q A α → VC R → σ → ℝ
  | .ret x, v, s => nrmC v * ofRat (g (x, s))
  | .ask q k, v, s => ER (st s q) fun r => run h st g (k r.1) v r.2
  | .coin d k, v, s => ER d fun b => run h st g (k b) v s
  | .meas I k, v, s => rsum I.l fun o => run h st g (k o) (appC (I.P o) (I.S o) v) s
  | .qry ov k, v, s => run h st g k (orcR R (over ov h) v.1, orcR R (over ov h) v.2) s
def CP.Budget (c : Q → Nat) (cq : Nat) : CP R Q A α → Nat → Prop
  | .ret _, _ => True
  | .ask q k, n => c q ≤ n ∧ ∀ a, Budget c cq (k a) (n - c q)
  | .coin d k, n => ∀ b, d.Supp b → Budget c cq (k b) n
  | .meas _ k, n => ∀ o, Budget c cq (k o) n
  | .qry _ k, n => cq ≤ n ∧ Budget c cq k (n - cq)

@[reducible] def double (R : Reg X Y) : Reg X Y where
  B := R.B × Bool
  uB := R.uB.map (·, false) ++ R.uB.map (·, true)
  nodup := List.nodup_append.2 ⟨List.pairwise_map.2 (R.nodup.imp fun n e => n (congrArg Prod.fst e)),
    List.pairwise_map.2 (R.nodup.imp fun n e => n (congrArg Prod.fst e)), fun a ha b hb e => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
      cases e⟩
  all b := by
    obtain ⟨b, s⟩ := b
    cases s
    · exact List.mem_append_left _ (List.mem_map.2 ⟨b, R.all b, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨b, R.all b, rfl⟩)
  b0 := (R.b0, false)
  y0 := R.y0
  pt b := R.pt b.1
  act y b := (R.act y b.1, b.2)
  act_act y b := by rw [R.act_act]
  pt_act y b := R.pt_act y b.1
def join (v : VC R) : VR (double R) := fun b => match b.2 with | false => v.1 b.1 | true => v.2 b.1
noncomputable def block (P S : R.B → R.B → ℝ) : (double R).B → (double R).B → ℝ := fun b c =>
  match b.2, c.2 with
  | false, false => P b.1 c.1 | false, true => - S b.1 c.1 | true, false => S b.1 c.1 | true, true => P b.1 c.1

theorem rsum_append {ι : Type} (f : ι → ℝ) (v : List ι) : ∀ u : List ι, rsum (u ++ v) f = rsum u f + rsum v f
  | [] => by simp only [List.nil_append, rsum]; grind
  | x :: u => by simp only [List.cons_append, rsum, rsum_append f v u]; grind
theorem rsum_double (f : R.B × Bool → ℝ) :
    rsum (double R).uB f = rsum R.uB (fun b => f (b, false)) + rsum R.uB fun b => f (b, true) := by
  show rsum (_ ++ _) f = _
  rw [rsum_append, rsum_map, rsum_map]
theorem nrm_join (v : VC R) : nrmR (double R) (join v) = nrmC v := rsum_double _
theorem app_join (P S : R.B → R.B → ℝ) (v : VC R) : appR (double R) (block P S) (join v) = join (appC P S v) := by
  funext b
  obtain ⟨b, s⟩ := b
  unfold appR
  rw [rsum_double]
  cases s
  · have := rsum_mul (-1) (fun c => S b c * v.2 c) R.uB
    have e : rsum R.uB (fun c => - S b c * v.2 c) = rsum R.uB fun c => -1 * (S b c * v.2 c) := rsum_congr fun c _ => by grind
    show rsum R.uB (fun c => P b c * v.1 c) + rsum R.uB (fun c => - S b c * v.2 c) =
      rsum R.uB (fun c => P b c * v.1 c) - rsum R.uB fun c => S b c * v.2 c
    rw [e, this]; grind
  · rfl
theorem join_split (w : VR (double R)) : join (fun b => w (b, false), fun b => w (b, true)) = w :=
  funext fun b => by obtain ⟨b, s⟩ := b; cases s <;> rfl
noncomputable def InsC.real (I : InsC R β) : InsR (double R) β :=
  ⟨I.l, fun o => block (I.P o) (I.S o), fun w => by
    rw [← join_split w]; simp only [app_join, nrm_join]; exact I.le _⟩
noncomputable def CP.real : CP R Q A α → RP (double R) Q A α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => (k a).real
  | .coin d k => .coin d fun b => (k b).real
  | .meas I k => .meas I.real fun o => (k o).real
  | .qry ov k => .qry ov k.real

theorem CP.run_real [DecidableEq X] (h : X → Y) (st : Step σ Q A) (g : α × σ → Rat) (T : CP R Q A α) (v : VC R) (s : σ) :
    RP.run h st g T.real (join v) s = T.run h st g v s := by
  induction T generalizing v s with
  | ret x => simp only [CP.real, RP.run, CP.run, nrm_join]
  | ask q k ih => simp only [CP.real, RP.run, CP.run, ih]
  | coin d k ih => simp only [CP.real, RP.run, CP.run, ih]
  | meas I k ih => simp only [CP.real, RP.run, CP.run, InsC.real, app_join, ih]
  | qry ov k ih =>
    have e : orcR (double R) (over ov h) (join v) = join (orcR R (over ov h) v.1, orcR R (over ov h) v.2) :=
      funext fun b => by obtain ⟨b, s⟩ := b; cases s <;> rfl
    simp only [CP.real, RP.run, CP.run, e, ih]
theorem join_v0 : join (up R R.v0, fun _ => 0) = up (double R) (double R).v0 := by
  funext b
  obtain ⟨b, s⟩ := b
  cases s
  · show ofRat (R.v0 b) = ofRat ((double R).v0 (b, false))
    unfold Reg.v0
    by_cases e : b = R.b0
    · rw [if_pos e, if_pos (by rw [e])]
    · rw [if_neg e, if_neg fun x => e (congrArg Prod.fst x)]
  · show 0 = ofRat ((double R).v0 (b, true))
    unfold Reg.v0
    rw [if_neg fun x => nomatch (congrArg Prod.snd x : true = false)]; rfl
theorem CP.budget_real {c : Q → Nat} {cq : Nat} {T : CP R Q A α} {n : Nat} (h : T.Budget c cq n) : T.real.Budget c cq n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry ov k ih => exact ⟨h.1, ih h.2⟩
noncomputable def Ctx.valC [DecidableEq X] {ι : Type} (C : Ctx ι Q A α) (lift : Prog X Y (X → Y) → Prog Q A (X → Y))
    (T : ι → CP R Q A α) : ℝ :=
  ER C.D fun ω => ER ((lift (readAll R.y0 (R.pts ++ R.pts))).run (C.st ω) (C.s0 ω)) fun r =>
    CP.run r.1 (C.st ω) (C.g ω) (T (C.idx ω)) (up R R.v0, fun _ => 0) r.2
theorem valC_real [DecidableEq X] {ι : Type} {G : (ι → Prog Q A α) → Rat} {C : Ctx ι Q A α} (hC : Rep G C)
    (lift : Prog X Y (X → Y) → Prog Q A (X → Y)) (T : ι → CP R Q A α) :
    C.valC lift T = realVal G lift fun i => (T i).real := by
  have e : (double R).pts = R.pts ++ R.pts := by simp only [Reg.pts, List.map_append, List.map_map]; rfl
  rw [realVal_eq lift hC]
  simp only [Ctx.valC, Ctx.valR, e, ← join_v0, CP.run_real]

end Skel.QL
